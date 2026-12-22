// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// @title VETO: Verifier-Efficient Transcript Objections
/// @notice A contract accepts a hash-based proximity proof without checking every query. The prover posts only a
/// header: the statement, the number of records, a Merkle commitment to the proof body, the per-round roots and a
/// bond. During a challenge window anyone may object by naming one atomic predicate and opening the few records it
/// reads. The contract checks that one predicate. The proof body itself is never read on chain.
///
/// The predicates are the conjuncts of the reference verifier's accept condition:
///   A1 one hash step of a Merkle authentication path,
///   A2 one folding step between consecutive rounds,
///   A3 one grinding check,
///   A4 the final polynomial against the last claimed value,
///   A5 one Fiat-Shamir transcript step, s_j = H(s_{j-1} || rec_j).
/// A5 is what makes the rest refutable: because every transcript state is a committed record, the contract can tell
/// a legitimate query index from an invented one by opening two consecutive states instead of rehashing the proof.
contract Veto {
    struct Header {
        bytes32 statement;
        bytes32 commitment;   // Merkle root over the proof records
        uint64 records;       // number of records, fixes the index range
        uint64 deadline;      // block number after which the proof is accepted
        uint128 bond;
        address prover;
        bool settled;
        bool refuted;
    }

    mapping(bytes32 => Header) public headers;
    mapping(bytes32 => bytes32) public roundRoot;   // keccak(id, round) => root

    event Posted(bytes32 indexed id, address prover, uint64 records, uint64 deadline);
    event Refuted(bytes32 indexed id, uint8 tag, uint64 index, address objector);
    event Accepted(bytes32 indexed id);

    error BadOpening();
    error PredicateHolds();
    error IndexOutOfRange();
    error WindowClosed();
    error WindowOpen();
    error AlreadySettled();

    uint64 public immutable window;

    /// @notice The field the proximity test works over. It is a constant of the protocol, not data an objector may
    /// choose: letting the caller pass it would let an objector break the fold of a correct record by naming another
    /// modulus, and the contract would accept a false objection.
    uint256 public immutable modulus;

    constructor(uint64 windowBlocks, uint256 fieldModulus) {
        window = windowBlocks;
        modulus = fieldModulus;
    }

    // ---------------------------------------------------------------- posting

    function post(bytes32 statement, bytes32 commitment, uint64 records, bytes32[] calldata roots)
        external payable returns (bytes32 id)
    {
        id = keccak256(abi.encodePacked(statement, commitment, records, msg.sender));
        require(headers[id].prover == address(0), "exists");
        headers[id] = Header({
            statement: statement, commitment: commitment, records: records,
            deadline: uint64(block.number) + window, bond: uint128(msg.value),
            prover: msg.sender, settled: false, refuted: false
        });
        for (uint256 r = 0; r < roots.length; r++) {
            roundRoot[keccak256(abi.encodePacked(id, r))] = roots[r];
        }
        emit Posted(id, msg.sender, records, headers[id].deadline);
    }

    function settle(bytes32 id) external {
        Header storage h = headers[id];
        if (h.settled) revert AlreadySettled();
        if (block.number <= h.deadline) revert WindowOpen();
        h.settled = true;
        emit Accepted(id);
        payable(h.prover).transfer(h.bond);
    }

    // ------------------------------------------------------- opening a record

    /// @dev One record opened against the commitment: `index` is the leaf position, `recordHash` the leaf, `path`
    /// its sibling list. Arguments are flat rather than a struct, which keeps the calldata layout simple and cheap.
    function _verifyOpening(bytes32 root, uint64 index, bytes32 recordHash, bytes32[] calldata path) private pure {
        bytes32 h = recordHash;
        uint256 i = index;
        for (uint256 d = 0; d < path.length; d++) {
            h = (i & 1 == 0) ? keccak256(abi.encodePacked(h, path[d]))
                             : keccak256(abi.encodePacked(path[d], h));
            i >>= 1;
        }
        if (h != root) revert BadOpening();
    }

    function _open(bytes32 id, uint64 index, bytes32 recordHash, bytes32[] calldata path) private view {
        Header storage h = headers[id];
        if (h.settled) revert AlreadySettled();
        if (block.number > h.deadline) revert WindowClosed();
        if (index >= h.records) revert IndexOutOfRange();
        _verifyOpening(h.commitment, index, recordHash, path);
    }

    function _win(bytes32 id, uint8 tag, uint64 index) private {
        Header storage h = headers[id];
        h.settled = true;
        h.refuted = true;
        emit Refuted(id, tag, index, msg.sender);
        payable(msg.sender).transfer(h.bond);
    }

    // ------------------------------------------------------------ predicates

    /// A5: the transcript step is wrong, s_j != H(s_{j-1} || rec_j). This predicate is what makes the index range
    /// of every other predicate checkable without rehashing the proof.
    function objectTranscript(
        bytes32 id, uint64 index, bytes32 prevState, bytes32 record, bytes32 curState,
        bytes32[] calldata prevPath, bytes32[] calldata curPath
    ) external {
        _open(id, index, keccak256(abi.encodePacked(prevState)), prevPath);
        _open(id, index + 1, keccak256(abi.encodePacked(record, curState)), curPath);
        if (keccak256(abi.encodePacked(prevState, record)) == curState) revert PredicateHolds();
        _win(id, 5, index);
    }

    /// A1: one hash step of an authentication path does not match the node above it.
    /// @dev The side is part of the committed record: if it were not, an objector could name the wrong side for a
    /// correct record, the recomputed node would differ from the one above it, and the contract would accept a false
    /// objection against a proof the reference verifier accepts.
    ///
    /// It is a `uint8` and not a `bool` on purpose. A committed `bool` occupies one byte but only two of its 256
    /// values are reachable through the ABI, so a prover could commit a third value that the reference verifier
    /// still reads and that no objector can present: a rejection with no refutation. E8 found exactly that, four
    /// times in 5,400 mutations. Every value a record commits must be presentable by an objection, and a one-byte
    /// field whose whole range is reachable restores that.
    function objectPathStep(
        bytes32 id, uint64 index, bytes32 lower, bytes32 sibling, bytes32 upper, uint8 side,
        bytes32[] calldata path
    ) external {
        _open(id, index, keccak256(abi.encodePacked(lower, sibling, upper, side)), path);
        bytes32 got = side != 0 ? keccak256(abi.encodePacked(sibling, lower))
                                : keccak256(abi.encodePacked(lower, sibling));
        if (got == upper) revert PredicateHolds();
        _win(id, 1, index);
    }

    /// A2: the value claimed in the next round is not the fold of this round's leaf values.
    function objectFold(
        bytes32 id, uint64 index, uint256 challenge, uint256 claimed,
        uint256[] calldata leaves, bytes32[] calldata path
    ) external {
        _open(id, index, keccak256(abi.encodePacked(leaves, challenge, claimed)), path);
        uint256 m = modulus;
        uint256 folded;
        for (uint256 i = leaves.length; i > 0; i--) {
            folded = addmod(mulmod(folded, challenge, m), leaves[i - 1] % m, m);
        }
        if (folded == claimed % m) revert PredicateHolds();
        _win(id, 2, index);
    }

    /// A4: the final polynomial breaks its degree bound, or does not evaluate to the value claimed for the last
    /// round. Both conjuncts of the reference verifier's last check live here, so one objection covers either failure.
    /// The degree bound is violated when any coefficient above it is non-zero, which is the test the reference
    /// verifier makes; a prover may pad with zeros and still be within the bound.
    function objectFinalPoly(
        bytes32 id, uint64 index, uint256 point, uint256 claimed, uint16 degreeBound,
        uint256[] calldata coeffs, bytes32[] calldata path
    ) external {
        _open(id, index, keccak256(abi.encodePacked(coeffs, point, claimed, degreeBound)), path);
        uint256 m = modulus;
        bool degreeOk = true;
        for (uint256 i = uint256(degreeBound) + 1; i < coeffs.length; i++) {
            if (coeffs[i] % m != 0) { degreeOk = false; break; }
        }
        uint256 ev;
        for (uint256 i = coeffs.length; i > 0; i--) {
            ev = addmod(mulmod(ev, point, m), coeffs[i - 1] % m, m);
        }
        if (degreeOk && ev == claimed % m) revert PredicateHolds();
        _win(id, 4, index);
    }

    /// A3: the grinding nonce of a round does not meet the difficulty.
    function objectGrinding(
        bytes32 id, uint64 index, bytes32 state, uint256 nonce, uint8 bits, bytes32[] calldata path
    ) external {
        _open(id, index, keccak256(abi.encodePacked(state, nonce, bits)), path);
        if (uint256(keccak256(abi.encodePacked(state, nonce))) < (uint256(1) << (256 - uint256(bits)))) {
            revert PredicateHolds();
        }
        _win(id, 3, index);
    }
}
