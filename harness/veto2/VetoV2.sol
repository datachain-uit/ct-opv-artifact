// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// @title VETO v2: an optimistic ("naysayer") verifier for a FRI low-degree test
/// @notice The prover posts a statement (the Merkle root of the function claimed to be close to a low-degree
/// polynomial) and one commitment C to the complete trace of a FRI verification, the "body". Nothing is verified
/// when the header is posted. During the challenge window anyone may object by naming ONE gate of the verifier,
/// opening against C exactly the records that gate reads, and letting the contract recompute that one gate. The
/// objection is accepted if and only if every opening verifies and the gate is false.
///
/// What makes this sound where the first version was not:
///   - The body is a list of records at indices that depend only on the public parameters. A gate reads records at
///     indices computed here from the gate's own index (q, r); the objector chooses neither an index nor a length.
///   - The contract owns every parameter: the field, the domain, the folding factor, the number of rounds, the number
///     of queries, the grinding difficulty and the size of the final polynomial are immutables of the deployment. No
///     record carries its own challenge, difficulty or degree bound.
///   - The Fiat-Shamir transcript is itself in the body (S_0 .. S_{M-1}, S_fin, S_q) and every link of it is a gate,
///     so a challenge or a query index that does not follow from the statement is refutable.
///   - Leaves and nodes are domain-separated (0x00 / 0x01) and a path against C has exactly h siblings, so an
///     internal node can never be opened as a record.
///
/// Records (all words are 32 bytes, big-endian; a word is reduced mod p where arithmetic is done, never rejected):
///   index r                 REC_S[r]    = root_r || S_r                         0 <= r < M
///   index M                 REC_FIN     = c_0 .. c_{D-1} || S_fin || W || S_q
///   index M+1+q             REC_Q[q]    = I_q                                   0 <= q < t
///   index M+1+t+2(qM+r)     REC_V[q][r] = the k values of leaf i_{q,r} of round r
///   index M+1+t+2(qM+r)+1   REC_B[q][r] = the depth_r siblings of that leaf, bottom-up
/// with i_{q,r} = I_q mod 2^depth_r and depth_r = n0 - kappa*(r+1).
contract VetoV2 {
    /// The scalar field of BLS12-381. 2-adicity 32.
    uint256 internal constant P = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001;

    // ------------------------------------------------------------ public parameters (one deployment, one set)
    uint256 public immutable w0;       // generator of the evaluation domain, of exact order 2^n0
    uint256 public immutable n0;       // log2 of the domain size
    uint256 public immutable kappa;    // log2 of the folding factor
    uint256 public immutable M;        // number of folding rounds
    uint256 public immutable t;        // number of queries
    uint256 public immutable g;        // grinding bits
    uint256 public immutable D;        // number of coefficients of the final polynomial
    bytes32 public immutable ppDigest; // keccak256(abi.encode(P, w0, n0, kappa, M, t, g, D))
    // derived once
    uint256 public immutable k;        // 2^kappa
    uint256 public immutable zetaInv;  // zeta^-1, zeta = w0^(N0/k): the same k-th root of unity in every round
    uint256 public immutable m;        // number of records, M + 1 + t + 2tM
    uint256 public immutable h;        // depth of the body commitment, ceil(log2 m)
    // the game
    uint256 public immutable window;   // challenge window, in blocks
    uint256 public immutable bond;     // exact bond a prover stakes with a header, in wei

    enum Status { None, Open, Accepted, Refuted }

    struct Header {
        bytes32 statement;   // root_0
        bytes32 commitment;  // C
        address prover;
        uint64 deadline;     // last block in which an objection is accepted
        Status status;
    }

    mapping(bytes32 => Header) public headers;

    uint8 internal constant GATE_T = 1;
    uint8 internal constant GATE_FIN = 2;
    uint8 internal constant GATE_QI = 3;
    uint8 internal constant GATE_PATH = 4;
    uint8 internal constant GATE_FOLD = 5;

    event Posted(bytes32 indexed id, address indexed prover, bytes32 statement, bytes32 commitment, uint64 deadline);
    event Refuted(bytes32 indexed id, address indexed objector, uint8 gate, uint256 q, uint256 r);
    event Accepted(bytes32 indexed id);

    error BadParameters();
    error BadBond();
    error AlreadyPosted();
    error UnknownHeader();
    error AlreadySettled();
    error WindowClosed();
    error WindowOpen();
    error IndexOutOfRange();
    error WrongRecordLength();
    error WrongPathLength();
    error BadOpening();
    error GateHolds();
    error TransferFailed();

    constructor(
        uint256 n0_, uint256 kappa_, uint256 M_, uint256 t_, uint256 g_, uint256 D_,
        uint256 w0_, uint256 window_, uint256 bond_
    ) {
        if (n0_ == 0 || n0_ > 32 || kappa_ == 0 || M_ == 0 || kappa_ * M_ > n0_) revert BadParameters();
        if (t_ == 0 || t_ > type(uint32).max || g_ > 255) revert BadParameters();
        // the final polynomial has D coefficients and is checked on a domain of N_M points: the rate D/N_M must
        // leave redundancy, so D <= N_M/2
        if (D_ == 0 || 2 * D_ > (uint256(1) << (n0_ - kappa_ * M_))) revert BadParameters();
        if (window_ == 0 || window_ > type(uint32).max) revert BadParameters();
        // w0 has exact order 2^n0 iff w0^(2^(n0-1)) == -1
        if (w0_ == 0 || w0_ >= P || _pow(w0_, uint256(1) << (n0_ - 1)) != P - 1) revert BadParameters();

        n0 = n0_; kappa = kappa_; M = M_; t = t_; g = g_; D = D_; w0 = w0_;
        window = window_; bond = bond_;
        ppDigest = keccak256(abi.encode(P, w0_, n0_, kappa_, M_, t_, g_, D_));
        k = uint256(1) << kappa_;
        // zeta^-1 = w0^(N0 - N0/k)
        zetaInv = _pow(w0_, (uint256(1) << n0_) - (uint256(1) << (n0_ - kappa_)));
        uint256 m_ = M_ + 1 + t_ + 2 * t_ * M_;
        m = m_;
        uint256 h_ = 0;
        while ((uint256(1) << h_) < m_) ++h_;
        h = h_;
    }

    // ------------------------------------------------------------------ the optimistic path

    /// @notice Post a header. Nothing is verified. The same sender cannot post the same (statement, C) twice.
    function post(bytes32 statement, bytes32 commitment) external payable returns (bytes32 id) {
        if (msg.value != bond) revert BadBond();
        id = keccak256(abi.encode(statement, commitment, msg.sender));
        Header storage hd = headers[id];
        if (hd.status != Status.None) revert AlreadyPosted();
        uint64 deadline = uint64(block.number + window);
        hd.statement = statement;
        hd.commitment = commitment;
        hd.prover = msg.sender;
        hd.deadline = deadline;
        hd.status = Status.Open;
        emit Posted(id, msg.sender, statement, commitment, deadline);
    }

    /// @notice After the window, with no accepted objection, the header is accepted and the bond returns.
    function settle(bytes32 id) external {
        Header storage hd = headers[id];
        Status s = hd.status;
        if (s == Status.None) revert UnknownHeader();
        if (s != Status.Open) revert AlreadySettled();
        if (block.number <= hd.deadline) revert WindowOpen();
        hd.status = Status.Accepted;
        emit Accepted(id);
        _pay(hd.prover);
    }

    // ------------------------------------------------------------------ objections, one function per gate kind
    //
    // An objection passes the records its gate reads as separate `bytes` arguments, in a fixed order, and their
    // Merkle paths against C in ONE array `paths`: the paths of the records in the same order, h siblings each,
    // bottom-up. A record of the wrong length is WrongRecordLength, a `paths` array whose length is not
    // (number of records) * h is WrongPathLength, and a record that is not the committed one at the index the gate
    // requires is BadOpening.

    /// @notice T(r). T(0): root_0 == statement and S_0 == H(ppDigest || root_0). T(r), r >= 1: S_r == H(S_{r-1} || root_r).
    /// @dev Records: REC_S[r-1], REC_S[r]. T(0) reads REC_S[0] only: recPrev must then be empty and `paths` holds
    /// one path.
    function objectT(bytes32 id, uint256 r, bytes calldata recPrev, bytes calldata recCur, bytes32[] calldata paths)
        external
    {
        Header storage hd = _live(id);
        if (r >= M) revert IndexOutOfRange();
        bytes32 c = hd.commitment;
        bool holds;
        if (r == 0) {
            if (recPrev.length != 0) revert WrongRecordLength();
            _paths(paths, 1);
            _open(c, 0, 64, recCur, paths, 0);
            bytes32 root0 = _word(recCur, 0);
            holds = root0 == hd.statement && _word(recCur, 1) == keccak256(abi.encodePacked(ppDigest, root0));
        } else {
            _paths(paths, 2);
            _open(c, r - 1, 64, recPrev, paths, 0);
            _open(c, r, 64, recCur, paths, 1);
            holds = _word(recCur, 1) == keccak256(abi.encodePacked(_word(recPrev, 1), _word(recCur, 0)));
        }
        if (holds) revert GateHolds();
        _win(hd, id, GATE_T, 0, r);
    }

    /// @notice FIN: S_fin == H(S_{M-1} || c_0 .. c_{D-1}) and S_q == H(S_fin || W) and the top g bits of S_q are zero.
    /// @dev Records: REC_S[M-1], REC_FIN.
    function objectFin(bytes32 id, bytes calldata recS, bytes calldata recFin, bytes32[] calldata paths) external {
        Header storage hd = _live(id);
        bytes32 c = hd.commitment;
        uint256 d = D;
        _paths(paths, 2);
        _open(c, M - 1, 64, recS, paths, 0);
        _open(c, M, 32 * (d + 3), recFin, paths, 1);
        bytes32 sFin = _word(recFin, d);
        bytes32 sQ = _word(recFin, d + 2);
        bool holds = sFin == keccak256(abi.encodePacked(_word(recS, 1), recFin[0:32 * d]))
            && sQ == keccak256(abi.encodePacked(sFin, _word(recFin, d + 1)))
            && (uint256(sQ) >> (256 - g)) == 0;   // g = 0: a shift by 256 gives 0, the condition is vacuous
        if (holds) revert GateHolds();
        _win(hd, id, GATE_FIN, 0, 0);
    }

    /// @notice QI(q): I_q == uint256(H(S_q || uint64_be(q))) mod 2^(n0 - kappa).
    /// @dev Records: REC_FIN, REC_Q[q].
    function objectQI(bytes32 id, uint256 q, bytes calldata recFin, bytes calldata recQ, bytes32[] calldata paths)
        external
    {
        Header storage hd = _live(id);
        if (q >= t) revert IndexOutOfRange();
        bytes32 c = hd.commitment;
        uint256 d = D;
        _paths(paths, 2);
        _open(c, M, 32 * (d + 3), recFin, paths, 0);
        _open(c, M + 1 + q, 32, recQ, paths, 1);
        uint256 want = uint256(keccak256(abi.encodePacked(_word(recFin, d + 2), uint64(q))))
            & ((uint256(1) << (n0 - kappa)) - 1);
        if (uint256(_word(recQ, 0)) == want) revert GateHolds();
        _win(hd, id, GATE_QI, q, 0);
    }

    /// @notice PATH(q, r): the path from H(0x00 || REC_V[q][r]) through the siblings REC_B[q][r], at leaf index
    /// i_{q,r} = I_q mod 2^depth_r, ends in root_r.
    /// @dev Records: REC_Q[q], REC_V[q][r], REC_B[q][r], REC_S[r].
    function objectPath(
        bytes32 id, uint256 q, uint256 r,
        bytes calldata recQ, bytes calldata recV, bytes calldata recB, bytes calldata recS,
        bytes32[] calldata paths
    ) external {
        Header storage hd = _live(id);
        if (q >= t || r >= M) revert IndexOutOfRange();
        bytes32 c = hd.commitment;
        uint256 depth = n0 - kappa * (r + 1);
        uint256 iv = M + 1 + t + 2 * (q * M + r);
        _paths(paths, 4);
        _open(c, M + 1 + q, 32, recQ, paths, 0);
        _open(c, iv, 32 * k, recV, paths, 1);
        _open(c, iv + 1, 32 * depth, recB, paths, 2);
        _open(c, r, 64, recS, paths, 3);
        uint256 i = uint256(_word(recQ, 0)) & ((uint256(1) << depth) - 1);
        bytes32 node = _leaf(recV);
        for (uint256 lvl = 0; lvl < depth; ++lvl) {
            bytes32 sib = _word(recB, lvl);
            node = ((i >> lvl) & 1) == 0 ? _node(node, sib) : _node(sib, node);
        }
        if (node == _word(recS, 0)) revert GateHolds();
        _win(hd, id, GATE_PATH, q, r);
    }

    /// @notice FOLD(q, r): the fold of REC_V[q][r] at alpha_r = S_r mod p and x = w_r^i, i = i_{q,r}, equals the
    /// target: for r < M-1 the word at offset i >> depth_{r+1} of REC_V[q][r+1], for r = M-1 the final polynomial
    /// at w_M^i. Checked without inversion as k * target == sum_j v_j * sum_{l<k} (alpha * x^-1 * zeta^-j)^l (mod p).
    /// @dev Records: REC_Q[q], REC_V[q][r], REC_S[r], and recT = REC_V[q][r+1] for r < M-1 or REC_FIN for r = M-1.
    function objectFold(
        bytes32 id, uint256 q, uint256 r,
        bytes calldata recQ, bytes calldata recV, bytes calldata recS, bytes calldata recT,
        bytes32[] calldata paths
    ) external {
        Header storage hd = _live(id);
        if (q >= t || r >= M) revert IndexOutOfRange();
        bytes32 c = hd.commitment;
        uint256 iv = M + 1 + t + 2 * (q * M + r);
        bool last = r == M - 1;
        _paths(paths, 4);
        _open(c, M + 1 + q, 32, recQ, paths, 0);
        _open(c, iv, 32 * k, recV, paths, 1);
        _open(c, r, 64, recS, paths, 2);
        if (last) _open(c, M, 32 * (D + 3), recT, paths, 3);
        else _open(c, iv + 2, 32 * k, recT, paths, 3);

        uint256 depth = n0 - kappa * (r + 1);
        uint256 i = uint256(_word(recQ, 0)) & ((uint256(1) << depth) - 1);
        uint256 sum = _foldSum(recV, uint256(_word(recS, 1)) % P, i, r);
        uint256 target;
        if (last) {
            // the final polynomial at y = w_M^i = w0^(i * k^M), by Horner
            uint256 y = _pow(w0, i << (kappa * M));
            for (uint256 l = D; l > 0; --l) {
                target = addmod(mulmod(target, y, P), uint256(_word(recT, l - 1)) % P, P);
            }
        } else {
            // depth_{r+1} = depth - kappa; the offset is below k because i < 2^depth
            target = uint256(_word(recT, i >> (depth - kappa))) % P;
        }
        if (mulmod(k, target, P) == sum) revert GateHolds();
        _win(hd, id, GATE_FOLD, q, r);
    }

    // ------------------------------------------------------------------ internals

    /// @dev The header must exist, be open, and its window must not have passed.
    function _live(bytes32 id) private view returns (Header storage hd) {
        hd = headers[id];
        Status s = hd.status;
        if (s == Status.None) revert UnknownHeader();
        if (s != Status.Open) revert AlreadySettled();
        if (block.number > hd.deadline) revert WindowClosed();
    }

    function _win(Header storage hd, bytes32 id, uint8 gate, uint256 q, uint256 r) private {
        hd.status = Status.Refuted;
        emit Refuted(id, msg.sender, gate, q, r);
        _pay(msg.sender);
    }

    function _pay(address to) private {
        (bool ok, ) = payable(to).call{value: bond}("");
        if (!ok) revert TransferFailed();
    }

    /// @dev An objection that opens `count` records carries exactly count * h siblings.
    function _paths(bytes32[] calldata paths, uint256 count) private view {
        if (paths.length != count * h) revert WrongPathLength();
    }

    /// @dev Opens the record at leaf position `index` of the body commitment with path number `slot` of `paths`
    /// (the siblings paths[slot*h .. slot*h + h - 1], bottom-up). The length of the record and the length of the
    /// path are fixed here, never by the objector. `index` is always computed in this contract from a range-checked
    /// gate index, so index < m <= 2^h and the walk consumes every bit of it.
    function _open(bytes32 root, uint256 index, uint256 len, bytes calldata rec, bytes32[] calldata paths, uint256 slot)
        private view
    {
        if (rec.length != len) revert WrongRecordLength();
        uint256 depth = h;
        uint256 base = slot * depth;
        bytes32 node = _leaf(rec);
        for (uint256 lvl = 0; lvl < depth; ++lvl) {
            bytes32 sib = paths[base + lvl];
            node = ((index >> lvl) & 1) == 0 ? _node(node, sib) : _node(sib, node);
        }
        if (node != root) revert BadOpening();
    }

    /// @dev H(0x00 || rec)
    function _leaf(bytes calldata rec) private pure returns (bytes32 out) {
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore8(ptr, 0x00)
            calldatacopy(add(ptr, 1), rec.offset, rec.length)
            out := keccak256(ptr, add(rec.length, 1))
        }
    }

    /// @dev H(0x01 || left || right)
    function _node(bytes32 left, bytes32 right) private pure returns (bytes32 out) {
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore8(ptr, 0x01)
            mstore(add(ptr, 1), left)
            mstore(add(ptr, 33), right)
            out := keccak256(ptr, 65)
        }
    }

    /// @dev Word number `index` of a record whose length was already checked by _open. The bound is checked again
    /// here so that no caller can read outside the record, whatever it passes.
    function _word(bytes calldata rec, uint256 index) private pure returns (bytes32 out) {
        if (32 * (index + 1) > rec.length) revert WrongRecordLength();
        assembly ("memory-safe") {
            out := calldataload(add(rec.offset, mul(index, 32)))
        }
    }

    /// @dev sum_j v_j * sum_{l<k} u_j^l with u_j = alpha * x^-1 * zeta^-j, x^-1 = w_r^(N_r - i) = w0^((N_r - i) * k^r).
    /// The inner geometric sum is evaluated as prod_{s<kappa} (1 + u^(2^s)), an identity in any commutative ring.
    function _foldSum(bytes calldata recV, uint256 alpha, uint256 i, uint256 r) private view returns (uint256 acc) {
        uint256 kap = kappa;
        uint256 nr = uint256(1) << (n0 - kap * r);                    // N_r; i < N_r / k, so nr - i >= 1
        uint256 u = mulmod(alpha, _pow(w0, (nr - i) << (kap * r)), P);
        uint256 zi = zetaInv;
        uint256 kk = k;
        for (uint256 j = 0; j < kk; ++j) {
            uint256 pw = u;
            uint256 inner = addmod(1, pw, P);
            for (uint256 s = 1; s < kap; ++s) {
                pw = mulmod(pw, pw, P);
                inner = mulmod(inner, addmod(1, pw, P), P);
            }
            acc = addmod(acc, mulmod(uint256(_word(recV, j)), inner, P), P);
            u = mulmod(u, zi, P);
        }
    }

    /// @dev base^e mod P by square and multiply.
    function _pow(uint256 base, uint256 e) private pure returns (uint256 result) {
        result = 1;
        base %= P;
        while (e != 0) {
            if ((e & 1) == 1) result = mulmod(result, base, P);
            base = mulmod(base, base, P);
            e >>= 1;
        }
    }
}
