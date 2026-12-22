// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// Three cut-down variants sit beside the full one: pathOnly drops the folding arithmetic, foldOnly drops
/// every hash, and nullRun drops both while still reading the same calldata. The difference between them is
/// how the gas of a verification splits into hashing, field arithmetic, and the cost of reading the payload.
///
/// @notice The query phase of a FRI-style verifier, the part a contract actually pays for.
/// For every query and every round it hashes the folded leaf, walks a Merkle authentication path up to the
/// round's commitment, and folds the leaf values with the round challenge. The work is the work of a real
/// verifier: the same hash calls, the same calldata, the same field arithmetic.
///
/// The computed root is accumulated into the return value instead of being compared with the commitment.
/// A real verifier compares and reverts on a mismatch; comparing here would stop the measurement at the first
/// query, because the inputs are shape-faithful but not a real proof. Accumulating keeps every operation and
/// stops the optimiser from removing the work. Gas is therefore the gas of a verification that passes.
contract FriQueryVerifier {
    /// 192-bit prime of the STIR harness field, as a 256-bit word.
    uint256 public constant P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF13;

    struct Shape {
        uint32 rounds;
        uint32 queriesPerRound;
        uint32 foldingFactor;   // values per folded leaf
        uint32 pathLen;         // authentication path length in the first round
        uint32 pathShrink;      // levels the path loses every round (log2 of the folding factor)
    }

    /// @param roots      one commitment per round
    /// @param challenges one folding challenge per round
    /// @param leaves     foldingFactor field elements per query per round, flattened
    /// @param paths      authentication path nodes, flattened in the same order
    /// @param indices    query position per query per round, flattened
    function verifyQueries(
        bytes32[] calldata roots,
        uint256[] calldata challenges,
        uint256[] calldata leaves,
        bytes32[] calldata paths,
        uint32[] calldata indices,
        Shape calldata s
    ) external pure returns (uint256 acc) {
        uint256 leafCursor;
        uint256 pathCursor;
        uint256 queryCursor;

        for (uint32 r = 0; r < s.rounds; r++) {
            uint256 pathLen = s.pathLen - uint256(r) * s.pathShrink;
            uint256 challenge = challenges[r] % P;

            for (uint32 q = 0; q < s.queriesPerRound; q++) {
                // fold the leaf values: Horner in the round challenge
                uint256 folded;
                bytes32 leafHash;
                {
                    uint256 start = leafCursor;
                    leafCursor += s.foldingFactor;
                    for (uint256 i = s.foldingFactor; i > 0; i--) {
                        folded = addmod(mulmod(folded, challenge, P), leaves[start + i - 1] % P, P);
                    }
                    leafHash = keccak256(abi.encodePacked(leaves[start:start + s.foldingFactor]));
                }

                // walk the authentication path to the round commitment
                uint256 index = indices[queryCursor++];
                bytes32 h = leafHash;
                for (uint256 d = 0; d < pathLen; d++) {
                    bytes32 sibling = paths[pathCursor + d];
                    h = (index & 1 == 0)
                        ? keccak256(abi.encodePacked(h, sibling))
                        : keccak256(abi.encodePacked(sibling, h));
                    index >>= 1;
                }
                pathCursor += pathLen;

                acc = addmod(acc, uint256(h) % P, P);
                acc = addmod(acc, folded, P);
            }
            acc ^= uint256(roots[r]);
        }
    }

    function pathOnly(
        bytes32[] calldata roots,
        uint256[] calldata challenges,
        uint256[] calldata leaves,
        bytes32[] calldata paths,
        uint32[] calldata indices,
        Shape calldata s
    ) external pure returns (uint256 acc) {
        uint256 leafCursor;
        uint256 pathCursor;
        uint256 queryCursor;

        for (uint32 r = 0; r < s.rounds; r++) {
            uint256 pathLen = s.pathLen - uint256(r) * s.pathShrink;
            uint256 challenge = challenges[r] % P;

            for (uint32 q = 0; q < s.queriesPerRound; q++) {
                // fold the leaf values: Horner in the round challenge
                uint256 folded;
                bytes32 leafHash;
                {
                    uint256 start = leafCursor;
                    leafCursor += s.foldingFactor;
                    folded = leaves[start];
                    leafHash = keccak256(abi.encodePacked(leaves[start:start + s.foldingFactor]));
                }

                // walk the authentication path to the round commitment
                uint256 index = indices[queryCursor++];
                bytes32 h = leafHash;
                for (uint256 d = 0; d < pathLen; d++) {
                    bytes32 sibling = paths[pathCursor + d];
                    h = (index & 1 == 0)
                        ? keccak256(abi.encodePacked(h, sibling))
                        : keccak256(abi.encodePacked(sibling, h));
                    index >>= 1;
                }
                pathCursor += pathLen;

                acc = addmod(acc, uint256(h) % P, P);
                acc = addmod(acc, folded, P);
            }
            acc ^= uint256(roots[r]);
        }
    }


    function foldOnly(
        bytes32[] calldata roots,
        uint256[] calldata challenges,
        uint256[] calldata leaves,
        bytes32[] calldata paths,
        uint32[] calldata indices,
        Shape calldata s
    ) external pure returns (uint256 acc) {
        uint256 leafCursor;
        uint256 pathCursor;
        uint256 queryCursor;

        for (uint32 r = 0; r < s.rounds; r++) {
            uint256 pathLen = s.pathLen - uint256(r) * s.pathShrink;
            uint256 challenge = challenges[r] % P;

            for (uint32 q = 0; q < s.queriesPerRound; q++) {
                // fold the leaf values: Horner in the round challenge
                uint256 folded;
                bytes32 leafHash;
                {
                    uint256 start = leafCursor;
                    leafCursor += s.foldingFactor;
                    for (uint256 i = s.foldingFactor; i > 0; i--) {
                        folded = addmod(mulmod(folded, challenge, P), leaves[start + i - 1] % P, P);
                    }
                    leafHash = bytes32(leaves[start]);
                }

                // walk the authentication path to the round commitment
                uint256 index = indices[queryCursor++];
                bytes32 h = leafHash;
                for (uint256 d = 0; d < pathLen; d++) {
                    h ^= paths[pathCursor + d];
                    index >>= 1;
                }
                pathCursor += pathLen;

                acc = addmod(acc, uint256(h) % P, P);
                acc = addmod(acc, folded, P);
            }
            acc ^= uint256(roots[r]);
        }
    }


    function nullRun(
        bytes32[] calldata roots,
        uint256[] calldata challenges,
        uint256[] calldata leaves,
        bytes32[] calldata paths,
        uint32[] calldata indices,
        Shape calldata s
    ) external pure returns (uint256 acc) {
        uint256 leafCursor;
        uint256 pathCursor;
        uint256 queryCursor;

        for (uint32 r = 0; r < s.rounds; r++) {
            uint256 pathLen = s.pathLen - uint256(r) * s.pathShrink;
            uint256 challenge = challenges[r] % P;

            for (uint32 q = 0; q < s.queriesPerRound; q++) {
                // fold the leaf values: Horner in the round challenge
                uint256 folded;
                bytes32 leafHash;
                {
                    uint256 start = leafCursor;
                    leafCursor += s.foldingFactor;
                    folded = leaves[start];
                    leafHash = bytes32(leaves[start]);
                }

                // walk the authentication path to the round commitment
                uint256 index = indices[queryCursor++];
                bytes32 h = leafHash;
                for (uint256 d = 0; d < pathLen; d++) {
                    h ^= paths[pathCursor + d];
                    index >>= 1;
                }
                pathCursor += pathLen;

                acc = addmod(acc, uint256(h) % P, P);
                acc = addmod(acc, folded, P);
            }
            acc ^= uint256(roots[r]);
        }
    }


    /// Hash calls the function above performs for a shape: one leaf hash plus one hash per path level, per query.
    function hashCalls(Shape calldata s) external pure returns (uint256 n) {
        for (uint32 r = 0; r < s.rounds; r++) {
            n += uint256(s.queriesPerRound) * (1 + s.pathLen - uint256(r) * s.pathShrink);
        }
    }
}
