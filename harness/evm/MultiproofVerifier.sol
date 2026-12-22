// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// @notice The same query phase as FriQueryVerifier, with the openings of one round batched.
///
/// A per-query authentication path sends one sibling for every level, for every query. When several
/// queries fall in the same tree their paths share every ancestor above the point where they meet, and
/// those shared nodes are sent, and hashed, once per query. A multiproof sends each distinct node once
/// and rebuilds the round's root level by level: at each level a node is paired with its sibling when
/// that sibling is also being rebuilt, and with a node taken from the proof stream otherwise.
///
/// Everything else is held equal with FriQueryVerifier on purpose: the same folding arithmetic, the
/// same leaf hashing, the same number of queries at the same depths, so the difference in gas is the
/// difference between the two encodings and nothing else. The computed root is accumulated rather than
/// compared, for the reason given in FriQueryVerifier.
contract MultiproofVerifier {
    uint256 public constant P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF13;

    struct Shape {
        uint32 rounds;
        uint32 queriesPerRound;
        uint32 foldingFactor;
        uint32 pathLen;
        uint32 pathShrink;
    }

    /// @param nodes the distinct sibling nodes, bottom level first, left to right within a level
    /// @param indices the query positions, strictly ascending within each round
    function verifyBatched(
        bytes32[] calldata roots,
        uint256[] calldata challenges,
        uint256[] calldata leaves,
        bytes32[] calldata nodes,
        uint32[] calldata indices,
        Shape calldata s
    ) external pure returns (uint256 acc) {
        uint256 leafCursor;
        uint256 nodeCursor;
        uint256 queryCursor;

        for (uint32 r = 0; r < s.rounds; r++) {
            uint256 pathLen = s.pathLen - uint256(r) * s.pathShrink;
            uint256 challenge = challenges[r] % P;
            uint256 n = s.queriesPerRound;

            uint256[] memory idx = new uint256[](n);
            bytes32[] memory hsh = new bytes32[](n);

            for (uint256 q = 0; q < n; q++) {
                uint256 start = leafCursor;
                leafCursor += s.foldingFactor;
                uint256 folded;
                for (uint256 i = s.foldingFactor; i > 0; i--) {
                    folded = addmod(mulmod(folded, challenge, P), leaves[start + i - 1] % P, P);
                }
                hsh[q] = keccak256(abi.encodePacked(leaves[start:start + s.foldingFactor]));
                idx[q] = indices[queryCursor++];
                acc = addmod(acc, folded, P);
            }

            for (uint256 d = 0; d < pathLen; d++) {
                uint256 m;
                uint256 i;
                while (i < n) {
                    uint256 cur = idx[i];
                    bytes32 parent;
                    if (i + 1 < n && cur % 2 == 0 && idx[i + 1] == cur + 1) {
                        parent = keccak256(abi.encodePacked(hsh[i], hsh[i + 1]));
                        i += 2;
                    } else {
                        bytes32 sib = nodes[nodeCursor++];
                        parent = cur % 2 == 0
                            ? keccak256(abi.encodePacked(hsh[i], sib))
                            : keccak256(abi.encodePacked(sib, hsh[i]));
                        i += 1;
                    }
                    idx[m] = cur >> 1;
                    hsh[m] = parent;
                    m += 1;
                }
                n = m;
            }

            for (uint256 i = 0; i < n; i++) {
                acc = addmod(acc, uint256(hsh[i]) % P, P);
            }
            acc ^= uint256(roots[r]);
        }
    }

    /// Rebuilds one round's root from a batched opening and returns it, so a test can check the
    /// reconstruction against the real root. Not used for the gas measurement.
    function rootOfRound(
        uint256[] calldata leaves,
        bytes32[] calldata nodes,
        uint32[] calldata indices,
        uint32 foldingFactor,
        uint32 pathLen
    ) external pure returns (bytes32, uint256 consumed) {
        uint256 n = indices.length;
        uint256[] memory idx = new uint256[](n);
        bytes32[] memory hsh = new bytes32[](n);
        for (uint256 q = 0; q < n; q++) {
            hsh[q] = keccak256(abi.encodePacked(leaves[q * foldingFactor:(q + 1) * foldingFactor]));
            idx[q] = indices[q];
        }
        for (uint256 d = 0; d < pathLen; d++) {
            uint256 m;
            uint256 i;
            while (i < n) {
                uint256 cur = idx[i];
                bytes32 parent;
                if (i + 1 < n && cur % 2 == 0 && idx[i + 1] == cur + 1) {
                    parent = keccak256(abi.encodePacked(hsh[i], hsh[i + 1]));
                    i += 2;
                } else {
                    bytes32 sib = nodes[consumed++];
                    parent = cur % 2 == 0
                        ? keccak256(abi.encodePacked(hsh[i], sib))
                        : keccak256(abi.encodePacked(sib, hsh[i]));
                    i += 1;
                }
                idx[m] = cur >> 1;
                hsh[m] = parent;
                m += 1;
            }
            n = m;
        }
        require(n == 1, "did not collapse to one root");
        return (hsh[0], consumed);
    }
}
