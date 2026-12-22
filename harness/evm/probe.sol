// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

contract Probe {
    // one keccak Merkle authentication path of depth d, sibling list in calldata
    function merkleKeccak(bytes32 leaf, bytes32[] calldata path, uint256 index) external pure returns (bytes32) {
        bytes32 h = leaf;
        uint256 i = index;
        for (uint256 k = 0; k < path.length; k++) {
            if (i & 1 == 0) { h = keccak256(abi.encodePacked(h, path[k])); }
            else { h = keccak256(abi.encodePacked(path[k], h)); }
            i >>= 1;
        }
        return h;
    }
    // n keccak256 over 64 bytes, isolating the hash cost itself
    function hashLoop(uint256 n) external pure returns (bytes32) {
        bytes32 a; bytes32 b;
        for (uint256 k = 0; k < n; k++) { a = keccak256(abi.encodePacked(a, b)); }
        return a;
    }
    // empty body with the same calldata shape, to separate calldata cost from work
    function nullArg(bytes32 leaf, bytes32[] calldata path, uint256 index) external pure returns (bytes32) {
        return bytes32(uint256(uint160(path.length)) ^ uint256(leaf) ^ index);
    }
}
