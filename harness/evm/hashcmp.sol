// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;
import "./Blake2s.sol";

contract HashCmp {
    function keccakPath(bytes32 leaf, bytes32[] calldata path) external pure returns (bytes32 h) {
        h = leaf;
        for (uint256 k = 0; k < path.length; k++) h = keccak256(abi.encodePacked(h, path[k]));
    }
    function blakePath(bytes32 leaf, bytes32[] calldata path) external pure returns (bytes32 h) {
        h = leaf;
        for (uint256 k = 0; k < path.length; k++) h = Blake2s.hash(abi.encodePacked(h, path[k]));
    }
    function nullPath(bytes32 leaf, bytes32[] calldata path) external pure returns (bytes32) {
        return bytes32(uint256(leaf) ^ path.length);
    }
}
