// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// @notice The work a Groth16 verifier does on chain, as the precompiles charge for it: one scalar
/// multiplication and one addition per public input to build the linear combination over the verification
/// key, then a single pairing check over four pairs. Points are multiples of the generator, so they are on
/// the curve and the precompiles run at their real cost. The pairing's truth value does not affect gas and is
/// returned rather than required, because the inputs are shape-faithful, not a real proof.
contract PairingRoute {
    uint256 constant Q = 21888242871839275222246405745257275088696311157297823662689037894645226208583;
    uint256 constant R = 21888242871839275222246405745257275088548364400416034343698204186575808495617;
    uint256 constant G2_X1 = 11559732032986387107991004021392285783925812861821192530917403151452391805634;
    uint256 constant G2_X0 = 10857046999023057135944570762232829481370756359578518086990519993285655852781;
    uint256 constant G2_Y1 = 4082367875863433681332203403145435568316851327593401208105741076214120093531;
    uint256 constant G2_Y0 = 8495653923123431417604973247489272438418190587263600148770280649306958101930;

    function _mul(uint256 x, uint256 y, uint256 s) private view returns (uint256, uint256) {
        uint256[3] memory inp = [x, y, s];
        uint256[2] memory out;
        bool ok;
        assembly { ok := staticcall(gas(), 0x07, inp, 0x60, out, 0x40) }
        require(ok, "ecMul");
        return (out[0], out[1]);
    }

    function _add(uint256 ax, uint256 ay, uint256 bx, uint256 by) private view returns (uint256, uint256) {
        uint256[4] memory inp = [ax, ay, bx, by];
        uint256[2] memory out;
        bool ok;
        assembly { ok := staticcall(gas(), 0x06, inp, 0x80, out, 0x40) }
        require(ok, "ecAdd");
        return (out[0], out[1]);
    }

    function verify(uint256[2] calldata a, uint256[2][2] calldata b, uint256[2] calldata c,
                    uint256[] calldata inputs) external view returns (bool) {
        uint256 vx = 1;
        uint256 vy = 2;
        for (uint256 i = 0; i < inputs.length; i++) {
            (uint256 px, uint256 py) = _mul(1, 2, (inputs[i] % R) + 1);
            (vx, vy) = _add(vx, vy, px, py);
        }

        uint256[24] memory p;
        p[0] = a[0]; p[1] = a[1];
        p[2] = b[0][0]; p[3] = b[0][1]; p[4] = b[1][0]; p[5] = b[1][1];
        p[6] = 1; p[7] = Q - 2;
        p[8] = G2_X1; p[9] = G2_X0; p[10] = G2_Y1; p[11] = G2_Y0;
        p[12] = vx; p[13] = vy;
        p[14] = G2_X1; p[15] = G2_X0; p[16] = G2_Y1; p[17] = G2_Y0;
        p[18] = c[0]; p[19] = c[1];
        p[20] = G2_X1; p[21] = G2_X0; p[22] = G2_Y1; p[23] = G2_Y0;
        uint256[1] memory out;
        bool ok;
        assembly { ok := staticcall(gas(), 0x08, p, 0x300, out, 0x20) }
        require(ok, "ecPairing");
        return out[0] == 1;
    }
}
