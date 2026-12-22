// E19, VETO-STARK-W, off-chain reference code, part 1: a WIDER AIR (W = 8 columns). A copy of air.mjs (which is not
// modified) with the computation widened; the round constants are air.mjs's (same tag, same 64 coefficients).
//
// Four MiMC-style lanes with an MDS-like mix, each with a running sum:
//   columns (W = 8)        x_0 .. x_3 (the lane states, columns 0..3), a_0 .. a_3 (the running sums, columns 4..7)
//   round constants        k(X) = K(X^(n/64)) as in air.mjs; lane l adds the constant l (0..3) to it
//   mix                    y_l = x_l + (x_0 + x_1 + x_2 + x_3), i.e. the circulant matrix circ(2, 1, 1, 1) applied to x
//   transition (rows 0 .. n-2, Z_T(X) = (X^n - 1)/(X - omega^(n-1)))
//     C_l       x_l(omega X) - (y_l(X) + k(X) + l)^3          degree 3, l = 0..3     (constraint index l)
//     C_{4+l}   a_l(omega X) - a_l(X) - x_l(X)                degree 1, l = 0..3     (constraint index 4 + l)
//   boundary (public inputs: in_0..in_3, out_0..out_3, acc_0..acc_3; statement = keccak256 of the 12 words in this order)
//     for lane l, constraint indices 8 + 4l + {0, 1, 2, 3}:
//       x_l(X) - in_l at X = 1,  x_l(X) - out_l at X = omega^(n-1),  a_l(X) at X = 1,  a_l(X) - acc_l at X = omega^(n-1)
//   composition   H(X) = sum_{j<8} al_j C_j / Z_T + sum_l (al_{8+4l} B_{l,0} + al_{8+4l+2} B_{l,2})/(X - 1)
//                        + sum_l (al_{8+4l+1} B_{l,1} + al_{8+4l+3} B_{l,3})/(X - omega^(n-1))
//                 deg H <= 2n - 2, split into NCHUNK = 2 chunks: H = H_0 + X^n H_1.
// 24 constraints (8 transition: 4 of degree 3, 4 of degree 1; 16 boundary), maximum degree 3.
// (With one lane and no mix this is air.mjs's AIR in the same constraint order: C1, C2, B1..B4.)
import { P, mod, add, sub, mul } from '../veto2/field.mjs'
import { RC, RC_COEFFS, RC_BYTES, RC_DIGEST, PERIOD, PERIOD_LOG } from './air.mjs'
export { RC, RC_COEFFS, RC_BYTES, RC_DIGEST, PERIOD, PERIOD_LOG }

export const LANES = 4
export const W = 2 * LANES
export const NTRANS = 2 * LANES
export const NBOUND = 4 * LANES
export const NCONS = NTRANS + NBOUND
export const DEG = 3
export const NCHUNK = DEG - 1
export const NOOD = 2 * W + NCHUNK            // T_c(z) for every column, T_c(omega z) for every column, H_i(z)
export const NPUB = 3 * LANES

const laneC = l => BigInt(l)

// The execution trace started at inputs[0..3] (field elements). fault = { step, col, delta } adds delta to column
// `col` (0..W-1) of row step+1 and continues from the faulty value (exactly one transition row violated).
export function genTrace (n, inputs, fault = null) {
  const cols = Array.from({ length: W }, () => new Array(n))
  for (let l = 0; l < LANES; l++) { cols[l][0] = mod(inputs[l]); cols[LANES + l][0] = 0n }
  for (let i = 0; i < n - 1; i++) {
    let s = 0n
    for (let l = 0; l < LANES; l++) s = add(s, cols[l][i])
    const kc = RC[i % PERIOD]
    for (let l = 0; l < LANES; l++) {
      const u = add(add(add(cols[l][i], s), kc), laneC(l))
      cols[l][i + 1] = mul(mul(u, u), u)
      cols[LANES + l][i + 1] = add(cols[LANES + l][i], cols[l][i])
    }
    if (fault && fault.step === i) cols[fault.col][i + 1] = add(cols[fault.col][i + 1], fault.delta)
  }
  const pub = []
  for (let l = 0; l < LANES; l++) pub.push(cols[l][0])
  for (let l = 0; l < LANES; l++) pub.push(cols[l][n - 1])
  for (let l = 0; l < LANES; l++) pub.push(cols[LANES + l][n - 1])
  return { cols, pub }
}

// The NCONS constraint values at one point: T[c] the column values there, Tw[c] at omega times it, kx = k there.
export function constraintValues (T, Tw, kx, pub) {
  const out = new Array(NCONS)
  let s = 0n
  for (let l = 0; l < LANES; l++) s = add(s, T[l])
  for (let l = 0; l < LANES; l++) {
    const u = add(add(add(T[l], s), kx), laneC(l))
    out[l] = sub(Tw[l], mul(mul(u, u), u))
    out[LANES + l] = sub(sub(Tw[LANES + l], T[LANES + l]), T[l])
    out[NTRANS + 4 * l] = sub(T[l], pub[l])
    out[NTRANS + 4 * l + 1] = sub(T[l], pub[LANES + l])
    out[NTRANS + 4 * l + 2] = T[LANES + l]
    out[NTRANS + 4 * l + 3] = sub(T[LANES + l], pub[2 * LANES + l])
  }
  return out
}
// divisor of constraint j: 'T' (transition), '1' (X - 1), 'g' (X - omega^(n-1))
export const divisorOf = j => j < NTRANS ? 'T' : ((j - NTRANS) % 2 === 0 ? '1' : 'g')

// The three weighted sums (transition, at 1, at g) of the constraint values with coefficients al.
export function weightedSums (cv, al) {
  let tr = 0n, a1 = 0n, ag = 0n
  for (let j = 0; j < NCONS; j++) {
    const v = mul(al[j], cv[j]), d = divisorOf(j)
    if (d === 'T') tr = add(tr, v); else if (d === '1') a1 = add(a1, v); else ag = add(ag, v)
  }
  return [tr, a1, ag]
}

// The OOD identity multiplied through by (z^n - 1)(z - 1)(z - g): zero iff sum al_j C_j(z)/Z_j(z) = H_0(z) + z^n H_1(z)
// whenever z^n != 1. ood = [T_0(z) .. T_7(z), T_0(wz) .. T_7(wz), H_0(z), H_1(z)].
export function airCross (z, zn, g, kz, ood, pub, al) {
  const cv = constraintValues(ood.slice(0, W), ood.slice(W, 2 * W), kz, pub)
  const [tr, a1, ag] = weightedSums(cv, al)
  const zm1 = sub(z, 1n), zg = sub(z, g), znm1 = sub(zn, 1n)
  const lhs = add(add(mul(mul(tr, mul(zg, zg)), zm1), mul(mul(a1, znm1), zg)), mul(mul(ag, znm1), zm1))
  const rhs = mul(mul(mul(add(ood[2 * W], mul(zn, ood[2 * W + 1])), znm1), zm1), zg)
  return sub(lhs, rhs)
}
export { P }
