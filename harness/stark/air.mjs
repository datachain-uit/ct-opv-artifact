// VETO-STARK, off-chain reference code, part 1: the AIR.
//
// A MiMC-style hash chain with an accumulator: the computation a rollup-like statement "output = MiMC^(n-1)(input),
// acc = sum of the intermediate states" stands in for. Fixed by the deployment (the contract hard-codes it).
//
//   columns (W = 2)        x = the chain state, a = the accumulator; rows i = 0 .. n-1, row i at omega^i
//   round constants        c_s = uint256(keccak256("veto-stark/mimc-rc" || uint64_be(s))) mod p, s = 0 .. 63; row i
//                          uses c_(i mod 64). As a polynomial this is the PERIODIC column k(X) = K(X^(n/64)), K the
//                          polynomial of degree < 64 with K(omega_64^s) = c_s (omega_64 = rootOfUnity(6)). The 64
//                          coefficients of K are a constant of the deployment (RC_COEFFS here, `RC` in VetoStark.sol,
//                          bound into ppDigest by RC_DIGEST = keccak256(the 64 coefficient words)). A verifier evaluates
//                          k at any point y as K(y^(n/64)) by Horner: no commitment, no opening.
//   transition (rows 0 .. n-2, vanishing polynomial Z_T(X) = (X^n - 1)/(X - omega^(n-1)))
//     C1   x(omega X) - (x(X) + k(X))^3          degree 3
//     C2   a(omega X) - a(X) - x(X)              degree 1
//   boundary (public inputs: input, output, acc)
//     B1   x(X) - input   at X = 1               B2   x(X) - output  at X = omega^(n-1)
//     B3   a(X)           at X = 1               B4   a(X) - acc     at X = omega^(n-1)
//   composition   H(X) = (al0 C1 + al1 C2)/Z_T + (al2 B1 + al4 B3)/(X - 1) + (al3 B2 + al5 B4)/(X - omega^(n-1)),
//                 deg H <= 3(n-1) - (n-1) = 2n - 2 < 2n, split into NCHUNK = DEG - 1 = 2 chunks of degree < n by
//                 consecutive coefficients: H(X) = H_0(X) + X^n H_1(X).
import { P, mod, add, sub, mul, rootOfUnity, intt, wordToBig, bigToWord, concat } from '../veto2/field.mjs'
import { H, u64be } from '../veto2/hash.mjs'

export const W = 2
export const NCONS = 6
export const DEG = 3
export const NCHUNK = DEG - 1
export const NOOD = 2 * W + NCHUNK            // T_j(z), T_j(omega z) for every column, H_i(z) for every chunk
export const PERIOD_LOG = 6
export const PERIOD = 1 << PERIOD_LOG

const TAG = new TextEncoder().encode('veto-stark/mimc-rc')
export const RC = Array.from({ length: PERIOD }, (_, s) => wordToBig(H(concat(TAG, u64be(s)))) % P)
export const RC_COEFFS = intt(RC.slice(), rootOfUnity(PERIOD_LOG))
export const RC_BYTES = concat(...RC_COEFFS.map(bigToWord))
export const RC_DIGEST = H(RC_BYTES)

// The execution trace of the chain started at `input`. `fault` = { step, col, delta } adds delta to column `col` of
// row step+1 and continues the chain from the faulty value, so exactly one transition (row `step`) is violated and the
// boundary values stay those of the trace.
export function genTrace (n, input, fault = null) {
  const x = new Array(n), a = new Array(n)
  x[0] = mod(input); a[0] = 0n
  for (let i = 0; i < n - 1; i++) {
    const s = add(x[i], RC[i % PERIOD])
    x[i + 1] = mul(mul(s, s), s)
    a[i + 1] = add(a[i], x[i])
    if (fault && fault.step === i) {
      if (fault.col === 0) x[i + 1] = add(x[i + 1], fault.delta)
      else a[i + 1] = add(a[i + 1], fault.delta)
    }
  }
  return { cols: [x, a], publics: { input: x[0], output: x[n - 1], acc: a[n - 1] } }
}

// The six constraint values at one point, from the column values there and at omega times it, and k there.
export function constraintValues (tx, ta, txw, taw, kx, pub) {
  const s = add(tx, kx)
  return [
    sub(txw, mul(mul(s, s), s)),       // C1
    sub(sub(taw, ta), tx),             // C2
    sub(tx, pub[0]),                   // B1
    sub(tx, pub[1]),                   // B2
    ta,                                // B3
    sub(ta, pub[2])                    // B4
  ]
}

// The OOD identity multiplied through by (z^n - 1)(z - 1)(z - g), g = omega^(n-1): zero iff
// sum al_j C_j(z)/Z_j(z) = H_0(z) + z^n H_1(z) whenever z^n != 1. ood = [x(z), a(z), x(wz), a(wz), H_0(z), H_1(z)].
export function airCross (z, zn, g, kz, ood, pub, al) {
  const [c1, c2, b1, b2, b3, b4] = constraintValues(ood[0], ood[1], ood[2], ood[3], kz, pub)
  const zm1 = sub(z, 1n), zg = sub(z, g), znm1 = sub(zn, 1n)
  const lhs = add(add(
    mul(mul(add(mul(al[0], c1), mul(al[1], c2)), mul(zg, zg)), zm1),
    mul(mul(add(mul(al[2], b1), mul(al[4], b3)), znm1), zg)),
  mul(mul(add(mul(al[3], b2), mul(al[5], b4)), znm1), zm1))
  const rhs = mul(mul(mul(add(ood[4], mul(zn, ood[5])), znm1), zm1), zg)
  return sub(lhs, rhs)
}
