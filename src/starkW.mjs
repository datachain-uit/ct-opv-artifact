// E19, VETO-STARK-W, off-chain reference code, part 2: the STARK for the wide AIR of airW.mjs (W = 8 columns, 24
// constraints, 12 public inputs). A copy of stark.mjs (which is not modified); what changes is only what the width
// changes: the number of columns, constraints, public inputs, OOD values (2W + 2 = 18) and DEEP coefficients (18),
// alpha_0 = ch(S_ood, NOOD), and ppDigest also encodes W (abi.encode(..., RC_DIGEST, W)). Everything else (domains,
// leaf layout, transcript order, FRI, grinding, queries) is stark.mjs's. The stark.mjs description follows; read
// "x, a" as "the W columns", "six" as NOOD and "al_0..5" as al_0..NCONS-1.
//
//
//   makeParams      the public parameters pp
//   prove           an honest prover, and on request a prover that cheats in one of the ways listed at `prove`
//   verifySTARK     the conventional procedural verifier
//
// Domains. Trace domain <omega>, |omega| = n = 2^logn. LDE coset D_0 = SHIFT * <w0>, |w0| = N = n * 2^rateBits,
// SHIFT = 7 (a generator of F_p^*, so D_0 is disjoint from every subgroup of 2-power order). FRI round r works on
// D_r = SHIFT^(k^r) * <w_r>, w_r = w0^(k^r), N_r = N / k^r, k = 2^kappa. One Merkle leaf of a tree over D_r holds the
// values at the k points x * zeta^j, j = 0..k-1, of one fold coset, x = s_r w_r^i, zeta = w_r^(N_r/k) (the same k-th
// root of unity for every r), leaf index i < N_r/k. The trace tree and the composition tree use the leaf layout of
// D_0: leaf i = for j < k, for column c: T_c(x zeta^j) (resp. H_c), so one opening serves one query.
//
// Transcript (H = keccak256, u64 = uint64 big-endian, words = 32-byte big-endian, ch(S, j) = uint256(H(S || u64(j))) mod p):
//   ppDigest  = H(abi.encode(p, w0, SHIFT, logn, rateBits, kappa, M, t, g, D, RC_DIGEST))
//   statement = H(input || output || acc)                                   (the public inputs, three words)
//   S_trace   = H(ppDigest || statement || traceRoot)
//   al_j      = ch(S_trace, j), j = 0..5                                    composition coefficients
//   S_comp    = H(S_trace || compRoot)
//   z         = ch(S_comp, c) for the least c in 0..7 with z^n != 1 and (z/SHIFT)^N != 1 (z in neither the trace
//               domain nor D_0; then omega*z is not in D_0 either); no such c: reject
//   S_ood     = H(S_comp || x(z) || a(z) || x(omega z) || a(omega z) || H_0(z) || H_1(z))
//   ga_j      = ch(S_ood, j), j = 0..5                                      DEEP coefficients
//   alpha_0   = ch(S_ood, 6)                                                FRI fold challenge of round 0
//   f_0(X)    = [ga_0 (x(X) - x(z)) + ga_1 (a(X) - a(z)) + ga_4 (H_0(X) - H_0(z)) + ga_5 (H_1(X) - H_1(z))] / (X - z)
//             + [ga_2 (x(X) - x(omega z)) + ga_3 (a(X) - a(omega z))] / (X - omega z)              degree < n
//   S_0       = S_ood; for r = 1..M-1: S_r = H(S_{r-1} || root_r), alpha_r = S_r mod p          (f_0 is NOT committed)
//   S_fin     = H(S_{M-1} || c_0 .. c_{D-1}),  S_q = H(S_fin || W) with its top g bits zero
//   I_q       = uint256(H(S_q || u64(q))) mod 2^(n0 - kappa), i_{q,r} = I_q mod 2^depth_r, depth_r = n0 - kappa(r+1)
// Fold: f_{r+1}(y) = sum_l alpha_r^l g_l(y) where f_r(X) = sum_{l<k} X^l g_l(X^k); D = n / k^M final coefficients.
import { P, mod, add, sub, mul, pow, inv, batchInv, rootOfUnity, evalPoly, ntt, intt, wordToBig, bigToWord, concat, eqBytes } from './lib/field.mjs'
import { H, leafHash, nodeHash, merkleBuild, merkleRoot, merklePath, u64be, prng } from './lib/hash.mjs'
import { foldCoeffs } from './lib/fri.mjs'
import * as AIR from './airW.mjs'

export const SHIFT = 7n
export const ZTRIES = 8

// 22/12/2026: t raised for Ms (56 -> 112), Ls and XLs (80 -> 172) (and Mw, Lw) so that the FRI query phase reaches
// about 83 bits against quantum provers by the estimate of experiments/quantum_level.py without counting grinding. The
// earlier values were used for results/classical_level only.
export const PARAM_SETS = {
  Ss: { name: 'Ss', logn: 6, rateBits: 2, kappa: 2, M: 2, t: 20, g: 8 },
  Ms: { name: 'Ms', logn: 12, rateBits: 3, kappa: 4, M: 2, t: 112, g: 16 },
  Ls: { name: 'Ls', logn: 16, rateBits: 2, kappa: 4, M: 3, t: 172, g: 20 },
  // the largest trace run here, for E16a (honest) and E16e (sizes, gas, prover time) only
  XLs: { name: 'XLs', logn: 20, rateBits: 2, kappa: 4, M: 4, t: 172, g: 20 },
  // E19 (W = 8): Sw for the pilot only, Mw = Ms's parameters, Lw = Ls's parameters
  Sw: { name: 'Sw', logn: 6, rateBits: 2, kappa: 2, M: 2, t: 20, g: 8 },
  Mw: { name: 'Mw', logn: 12, rateBits: 3, kappa: 4, M: 2, t: 112, g: 16 },
  Lw: { name: 'Lw', logn: 16, rateBits: 2, kappa: 4, M: 3, t: 172, g: 20 }
}

export function makeParams ({ name = '', logn, rateBits, kappa, M, t, g }) {
  for (const [k, v] of Object.entries({ logn, rateBits, kappa, M, t, g })) {
    if (!Number.isInteger(v) || v < 0) throw new Error('makeParams: ' + k + ' must be a non-negative integer')
  }
  if (logn < AIR.PERIOD_LOG) throw new Error('makeParams: n must be a multiple of the period 64')
  if (rateBits < 1 || logn + rateBits > 32) throw new Error('makeParams: rateBits out of range')
  if (kappa < 1 || M < 2 || kappa * M > logn) throw new Error('makeParams: need kappa >= 1, M >= 2, kappa*M <= logn')
  if (t < 1 || g > 255) throw new Error('makeParams: t, g out of range')
  const n = 2 ** logn, n0 = logn + rateBits, N = 2 ** n0, k = 2 ** kappa, blowup = 2 ** rateBits
  const D = 2 ** (logn - kappa * M)
  const w0 = rootOfUnity(n0), omega = rootOfUnity(logn)
  if (pow(w0, BigInt(blowup)) !== omega) throw new Error('makeParams: w0^blowup != omega')
  const word = x => bigToWord(BigInt(x))
  const ppDigest = H(concat(word(P), word(w0), word(SHIFT), word(logn), word(rateBits), word(kappa), word(M), word(t), word(g), word(D), AIR.RC_DIGEST, word(AIR.W)))
  const perQ = 2 * M + 3
  const m = 4 + M + t + t * perQ
  let h = 0
  while (2 ** h < m) h++
  return Object.freeze({
    name, logn, rateBits, kappa, M, t, g, D, n, n0, N, k, blowup, w0, omega,
    omegaLast: pow(omega, BigInt(n - 1)), shiftInv: inv(SHIFT), zeta: pow(w0, BigInt(N / k)), ppDigest, perQ, m, h,
    W: AIR.W, NCHUNK: AIR.NCHUNK, NOOD: AIR.NOOD, NPUB: AIR.NPUB, NCONS: AIR.NCONS, LANES: AIR.LANES,
    depth: r => n0 - kappa * (r + 1),
    Nr: r => 2 ** (n0 - kappa * r),
    shiftR: r => pow(SHIFT, BigInt(k) ** BigInt(r))
  })
}

// Bytes of the conventional (non-interactive) proof: traceRoot, compRoot, the six OOD values, the M-1 FRI roots, the
// D final coefficients, the nonce, and per query the trace leaf (k*W words) and its depth_0 siblings, the composition
// leaf (k*NCHUNK words) and its depth_0 siblings, and for every FRI round r >= 1 the k leaf values and depth_r
// siblings. The public inputs (3 words) are the statement and are not counted; f_0 on the queried cosets is not sent
// (the verifier computes it). No path pruning.
export function conventionalProofBytes (pp) {
  let per = 32 * (pp.k * pp.W + pp.depth(0) + pp.k * pp.NCHUNK + pp.depth(0))
  for (let r = 1; r < pp.M; r++) per += 32 * (pp.k + pp.depth(r))
  return 32 * (2 + pp.NOOD + (pp.M - 1) + pp.D + 1) + pp.t * per
}
export function serializeProof (proof) {
  const parts = [proof.traceRoot, proof.compRoot, ...proof.ood, ...proof.roots, ...proof.final, proof.nonce]
  for (const qq of proof.queries) {
    parts.push(...qq.trace.values, ...qq.trace.siblings, ...qq.comp.values, ...qq.comp.siblings)
    for (const rd of qq.rounds) parts.push(...rd.values, ...rd.siblings)
  }
  return concat(...parts)
}

export const challenge = (S, j) => wordToBig(H(concat(S, u64be(j)))) % P
export function deriveZ (pp, Scomp) {
  for (let c = 0; c < ZTRIES; c++) {
    const z = challenge(Scomp, c)
    if (pow(z, BigInt(pp.n)) === 1n) continue
    if (pow(mul(z, pp.shiftInv), BigInt(pp.N)) === 1n) continue
    return z
  }
  return null
}

// ------------------------------------------------------------------ polynomial helpers
// Values on s*<w> (size `size`) of the polynomial with coefficients c (c.length <= size).
export function cosetEval (c, size, w, s) {
  if (c.length > size) throw new Error('cosetEval: more coefficients than points')
  const a = new Array(size).fill(0n)
  let sp = 1n
  for (let l = 0; l < c.length; l++) { a[l] = (c[l] * sp) % P; sp = (sp * s) % P }
  return ntt(a, w)
}
// Coefficients (size of them) of the interpolant of degree < size through the values on s*<w>.
export function cosetInterp (evals, w, s) {
  const a = intt(evals.slice(), w)
  const si = inv(s)
  let sp = 1n
  for (let l = 0; l < a.length; l++) { a[l] = (a[l] * sp) % P; sp = (sp * si) % P }
  return a
}
const degreeOf = c => { for (let l = c.length - 1; l >= 0; l--) if (c[l] !== 0n) return l; return -1 }
// A Merkle tree over a domain of `size` points with the leaf layout above: leaf i = for j < k, for column c: cols[c][i + j*size/k]
function commitCols (cols, size, k) {
  const nl = size / k, buf = new Uint8Array(32 * k * cols.length), hashes = new Array(nl)
  for (let i = 0; i < nl; i++) {
    let o = 0
    for (let j = 0; j < k; j++) for (const col of cols) { buf.set(bigToWord(col[i + j * nl]), o); o += 32 }
    hashes[i] = leafHash(buf)
  }
  return merkleBuild(hashes)
}
const leafWords = (cols, size, k, i) => {
  const nl = size / k, out = []
  for (let j = 0; j < k; j++) for (const col of cols) out.push(bigToWord(col[i + j * nl]))
  return out
}
const topBitsZero = (word, g) => g === 0 || (wordToBig(word) >> BigInt(256 - g)) === 0n

// ------------------------------------------------------------------ the prover
// prove(pp, seed)          honest
// prove(pp, seed, cheat)   a prover that produces a FALSE but well-formed proof (every hash consistent with what it
//                          committed; only the algebra can catch it):
//   { kind: 'bad_step', step, col, quotient: 'full' | 'truncate', final }   the trace violates the transition of row
//        `step` in column `col` (C1 or C2). quotient 'full': the composition is computed honestly from the coset values,
//        its interpolant (degree < N) is split as H_0 = coefficients [0, n), H_1 = [n, N) (so H_1 is not of degree < n);
//        'truncate': H_0 = [0, n), H_1 = [n, 2n) (both low degree, H wrong). OOD values are the true evaluations of the
//        committed polynomials.                                                      classes (i) and (ii)
//   { kind: 'wrong_output', which, quotient, final }   the honest trace, public input `which` (1 output, 2 acc) claimed
//        wrong by a random non-zero delta; composition computed for the claimed publics.            class (iii)
//   { kind: 'ood_lie', step, col, lie, final }   bad_step with quotient 'truncate', and the OOD value number `lie`
//        (3 a(omega z), 4 H_0(z), 5 H_1(z)) replaced by the value that makes the OOD identity hold; f_0 is computed with
//        the lied value, so it is not of degree < n.                                                 class (iv)
//   { kind: 'deep_mismatch', step, col, lie }   ood_lie, and then FRI is run on the low-degree substitute f_0' =
//        f_0 truncated to its n lowest coefficients; V[q][0] carries f_0', which is not the DEEP value. class (v)
//   { kind: 'fri_A', round, leaves, absorb }    the E12 cheat A: random values in leaves `leaves` of FRI round `round`
//        (1 <= round <= absorb <= M-1), damage carried by honest folding up to round `absorb`, clean afterwards
//   { kind: 'fri_B', coeff }                    the E12 cheat B: one final coefficient changed
// `final` ('truncate' | 'subgroup') is how a prover whose f_M is not of degree < D picks the D final coefficients
// (the E12 cheat C strategies): its D lowest coefficients, or the polynomial agreeing with f_M on the subgroup coset
// s_M * <w_M^(N_M/D)> (coefficients reduced mod X^D - s_M^D).
export function prove (pp, seed, cheat = null) {
  const { n, N, k, M, D, t, g, kappa, n0, w0, omega, blowup } = pp
  const timing = {}
  const clock = () => Number(process.hrtime.bigint()) / 1e6
  const tStart = clock()
  let tMark = tStart
  const lap = name => { const now = clock(); timing[name] = (timing[name] ?? 0) + (now - tMark); tMark = now }
  const rnd = prng('veto-stark/input/' + seed)
  const crnd = prng('veto-stark/cheat/' + seed + '/' + JSON.stringify(cheat))
  const kind = cheat ? cheat.kind : null
  const KINDS = ['bad_step', 'wrong_output', 'ood_lie', 'deep_mismatch', 'fri_A', 'fri_B']
  if (kind && !KINDS.includes(kind)) throw new Error('prove: unknown cheat ' + kind)
  const honestAlg = kind === null || kind === 'fri_A' || kind === 'fri_B'
  const nz = () => 1n + crnd.big() % (P - 1n)

  // 1. the trace and the claimed public inputs
  const inputs = Array.from({ length: AIR.LANES }, () => rnd.big() % P)
  const faulty = ['bad_step', 'ood_lie', 'deep_mismatch'].includes(kind)
  if (faulty && !(Number.isInteger(cheat.step) && cheat.step >= 0 && cheat.step < n - 1 && Number.isInteger(cheat.col) && cheat.col >= 0 && cheat.col < AIR.W)) throw new Error('prove: bad step/col')
  const tr = AIR.genTrace(n, inputs, faulty ? { step: cheat.step, col: cheat.col, delta: nz() } : null)
  const pub = tr.pub.slice()
  if (kind === 'wrong_output') {
    // which = index of a claimed output or accumulator, LANES .. NPUB-1
    if (!(Number.isInteger(cheat.which) && cheat.which >= AIR.LANES && cheat.which < AIR.NPUB)) throw new Error('prove: wrong_output.which')
    pub[cheat.which] = add(pub[cheat.which], nz())
  }
  const publics = pub.map(bigToWord)
  const statement = H(concat(...publics))
  lap('trace_ms')

  // 2. trace LDE and commitment
  const tcoef = tr.cols.map(c => intt(c.slice(), omega))
  const tl = tcoef.map(c => cosetEval(c, N, w0, SHIFT))
  lap('lde_ms')
  const ttree = commitCols(tl, N, k), traceRoot = merkleRoot(ttree)
  const Strace = H(concat(pp.ppDigest, statement, traceRoot))
  const al = Array.from({ length: AIR.NCONS }, (_, j) => challenge(Strace, j))
  lap('commit_ms')

  // 3. composition on D_0, its interpolant, the split
  const kcoef = new Array(n).fill(0n)
  for (let l = 0; l < AIR.PERIOD; l++) kcoef[l * (n / AIR.PERIOD)] = AIR.RC_COEFFS[l]
  const kl = cosetEval(kcoef, N, w0, SHIFT)
  const xs = new Array(N)
  { let x = SHIFT; for (let i = 0; i < N; i++) { xs[i] = x; x = (x * w0) % P } }
  const den = new Array(2 * N)
  for (let i = 0; i < N; i++) { den[i] = sub(xs[i], 1n); den[N + i] = sub(xs[i], pp.omegaLast) }
  const dinv = batchInv(den)
  const zninv = batchInv(Array.from({ length: blowup }, (_, r) => sub(pow(xs[r], BigInt(n)), 1n)))  // x^n depends on i mod blowup
  const Hev = new Array(N)
  const Tc = new Array(AIR.W), Tw = new Array(AIR.W)
  for (let i = 0; i < N; i++) {
    const ib = (i + blowup) % N
    for (let c = 0; c < AIR.W; c++) { Tc[c] = tl[c][i]; Tw[c] = tl[c][ib] }
    const [tr0, a1, ag] = AIR.weightedSums(AIR.constraintValues(Tc, Tw, kl[i], pub), al)
    const trans = mul(mul(tr0, sub(xs[i], pp.omegaLast)), zninv[i % blowup])
    Hev[i] = add(add(trans, mul(a1, dinv[i])), mul(ag, dinv[N + i]))
  }
  const hcoef = cosetInterp(Hev, w0, SHIFT)
  const hdeg = degreeOf(hcoef)
  if (honestAlg && hdeg >= 2 * n) throw new Error('prove: the honest composition has degree ' + hdeg + ' >= 2n')
  const quotient = honestAlg ? 'truncate' : (kind === 'ood_lie' || kind === 'deep_mismatch') ? 'truncate' : cheat.quotient
  if (quotient !== 'full' && quotient !== 'truncate') throw new Error('prove: quotient must be full or truncate')
  const chunks = quotient === 'full' ? [hcoef.slice(0, n), hcoef.slice(n)] : [hcoef.slice(0, n), hcoef.slice(n, 2 * n)]
  const hl = chunks.map(c => cosetEval(c, N, w0, SHIFT))
  lap('composition_ms')
  const ctree = commitCols(hl, N, k), compRoot = merkleRoot(ctree)
  const Scomp = H(concat(Strace, compRoot))
  lap('commit_ms')

  // 4. out-of-domain values
  const z = deriveZ(pp, Scomp)
  if (z === null) throw new Error('prove: no admissible OOD point in ' + ZTRIES + ' tries')
  const wz = mul(omega, z)
  const ood = [...tcoef.map(c => evalPoly(c, z)), ...tcoef.map(c => evalPoly(c, wz)), evalPoly(chunks[0], z), evalPoly(chunks[1], z)]
  const zn = pow(z, BigInt(n)), kz = evalPoly(AIR.RC_COEFFS, pow(z, BigInt(n / AIR.PERIOD)))
  const residual = o => AIR.airCross(z, zn, pp.omegaLast, kz, o, pub, al)
  if (honestAlg && residual(ood) !== 0n) throw new Error('prove: honest OOD identity fails')
  if (kind === 'ood_lie' || kind === 'deep_mismatch') {
    const v = cheat.lie
    if (![2 * AIR.W - 1, 2 * AIR.W, 2 * AIR.W + 1].includes(v)) throw new Error('prove: lie must be 2W-1 (a_last(wz)), 2W (H_0(z)) or 2W+1 (H_1(z))')
    const o0 = ood.slice(); o0[v] = 0n
    const o1 = ood.slice(); o1[v] = 1n
    const f0 = residual(o0), c = sub(residual(o1), f0)
    if (c === 0n) throw new Error('prove: the lied value has coefficient 0')
    ood[v] = mul(sub(0n, f0), inv(c))
    if (residual(ood) !== 0n) throw new Error('prove: lie does not satisfy the OOD identity')
  }
  const oodWords = ood.map(bigToWord)
  const Sood = H(concat(Scomp, ...oodWords))
  const ga = Array.from({ length: AIR.NOOD }, (_, j) => challenge(Sood, j))
  const alpha0 = challenge(Sood, AIR.NOOD)
  lap('ood_ms')

  // 5. the DEEP composition f_0 on D_0
  const dd = new Array(2 * N)
  for (let i = 0; i < N; i++) { dd[i] = sub(xs[i], z); dd[N + i] = sub(xs[i], wz) }
  const ddi = batchInv(dd)
  let f0 = new Array(N)
  const WW = AIR.W
  for (let i = 0; i < N; i++) {
    let A = add(mul(ga[2 * WW], sub(hl[0][i], ood[2 * WW])), mul(ga[2 * WW + 1], sub(hl[1][i], ood[2 * WW + 1])))
    let B = 0n
    for (let c = 0; c < WW; c++) {
      A = add(A, mul(ga[c], sub(tl[c][i], ood[c])))
      B = add(B, mul(ga[WW + c], sub(tl[c][i], ood[WW + c])))
    }
    f0[i] = add(mul(A, ddi[i]), mul(B, ddi[N + i]))
  }
  let cur = cosetInterp(f0, w0, SHIFT)
  const f0deg = degreeOf(cur)
  if (honestAlg && f0deg >= n) throw new Error('prove: the honest DEEP polynomial has degree ' + f0deg + ' >= n')
  if (kind === 'deep_mismatch') {
    cur = cur.slice(0, n)
    f0 = cosetEval(cur, N, w0, SHIFT)
  }
  lap('deep_ms')

  // 6. FRI on f_0 (round 0 not committed)
  if (kind === 'fri_A' && !(cheat.round >= 1 && cheat.round <= cheat.absorb && cheat.absorb <= M - 1)) throw new Error('prove: bad fri_A')
  const rounds = new Array(M)
  rounds[0] = { evals: f0, S: Sood, alpha: alpha0 }
  let clean = foldCoeffs(cur, alpha0, k)
  cur = clean
  let S = Sood
  for (let r = 1; r < M; r++) {
    const Nr = pp.Nr(r), wr = rootOfUnity(n0 - kappa * r), sr = pp.shiftR(r)
    const evals = cosetEval(cur, Nr, wr, sr)
    let eff = cur
    if (kind === 'fri_A' && r === cheat.round) {
      const stride = Nr / k
      for (const leaf of cheat.leaves) {
        for (let j = 0; j < k; j++) {
          let v = crnd.big() % P
          if (v === evals[leaf + j * stride]) v = (v + 1n) % P
          evals[leaf + j * stride] = v
        }
      }
      eff = cosetInterp(evals, wr, sr)
    }
    const tree = commitCols([evals], Nr, k), root = merkleRoot(tree)
    S = H(concat(S, root))
    const alpha = wordToBig(S) % P
    const next = foldCoeffs(eff, alpha, k), cleanNext = foldCoeffs(clean, alpha, k)
    cur = (kind === 'fri_A' && cheat.round <= r && r < cheat.absorb) ? next : cleanNext
    clean = cleanNext
    rounds[r] = { evals, tree, root, S, alpha }
  }
  lap('fri_ms')
  // the final polynomial: f_M has N_M = D * blowup coefficients
  let finalC
  const fdeg = degreeOf(cur)
  if (fdeg < D) finalC = cur.slice(0, D)
  else {
    if (kind === null) throw new Error('prove: honest final polynomial has degree ' + fdeg)
    const strat = cheat.final ?? 'truncate'
    if (strat === 'truncate') finalC = cur.slice(0, D)
    else if (strat === 'subgroup') {
      const sD = pow(pp.shiftR(M), BigInt(D))
      finalC = new Array(D).fill(0n)
      let mult = 1n
      for (let l = 0; l < cur.length; l++) {
        if (l > 0 && l % D === 0) mult = mul(mult, sD)
        finalC[l % D] = add(finalC[l % D], mul(cur[l], mult))
      }
    } else throw new Error('prove: unknown final strategy')
  }
  while (finalC.length < D) finalC.push(0n)
  if (kind === 'fri_B') {
    let v = crnd.big() % P
    if (v === finalC[cheat.coeff]) v = (v + 1n) % P
    finalC[cheat.coeff] = v
  }
  const finalWords = finalC.map(bigToWord)
  const Sfin = H(concat(S, ...finalWords))
  let W, Sq, tries = 0
  const buf = new Uint8Array(64)
  buf.set(Sfin, 0)
  for (;; tries++) {
    if (tries > 0) for (let b = 63; b >= 32; b--) { buf[b] = (buf[b] + 1) & 255; if (buf[b] !== 0) break }
    Sq = H(buf)
    if (topBitsZero(Sq, g)) { W = buf.slice(32, 64); break }
  }
  lap('grind_ms')

  // 7. queries
  const mask = (1n << BigInt(n0 - kappa)) - 1n
  const queries = [], v0 = [], indices = []
  for (let q = 0; q < t; q++) {
    const I = Number(wordToBig(H(concat(Sq, u64be(q)))) & mask)
    indices.push(I)
    const per = { trace: { values: leafWords(tl, N, k, I), siblings: merklePath(ttree, I) }, comp: { values: leafWords(hl, N, k, I), siblings: merklePath(ctree, I) }, rounds: [] }
    for (let r = 1; r < M; r++) {
      const i = I % (2 ** pp.depth(r)), rd = rounds[r]
      per.rounds.push({ values: leafWords([rd.evals], pp.Nr(r), k, i), siblings: merklePath(rd.tree, i) })
    }
    queries.push(per)
    v0.push(leafWords([f0], N, k, I))
  }
  lap('open_ms')
  timing.total_ms = clock() - tStart
  const proof = { publics, traceRoot, compRoot, ood: oodWords, roots: rounds.slice(1).map(x => x.root), final: finalWords, nonce: W, queries }
  return { publics, statement, proof, v0, indices, grindTries: tries + 1, timing, info: { hdeg, f0deg, fdeg, quotient } }
}

// ------------------------------------------------------------------ the conventional verifier
// Value at z of the interpolant of degree < n through (xs[j], vs[j]), by the Lagrange formula with inversions.
function lagrangeAt (xs, vs, z) {
  const n = xs.length, den = new Array(n)
  for (let j = 0; j < n; j++) {
    let d = 1n
    for (let m = 0; m < n; m++) if (m !== j) d = (d * ((xs[j] - xs[m] + P) % P)) % P
    den[j] = d
  }
  const dinv = batchInv(den)
  let acc = 0n
  for (let j = 0; j < n; j++) {
    let num = 1n
    for (let m = 0; m < n; m++) if (m !== j) num = (num * ((z - xs[m] + P) % P)) % P
    acc = (acc + ((vs[j] * num) % P) * dinv[j]) % P
  }
  return acc
}
function rootFromPath (leafBytes, index, siblings) {
  let node = leafHash(leafBytes), idx = BigInt(index)
  for (const s of siblings) { node = (idx % 2n === 1n) ? nodeHash(s, node) : nodeHash(node, s); idx /= 2n }
  return node
}

// verifySTARK(pp, publics, proof) -> { ok: true, code: 'accept' } or { ok: false, code, q, r }.
// `publics` = the three public-input words the statement is the hash of. proof = { publics (the prover's copy),
// traceRoot, compRoot, ood[6], roots[M-1] (rounds 1..M-1), final[D], nonce, queries[t] = { trace: {values[k*W],
// siblings[depth_0]}, comp: {values[k*NCHUNK], siblings[depth_0]}, rounds[M-1] = {values[k], siblings[depth_r]} } }.
// Written procedurally and NOT from the gate evaluator: it divides where the gates multiply through, interpolates by
// Lagrange where the gates use the closed-form fold, and recomputes every challenge from the proof's own messages.
export function verifySTARK (pp, publicInputs, proof) {
  const { n, N, k, M, D, t, g, kappa, n0, w0, omega } = pp
  const no = (code, q = -1, r = -1) => ({ ok: false, code, q, r })
  const isWord = w => w instanceof Uint8Array && w.length === 32
  const words = (a, len) => Array.isArray(a) && a.length === len && a.every(isWord)
  if (!proof || !words(proof.publics, AIR.NPUB) || !isWord(proof.traceRoot) || !isWord(proof.compRoot)) return no('shape')
  if (!words(proof.ood, AIR.NOOD) || !words(proof.roots, M - 1) || !words(proof.final, D) || !isWord(proof.nonce)) return no('shape')
  if (!Array.isArray(proof.queries) || proof.queries.length !== t) return no('shape')
  for (let q = 0; q < t; q++) {
    const pq = proof.queries[q]
    if (!pq || !pq.trace || !pq.comp || !words(pq.trace.values, k * AIR.W) || !words(pq.trace.siblings, n0 - kappa)) return no('shape', q)
    if (!words(pq.comp.values, k * AIR.NCHUNK) || !words(pq.comp.siblings, n0 - kappa)) return no('shape', q)
    if (!Array.isArray(pq.rounds) || pq.rounds.length !== M - 1) return no('shape', q)
    for (let r = 1; r < M; r++) {
      const o = pq.rounds[r - 1]
      if (!o || !words(o.values, k) || !words(o.siblings, n0 - kappa * (r + 1))) return no('shape', q, r)
    }
  }
  if (!words(publicInputs, AIR.NPUB)) return no('shape_publics')
  for (let i = 0; i < AIR.NPUB; i++) if (!eqBytes(proof.publics[i], publicInputs[i])) return no('publics')
  for (const w of publicInputs) if (wordToBig(w) >= P) return no('publics_noncanonical')   // v4.1
  const pub = publicInputs.map(w => wordToBig(w) % P)
  // transcript
  const statement = H(concat(...publicInputs))
  const Strace = H(concat(pp.ppDigest, statement, proof.traceRoot))
  const al = []
  for (let j = 0; j < AIR.NCONS; j++) al.push(wordToBig(H(concat(Strace, u64be(j)))) % P)
  const Scomp = H(concat(Strace, proof.compRoot))
  let z = null
  for (let c = 0; c < ZTRIES && z === null; c++) {
    const cand = wordToBig(H(concat(Scomp, u64be(c)))) % P
    if (pow(cand, BigInt(n)) !== 1n && pow(mul(cand, inv(SHIFT)), BigInt(N)) !== 1n) z = cand
  }
  if (z === null) return no('ood_point')
  const ov = proof.ood.map(w => wordToBig(w) % P)
  // OOD: the AIR at z, by division
  {
    const zn = pow(z, BigInt(n)), gl = pow(omega, BigInt(n - 1))
    const kz = evalPoly(AIR.RC_COEFFS, pow(z, BigInt(n / AIR.PERIOD)))
    const cv = AIR.constraintValues(ov.slice(0, AIR.W), ov.slice(AIR.W, 2 * AIR.W), kz, pub)
    const ZTinv = mul(sub(z, gl), inv(sub(zn, 1n)))                   // 1 / Z_T(z)
    const i1 = inv(sub(z, 1n)), ig = inv(sub(z, gl))
    let lhs = 0n
    for (let j = 0; j < AIR.NCONS; j++) {
      const d = AIR.divisorOf(j)
      lhs = (lhs + al[j] * cv[j] % P * (d === 'T' ? ZTinv : d === '1' ? i1 : ig)) % P
    }
    const rhs = (ov[2 * AIR.W] + zn * ov[2 * AIR.W + 1]) % P
    if (lhs !== rhs) return no('ood')
  }
  const Sood = H(concat(Scomp, ...proof.ood))
  const ga = []
  for (let j = 0; j < AIR.NOOD; j++) ga.push(wordToBig(H(concat(Sood, u64be(j)))) % P)
  const alphas = [wordToBig(H(concat(Sood, u64be(AIR.NOOD)))) % P]
  let S = Sood
  for (let r = 1; r < M; r++) { S = H(concat(S, proof.roots[r - 1])); alphas.push(wordToBig(S) % P) }
  const Sfin = H(concat(S, ...proof.final))
  const Sq = H(concat(Sfin, proof.nonce))
  if (g > 0 && wordToBig(Sq) >= (1n << BigInt(256 - g))) return no('grinding')
  const finalC = proof.final.map(w => wordToBig(w) % P)
  const wz = mul(omega, z)
  const range0 = 2n ** BigInt(n0 - kappa)
  for (let q = 0; q < t; q++) {
    const I = wordToBig(H(concat(Sq, u64be(q)))) % range0
    const pq = proof.queries[q]
    if (!eqBytes(rootFromPath(concat(...pq.trace.values), I, pq.trace.siblings), proof.traceRoot)) return no('trace_merkle', q)
    if (!eqBytes(rootFromPath(concat(...pq.comp.values), I, pq.comp.siblings), proof.compRoot)) return no('comp_merkle', q)
    // f_0 at the k points of the leaf, by the DEEP formula with inversions
    const N0 = BigInt(N)
    const xs = [], vs = []
    for (let j = 0; j < k; j++) {
      const x = mul(SHIFT, pow(w0, I + BigInt(j) * (N0 / BigInt(k))))
      const WW = AIR.W
      const H0 = wordToBig(pq.comp.values[j * AIR.NCHUNK]) % P, H1 = wordToBig(pq.comp.values[j * AIR.NCHUNK + 1]) % P
      const iz = inv(sub(x, z)), iwz = inv(sub(x, wz))
      let f = 0n
      for (let c = 0; c < WW; c++) {
        const Tc = wordToBig(pq.trace.values[j * WW + c]) % P
        f += ga[c] * sub(Tc, ov[c]) % P * iz
        f += ga[WW + c] * sub(Tc, ov[WW + c]) % P * iwz
      }
      f += ga[2 * WW] * sub(H0, ov[2 * WW]) % P * iz
      f += ga[2 * WW + 1] * sub(H1, ov[2 * WW + 1]) % P * iz
      xs.push(x); vs.push(f % P)
    }
    let carried = lagrangeAt(xs, vs, alphas[0]), iPrev = I
    for (let r = 1; r < M; r++) {
      const nLeaves = 2n ** BigInt(n0 - kappa * (r + 1)), i = I % nLeaves
      const { values, siblings } = pq.rounds[r - 1]
      if (!eqBytes(rootFromPath(concat(...values), i, siblings), proof.roots[r - 1])) return no('merkle', q, r)
      const v = values.map(w => wordToBig(w) % P)
      if (v[Number(iPrev / nLeaves)] !== carried) return no('fold', q, r - 1)
      const wr = rootOfUnity(n0 - kappa * r), Nr = 2n ** BigInt(n0 - kappa * r), sr = pow(SHIFT, BigInt(k) ** BigInt(r))
      const px = []
      for (let j = 0; j < k; j++) px.push(mul(sr, pow(wr, i + BigInt(j) * (Nr / BigInt(k)))))
      carried = lagrangeAt(px, v, alphas[r])
      iPrev = i
    }
    const y = mul(pow(SHIFT, BigInt(k) ** BigInt(M)), pow(rootOfUnity(n0 - kappa * M), iPrev))
    if (evalPoly(finalC, y) !== carried) return no('fold', q, M - 1)
  }
  return { ok: true, code: 'accept', q: -1, r: -1 }
}

// f_0 on the k points of trace/composition leaf I, from the opened rows and the OOD values (as the honest body
// builder computes V[q][0]); null if the OOD point cannot be derived.
export function deepValues (pp, Sood, z, oodWords, traceWords, compWords, I) {
  const ov = oodWords.map(w => wordToBig(w) % P)
  const ga = []
  for (let j = 0; j < AIR.NOOD; j++) ga.push(challenge(Sood, j))
  const wz = mul(pp.omega, z), out = [], WW = AIR.W
  let x = mul(SHIFT, pow(pp.w0, BigInt(I)))
  for (let j = 0; j < pp.k; j++) {
    const H0 = wordToBig(compWords[j * AIR.NCHUNK]) % P, H1 = wordToBig(compWords[j * AIR.NCHUNK + 1]) % P
    let A = add(mul(ga[2 * WW], sub(H0, ov[2 * WW])), mul(ga[2 * WW + 1], sub(H1, ov[2 * WW + 1]))), B = 0n
    for (let c = 0; c < WW; c++) {
      const Tc = wordToBig(traceWords[j * WW + c]) % P
      A = add(A, mul(ga[c], sub(Tc, ov[c])))
      B = add(B, mul(ga[WW + c], sub(Tc, ov[WW + c])))
    }
    out.push(bigToWord(add(mul(A, inv(sub(x, z))), mul(B, inv(sub(x, wz))))))
    x = mul(x, pp.zeta)
  }
  return out
}
