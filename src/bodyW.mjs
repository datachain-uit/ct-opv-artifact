// E19, VETO-STARK-W, off-chain reference code, part 3: the body, its commitment, its gates and the off-chain mirror of
// VetoStarkW.sol, for the wide AIR (airW.mjs, starkW.mjs). A copy of body.mjs (which is not modified); the layout
// principle and the gates are body.mjs's, only the width-dependent sizes and the AIR/DEEP predicates change:
//   PUB = the NPUB = 12 public-input words (384 bytes); OOD = T_c(z) for c < W, T_c(wz) for c < W, H_0(z), H_1(z), z,
//   S_ood (32 (NOOD + 2) = 640 bytes); TL[q] = k W words (a trace leaf holds k*W = 8k words); al_j, j < NCONS = 24;
//   ga_j, j < NOOD = 18; alpha_0 = ch(S_ood, NOOD).
//   AIR   (sum_{transition j} al_j C_j)(z-g)^2(z-1) + (sum_{at 1} al_j B_j)(z^n-1)(z-g) + (sum_{at g} al_j B_j)(z^n-1)(z-1)
//           == (H_0(z) + z^n H_1(z))(z^n-1)(z-1)(z-g)                                         reads PUB, ST, OOD
//   DEEP  V_j (x-z)(x-wz) == [sum_c ga_c (T_c - T_c(z)) + ga_2W (H0 - H_0(z)) + ga_2W+1 (H1 - H_1(z))](x-wz)
//                            + [sum_c ga_{W+c} (T_c - T_c(wz))](x-z)                  reads Q, TL, CL, V[q][0], OOD
// The body.mjs description follows (its byte counts are for W = 2).
//
// Records, at indices fixed by pp (M >= 2, perQ = 2M + 3, base = 4 + M + t; words are 32-byte big-endian, reduced
// mod p where arithmetic is done, hashed raw):
//   0                 PUB       input || output || acc                                              96 bytes
//   1                 ST        traceRoot || S_trace                                                64
//   2                 SC        compRoot || S_comp                                                  64
//   3                 OOD       x(z) || a(z) || x(wz) || a(wz) || H_0(z) || H_1(z) || z || S_ood    256
//   3 + r             S[r]      root_r || S_r                          1 <= r <= M-1              64
//   3 + M             FIN       c_0 .. c_{D-1} || S_fin || W || S_q                                 32(D+3)
//   4 + M + q         Q[q]      I_q                                    0 <= q < t                  32
//   base + perQ q     TL[q]     trace leaf I_q: for j<k, for column c: T_c(x zeta^j)               32 k W
//          + 1        TB[q]     its depth_0 siblings, bottom-up                                    32 depth_0
//          + 2        CL[q]     composition leaf I_q: for j<k, for chunk c: H_c(x zeta^j)          32 k NCHUNK
//          + 3        CB[q]     its depth_0 siblings                                               32 depth_0
//          + 4        V[q][0]   f_0 at the k points of leaf I_q (redundant: the DEEP value)        32 k
//          + 5+2(r-1) V[q][r]   the k values of leaf i_{q,r} of FRI round r     1 <= r <= M-1      32 k
//          + 6+2(r-1) B[q][r]   its depth_r siblings                                               32 depth_r
// Redundant cells (a conventional verifier recomputes them): S_trace, S_comp, z, S_ood, S_r, S_fin, S_q, I_q, V[q][0].
// Body commitment C: as in veto2 (leaf H(0x00 || record), node H(0x01 || l || r), 2^h leaf positions, padding = zero
// word), h = ceil(log2 m).
//
// Gates (the conjuncts of the verifier's accept condition); kind number = the uint8 the contract takes:
//   1 PUB         H(PUB) == statement                                                         reads PUB
//   2 TTR         S_trace == H(ppDigest || statement || traceRoot)                            reads ST
//   3 TCO         S_comp == H(S_trace || compRoot)                                            reads ST, SC
//   4 TOOD        z == derived z(S_comp) (and one exists) and S_ood == H(S_comp || OOD[0..6)) reads SC, OOD
//   5 T(r)        S_r == H(S_{r-1} || root_r), S_0 = S_ood, 1 <= r < M                        reads OOD or S[r-1], S[r]
//   6 FIN         S_fin == H(S_{M-1} || c), S_q == H(S_fin || W), top g bits of S_q zero      reads S[M-1], FIN
//   7 QI(q)       I_q == H(S_q || u64(q)) mod 2^(n0-kappa)                                     reads FIN, Q[q]
//   8 AIR         the AIR at z, multiplied through by (z^n - 1)(z - 1)(z - g):
//                 (al0 C1 + al1 C2)(z-g)^2(z-1) + (al2 B1 + al4 B3)(z^n-1)(z-g) + (al3 B2 + al5 B4)(z^n-1)(z-1)
//                   == (H_0(z) + z^n H_1(z))(z^n-1)(z-1)(z-g),  al_j = ch(S_trace, j), k(z) = K(z^(n/64))
//                                                                                              reads PUB, ST, OOD
//   9 TPATH(q)    TL[q] opens to traceRoot at index I_q mod 2^depth_0                         reads Q, TL, TB, ST
//  10 CPATH(q)    CL[q] opens to compRoot at index I_q mod 2^depth_0                          reads Q, CL, CB, SC
//  11 DEEP(q)     for j < k, x = SHIFT w0^i zeta^j, i = I_q mod 2^depth_0:
//                 V_j (x - z)(x - wz) == [ga0(T0-x(z)) + ga1(T1-a(z)) + ga4(H0-H_0(z)) + ga5(H1-H_1(z))](x - wz)
//                                       + [ga2(T0-x(wz)) + ga3(T1-a(wz))](x - z),     ga_j = ch(S_ood, j)
//                                                                                              reads Q, TL, CL, V[q][0], OOD
//  12 PATH(q,r)   V[q][r] opens to root_r at i_{q,r} through B[q][r], 1 <= r < M              reads Q, V[q][r], B[q][r], S[r]
//  13 FOLD(q,r)   k * target == sum_j v_j sum_{l<k} (alpha_r x^-1 zeta^-j)^l, x = s_r w_r^i, i = i_{q,r},
//                 alpha_0 = ch(S_ood, 6), alpha_r = S_r mod p; target = word i >> depth_{r+1} of V[q][r+1], or the
//                 final polynomial at s_M w_M^i for r = M-1        reads Q, V[q][r], OOD or S[r], V[q][r+1] or FIN
// At most 5 records per gate (DEEP). Every byte of every record is read by some gate.
import { P, pow, mul, wordToBig, bigToWord, concat, eqBytes, hex } from './lib/field.mjs'
import { H, ZERO32, leafHash, nodeHash, merkleBuild, merkleRoot, merklePath, u64be } from './lib/hash.mjs'
import { SHIFT, deriveZ, deepValues } from './starkW.mjs'
import * as AIR from './airW.mjs'

export const GATE = { PUB: 1, TTR: 2, TCO: 3, TOOD: 4, T: 5, FIN: 6, QI: 7, AIR: 8, TPATH: 9, CPATH: 10, DEEP: 11, PATH: 12, FOLD: 13 }
export const GATE_NAME = Object.fromEntries(Object.entries(GATE).map(([a, b]) => [b, a]))
export const KINDS = Object.keys(GATE)

// ------------------------------------------------------------------ layout
export function layout (pp) {
  const { M, t, D, k, perQ, W, NCHUNK, NOOD } = pp
  const base = 4 + M + t
  const d0 = pp.depth(0)
  const L = {
    m: pp.m, h: pp.h, base, PUB: 0, ST: 1, SC: 2, OOD: 3,
    S: r => 3 + r, FIN: 3 + M, Q: q => 4 + M + q,
    TL: q => base + perQ * q, TB: q => base + perQ * q + 1, CL: q => base + perQ * q + 2, CB: q => base + perQ * q + 3,
    V: (q, r) => r === 0 ? base + perQ * q + 4 : base + perQ * q + 5 + 2 * (r - 1),
    B: (q, r) => base + perQ * q + 6 + 2 * (r - 1),
    lenPUB: 32 * AIR.NPUB, lenS: 64, lenOOD: 32 * (NOOD + 2), lenFIN: 32 * (D + 3), lenQ: 32,
    lenTL: 32 * k * W, lenTB: 32 * d0, lenCL: 32 * k * NCHUNK, lenCB: 32 * d0, lenV: 32 * k,
    lenB: r => 32 * pp.depth(r)
  }
  L.describe = index => {
    if (!(index >= 0 && index < L.m)) throw new Error('layout: no record at index ' + index)
    if (index === 0) return { kind: 'PUB', len: L.lenPUB }
    if (index === 1) return { kind: 'ST', len: 64 }
    if (index === 2) return { kind: 'SC', len: 64 }
    if (index === 3) return { kind: 'OOD', len: L.lenOOD }
    if (index < 3 + M) return { kind: 'S', r: index - 3, len: 64 }
    if (index === 3 + M) return { kind: 'FIN', len: L.lenFIN }
    if (index < base) return { kind: 'Q', q: index - 4 - M, len: 32 }
    const o = index - base, q = Math.floor(o / perQ), s = o % perQ
    if (s === 0) return { kind: 'TL', q, len: L.lenTL }
    if (s === 1) return { kind: 'TB', q, len: L.lenTB }
    if (s === 2) return { kind: 'CL', q, len: L.lenCL }
    if (s === 3) return { kind: 'CB', q, len: L.lenCB }
    if (s === 4) return { kind: 'V', q, r: 0, len: L.lenV }
    const r = 1 + ((s - 5) >> 1)
    return ((s - 5) & 1) === 0 ? { kind: 'V', q, r, len: L.lenV } : { kind: 'B', q, r, len: L.lenB(r) }
  }
  return L
}
export function recordLengths (pp) { const L = layout(pp), out = []; for (let i = 0; i < L.m; i++) out.push(L.describe(i).len); return out }
export function bodyOffsets (pp) { const out = []; let o = 0; for (const len of recordLengths(pp)) { out.push(o); o += len } out.push(o); return out }

const REDUNDANT = new Set(['S_trace', 'S_comp', 'z', 'S_ood', 'S_r', 'S_fin', 'S_q', 'I_q', 'V0'])
export function cellAt (pp, offset) {
  const L = layout(pp), offs = bodyOffsets(pp)
  let lo = 0, hi = L.m - 1
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (offs[mid] <= offset) lo = mid; else hi = mid - 1 }
  const d = L.describe(lo), rel = offset - offs[lo], word = rel >> 5
  let cell
  switch (d.kind) {
    case 'PUB': cell = 'pub'; break
    case 'ST': cell = word === 0 ? 'trace_root' : 'S_trace'; break
    case 'SC': cell = word === 0 ? 'comp_root' : 'S_comp'; break
    case 'OOD': cell = word < 2 * pp.W ? 'ood_T' : word < pp.NOOD ? 'ood_H' : word === pp.NOOD ? 'z' : 'S_ood'; break
    case 'S': cell = word === 0 ? 'root_r' : 'S_r'; break
    case 'FIN': cell = word < pp.D ? 'c_l' : word === pp.D ? 'S_fin' : word === pp.D + 1 ? 'W' : 'S_q'; break
    case 'Q': cell = 'I_q'; break
    case 'V': cell = d.r === 0 ? 'V0' : 'V'; break
    default: cell = d.kind
  }
  return { index: lo, rel, word, cell, redundant: REDUNDANT.has(cell), ...d }
}

// ------------------------------------------------------------------ build, commit, extract
// buildBody(pp, proof, v0 = null): the records of the trace of verifying `proof` (public inputs = proof.publics).
// The redundant cells are computed here by the transcript rule and the DEEP formula; `v0` (the prover's V[q][0]
// values, words) replaces the computed f_0 values when given. Nothing is checked. Throws if no OOD point exists.
export function buildBody (pp, proof, v0 = null) {
  const { M, t, n0, kappa } = pp
  const L = layout(pp)
  const rec = new Array(L.m)
  const statement = H(concat(...proof.publics))
  rec[L.PUB] = concat(...proof.publics)
  const Strace = H(concat(pp.ppDigest, statement, proof.traceRoot))
  rec[L.ST] = concat(proof.traceRoot, Strace)
  const Scomp = H(concat(Strace, proof.compRoot))
  rec[L.SC] = concat(proof.compRoot, Scomp)
  const z = deriveZ(pp, Scomp)
  if (z === null) throw new Error('buildBody: no OOD point')
  const Sood = H(concat(Scomp, ...proof.ood))
  rec[L.OOD] = concat(...proof.ood, bigToWord(z), Sood)
  let S = Sood
  for (let r = 1; r < M; r++) { S = H(concat(S, proof.roots[r - 1])); rec[L.S(r)] = concat(proof.roots[r - 1], S) }
  const Sfin = H(concat(S, ...proof.final))
  const Sq = H(concat(Sfin, proof.nonce))
  rec[L.FIN] = concat(...proof.final, Sfin, proof.nonce, Sq)
  const mask = (1n << BigInt(n0 - kappa)) - 1n
  for (let q = 0; q < t; q++) {
    const I = wordToBig(H(concat(Sq, u64be(q)))) & mask
    rec[L.Q(q)] = bigToWord(I)
    const pq = proof.queries[q]
    rec[L.TL(q)] = concat(...pq.trace.values); rec[L.TB(q)] = concat(...pq.trace.siblings)
    rec[L.CL(q)] = concat(...pq.comp.values); rec[L.CB(q)] = concat(...pq.comp.siblings)
    rec[L.V(q, 0)] = concat(...(v0 ? v0[q] : deepValues(pp, Sood, z, proof.ood, pq.trace.values, pq.comp.values, Number(I))))
    for (let r = 1; r < M; r++) { rec[L.V(q, r)] = concat(...pq.rounds[r - 1].values); rec[L.B(q, r)] = concat(...pq.rounds[r - 1].siblings) }
  }
  const lens = recordLengths(pp)
  for (let i = 0; i < L.m; i++) if (rec[i].length !== lens[i]) throw new Error('buildBody: record ' + i + ' has the wrong length')
  return rec
}
export function commit (pp, records) {
  const n = 2 ** pp.h, leaves = new Array(n)
  for (let i = 0; i < n; i++) leaves[i] = i < records.length ? leafHash(records[i]) : ZERO32
  const tree = merkleBuild(leaves)
  return { C: merkleRoot(tree), tree }
}
export const serializeBody = records => concat(...records)
const words = (bytes, from, n) => { const out = []; for (let i = 0; i < n; i++) out.push(bytes.slice(from + 32 * i, from + 32 * i + 32)); return out }
// The conventional proof inside a body: every non-redundant cell (PUB is the prover's copy of the public inputs).
export function extractProof (pp, records) {
  const { M, t, k, D, W, NCHUNK, NOOD } = pp
  const L = layout(pp), d0 = pp.depth(0)
  const queries = []
  for (let q = 0; q < t; q++) {
    const rounds = []
    for (let r = 1; r < M; r++) rounds.push({ values: words(records[L.V(q, r)], 0, k), siblings: words(records[L.B(q, r)], 0, pp.depth(r)) })
    queries.push({ trace: { values: words(records[L.TL(q)], 0, k * W), siblings: words(records[L.TB(q)], 0, d0) }, comp: { values: words(records[L.CL(q)], 0, k * NCHUNK), siblings: words(records[L.CB(q)], 0, d0) }, rounds })
  }
  const roots = []
  for (let r = 1; r < M; r++) roots.push(records[L.S(r)].slice(0, 32))
  const fin = records[L.FIN]
  return {
    publics: words(records[L.PUB], 0, AIR.NPUB), traceRoot: records[L.ST].slice(0, 32), compRoot: records[L.SC].slice(0, 32),
    ood: words(records[L.OOD], 0, NOOD), roots, final: words(fin, 0, D), nonce: fin.slice(32 * (D + 1), 32 * (D + 2)), queries
  }
}
// The redundant cells of `records` equal their recomputation from the conventional proof inside them: the body is
// rebuilt from extractProof and compared byte for byte, except V[q][0], whose words are compared mod p (the DEEP gate
// reads them as field elements). Returns false when the rebuild is impossible (no OOD point).
export function cellsMatch (pp, records) {
  let rb
  try { rb = buildBody(pp, extractProof(pp, records)) } catch (e) { return false }
  const L = layout(pp)
  const v0 = new Set(); for (let q = 0; q < pp.t; q++) v0.add(L.V(q, 0))
  for (let i = 0; i < L.m; i++) {
    if (v0.has(i)) {
      for (let j = 0; j < pp.k; j++) if (wordToBig(records[i], 32 * j) % P !== wordToBig(rb[i], 32 * j) % P) return false
    } else if (!eqBytes(records[i], rb[i])) return false
  }
  return true
}

// ------------------------------------------------------------------ gates
export function allGates (pp) {
  const out = [{ kind: 'PUB' }, { kind: 'TTR' }, { kind: 'TCO' }, { kind: 'TOOD' }]
  for (let r = 1; r < pp.M; r++) out.push({ kind: 'T', r })
  out.push({ kind: 'FIN' }, { kind: 'AIR' })
  for (let q = 0; q < pp.t; q++) out.push({ kind: 'QI', q })
  for (let q = 0; q < pp.t; q++) {
    out.push({ kind: 'TPATH', q }, { kind: 'CPATH', q }, { kind: 'DEEP', q })
    for (let r = 1; r < pp.M; r++) out.push({ kind: 'PATH', q, r })
    for (let r = 0; r < pp.M; r++) out.push({ kind: 'FOLD', q, r })
  }
  return out
}
export const gateName = g => ['PUB', 'TTR', 'TCO', 'TOOD', 'FIN', 'AIR'].includes(g.kind) ? g.kind
  : g.kind === 'T' ? `T(${g.r})` : ['QI', 'TPATH', 'CPATH', 'DEEP'].includes(g.kind) ? `${g.kind}(${g.q})` : `${g.kind}(${g.q},${g.r})`
export const idxOf = g => ({ q: g.q ?? 0, r: g.r ?? 0 })

// [record index, length] of every record a gate reads, in the order the contract takes them.
export function gatePlan (pp, gate) {
  const L = layout(pp), { M } = pp, q = gate.q ?? 0, r = gate.r ?? 0
  switch (gate.kind) {
    case 'PUB': return [[L.PUB, L.lenPUB]]
    case 'TTR': return [[L.ST, 64]]
    case 'TCO': return [[L.ST, 64], [L.SC, 64]]
    case 'TOOD': return [[L.SC, 64], [L.OOD, L.lenOOD]]
    case 'T': return [r === 1 ? [L.OOD, L.lenOOD] : [L.S(r - 1), 64], [L.S(r), 64]]
    case 'FIN': return [[L.S(M - 1), 64], [L.FIN, L.lenFIN]]
    case 'QI': return [[L.FIN, L.lenFIN], [L.Q(q), 32]]
    case 'AIR': return [[L.PUB, L.lenPUB], [L.ST, 64], [L.OOD, L.lenOOD]]
    case 'TPATH': return [[L.Q(q), 32], [L.TL(q), L.lenTL], [L.TB(q), L.lenTB], [L.ST, 64]]
    case 'CPATH': return [[L.Q(q), 32], [L.CL(q), L.lenCL], [L.CB(q), L.lenCB], [L.SC, 64]]
    case 'DEEP': return [[L.Q(q), 32], [L.TL(q), L.lenTL], [L.CL(q), L.lenCL], [L.V(q, 0), L.lenV], [L.OOD, L.lenOOD]]
    case 'PATH': return [[L.Q(q), 32], [L.V(q, r), L.lenV], [L.B(q, r), L.lenB(r)], [L.S(r), 64]]
    case 'FOLD': return [[L.Q(q), 32], [L.V(q, r), L.lenV], r === 0 ? [L.OOD, L.lenOOD] : [L.S(r), 64], r === M - 1 ? [L.FIN, L.lenFIN] : [L.V(q, r + 1), L.lenV]]
    default: throw new Error('gatePlan: unknown gate kind ' + gate.kind)
  }
}
export const gateReads = (pp, gate) => gatePlan(pp, gate).map(x => x[0])

const Wd = (bytes, i) => bytes.subarray(32 * i, 32 * i + 32)
const F = (bytes, i) => wordToBig(bytes, 32 * i) % P
const ch = (S, j) => wordToBig(H(concat(S, u64be(j)))) % P
const sb = (a, b) => (a - b + P) % P
const pw2 = (x, e) => { for (let i = 0; i < e; i++) x = x * x % P; return x }

// gateHolds(pp, statement, rec, gate): rec is indexed by record index (a sparse array is enough).
export function gateHolds (pp, statement, rec, gate) {
  const { M, t, D, k, g, n0, kappa, logn, W, NCHUNK, NOOD } = pp
  const L = layout(pp)
  const q = gate.q ?? 0, r = gate.r ?? 0
  switch (gate.kind) {
    case 'PUB': { const w = rec[L.PUB]; for (let i = 0; i < w.length / 32; i++) if (wordToBig(w, 32 * i) >= P) return false; return eqBytes(H(w), statement) }   // v4.1: canonical public inputs
    case 'TTR': return eqBytes(Wd(rec[L.ST], 1), H(concat(pp.ppDigest, statement, Wd(rec[L.ST], 0))))
    case 'TCO': return eqBytes(Wd(rec[L.SC], 1), H(concat(Wd(rec[L.ST], 1), Wd(rec[L.SC], 0))))
    case 'TOOD': {
      const Sc = Wd(rec[L.SC], 1), o = rec[L.OOD]
      let z = null
      for (let c = 0; c < 8 && z === null; c++) {
        const cand = ch(Sc, c)
        if (pw2(cand, logn) !== 1n && pw2(cand * pp.shiftInv % P, n0) !== 1n) z = cand
      }
      if (z === null) return false
      return eqBytes(Wd(o, NOOD), bigToWord(z)) && eqBytes(Wd(o, NOOD + 1), H(concat(Sc, o.subarray(0, 32 * NOOD))))
    }
    case 'T': {
      const prev = r === 1 ? Wd(rec[L.OOD], NOOD + 1) : Wd(rec[L.S(r - 1)], 1)
      return eqBytes(Wd(rec[L.S(r)], 1), H(concat(prev, Wd(rec[L.S(r)], 0))))
    }
    case 'FIN': {
      const fin = rec[L.FIN], Sfin = Wd(fin, D), Wn = Wd(fin, D + 1), Sq = Wd(fin, D + 2)
      if (!eqBytes(Sfin, H(concat(Wd(rec[L.S(M - 1)], 1), fin.subarray(0, 32 * D))))) return false
      if (!eqBytes(Sq, H(concat(Sfin, Wn)))) return false
      return g === 0 || (wordToBig(Sq) >> BigInt(256 - g)) === 0n
    }
    case 'QI': return wordToBig(rec[L.Q(q)]) === (wordToBig(H(concat(Wd(rec[L.FIN], D + 2), u64be(q)))) & ((1n << BigInt(n0 - kappa)) - 1n))
    case 'AIR': {
      const pub = rec[L.PUB], st = rec[L.ST], o = rec[L.OOD]
      const a = []; for (let j = 0; j < AIR.NCONS; j++) a.push(ch(Wd(st, 1), j))
      const z = F(o, NOOD), h0 = F(o, 2 * W), h1 = F(o, 2 * W + 1)
      const T = [], Tw = [], pv = []
      for (let c = 0; c < W; c++) { T.push(F(o, c)); Tw.push(F(o, W + c)) }
      for (let j = 0; j < AIR.NPUB; j++) pv.push(F(pub, j))
      const zn = pw2(z, logn), y = pw2(z, logn - AIR.PERIOD_LOG)
      let kz = 0n
      for (let l = AIR.PERIOD - 1; l >= 0; l--) kz = (kz * y + AIR.RC_COEFFS[l]) % P
      const [tr, a1, ag] = AIR.weightedSums(AIR.constraintValues(T, Tw, kz, pv), a)
      const zm1 = sb(z, 1n), zg = sb(z, pp.omegaLast), znm1 = sb(zn, 1n)
      const lhs = (tr * zg % P * zg % P * zm1 + a1 * znm1 % P * zg + ag * znm1 % P * zm1) % P
      const rhs = (h0 + zn * h1) % P * znm1 % P * zm1 % P * zg % P
      return lhs === rhs
    }
    case 'TPATH': case 'CPATH': case 'PATH': {
      const depth = gate.kind === 'PATH' ? n0 - kappa * (r + 1) : n0 - kappa
      const [leaf, sib, root] = gate.kind === 'TPATH' ? [rec[L.TL(q)], rec[L.TB(q)], Wd(rec[L.ST], 0)]
        : gate.kind === 'CPATH' ? [rec[L.CL(q)], rec[L.CB(q)], Wd(rec[L.SC], 0)] : [rec[L.V(q, r)], rec[L.B(q, r)], Wd(rec[L.S(r)], 0)]
      let i = wordToBig(rec[L.Q(q)]) & ((1n << BigInt(depth)) - 1n), node = leafHash(leaf)
      for (let d = 0; d < depth; d++) { node = (i & 1n) ? nodeHash(Wd(sib, d), node) : nodeHash(node, Wd(sib, d)); i >>= 1n }
      return eqBytes(node, root)
    }
    case 'DEEP': {
      const o = rec[L.OOD], tl = rec[L.TL(q)], cl = rec[L.CL(q)], v = rec[L.V(q, 0)]
      const ga = []; for (let j = 0; j < NOOD; j++) ga.push(ch(Wd(o, NOOD + 1), j))
      const ov = []; for (let j = 0; j < NOOD; j++) ov.push(F(o, j))
      const z = F(o, NOOD), wz = pp.omega * z % P
      const i = wordToBig(rec[L.Q(q)]) & ((1n << BigInt(n0 - kappa)) - 1n)
      let x = SHIFT * pow(pp.w0, i) % P
      for (let j = 0; j < k; j++) {
        const H0 = F(cl, j * NCHUNK), H1 = F(cl, j * NCHUNK + 1)
        let A = ga[2 * W] * sb(H0, ov[2 * W]) + ga[2 * W + 1] * sb(H1, ov[2 * W + 1]), B = 0n
        for (let c = 0; c < W; c++) { const Tc = F(tl, j * W + c); A += ga[c] * sb(Tc, ov[c]); B += ga[W + c] * sb(Tc, ov[W + c]) }
        A %= P; B %= P
        const xz = sb(x, z), xwz = sb(x, wz)
        if (F(v, j) * xz % P * xwz % P !== (A * xwz + B * xz) % P) return false
        x = x * pp.zeta % P
      }
      return true
    }
    case 'FOLD': {
      const depth = n0 - kappa * (r + 1)
      const i = wordToBig(rec[L.Q(q)]) & ((1n << BigInt(depth)) - 1n)
      const alpha = r === 0 ? ch(Wd(rec[L.OOD], NOOD + 1), NOOD) : F(rec[L.S(r)], 1)
      const Nr = 1n << BigInt(n0 - kappa * r), kr = BigInt(k) ** BigInt(r)
      const xinv = pow(pp.shiftInv, kr) * pow(pp.w0, (Nr - i) * kr) % P              // (s_r w_r^i)^-1
      const zinv = pow(pp.w0, (1n << BigInt(n0)) - (1n << BigInt(n0 - kappa)))      // zeta^-1
      const V = rec[L.V(q, r)]
      let sum = 0n, zj = 1n
      for (let j = 0; j < k; j++) {
        const u = alpha * xinv % P * zj % P
        let inner = 0n, ul = 1n
        for (let l = 0; l < k; l++) { inner = (inner + ul) % P; ul = ul * u % P }
        sum = (sum + F(V, j) * inner) % P
        zj = zj * zinv % P
      }
      let target
      if (r < M - 1) target = F(rec[L.V(q, r + 1)], Number(i >> BigInt(depth - kappa)))
      else {
        const kM = BigInt(k) ** BigInt(M)
        const y = pow(SHIFT, kM) * pow(pp.w0, i * kM) % P
        const fin = rec[L.FIN]
        target = 0n
        for (let l = D - 1; l >= 0; l--) target = (target * y + F(fin, l)) % P
      }
      return BigInt(k) * target % P === sum
    }
    default: throw new Error('gateHolds: unknown gate kind ' + gate.kind)
  }
}
export function evalGates (pp, statement, records) {
  const lens = recordLengths(pp)
  if (records.length !== pp.m) throw new Error('evalGates: wrong number of records')
  for (let i = 0; i < pp.m; i++) if (records[i].length !== lens[i]) throw new Error('evalGates: record ' + i + ' has the wrong length')
  return allGates(pp).filter(gt => !gateHolds(pp, statement, records, gt))
}

// ------------------------------------------------------------------ objections
// The honest openings of a gate: the records it reads and their paths against C (h siblings each, concatenated).
export function honestOpenings (pp, gate, records, tree) {
  const reads = gateReads(pp, gate)
  const recs = reads.map(ix => records[ix]), per = reads.map(ix => merklePath(tree, ix))
  return { recs, per, paths: per.flat() }
}
// judgeObjection: what VetoStark.reveal must answer after its commitment check, written from the specification in the
// contract's order of checks: gate kind, index ranges, record count, path length, then per record its length and its
// opening against C, then the gate. Returns 'UnknownGate', 'IndexOutOfRange', 'WrongRecordCount', 'WrongPathLength',
// 'WrongRecordLength', 'BadOpening', 'GateHolds' or 'ACCEPT'. kindNum is the uint8, q and r any non-negative integers.
export function judgeObjection (pp, statement, C, kindNum, q, r, recs, paths) {
  const { M, t, h } = pp
  q = BigInt(q); r = BigInt(r)
  const kind = GATE_NAME[kindNum]
  if (!kind) return 'UnknownGate'
  const perQuery = ['QI', 'TPATH', 'CPATH', 'DEEP', 'PATH', 'FOLD'].includes(kind)
  if (perQuery ? q >= BigInt(t) : q !== 0n) return 'IndexOutOfRange'
  if (kind === 'T' || kind === 'PATH') { if (r === 0n || r >= BigInt(M)) return 'IndexOutOfRange' } else if (kind === 'FOLD') { if (r >= BigInt(M)) return 'IndexOutOfRange' } else if (r !== 0n) return 'IndexOutOfRange'
  const gate = { kind, q: Number(q), r: Number(r) }
  const plan = gatePlan(pp, gate)
  if (recs.length !== plan.length) return 'WrongRecordCount'
  if (paths.length !== plan.length * h) return 'WrongPathLength'
  const sparse = []
  for (let a = 0; a < plan.length; a++) {
    const [index, len] = plan[a]
    if (recs[a].length !== len) return 'WrongRecordLength'
    let node = leafHash(recs[a])
    for (let lvl = 0; lvl < h; lvl++) { const sib = paths[a * h + lvl]; node = ((index >> lvl) & 1) ? nodeHash(sib, node) : nodeHash(node, sib) }
    if (!eqBytes(node, C)) return 'BadOpening'
    sparse[index] = recs[a]
  }
  return gateHolds(pp, statement, sparse, gate) ? 'GateHolds' : 'ACCEPT'
}
export { hex }
