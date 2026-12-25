// NOTE: kept from an earlier, FRI-only version for its ABI encoder. The body and the checks of the paper are in src/body.mjs.
// VETO v2, off-chain reference code, part 3: the trace ("body") of a FRI verification, its commitment, and its gates.
//
// The body is m = M + 1 + t + 2*t*M records at indices that depend only on the public parameters:
//
//   index r                    (0 <= r < M)   REC_S[r]    = root_r || S_r                          64 bytes
//   index M                                   REC_FIN     = c_0 .. c_{D-1} || S_fin || W || S_q    32*(D+3) bytes
//   index M+1+q                (0 <= q < t)   REC_Q[q]    = I_q                                    32 bytes
//   index M+1+t+2*(q*M+r)                     REC_V[q][r] = the k leaf values                      32*k bytes
//   index M+1+t+2*(q*M+r)+1                   REC_B[q][r] = the depth_r siblings, bottom-up        32*depth_r bytes
//
// Body commitment C: Merkle root over H(0x00 || record bytes), nodes H(0x01 || left || right), padded to 2^h leaf
// positions with the all-zero 32-byte value (the padding is the leaf-level node itself, not the hash of anything),
// h = ceil(log2 m). Record lengths and h are fixed by pp and the index, never by the party that opens a record.
//
// Gates, the conjuncts of the verifier's accept condition (evalGates returns the ones that are FALSE):
//   T(0)        root_0 == statement and S_0 == H(ppDigest || root_0)                         reads REC_S[0]
//   T(r)        S_r == H(S_{r-1} || root_r), 1 <= r < M                                      reads REC_S[r-1], REC_S[r]
//   FIN         S_fin == H(S_{M-1} || c_0..c_{D-1}), S_q == H(S_fin || W), top g bits of S_q zero
//                                                                                            reads REC_S[M-1], REC_FIN
//   QI(q)       I_q == uint256(H(S_q || uint64_be(q))) mod 2^(n0-kappa)                      reads REC_FIN, REC_Q[q]
//   PATH(q,r)   the path from H(0x00 || REC_V[q][r]) through REC_B[q][r] at index i_{q,r} ends in root_r
//                                                                    reads REC_Q[q], REC_V[q][r], REC_B[q][r], REC_S[r]
//   FOLD(q,r)   k * target == sum_j v_j * sum_{l<k} (alpha_r * x^-1 * zeta^-j)^l  (mod p), with alpha_r = S_r mod p,
//               x = w_r^i, i = i_{q,r} = I_q mod 2^depth_r, and target = the word at offset i >> depth_{r+1} of
//               REC_V[q][r+1] for r < M-1, or the final polynomial at w_M^i for r = M-1
//                                                    reads REC_Q[q], REC_V[q][r], REC_S[r], REC_V[q][r+1] or REC_FIN
//
// This file is written from that specification. It shares no code with verifyRef in fri.mjs beyond the field and the
// hash, and it is the off-chain mirror of VetoV2.sol: evalGates says which objections the contract must accept.
//
// Byte layout for publication (the body and its tree will later be carried in EIP-4844 blobs; not part of E12):
//   serializeBody(records)   the records concatenated in index order. Record i starts at bodyOffsets(pp)[i]:
//                              REC_S[r]     at 64*r
//                              REC_FIN      at 64*M
//                              REC_Q[q]     at 64*M + 32*(D+3) + 32*q
//                              REC_V[q][r]  at 64*M + 32*(D+3) + 32*t + q*sum_{s<M}(32*k + 32*depth_s)
//                                              + sum_{s<r}(32*k + 32*depth_s)
//                              REC_B[q][r]  directly after REC_V[q][r], that is 32*k bytes later
//                            total: 64*M + 32*(D+3) + 32*t + t*sum_{r<M}(32*k + 32*depth_r) bytes.
//   serializeTree(tree)      every level of the commitment tree, bottom-up, 32 bytes a node: level d (0 = the 2^h
//                              leaf positions, h = the root) starts at 32*(2^(h+1) - 2^(h+1-d)) and node j of that
//                              level is 32*j further on. Total 32*(2^(h+1) - 1) bytes; the last 32 bytes are C.
import { P, pow, wordToBig, bigToWord, concat, eqBytes, hex } from './field.mjs'
import { H, ZERO32, leafHash, nodeHash, merkleBuild, merkleRoot, merklePath, u64be } from './hash.mjs'

// ------------------------------------------------------------------ layout
export function layout (pp) {
  const { M, t, k, D, n0, kappa } = pp
  const base = M + 1 + t
  const L = {
    m: pp.m,
    h: pp.h,
    S: r => r,
    FIN: M,
    Q: q => M + 1 + q,
    V: (q, r) => base + 2 * (q * M + r),
    B: (q, r) => base + 2 * (q * M + r) + 1,
    lenS: 64,
    lenFIN: 32 * (D + 3),
    lenQ: 32,
    lenV: 32 * k,
    lenB: r => 32 * (n0 - kappa * (r + 1))
  }
  // kind and length of the record at a given index
  L.describe = index => {
    if (index < 0 || index >= L.m) throw new Error('layout: no record at index ' + index)
    if (index < M) return { kind: 'S', r: index, len: 64 }
    if (index === M) return { kind: 'FIN', len: L.lenFIN }
    if (index < base) return { kind: 'Q', q: index - M - 1, len: 32 }
    const o = index - base, q = Math.floor(o / (2 * M)), r = (o % (2 * M)) >> 1
    return (o & 1) ? { kind: 'B', q, r, len: L.lenB(r) } : { kind: 'V', q, r, len: L.lenV }
  }
  return L
}
export function recordLengths (pp) {
  const L = layout(pp), out = []
  for (let i = 0; i < L.m; i++) out.push(L.describe(i).len)
  return out
}
export function bodyOffsets (pp) {
  const out = []
  let o = 0
  for (const len of recordLengths(pp)) { out.push(o); o += len }
  out.push(o)                       // one past the end: the body size
  return out
}

// Which cell of the body a byte offset falls in. `redundant` marks the cells a conventional verifier never receives
// (it recomputes them): the transcript states S_r, S_fin, S_q and the query indices I_q.
export function cellAt (pp, offset) {
  const L = layout(pp), offs = bodyOffsets(pp)
  let lo = 0, hi = L.m - 1
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (offs[mid] <= offset) lo = mid; else hi = mid - 1 }
  const d = L.describe(lo), rel = offset - offs[lo], word = rel >> 5
  let cell
  if (d.kind === 'S') cell = word === 0 ? (d.r === 0 ? 'root_0' : 'root_r') : 'S_r'
  else if (d.kind === 'FIN') cell = word < pp.D ? 'c_l' : word === pp.D ? 'S_fin' : word === pp.D + 1 ? 'W' : 'S_q'
  else if (d.kind === 'Q') cell = 'I_q'
  else if (d.kind === 'V') cell = 'V'
  else cell = 'B'
  return { index: lo, rel, word, cell, redundant: ['S_r', 'S_fin', 'S_q', 'I_q'].includes(cell), ...d }
}

// ------------------------------------------------------------------ building, committing, serialising
// buildBody(pp, root0, proof): the records of an honest trace of verifying `proof`. The redundant cells are computed
// here, by the transcript rule; nothing is checked (a body can be built for a proof that does not verify).
export function buildBody (pp, root0, proof) {
  const { M, D, t, k, n0, kappa } = pp
  const L = layout(pp)
  if (!eqBytes(root0, proof.roots[0])) throw new Error('buildBody: proof.roots[0] is not the statement')
  const rec = new Array(L.m)
  let S = H(concat(pp.ppDigest, proof.roots[0]))
  rec[L.S(0)] = concat(proof.roots[0], S)
  for (let r = 1; r < M; r++) {
    S = H(concat(S, proof.roots[r]))
    rec[L.S(r)] = concat(proof.roots[r], S)
  }
  const Sfin = H(concat(S, ...proof.final))
  const Sq = H(concat(Sfin, proof.nonce))
  rec[L.FIN] = concat(...proof.final, Sfin, proof.nonce, Sq)
  const mask = (1n << BigInt(n0 - kappa)) - 1n
  for (let q = 0; q < t; q++) {
    rec[L.Q(q)] = bigToWord(wordToBig(H(concat(Sq, u64be(q)))) & mask)
    for (let r = 0; r < M; r++) {
      rec[L.V(q, r)] = concat(...proof.queries[q][r].values)
      rec[L.B(q, r)] = concat(...proof.queries[q][r].siblings)
    }
  }
  const lens = recordLengths(pp)
  for (let i = 0; i < L.m; i++) if (rec[i].length !== lens[i]) throw new Error('buildBody: record ' + i + ' has the wrong length')
  return rec
}

// commit(pp, records) -> { C, tree }: tree[0] are the 2^h leaf positions, tree[h][0] = C.
export function commit (pp, records) {
  const n = 2 ** pp.h, leaves = new Array(n)
  for (let i = 0; i < n; i++) leaves[i] = i < records.length ? leafHash(records[i]) : ZERO32
  const tree = merkleBuild(leaves)
  return { C: merkleRoot(tree), tree }
}
export const openRecord = (tree, index) => merklePath(tree, index)

export const serializeBody = records => concat(...records)
export function deserializeBody (pp, bytes) {
  const offs = bodyOffsets(pp)
  if (bytes.length !== offs[offs.length - 1]) throw new Error('deserializeBody: wrong size')
  const out = []
  for (let i = 0; i < pp.m; i++) out.push(bytes.slice(offs[i], offs[i + 1]))
  return out
}
export function serializeTree (tree) {
  const parts = []
  for (const level of tree) for (const node of level) parts.push(node)
  return concat(...parts)
}

// extractProof(pp, records): the conventional proof inside a body. The redundant cells S_r, S_fin, S_q and I_q are
// dropped; root_0 is kept as roots[0], the prover's copy of the statement.
export function extractProof (pp, records) {
  const { M, D, t, k } = pp
  const L = layout(pp)
  const words = (bytes, from, n) => { const out = []; for (let i = 0; i < n; i++) out.push(bytes.slice(from + 32 * i, from + 32 * i + 32)); return out }
  const roots = []
  for (let r = 0; r < M; r++) roots.push(records[L.S(r)].slice(0, 32))
  const fin = records[L.FIN]
  const queries = []
  for (let q = 0; q < t; q++) {
    const per = []
    for (let r = 0; r < M; r++) {
      per.push({ values: words(records[L.V(q, r)], 0, k), siblings: words(records[L.B(q, r)], 0, pp.depth(r)) })
    }
    queries.push(per)
  }
  return { roots, final: words(fin, 0, D), nonce: fin.slice(32 * (D + 1), 32 * (D + 2)), queries }
}

// ------------------------------------------------------------------ gates
export function allGates (pp) {
  const out = []
  for (let r = 0; r < pp.M; r++) out.push({ kind: 'T', r })
  out.push({ kind: 'FIN' })
  for (let q = 0; q < pp.t; q++) out.push({ kind: 'QI', q })
  for (let q = 0; q < pp.t; q++) {
    for (let r = 0; r < pp.M; r++) { out.push({ kind: 'PATH', q, r }); out.push({ kind: 'FOLD', q, r }) }
  }
  return out
}
export const gateName = g => g.kind === 'T' ? `T(${g.r})` : g.kind === 'FIN' ? 'FIN' : g.kind === 'QI' ? `QI(${g.q})` : `${g.kind}(${g.q},${g.r})`

// The indices of the records a gate reads, in the order the contract takes them.
export function gateReads (pp, gate) {
  const L = layout(pp), { M } = pp
  switch (gate.kind) {
    case 'T': return gate.r === 0 ? [L.S(0)] : [L.S(gate.r - 1), L.S(gate.r)]
    case 'FIN': return [L.S(M - 1), L.FIN]
    case 'QI': return [L.FIN, L.Q(gate.q)]
    case 'PATH': return [L.Q(gate.q), L.V(gate.q, gate.r), L.B(gate.q, gate.r), L.S(gate.r)]
    case 'FOLD': return [L.Q(gate.q), L.V(gate.q, gate.r), L.S(gate.r), gate.r === M - 1 ? L.FIN : L.V(gate.q, gate.r + 1)]
    default: throw new Error('gateReads: unknown gate kind')
  }
}

const W = (bytes, i) => bytes.subarray(32 * i, 32 * i + 32)

// gateHolds(pp, statement, records, gate) -> true iff the gate is TRUE on these records.
export function gateHolds (pp, statement, rec, gate) {
  const { M, D, t, k, g, n0, kappa } = pp
  const L = layout(pp)
  if (gate.kind === 'T') {
    const r = gate.r
    if (!(Number.isInteger(r) && r >= 0 && r < M)) throw new Error('gate index out of range')
    const cur = rec[L.S(r)]
    if (r === 0) return eqBytes(W(cur, 0), statement) && eqBytes(W(cur, 1), H(concat(pp.ppDigest, W(cur, 0))))
    return eqBytes(W(cur, 1), H(concat(W(rec[L.S(r - 1)], 1), W(cur, 0))))
  }
  if (gate.kind === 'FIN') {
    const fin = rec[L.FIN]
    const Sfin = W(fin, D), Wn = W(fin, D + 1), Sq = W(fin, D + 2)
    if (!eqBytes(Sfin, H(concat(W(rec[L.S(M - 1)], 1), fin.subarray(0, 32 * D))))) return false
    if (!eqBytes(Sq, H(concat(Sfin, Wn)))) return false
    return g === 0 || (wordToBig(Sq) >> BigInt(256 - g)) === 0n
  }
  const q = gate.q
  if (!(Number.isInteger(q) && q >= 0 && q < t)) throw new Error('gate index out of range')
  if (gate.kind === 'QI') {
    const Sq = W(rec[L.FIN], D + 2)
    const want = wordToBig(H(concat(Sq, u64be(q)))) & ((1n << BigInt(n0 - kappa)) - 1n)
    return wordToBig(rec[L.Q(q)]) === want
  }
  const r = gate.r
  if (!(Number.isInteger(r) && r >= 0 && r < M)) throw new Error('gate index out of range')
  const depth = n0 - kappa * (r + 1)
  const i = wordToBig(rec[L.Q(q)]) & ((1n << BigInt(depth)) - 1n)          // i_{q,r} = I_q mod 2^depth_r
  if (gate.kind === 'PATH') {
    const sib = rec[L.B(q, r)]
    let node = leafHash(rec[L.V(q, r)]), idx = i
    for (let d = 0; d < depth; d++) {
      node = (idx & 1n) ? nodeHash(W(sib, d), node) : nodeHash(node, W(sib, d))
      idx >>= 1n
    }
    return eqBytes(node, W(rec[L.S(r)], 0))
  }
  if (gate.kind === 'FOLD') {
    const alpha = wordToBig(W(rec[L.S(r)], 1)) % P
    const Nr = 1n << BigInt(n0 - kappa * r)
    const wr = pow(pp.w0, BigInt(k) ** BigInt(r))                          // w_r = w0^(k^r)
    const xinv = pow(wr, Nr - i)                                           // x^-1 = w_r^(N_r - i)
    const zinv = pow(wr, Nr - Nr / BigInt(k))                              // zeta^-1, zeta = w_r^(N_r/k)
    const V = rec[L.V(q, r)]
    let sum = 0n, zj = 1n                                                  // zj = zeta^-j
    for (let j = 0; j < k; j++) {
      const u = (((alpha * xinv) % P) * zj) % P
      let inner = 0n, ul = 1n                                              // ul = u^l
      for (let l = 0; l < k; l++) { inner = (inner + ul) % P; ul = (ul * u) % P }
      sum = (sum + (wordToBig(W(V, j)) % P) * inner) % P
      zj = (zj * zinv) % P
    }
    let target
    if (r < M - 1) {
      const jstar = Number(i >> BigInt(depth - kappa))                     // offset in the round-(r+1) leaf
      target = wordToBig(W(rec[L.V(q, r + 1)], jstar)) % P
    } else {
      const y = pow(pow(pp.w0, BigInt(k) ** BigInt(M)), i)                 // w_M^i
      const fin = rec[L.FIN]
      target = 0n
      let yl = 1n
      for (let l = 0; l < D; l++) { target = (target + (wordToBig(W(fin, l)) % P) * yl) % P; yl = (yl * y) % P }
    }
    return (BigInt(k) * target) % P === sum
  }
  throw new Error('gateHolds: unknown gate kind')
}

// evalGates(pp, statement, records) -> the gates that are false, in the canonical order of allGates.
export function evalGates (pp, statement, records) {
  const lens = recordLengths(pp)
  if (records.length !== pp.m) throw new Error('evalGates: wrong number of records')
  for (let i = 0; i < pp.m; i++) if (records[i].length !== lens[i]) throw new Error('evalGates: record ' + i + ' has the wrong length')
  return allGates(pp).filter(gt => !gateHolds(pp, statement, records, gt))
}

// ------------------------------------------------------------------ calldata
const selector = sig => hex(H(new TextEncoder().encode(sig))).slice(0, 8)
export const SIG = {
  post: 'post(bytes32,bytes32)',
  settle: 'settle(bytes32)',
  T: 'objectT(bytes32,uint256,bytes,bytes,bytes32[])',
  FIN: 'objectFin(bytes32,bytes,bytes,bytes32[])',
  QI: 'objectQI(bytes32,uint256,bytes,bytes,bytes32[])',
  PATH: 'objectPath(bytes32,uint256,uint256,bytes,bytes,bytes,bytes,bytes32[])',
  FOLD: 'objectFold(bytes32,uint256,uint256,bytes,bytes,bytes,bytes,bytes32[])'
}
// Minimal ABI encoder for the three argument shapes the contract takes: a static word, `bytes`, and `bytes32[]`.
//   { w: Uint8Array(32) | bigint | number }   { b: Uint8Array }   { a: Uint8Array(32)[] }
export function abiEncode (sig, args) {
  const word = x => (x instanceof Uint8Array ? x : bigToWord(BigInt(x)))
  const heads = [], tails = []
  let tailOff = 32 * args.length
  for (const a of args) {
    if ('w' in a) { const w = word(a.w); if (w.length !== 32) throw new Error('abiEncode: bad word'); heads.push(w); continue }
    heads.push(bigToWord(BigInt(tailOff)))
    let tail
    if ('b' in a) {
      const pad = (32 - (a.b.length % 32)) % 32
      tail = concat(bigToWord(BigInt(a.b.length)), a.b, new Uint8Array(pad))
    } else if ('a' in a) {
      tail = concat(bigToWord(BigInt(a.a.length)), ...a.a)
    } else throw new Error('abiEncode: unknown argument shape')
    tails.push(tail)
    tailOff += tail.length
  }
  return selector(sig) + hex(concat(...heads, ...tails))
}

// The raw form of an objection: the gate kind, the gate indices as written into the calldata, the record arguments
// in the order the contract's function takes them (objectT always takes two, the first empty for T(0)), and the
// flat list of siblings.
export function objectionRaw (id, kind, idx, recs, paths) {
  const R = recs.map(b => ({ b })), Pth = { a: paths }
  switch (kind) {
    case 'T': return abiEncode(SIG.T, [{ w: id }, { w: idx.r }, ...R, Pth])
    case 'FIN': return abiEncode(SIG.FIN, [{ w: id }, ...R, Pth])
    case 'QI': return abiEncode(SIG.QI, [{ w: id }, { w: idx.q }, ...R, Pth])
    case 'PATH': return abiEncode(SIG.PATH, [{ w: id }, { w: idx.q }, { w: idx.r }, ...R, Pth])
    case 'FOLD': return abiEncode(SIG.FOLD, [{ w: id }, { w: idx.q }, { w: idx.r }, ...R, Pth])
    default: throw new Error('objectionRaw: unknown gate kind')
  }
}
// The honest openings of a gate, as the contract's function takes them: { recs, paths }.
export function honestOpenings (pp, gate, records, tree) {
  const reads = gateReads(pp, gate)
  const recs = reads.map(ix => records[ix]), per = reads.map(ix => openRecord(tree, ix))
  if (gate.kind === 'T' && gate.r === 0) { recs.unshift(new Uint8Array(0)); per.unshift([]) }
  return { recs, per, paths: per.flat() }
}
// objection(pp, id, gate, records, tree) -> calldata (hex, no 0x) of the objection that names `gate` and opens
// exactly the records it reads: the records as separate `bytes` arguments, then their paths against C concatenated
// in the same order in one bytes32[].
export function objection (pp, id, gate, records, tree) {
  const o = honestOpenings(pp, gate, records, tree)
  return objectionRaw(id, gate.kind, { q: gate.q ?? 0, r: gate.r ?? 0 }, o.recs, o.paths)
}

// judgeObjection: what VetoV2 must answer to a raw objection against a header (statement, C), written from the
// specification and in the contract's order of checks: gate index range, the empty record of T(0), the length of
// `paths`, then for every record its length and its opening against C, and last the gate itself. Returns one of
// 'IndexOutOfRange', 'WrongRecordLength', 'WrongPathLength', 'BadOpening', 'GateHolds', 'ACCEPT'.
export function judgeObjection (pp, statement, C, kind, idx, recs, paths) {
  const { M, t, h } = pp
  const L = layout(pp)
  const q = BigInt(idx.q ?? 0), r = BigInt(idx.r ?? 0)
  let plan                                   // [record index, required length] for every record argument
  if (kind === 'T') {
    if (r >= BigInt(M)) return 'IndexOutOfRange'
    if (r === 0n) {
      if (recs[0].length !== 0) return 'WrongRecordLength'
      plan = [null, [L.S(0), 64]]
    } else plan = [[L.S(Number(r) - 1), 64], [L.S(Number(r)), 64]]
  } else if (kind === 'FIN') {
    plan = [[L.S(M - 1), 64], [L.FIN, L.lenFIN]]
  } else if (kind === 'QI') {
    if (q >= BigInt(t)) return 'IndexOutOfRange'
    plan = [[L.FIN, L.lenFIN], [L.Q(Number(q)), 32]]
  } else if (kind === 'PATH' || kind === 'FOLD') {
    if (q >= BigInt(t) || r >= BigInt(M)) return 'IndexOutOfRange'
    const qq = Number(q), rr = Number(r)
    plan = kind === 'PATH'
      ? [[L.Q(qq), 32], [L.V(qq, rr), L.lenV], [L.B(qq, rr), L.lenB(rr)], [L.S(rr), 64]]
      : [[L.Q(qq), 32], [L.V(qq, rr), L.lenV], [L.S(rr), 64], rr === M - 1 ? [L.FIN, L.lenFIN] : [L.V(qq, rr + 1), L.lenV]]
  } else throw new Error('judgeObjection: unknown gate kind')
  const live = plan.filter(x => x !== null)
  if (paths.length !== live.length * h) return 'WrongPathLength'
  const sparse = []
  let slot = 0
  for (let a = 0; a < plan.length; a++) {
    if (plan[a] === null) continue
    const [index, len] = plan[a]
    if (recs[a].length !== len) return 'WrongRecordLength'
    let node = leafHash(recs[a])
    for (let lvl = 0; lvl < h; lvl++) {
      const sib = paths[slot * h + lvl]
      node = ((index >> lvl) & 1) ? nodeHash(sib, node) : nodeHash(node, sib)
    }
    if (!eqBytes(node, C)) return 'BadOpening'
    sparse[index] = recs[a]
    slot++
  }
  const gate = kind === 'T' ? { kind, r: Number(r) } : kind === 'FIN' ? { kind } : kind === 'QI' ? { kind, q: Number(q) } : { kind, q: Number(q), r: Number(r) }
  return gateHolds(pp, statement, sparse, gate) ? 'GateHolds' : 'ACCEPT'
}
export const postCalldata = (statement, C) => abiEncode(SIG.post, [{ w: statement }, { w: C }])
export const settleCalldata = id => abiEncode(SIG.settle, [{ w: id }])
