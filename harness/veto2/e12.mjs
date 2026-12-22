// E12: VETO v2 against a real FRI low-degree test.
//
//   node harness/veto2/e12.mjs <a|b|c|d> <S|Mid|L> <out dir>
//
//   a  honest proofs: verifyRef accepts, evalGates finds no false gate, the contract accepts `post` and rejects every
//      objection (every gate instance of every proof) with GateHolds
//   b  mutation sweep: 80 % random byte XOR, 20 % targeted; the malicious prover recommits. For every mutation:
//      falseGates = evalGates, ref = verifyRef(extractProof(body)), and the objection(s) for false gates on the EVM.
//      Supplementary class "alg": provers that cheat in the algebra and keep every hash consistent (fri.mjs cheats).
//   c  adversarial objections against the honest body: >= 200 attempts per gate kind
//   d  gas of post, settle and one accepted objection of every gate kind (PATH and FOLD: every round)
//
// With LAB_PILOT=1 every count is reduced and the output goes to <out dir>/pilot. Everything is drawn from one seeded
// stream (E12_SEED, default 20261220), so a run is reproducible from its seed and its commit.
// The last line printed is `e12_done 1`; the thresholds are printed as metrics, never turned into an exit code.
import { mkdirSync, writeFileSync, appendFileSync } from 'fs'
import { PARAM_SETS, makeParams, prove, verifyRef, conventionalProofBytes, foldCoeffs, foldEvals } from './fri.mjs'
import * as T from './trace.mjs'
import { deploy, PROVER, calldataBytes, txGas, compileVetoV2 } from './evm.mjs'
import { prng, merklePath, H } from './hash.mjs'
import { P, ntt, evalPoly, rootOfUnity, pow, bigToWord, wordToBig, concat, eqBytes } from './field.mjs'

const [SUB, SET, OUT_ARG] = process.argv.slice(2)
if (!['a', 'b', 'c', 'd'].includes(SUB) || !PARAM_SETS[SET] || !OUT_ARG) {
  console.error('usage: node e12.mjs <a|b|c|d> <S|Mid|L> <out dir>'); process.exit(2)
}
const PILOT = process.env.LAB_PILOT === '1'
const OUT = PILOT ? OUT_ARG + '/pilot' : OUT_ARG
mkdirSync(OUT + '/raw', { recursive: true })
const SEED = process.env.E12_SEED ?? '20261220'
const pp = makeParams(PARAM_SETS[SET])
const TAG = `e12${SUB}_${SET}`
const LOG = `${OUT}/raw/${TAG}.log`
writeFileSync(LOG, '')
const say = (...a) => { const s = a.join(' '); console.log(s); appendFileSync(LOG, s + '\n') }
function csv (name, cols) {
  const path = `${OUT}/${name}.csv`
  writeFileSync(path, cols.join(',') + '\n')
  return row => appendFileSync(path, cols.map(c => { const v = row[c]; const s = v === undefined ? '' : String(v); return /[",\n]/.test(s) ? '"' + s.replace(/"/g, '""') + '"' : s }).join(',') + '\n')
}
const now = () => Number(process.hrtime.bigint()) / 1e6
const tStart = now()
const art = compileVetoV2()
say(`== ${TAG} pilot=${PILOT ? 1 : 0} seed=${SEED} pp=${JSON.stringify({ n0: pp.n0, rateBits: pp.rateBits, kappa: pp.kappa, M: pp.M, D: pp.D, t: pp.t, g: pp.g })} m=${pp.m} h=${pp.h}`)
say(`== solc ${art.solc} VetoV2.sol keccak ${art.sourceKeccak} runtime ${art.runtimeBytes} bytes warnings ${art.warnings.length}`)

const idxOf = g => ({ q: g.q ?? 0, r: g.r ?? 0 })
const flip = (bytes, at, x) => { const c = bytes.slice(); c[at] ^= x; return c }
const withRec = (recs, i, v) => { const c = recs.slice(); c[i] = v; return c }
const L = T.layout(pp)

// One header for a body: post it inside a checkpoint, run `body(id)`, throw the state away.
async function withHeader (d, statement, C, fn) {
  return d.trial(async () => {
    const p = await d.tx(T.postCalldata(statement, C), { from: PROVER, value: d.bond })
    if (!p.ok) throw new Error('post failed: ' + p.error)
    return fn(d.headerId(statement, C), p)
  })
}
// One objection, sent and thrown away (the header stays open), with the off-chain mirror's prediction.
async function object (d, statement, C, id, kind, idx, recs, paths) {
  const cd = T.objectionRaw(id, kind, idx, recs, paths)
  const r = await d.trial(() => d.tx(cd))
  const mirror = T.judgeObjection(pp, statement, C, kind, idx, recs, paths)
  return { ...r, mirror, evm: r.ok ? 'ACCEPT' : r.error, cd }
}

function honest (label) {
  const t0 = now()
  const pr = prove(pp, `${SEED}/${SET}/${label}`)
  const t1 = now()
  const recs = T.buildBody(pp, pr.root0, pr.proof)
  const t2 = now()
  const { C, tree } = T.commit(pp, recs)
  const t3 = now()
  return { pr, recs, C, tree, ms: { prove: t1 - t0, build: t2 - t1, commit: t3 - t2 } }
}

// ====================================================================================================== E12a
async function e12a () {
  // self-test of the field code the prover relies on: NTT against Horner, and the two prover folds against each other
  {
    const rnd = prng('veto2/selftest/' + SET)
    const n = 64, w = rootOfUnity(6), c = Array.from({ length: 16 }, () => rnd.big() % P)
    const ev = c.concat(new Array(n - 16).fill(0n)); ntt(ev, w)
    let ok = true
    for (let i = 0; i < n; i += 7) ok &&= ev[i] === evalPoly(c, pow(w, BigInt(i)))
    const alpha = rnd.big() % P, f1 = foldCoeffs(c, alpha, pp.k)
    const e1 = f1.concat(new Array(n / pp.k - f1.length).fill(0n)); ntt(e1, pow(w, BigInt(pp.k)))
    const e2 = foldEvals(ev, w, alpha, pp.kappa)
    for (let i = 0; i < e1.length; i++) ok &&= e1[i] === e2[i]
    say(`selftest_field ${ok ? 1 : 0}`)
  }
  const nProofs = PILOT ? 1 : { S: 3, Mid: 2, L: 1 }[SET]
  const d = await deploy(pp)
  const row = csv(`e12a_${SET}`, ['proof', 'gate', 'kind', 'evm', 'mirror', 'exec'])
  let refReject = 0, falseGates = 0, objections = 0, gateHolds = 0, other = 0, mirrorMismatch = 0, postFail = 0
  for (let p = 0; p < nProofs; p++) {
    const hb = honest('a' + p)
    const ref = verifyRef(pp, hb.pr.root0, hb.pr.proof)
    const refBody = verifyRef(pp, hb.pr.root0, T.extractProof(pp, hb.recs))
    if (!ref.ok || !refBody.ok) refReject++
    const fg = T.evalGates(pp, hb.pr.root0, hb.recs)
    falseGates += fg.length
    say(`proof ${p}: prove ${hb.ms.prove.toFixed(0)} ms, grind tries ${hb.pr.grindTries}, verifyRef ${ref.code}/${refBody.code}, false gates ${fg.length}`)
    let gates = T.allGates(pp)
    if (PILOT) { const r = prng('pilot'); gates = gates.filter((g, i) => g.kind === 'T' || g.kind === 'FIN' || r.int(10) === 0) }
    await withHeader(d, hb.pr.root0, hb.C, async (id, post) => {
      if (!post.ok) postFail++
      for (const g of gates) {
        const o = T.honestOpenings(pp, g, hb.recs, hb.tree)
        const r = await object(d, hb.pr.root0, hb.C, id, g.kind, idxOf(g), o.recs, o.paths)
        objections++
        if (r.evm === 'GateHolds') gateHolds++; else other++
        if (r.mirror !== r.evm) mirrorMismatch++
        row({ proof: p, gate: T.gateName(g), kind: g.kind, evm: r.evm, mirror: r.mirror, exec: r.exec })
      }
    })
  }
  say(`e12a_proofs ${nProofs}`)
  say(`e12a_ref_rejects ${refReject}`)
  say(`e12a_false_gates ${falseGates}`)
  say(`e12a_objections ${objections}`)
  say(`e12a_gateholds ${gateHolds}`)
  say(`e12a_other_outcomes ${other}`)
  say(`e12a_mirror_mismatch ${mirrorMismatch}`)
  say(`e12a_ok ${refReject === 0 && falseGates === 0 && other === 0 && postFail === 0 ? 1 : 0}`)
}

// ====================================================================================================== E12b
const TARGETED = ['S_r', 'I_q', 'swap_siblings', 'final_coeff', 'failing_nonce', 'copy_V', 'zero_record']

function mutate (rnd, recs, kind) {
  const { M, t, D, n0, kappa, g } = pp
  const W = (b, i) => b.subarray(32 * i, 32 * i + 32)
  if (kind === 'random') {
    const total = T.bodyOffsets(pp)[pp.m]
    const off = rnd.int(total), x = rnd.nonZeroByte(), c = T.cellAt(pp, off)
    return { recs: withRec(recs, c.index, flip(recs[c.index], c.rel, x)), cell: c.cell, where: `rec ${c.index} byte ${c.rel} xor ${x}` }
  }
  if (kind === 'S_r') {
    const r = rnd.int(M)
    return { recs: withRec(recs, L.S(r), concat(W(recs[L.S(r)], 0), rnd.word())), cell: 'S_r', where: `r ${r}` }
  }
  if (kind === 'I_q') {
    const q = rnd.int(t), range = 2 ** (n0 - kappa), old = Number(wordToBig(recs[L.Q(q)]))
    let v; do v = rnd.int(range); while (v === old)
    return { recs: withRec(recs, L.Q(q), bigToWord(BigInt(v))), cell: 'I_q', where: `q ${q} ${old}->${v}` }
  }
  if (kind === 'swap_siblings') {
    for (;;) {
      const q = rnd.int(t), r = rnd.int(M), dep = pp.depth(r)
      if (dep < 2) continue
      const a = rnd.int(dep); let b; do b = rnd.int(dep); while (b === a)
      const B = recs[L.B(q, r)]
      if (eqBytes(W(B, a), W(B, b))) continue
      const nb = B.slice(); nb.set(W(B, b), 32 * a); nb.set(W(B, a), 32 * b)
      return { recs: withRec(recs, L.B(q, r), nb), cell: 'B', where: `q ${q} r ${r} swap ${a} ${b}` }
    }
  }
  if (kind === 'final_coeff') {
    const l = rnd.int(D), f = recs[L.FIN].slice(); f.set(rnd.word(), 32 * l)
    return { recs: withRec(recs, L.FIN, f), cell: 'c_l', where: `l ${l}` }
  }
  if (kind === 'failing_nonce') {
    const f = recs[L.FIN].slice(), Sfin = f.subarray(32 * D, 32 * D + 32)
    let Wn, Sq
    if (g === 0) throw new Error('failing_nonce: with g = 0 every nonce passes')
    do { Wn = rnd.word(); Sq = H(concat(Sfin, Wn)) } while ((wordToBig(Sq) >> BigInt(256 - g)) === 0n)
    const variant = ['W_only', 'W_and_Sq', 'W_Sq_and_I'][rnd.int(3)]
    f.set(Wn, 32 * (D + 1))
    if (variant !== 'W_only') f.set(Sq, 32 * (D + 2))
    let out = withRec(recs, L.FIN, f)
    if (variant === 'W_Sq_and_I') {
      const mask = (1n << BigInt(n0 - kappa)) - 1n
      out = out.slice()
      for (let q = 0; q < t; q++) {
        const qb = new Uint8Array(8); let x = BigInt(q); for (let i = 7; i >= 0; i--) { qb[i] = Number(x & 255n); x >>= 8n }
        out[L.Q(q)] = bigToWord(wordToBig(H(concat(Sq, qb))) & mask)
      }
    }
    return { recs: out, cell: 'W', where: variant }
  }
  if (kind === 'copy_V') {
    for (;;) {
      const q = rnd.int(t), q2 = rnd.int(t), r = rnd.int(M)
      if (q === q2 || eqBytes(recs[L.V(q, r)], recs[L.V(q2, r)])) continue
      return { recs: withRec(recs, L.V(q, r), recs[L.V(q2, r)].slice()), cell: 'V', where: `q ${q} r ${r} from q ${q2}` }
    }
  }
  if (kind === 'zero_record') {
    const i = rnd.int(pp.m)
    return { recs: withRec(recs, i, new Uint8Array(recs[i].length)), cell: 'zero:' + L.describe(i).kind, where: `rec ${i}` }
  }
  throw new Error('mutate: ' + kind)
}

async function e12b () {
  const N = PILOT ? { S: 300, Mid: 100, L: 20 }[SET] : { S: 5000, Mid: 2000, L: 300 }[SET]
  const NALG = PILOT ? { S: 20, Mid: 6, L: 2 }[SET] : { S: 300, Mid: 60, L: 12 }[SET]
  const everyGate = SET === 'S'
  const rnd = prng(`veto2/e12b/${SEED}/${SET}`)
  const hb = honest('b')
  say(`honest base: prove ${hb.ms.prove.toFixed(0)} ms, body ${T.bodyOffsets(pp)[pp.m]} bytes`)
  const d = await deploy(pp)
  const row = csv(`e12b_${SET}`, ['n', 'class', 'cell', 'where', 'n_false', 'first_false', 'false_kinds', 'ref_ok', 'ref_code', 'objections', 'accepted', 'evm_errors', 'mirror_mismatch', 'T1_exc', 'T2_exc', 'T3_exc'])
  const tot = { n: 0, withFalse: 0, noFalse: 0, refReject: 0, T1: 0, T2: 0, T3: 0, objections: 0, accepted: 0, mirror: 0, unchanged: 0 }
  const byCell = {}
  const one = async (n, cls, statement, recs, cell, where) => {
    const { C, tree } = T.commit(pp, recs)
    const fg = T.evalGates(pp, statement, recs)
    let ref
    try { ref = verifyRef(pp, statement, T.extractProof(pp, recs)) } catch (e) { ref = { ok: false, code: 'throw:' + e.message } }
    let objs = 0, acc = 0, mm = 0
    const errs = new Set()
    if (fg.length) {
      await withHeader(d, statement, C, async id => {
        for (const g of (everyGate ? fg : [fg[0]])) {
          const o = T.honestOpenings(pp, g, recs, tree)
          const r = await object(d, statement, C, id, g.kind, idxOf(g), o.recs, o.paths)
          objs++
          if (r.ok) acc++; else errs.add(r.evm)
          if (r.mirror !== r.evm) mm++
        }
      })
    }
    const t1 = fg.length > 0 && acc !== objs
    const t2 = fg.length === 0 && !ref.ok
    const t3 = !ref.ok && fg.length === 0
    tot.n++; if (fg.length) tot.withFalse++; else tot.noFalse++
    if (!ref.ok) tot.refReject++
    tot.T1 += t1; tot.T2 += t2; tot.T3 += t3; tot.objections += objs; tot.accepted += acc; tot.mirror += mm
    const key = cls === 'random' ? 'random:' + cell : cls === 'alg' ? 'alg:' + cell : 'targeted:' + cls
    const b = byCell[key] ??= { n: 0, gateFalse: 0, refReject: 0, falseButRefAccepts: 0, neither: 0, both: 0 }
    b.n++
    if (fg.length && ref.ok) b.falseButRefAccepts++
    if (fg.length) b.gateFalse++
    if (!ref.ok) b.refReject++
    if (!fg.length && ref.ok) b.neither++
    if (fg.length && !ref.ok) b.both++
    row({ n, class: cls, cell, where, n_false: fg.length, first_false: fg.length ? T.gateName(fg[0]) : '', false_kinds: [...new Set(fg.map(g => g.kind))].join('|'), ref_ok: ref.ok ? 1 : 0, ref_code: ref.code, objections: objs, accepted: acc, evm_errors: [...errs].join('|'), mirror_mismatch: mm, T1_exc: +t1, T2_exc: +t2, T3_exc: +t3 })
    if (t1 || t2 || t3) say(`EXCEPTION n=${n} class=${cls} cell=${cell} where=${where} false=${fg.map(T.gateName).slice(0, 6).join(' ')} ref=${ref.code} acc=${acc}/${objs} errs=${[...errs].join('|')}`)
  }
  const t0 = now()
  for (let n = 0; n < N; n++) {
    const cls = rnd.int(100) < 80 ? 'random' : TARGETED[rnd.int(TARGETED.length)]
    const m = mutate(rnd, hb.recs, cls)
    let changed = false
    for (let i = 0; i < pp.m; i++) if (!eqBytes(m.recs[i], hb.recs[i])) { changed = true; break }
    if (!changed) { tot.unchanged++; say(`mutation ${n} left the body unchanged (${cls} ${m.where})`) }
    await one(n, cls, hb.pr.root0, m.recs, m.cell, m.where)
    if ((n + 1) % 500 === 0) say(`.. ${n + 1}/${N} mutations, ${((now() - t0) / 1000).toFixed(0)} s`)
  }
  // supplementary: provers that cheat in the algebra and keep every hash consistent
  for (let a = 0; a < NALG; a++) {
    const which = ['A', 'A', 'B', 'C'][rnd.int(4)]
    let cheat
    if (which === 'A') {
      const round = rnd.int(pp.M), absorb = round + rnd.int(pp.M - round), nl = 2 ** pp.depth(round)
      const frac = [0, 0.01, 0.1, 0.5][rnd.int(4)], cnt = Math.max(1, Math.floor(nl * frac)), set = new Set()
      while (set.size < cnt) set.add(rnd.int(nl))
      cheat = { kind: 'A', round, leaves: [...set], absorb }
    } else if (which === 'B') cheat = { kind: 'B', coeff: rnd.int(pp.D) }
    else cheat = { kind: 'C', factor: 2, final: rnd.int(2) ? 'truncate' : 'subgroup' }
    const c = prove(pp, `${SEED}/${SET}/b`, cheat, hb.pr.state)
    const recs = T.buildBody(pp, c.root0, c.proof)
    const desc = cheat.kind === 'A' ? `A r${cheat.round} leaves${cheat.leaves.length} absorb${cheat.absorb}` : cheat.kind === 'B' ? `B coeff${cheat.coeff}` : `C ${cheat.final}`
    await one(N + a, 'alg', c.root0, recs, 'cheat' + cheat.kind, desc)
  }
  const tbl = csv(`e12b_${SET}_by_cell`, ['class_cell', 'n', 'gate_false', 'ref_reject', 'gate_false_ref_accepts', 'both', 'neither'])
  for (const [k, b] of Object.entries(byCell).sort()) tbl({ class_cell: k, n: b.n, gate_false: b.gateFalse, ref_reject: b.refReject, gate_false_ref_accepts: b.falseButRefAccepts, both: b.both, neither: b.neither })
  say(`by cell: ${JSON.stringify(byCell)}`)
  say(`e12b_mutations ${N}`)
  say(`e12b_alg ${NALG}`)
  say(`e12b_total ${tot.n}`)
  say(`e12b_with_false_gate ${tot.withFalse}`)
  say(`e12b_no_false_gate ${tot.noFalse}`)
  say(`e12b_ref_rejects ${tot.refReject}`)
  say(`e12b_objections ${tot.objections}`)
  say(`e12b_accepted ${tot.accepted}`)
  say(`e12b_mirror_mismatch ${tot.mirror}`)
  say(`e12b_unchanged ${tot.unchanged}`)
  say(`e12b_T1_exceptions ${tot.T1}`)
  say(`e12b_T2_exceptions ${tot.T2}`)
  say(`e12b_T3_exceptions ${tot.T3}`)
  say(`e12b_seconds ${((now() - t0) / 1000).toFixed(1)}`)
}

// ====================================================================================================== E12c
const ATTACKS = ['true_gate', 'path_length', 'node_as_record', 'byte_changed', 'wrong_length', 'index_out_of_range', 'other_record', 'wrong_order']

function attack (rnd, hb, gate, kind) {
  const o = T.honestOpenings(pp, gate, hb.recs, hb.tree)
  const reads = T.gateReads(pp, gate)
  const t0 = gate.kind === 'T' && gate.r === 0
  const slots = o.recs.map((_, i) => i).filter(i => !(t0 && i === 0))  // argument positions that carry a record
  const recIdx = a => reads[t0 ? a - 1 : a]                              // body index the contract expects at slot a
  let recs = o.recs.map(b => b.slice()), per = o.per.map(p => p.slice()), idx = idxOf(gate), note = ''
  const pick = arr => arr[rnd.int(arr.length)]
  switch (kind) {
    case 'true_gate': break
    case 'path_length': {
      const v = slots.length >= 2 ? pick(['short', 'long', 'shift']) : pick(['short', 'long'])
      const a = pick(slots)
      if (v === 'short') per[a] = per[a].slice(0, -1)
      else if (v === 'long') per[a] = per[a].concat([rnd.word()])
      else { let b; do b = pick(slots); while (b === a); per[b] = per[b].concat([per[a][per[a].length - 1]]); per[a] = per[a].slice(0, -1) }
      note = v + ' slot ' + a
      break
    }
    case 'node_as_record': {
      const a = pick(slots), ix = recIdx(a), lvl = 1 + rnd.int(pp.h - 1)
      const node = ix >> lvl
      const len = recs[a].length
      // a 32-byte slot gets the internal node itself; any other slot gets the node's two children (64 bytes)
      recs[a] = len === 32 ? hb.tree[lvl][node] : concat(hb.tree[lvl - 1][2 * node], hb.tree[lvl - 1][2 * node + 1])
      const up = pathFrom(hb.tree, lvl, node)
      // pad the path to h siblings at the bottom so that only the domain separation can stop it
      const pad = []; while (pad.length + up.length < pp.h) pad.push(len === 32 ? hb.tree[lvl - 1][(node << 1) ^ 1] : rnd.word())
      per[a] = pad.concat(up)
      note = `slot ${a} level ${lvl} node ${node}`
      break
    }
    case 'byte_changed': {
      const a = pick(slots), at = rnd.int(recs[a].length)
      recs[a] = flip(recs[a], at, rnd.nonZeroByte()); note = `slot ${a} byte ${at}`
      break
    }
    case 'wrong_length': {
      const a = t0 && rnd.int(3) === 0 ? 0 : pick(slots), v = pick(['+1', '-1', '+32', '-32'])
      if (v[0] === '+') recs[a] = concat(recs[a], new Uint8Array(Number(v.slice(1))).map(() => rnd.byte()))
      else recs[a] = recs[a].length >= Number(v.slice(1)) ? recs[a].slice(0, -Number(v.slice(1))) : concat(recs[a], new Uint8Array(1))
      note = `slot ${a} ${v}`
      break
    }
    case 'index_out_of_range': {
      const huge = [(1n << 256n) - 1n, 1n << 255n, 1n << 64n, 1n << 32n]
      const bad = which => pick([BigInt(which), BigInt(which) + 1n, BigInt(which) * 2n, ...huge])
      if (gate.kind === 'T') idx = { q: 0, r: bad(pp.M) }
      else if (gate.kind === 'QI') idx = { q: bad(pp.t), r: 0 }
      else if (rnd.int(2)) idx = { q: bad(pp.t), r: idx.r }
      else idx = { q: idx.q, r: bad(pp.M) }
      note = `q ${idx.q} r ${idx.r}`
      break
    }
    case 'other_record': {
      if (rnd.int(3) === 0 && gate.kind !== 'FIN') {
        // the gate index of a different instance, with the openings of this one
        if (gate.kind === 'T') { let r; do r = rnd.int(pp.M); while (r === gate.r); idx = { q: 0, r } }   // M >= 2 for every set
        else if (gate.kind === 'QI') { let q; do q = rnd.int(pp.t); while (q === gate.q); idx = { q, r: 0 } }
        else { let q, r; do { q = rnd.int(pp.t); r = rnd.int(pp.M) } while (q === gate.q && r === gate.r); idx = { q, r } }
        note = `claims ${idx.q},${idx.r}`
        break
      }
      const a = pick(slots), ix = recIdx(a), len = recs[a].length
      const lens = T.recordLengths(pp)
      const same = []; for (let j = 0; j < pp.m; j++) if (j !== ix && lens[j] === len) same.push(j)
      let j; if (same.length) j = pick(same); else do j = rnd.int(pp.m); while (j === ix)
      recs[a] = hb.recs[j].slice(); per[a] = merklePath(hb.tree, j)
      note = `slot ${a} gets record ${j} (expects ${ix})`
      break
    }
    case 'wrong_order': {
      const all = recs.map((_, i) => i)
      let perm
      do { perm = all.slice(); for (let i = perm.length - 1; i > 0; i--) { const j = rnd.int(i + 1); [perm[i], perm[j]] = [perm[j], perm[i]] } } while (perm.every((v, i) => v === i))
      recs = perm.map(i => recs[i]); per = perm.map(i => per[i])
      note = 'perm ' + perm.join('')
      break
    }
    default: throw new Error('attack ' + kind)
  }
  return { idx, recs, paths: per.flat(), note }
}
// siblings of node `node` at level `lvl` up to the root
function pathFrom (tree, lvl, node) {
  const out = []; let i = node
  for (let d = lvl; d < tree.length - 1; d++) { out.push(tree[d][i ^ 1]); i >>= 1 }
  return out
}

async function e12c () {
  const per = PILOT ? 24 : 200
  const rnd = prng(`veto2/e12c/${SEED}/${SET}`)
  const hb = honest('c')
  const d = await deploy(pp)
  const row = csv(`e12c_${SET}`, ['n', 'gate', 'kind', 'attack', 'note', 'evm', 'mirror', 'accepted'])
  const res = {}
  let accepted = 0, total = 0, mm = 0
  const kinds = ['T', 'FIN', 'QI', 'PATH', 'FOLD']
  await withHeader(d, hb.pr.root0, hb.C, async id => {
    let n = 0
    for (const kind of kinds) {
      const pool = T.allGates(pp).filter(g => g.kind === kind)
      const atks = ATTACKS.filter(a => !(kind === 'FIN' && a === 'index_out_of_range'))
      for (let i = 0; i < per; i++) {
        const gate = pool[rnd.int(pool.length)], a = atks[i % atks.length]
        const x = attack(rnd, hb, gate, a)
        const r = await object(d, hb.pr.root0, hb.C, id, kind, x.idx, x.recs, x.paths)
        total++; if (r.ok) accepted++; if (r.mirror !== r.evm) mm++
        const key = kind + '/' + a; (res[key] ??= {}); res[key][r.evm] = (res[key][r.evm] ?? 0) + 1
        row({ n: n++, gate: T.gateName(gate), kind, attack: a, note: x.note, evm: r.evm, mirror: r.mirror, accepted: r.ok ? 1 : 0 })
      }
    }
  })
  const tbl = csv(`e12c_${SET}_summary`, ['kind', 'attack', 'outcomes'])
  for (const [k, v] of Object.entries(res)) { const [kind, a] = k.split('/'); tbl({ kind, attack: a, outcomes: Object.entries(v).map(([e, c]) => `${e}:${c}`).join(' ') }) }
  say(`outcomes: ${JSON.stringify(res)}`)
  say(`e12c_attempts ${total}`)
  say(`e12c_per_kind ${per}`)
  say(`e12c_mirror_mismatch ${mm}`)
  say(`e12c_T4_accepted ${accepted}`)
}

// ====================================================================================================== E12d
async function e12d () {
  const hb = honest('d')
  const d = await deploy(pp)
  const bodyBytes = T.serializeBody(hb.recs).length, treeBytes = T.serializeTree(hb.tree).length
  const meta = csv(`e12d_${SET}_meta`, ['set', 'n0', 'rho', 'kappa', 'M', 'D', 't', 'g', 'm', 'h', 'body_bytes', 'tree_bytes', 'proof_bytes', 'prove_ms', 'grind_tries', 'build_ms', 'commit_ms', 'runtime_bytes', 'deploy_exec'])
  meta({ set: SET, n0: pp.n0, rho: `1/${2 ** pp.rateBits}`, kappa: pp.kappa, M: pp.M, D: pp.D, t: pp.t, g: pp.g, m: pp.m, h: pp.h, body_bytes: bodyBytes, tree_bytes: treeBytes, proof_bytes: conventionalProofBytes(pp), prove_ms: hb.ms.prove.toFixed(1), grind_tries: hb.pr.grindTries, build_ms: hb.ms.build.toFixed(1), commit_ms: hb.ms.commit.toFixed(1), runtime_bytes: d.runtimeBytes, deploy_exec: d.deployGas })
  say(`m ${pp.m} h ${pp.h} body ${bodyBytes} tree ${treeBytes} proof ${conventionalProofBytes(pp)} prove_ms ${hb.ms.prove.toFixed(0)} timing ${JSON.stringify(hb.pr.timing)}`)
  const row = csv(`e12d_${SET}`, ['set', 'tx', 'gate', 'r', 'q', 'ok', 'error', 'exec', 'bytes', 'zero', 'nonzero', 'std', 'tx_cancun', 'tx_prague', 'tx_7976'])
  const rec = (tx, gate, r, q, res, cd) => {
    const cb = calldataBytes(cd), g = txGas(cb, res.exec)
    row({ set: SET, tx, gate, r, q, ok: res.ok ? 1 : 0, error: res.error, exec: res.exec, bytes: cb.bytes, zero: cb.zero, nonzero: cb.nonzero, ...g })
    return res.ok
  }
  let bad = 0
  // post and settle
  await d.trial(async () => {
    const cdp = T.postCalldata(hb.pr.root0, hb.C)
    const p = await d.tx(cdp, { from: PROVER, value: d.bond })
    if (!rec('post', '', '', '', p, cdp)) bad++
    d.advance(Number(d.window) + 1)
    const cds = T.settleCalldata(d.headerId(hb.pr.root0, hb.C))
    const s = await d.tx(cds, { from: PROVER })
    if (!rec('settle', '', '', '', s, cds)) bad++
    d.setBlock(1)
  })
  // one accepted objection per gate instance listed, each against a body with a minimal mutation that falsifies it
  const W = (b, i) => b.subarray(32 * i, 32 * i + 32)
  const nq = PILOT ? 2 : SET === 'S' ? pp.t : 16
  const qs = Array.from({ length: nq }, (_, i) => Math.floor(i * pp.t / nq))
  const targets = []
  for (let r = 0; r < pp.M; r++) targets.push({ kind: 'T', r })
  targets.push({ kind: 'FIN' })
  for (const q of qs.slice(0, 4)) targets.push({ kind: 'QI', q })
  for (let r = 0; r < pp.M; r++) for (const q of qs) { targets.push({ kind: 'PATH', q, r }); targets.push({ kind: 'FOLD', q, r }) }
  for (const g of targets) {
    let i, at
    if (g.kind === 'T') { i = L.S(g.r); at = 63 }
    else if (g.kind === 'FIN') { i = L.FIN; at = 32 * pp.D + 31 }
    else if (g.kind === 'QI') { i = L.Q(g.q); at = 31 }
    else if (g.kind === 'PATH') { i = L.B(g.q, g.r); at = 31 }
    else { i = L.V(g.q, g.r); at = 31 }
    let recs = withRec(hb.recs, i, flip(hb.recs[i], at, 1))
    if (T.gateHolds(pp, hb.pr.root0, recs, g)) recs = withRec(hb.recs, i, flip(hb.recs[i], at + 32, 1))
    if (T.gateHolds(pp, hb.pr.root0, recs, g)) { say('could not falsify ' + T.gateName(g)); bad++; continue }
    const { C, tree } = T.commit(pp, recs)
    await withHeader(d, hb.pr.root0, C, async id => {
      const cd = T.objection(pp, id, g, recs, tree)
      const r = await d.tx(cd)
      if (!rec('object', g.kind, g.r ?? '', g.q ?? '', r, cd)) { bad++; say('objection not accepted: ' + T.gateName(g) + ' ' + r.error) }
    })
  }
  say(`e12d_rows ${targets.length + 2}`)
  say(`e12d_failed ${bad}`)
}

await ({ a: e12a, b: e12b, c: e12c, d: e12d })[SUB]()
say(`e12_seconds ${((now() - tStart) / 1000).toFixed(1)}`)
say('e12_done 1')
