// E15: VetoV3 (VetoV2DA with pull payments, commit-reveal objections, a split bond, demands bounded by the original
// deadline and batched) against a real FRI low-degree test.
//
//   node harness/veto2/e15.mjs <a|b|c|d|e|f> <S|Mid|L|P> <out dir>
//
//   a  honest proofs: verifyRef accepts, evalGates finds no false gate, every gate instance committed and revealed
//      against the honest header reverts GateHolds; plus functional checks of the new game (batched demand / supply of
//      every record, settle timing with the reveal window, credits, withdraw, contract balance)
//   b  mutation sweep (the E12 generator, copied unchanged): every mutation with a false gate must be refuted through
//      commit + reveal (T1); verifyRef and the gates agree (T2, T3); the cheatA class is reported in detail
//   c  adversarial reveals against the honest body (the E12c attacks, >= 200 per gate kind, each with a valid
//      commitment of the attacker; T4) and attacks on commit-reveal against a FALSE header
//   d  attacks on the availability game (the 32 E14b kinds adapted to batches, plus new kinds) and liveness checks
//      with a demander that reverts on receive (and the same scenario on VetoV2DA as a control for D2)
//   e  economics: copier vs honest committer, self-refutation, blind objector vs a prover that answers every demand,
//      griefer vs honest prover (delay); controls on VetoV2DA for D1
//   f  gas of every transaction under the three rules; m, h, trace bytes, proof bytes, prover seconds, blobs
//
// LAB_PILOT=1 reduces the counts and writes to <out dir>/pilot. Seeded (E15_SEED, default 20261220).
// The last line printed is `e15_done 1`; thresholds are printed as metrics, never turned into an exit code.
import { mkdirSync, writeFileSync, appendFileSync } from 'fs'
import { PARAM_SETS, makeParams, prove, verifyRef, conventionalProofBytes } from './fri.mjs'
import * as T from './trace.mjs'
import {
  deploy, commitmentOf, commitCalldata, revealCalldata, demandCalldata, supplyCalldata, forfeitCalldata, reclaimCalldata,
  withdrawCalldata, settleCalldata, postCalldata, v2, PROVER, OBJECTOR, OTHER, REVERTER, COPIER, GRIEFER
} from './evm_v3.mjs'
import { prng, merklePath, H } from './hash.mjs'
import { bigToWord, wordToBig, concat, eqBytes } from './field.mjs'

const SETS = { ...PARAM_SETS, P: { name: 'P', n0: 22, rateBits: 2, kappa: 4, M: 4, D: 16, t: 80, g: 20 } }
const [SUB, SET, OUT_ARG] = process.argv.slice(2)
if (!['a', 'b', 'c', 'd', 'e', 'f'].includes(SUB) || !SETS[SET] || !OUT_ARG) {
  console.error('usage: node e15.mjs <a|b|c|d|e|f> <S|Mid|L|P> <out dir>'); process.exit(2)
}
const PILOT = process.env.LAB_PILOT === '1'
const OUT = PILOT ? OUT_ARG + '/pilot' : OUT_ARG
mkdirSync(OUT + '/raw', { recursive: true })
const SEED = process.env.E15_SEED ?? '20261220'
const pp = makeParams(SETS[SET])
const TAG = `e15${SUB}_${SET}`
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
const WINDOW = 100, BOND = 10n ** 16n, RW = 50, DBOND = 10n ** 15n, REVEAL = 50
const HALF = BOND / 2n, BURN = BOND - HALF
const opts = { window: WINDOW, bond: BOND, responseWindow: RW, demandBond: DBOND, revealWindow: REVEAL }
const D0 = 1 + WINDOW   // original deadline of a header posted at block 1
const L = T.layout(pp)
const flip = (bytes, at, x) => { const c = bytes.slice(); c[at] ^= x; return c }
const withRec = (recs, i, v) => { const c = recs.slice(); c[i] = v; return c }
const idxOf = g => ({ q: g.q ?? 0, r: g.r ?? 0 })
const headerId = (statement, C, from = PROVER) => H(concat(statement, C, new Uint8Array(12), from.bytes))
const BLOB = 126976

function honest (label) {
  const t0 = now()
  const pr = prove(pp, `${SEED}/${SET}/${label}`)
  const t1 = now()
  const recs = T.buildBody(pp, pr.root0, pr.proof)
  const t2 = now()
  const { C, tree } = T.commit(pp, recs)
  const t3 = now()
  return { pr, statement: pr.root0, recs, C, tree, ms: { prove: t1 - t0, build: t2 - t1, commit: t3 - t2 } }
}
function falseBody (hb, rnd, cls) {
  const offs = T.bodyOffsets(pp)
  for (let tries = 0; tries < 20000; tries++) {
    const off = rnd.int(offs[pp.m]), c = T.cellAt(pp, off)
    if (c.cell !== cls) continue
    const recs = withRec(hb.recs, c.index, flip(hb.recs[c.index], c.rel, rnd.nonZeroByte()))
    let ref
    try { ref = verifyRef(pp, hb.statement, T.extractProof(pp, recs)) } catch (e) { ref = { ok: false, code: 'throw' } }
    const fg = T.evalGates(pp, hb.statement, recs)
    if (ref.ok || fg.length === 0) continue
    const { C, tree } = T.commit(pp, recs)
    return { statement: hb.statement, recs, C, tree, ref: ref.code, falseGates: fg, where: `${cls} rec ${c.index} byte ${c.rel}` }
  }
  throw new Error('falseBody: no mutation found for ' + cls)
}

// A game client: every call returns the tx result with its gas under the three rules (evm_v3.tx).
function client (d) {
  let saltCounter = 0n
  const c = {
    post: (b, from = PROVER) => d.tx(postCalldata(b.statement, b.C), { from, value: d.bond }),
    settle: (id, from = PROVER) => d.tx(settleCalldata(id), { from }),
    withdraw: from => d.tx(withdrawCalldata(), { from }),
    demand: (id, js, { from = OBJECTOR, value } = {}) => d.tx(demandCalldata(id, js), { from, value: value ?? BigInt(js.length) * d.demandBond }),
    supply: (id, js, records, paths, from = PROVER) => d.tx(supplyCalldata(id, js, records, paths), { from }),
    forfeit: (id, j, from = OBJECTOR) => d.tx(forfeitCalldata(id, j), { from }),
    reclaim: (id, js, from = OBJECTOR) => d.tx(reclaimCalldata(id, js), { from }),
    commit: (id, cval, from = OBJECTOR) => d.tx(commitCalldata(id, cval), { from }),
    reveal: (id, kind, idx, recs, paths, salt, from = OBJECTOR) => d.tx(revealCalldata(id, kind, idx, recs, paths, salt), { from }),
    newSalt: () => bigToWord(0x5a17n * (1n << 128n) + (++saltCounter)),
    // commit now, reveal one block later: { commit, reveal }
    async object (id, kind, idx, recs, paths, from = OBJECTOR) {
      const salt = c.newSalt()
      const cm = await c.commit(id, commitmentOf(id, kind, idx, from, salt), from)
      d.advance(1)
      const rv = await c.reveal(id, kind, idx, recs, paths, salt, from)
      return { commit: cm, reveal: rv, salt }
    }
  }
  return c
}
const supplyArgs = (b, js) => [js, js.map(j => b.recs[j]), js.map(j => merklePath(b.tree, j))]
const chunks = (arr, n) => { const out = []; for (let i = 0; i < arr.length; i += n) out.push(arr.slice(i, i + n)); return out }
const range = n => Array.from({ length: n }, (_, i) => i)

// sum of credits of the known accounts + burned + open value must equal the contract balance (no value lost or created)
const ACCOUNTS = [PROVER, OBJECTOR, OTHER, COPIER, GRIEFER, REVERTER]
async function creditsSum (d) { let s = 0n; for (const a of ACCOUNTS) s += await d.credit(a); return s }

const art0 = await deploy(pp, opts)
say(`== ${TAG} pilot=${PILOT ? 1 : 0} seed=${SEED} pp=${JSON.stringify({ n0: pp.n0, rateBits: pp.rateBits, kappa: pp.kappa, M: pp.M, D: pp.D, t: pp.t, g: pp.g })} m=${pp.m} h=${pp.h} window=${WINDOW} bond=${BOND} responseWindow=${RW} demandBond=${DBOND} revealWindow=${REVEAL}`)
say(`== solc ${art0.solc} VetoV3.sol keccak ${art0.sourceKeccak} runtime ${art0.runtimeBytes} bytes warnings ${art0.warnings.length} deploy_exec ${art0.deployGas}`)

// ====================================================================================================== E15a
async function e15a () {
  const nProofs = PILOT ? 1 : { S: 3, Mid: 2, L: 1, P: 1 }[SET]
  const d = await deploy(pp, opts), c = client(d)
  const row = csv(`e15a_${SET}`, ['proof', 'gate', 'kind', 'commit', 'evm', 'mirror', 'exec'])
  const chk = csv(`e15a_${SET}_checks`, ['scenario', 'check', 'ok', 'detail'])
  let refReject = 0, falseGates = 0, objections = 0, gateHolds = 0, other = 0, mirrorMismatch = 0, checks = 0, failed = 0
  const check = (sc, name, ok, detail = '') => { checks++; if (!ok) { failed++; say(`CHECK FAILED ${sc}: ${name} ${detail}`) } chk({ scenario: sc, check: name, ok: ok ? 1 : 0, detail }) }
  const expect = (sc, name, r, want) => check(sc, name, want === 'ok' ? r.ok : (!r.ok && r.error === want), `want ${want} got ${r.ok ? 'ok' : r.error}`)
  let hb0
  for (let p = 0; p < nProofs; p++) {
    const hb = honest('a' + p); if (p === 0) hb0 = hb
    const ref = verifyRef(pp, hb.statement, hb.pr.proof), refBody = verifyRef(pp, hb.statement, T.extractProof(pp, hb.recs))
    if (!ref.ok || !refBody.ok) refReject++
    const fg = T.evalGates(pp, hb.statement, hb.recs)
    falseGates += fg.length
    say(`proof ${p}: prove ${hb.ms.prove.toFixed(0)} ms, grind tries ${hb.pr.grindTries}, verifyRef ${ref.code}/${refBody.code}, false gates ${fg.length}`)
    let gates = T.allGates(pp)
    if (PILOT) { const r = prng('pilot'); gates = gates.filter(g => g.kind === 'T' || g.kind === 'FIN' || r.int(10) === 0) }
    const id = headerId(hb.statement, hb.C)
    await d.trial(async () => {
      d.setBlock(1)
      const post = await c.post(hb); if (!post.ok) throw new Error('post ' + post.error)
      for (const g of gates) {
        await d.trial(async () => {
          d.setBlock(2)
          const o = T.honestOpenings(pp, g, hb.recs, hb.tree)
          const r = await c.object(id, g.kind, idxOf(g), o.recs, o.paths)
          const mirror = T.judgeObjection(pp, hb.statement, hb.C, g.kind, idxOf(g), o.recs, o.paths)
          const evm = r.reveal.ok ? 'ACCEPT' : r.reveal.error
          objections++
          if (evm === 'GateHolds' && r.commit.ok) gateHolds++; else other++
          if (mirror !== evm) mirrorMismatch++
          row({ proof: p, gate: T.gateName(g), kind: g.kind, commit: r.commit.ok ? 'ok' : r.commit.error, evm, mirror, exec: r.reveal.exec })
        })
      }
    })
  }
  // functional checks of the new game on the honest proof 0
  const hb = hb0, id = headerId(hb.statement, hb.C)
  await d.trial(async () => {
    // F1: every record demanded in batches of 64 at block 2, supplied in batches of 64 at block 3; settle timing
    d.setBlock(1)
    const p0 = await d.balance(PROVER), o0 = await d.balance(OBJECTOR)
    expect('F1', 'post', await c.post(hb), 'ok')
    d.setBlock(2)
    let allD = true, allS = true, logs = 0
    for (const js of chunks(range(pp.m), 64)) { const r = await c.demand(id, js); allD &&= r.ok; if (!r.ok) say('demand ' + r.error) }
    check('F1', `all ${pp.m} records demanded in batches of 64`, allD)
    d.setBlock(3)
    for (const js of chunks(range(pp.m), 64)) {
      const r = await c.supply(id, ...supplyArgs(hb, js)); allS &&= r.ok; logs += r.logs.length
      if (!r.ok) say('supply ' + r.error)
    }
    check('F1', 'all records supplied in batches of 64', allS)
    check('F1', 'one Supplied log per record', logs === pp.m, `${logs}`)
    const dl = 3 + WINDOW
    d.setBlock(dl + REVEAL)
    expect('F1', 'settle at extended deadline + revealWindow', await c.settle(id), 'WindowOpen')
    d.setBlock(dl + REVEAL + 1)
    expect('F1', 'settle after extended deadline + revealWindow', await c.settle(id), 'ok')
    check('F1', 'prover credit = bond + m * demandBond', (await d.credit(PROVER)) === BOND + BigInt(pp.m) * DBOND)
    check('F1', 'nothing moved by settle (pull)', (await d.balance(PROVER)) - p0 === -BOND)
    expect('F1', 'withdraw by prover', await c.withdraw(PROVER), 'ok')
    expect('F1', 'withdraw twice', await c.withdraw(PROVER), 'NothingToWithdraw')
    check('F1', 'prover net = m * demandBond', (await d.balance(PROVER)) - p0 === BigInt(pp.m) * DBOND)
    check('F1', 'objector net = -m * demandBond', (await d.balance(OBJECTOR)) - o0 === -BigInt(pp.m) * DBOND)
    check('F1', 'contract balance 0', (await d.balance(d.contract)) === 0n)
  })
  await d.trial(async () => {
    // F2: no demand: settle blocked until deadline0 + revealWindow; a commitment at the deadline can be revealed at
    // deadline + revealWindow (GateHolds here: honest header), and settle passes one block later
    d.setBlock(1)
    expect('F2', 'post', await c.post(hb), 'ok')
    const g = { kind: 'QI', q: 0 }, o = T.honestOpenings(pp, g, hb.recs, hb.tree), salt = c.newSalt()
    d.setBlock(D0)
    expect('F2', 'commit at the deadline', await c.commit(id, commitmentOf(id, 'QI', idxOf(g), OBJECTOR, salt)), 'ok')
    d.setBlock(D0 + REVEAL)
    expect('F2', 'settle at deadline + revealWindow', await c.settle(id), 'WindowOpen')
    expect('F2', 'reveal at commit + revealWindow (honest header)', await c.reveal(id, 'QI', idxOf(g), o.recs, o.paths, salt), 'GateHolds')
    d.setBlock(D0 + REVEAL + 1)
    expect('F2', 'settle after deadline + revealWindow', await c.settle(id), 'ok')
    check('F2', 'prover credit = bond', (await d.credit(PROVER)) === BOND)
  })
  await d.trial(async () => {
    // F3: a supply extends the objection deadline but not the demand deadline
    d.setBlock(1)
    expect('F3', 'post', await c.post(hb), 'ok')
    d.setBlock(D0)
    expect('F3', 'demand at the original deadline', await c.demand(id, [0]), 'ok')
    d.setBlock(D0 + RW)
    expect('F3', 'supply at the last response block', await c.supply(id, ...supplyArgs(hb, [0])), 'ok')
    d.setBlock(D0 + RW + 1)
    expect('F3', 'demand after the original deadline (deadline extended)', await c.demand(id, [1]), 'WindowClosed')
    const salt = c.newSalt(), g = { kind: 'T', r: 0 }
    d.setBlock(D0 + RW + WINDOW)
    expect('F3', 'commit at the extended deadline', await c.commit(id, commitmentOf(id, 'T', idxOf(g), OBJECTOR, salt)), 'ok')
    d.setBlock(D0 + RW + WINDOW + 1)
    expect('F3', 'commit after the extended deadline', await c.commit(id, commitmentOf(id, 'T', idxOf(g), OBJECTOR, c.newSalt())), 'WindowClosed')
    d.setBlock(D0 + RW + WINDOW + REVEAL)
    expect('F3', 'settle at extended deadline + revealWindow', await c.settle(id), 'WindowOpen')
    d.setBlock(D0 + RW + WINDOW + REVEAL + 1)
    expect('F3', 'settle at the bound deadline0 + RW + W + R + 1', await c.settle(id), 'ok')
  })
  say(`e15a_proofs ${nProofs}`)
  say(`e15a_ref_rejects ${refReject}`)
  say(`e15a_false_gates ${falseGates}`)
  say(`e15a_objections ${objections}`)
  say(`e15a_gateholds ${gateHolds}`)
  say(`e15a_other_outcomes ${other}`)
  say(`e15a_mirror_mismatch ${mirrorMismatch}`)
  say(`e15a_checks ${checks}`)
  say(`e15a_checks_failed ${failed}`)
  say(`e15a_failed ${refReject + falseGates + other + failed}`)
}

// ====================================================================================================== E15b
// The E12 mutation generator, copied unchanged from e12.mjs (e12.mjs runs on import, so it cannot be imported).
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

async function e15b () {
  const N = PILOT ? { S: 200, Mid: 60, L: 15, P: 10 }[SET] : { S: 2000, Mid: 1000, L: 300, P: 200 }[SET]
  const NALG = PILOT ? { S: 20, Mid: 6, L: 2, P: 2 }[SET] : { S: 300, Mid: 60, L: 12, P: 8 }[SET]
  const everyGate = SET === 'S'
  const rnd = prng(`veto2/e15b/${SEED}/${SET}`)
  const hb = honest('b')
  say(`honest base: prove ${hb.ms.prove.toFixed(0)} ms, body ${T.bodyOffsets(pp)[pp.m]} bytes`)
  const d = await deploy(pp, opts), c = client(d)
  const row = csv(`e15b_${SET}`, ['n', 'class', 'cell', 'where', 'n_false', 'first_false', 'false_kinds', 'ref_ok', 'ref_code', 'objections', 'accepted', 'evm_errors', 'mirror_mismatch', 'T1_exc', 'T2_exc', 'T3_exc', 'cheat_leaves', 'cheat_frac', 'cheat_hit_queries'])
  const tot = { n: 0, withFalse: 0, noFalse: 0, refReject: 0, T1: 0, T2: 0, T3: 0, objections: 0, accepted: 0, mirror: 0, unchanged: 0 }
  const byCell = {}
  const one = async (n, cls, statement, recs, cell, where, cheatInfo = {}) => {
    const { C, tree } = T.commit(pp, recs)
    const fg = T.evalGates(pp, statement, recs)
    let ref
    try { ref = verifyRef(pp, statement, T.extractProof(pp, recs)) } catch (e) { ref = { ok: false, code: 'throw:' + e.message } }
    let objs = 0, acc = 0, mm = 0
    const errs = new Set()
    if (fg.length) {
      const id = headerId(statement, C)
      await d.trial(async () => {
        d.setBlock(1)
        const p = await c.post({ statement, C }); if (!p.ok) throw new Error('post ' + p.error)
        for (const g of (everyGate ? fg : [fg[0]])) {
          await d.trial(async () => {
            d.setBlock(2)
            const o = T.honestOpenings(pp, g, recs, tree)
            const r = await c.object(id, g.kind, idxOf(g), o.recs, o.paths)
            const evm = r.reveal.ok ? 'ACCEPT' : r.reveal.error
            const mirror = T.judgeObjection(pp, statement, C, g.kind, idxOf(g), o.recs, o.paths)
            objs++
            if (r.commit.ok && r.reveal.ok) acc++; else errs.add(r.commit.ok ? evm : 'commit:' + r.commit.error)
            if (mirror !== evm) mm++
          })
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
    row({ n, class: cls, cell, where, n_false: fg.length, first_false: fg.length ? T.gateName(fg[0]) : '', false_kinds: [...new Set(fg.map(g => g.kind))].join('|'), ref_ok: ref.ok ? 1 : 0, ref_code: ref.code, objections: objs, accepted: acc, evm_errors: [...errs].join('|'), mirror_mismatch: mm, T1_exc: +t1, T2_exc: +t2, T3_exc: +t3, ...cheatInfo })
    if (t1 || t2 || t3) say(`EXCEPTION n=${n} class=${cls} cell=${cell} where=${where} false=${fg.map(T.gateName).slice(0, 6).join(' ')} ref=${ref.code} acc=${acc}/${objs} errs=${[...errs].join('|')}`)
    if (cell === 'cheatA' && !fg.length && ref.ok) say(`cheatA accepted by both: ${where} ${JSON.stringify(cheatInfo)}`)
  }
  const t0 = now()
  for (let n = 0; n < N; n++) {
    const cls = rnd.int(100) < 80 ? 'random' : TARGETED[rnd.int(TARGETED.length)]
    const m = mutate(rnd, hb.recs, cls)
    let changed = false
    for (let i = 0; i < pp.m; i++) if (!eqBytes(m.recs[i], hb.recs[i])) { changed = true; break }
    if (!changed) { tot.unchanged++; say(`mutation ${n} left the body unchanged (${cls} ${m.where})`) }
    await one(n, cls, hb.statement, m.recs, m.cell, m.where)
    if ((n + 1) % 250 === 0) say(`.. ${n + 1}/${N} mutations, ${((now() - t0) / 1000).toFixed(0)} s`)
  }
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
    const cp = prove(pp, `${SEED}/${SET}/b`, cheat, hb.pr.state)
    const recs = T.buildBody(pp, cp.root0, cp.proof)
    const desc = cheat.kind === 'A' ? `A r${cheat.round} leaves${cheat.leaves.length} absorb${cheat.absorb}` : cheat.kind === 'B' ? `B coeff${cheat.coeff}` : `C ${cheat.final}`
    let info = {}
    if (cheat.kind === 'A') {
      // how many of the t queries land on a corrupted leaf of the corrupted round (i_{q,round} = I_q mod 2^depth)
      const set = new Set(cheat.leaves), dep = pp.depth(cheat.round)
      let hit = 0
      for (let q = 0; q < pp.t; q++) if (set.has(Number(wordToBig(recs[L.Q(q)]) % (2n ** BigInt(dep))))) hit++
      info = { cheat_leaves: cheat.leaves.length, cheat_frac: (cheat.leaves.length / 2 ** dep).toExponential(3), cheat_hit_queries: hit }
    }
    await one(N + a, 'alg', cp.root0, recs, 'cheat' + cheat.kind, desc, info)
  }
  const tbl = csv(`e15b_${SET}_by_cell`, ['class_cell', 'n', 'gate_false', 'ref_reject', 'gate_false_ref_accepts', 'both', 'neither'])
  for (const [k, b] of Object.entries(byCell).sort()) tbl({ class_cell: k, n: b.n, gate_false: b.gateFalse, ref_reject: b.refReject, gate_false_ref_accepts: b.falseButRefAccepts, both: b.both, neither: b.neither })
  say(`by cell: ${JSON.stringify(byCell)}`)
  say(`e15b_mutations ${N}`)
  say(`e15b_alg ${NALG}`)
  say(`e15b_total ${tot.n}`)
  say(`e15b_with_false_gate ${tot.withFalse}`)
  say(`e15b_no_false_gate ${tot.noFalse}`)
  say(`e15b_ref_rejects ${tot.refReject}`)
  say(`e15b_objections ${tot.objections}`)
  say(`e15b_accepted ${tot.accepted}`)
  say(`e15b_mirror_mismatch ${tot.mirror}`)
  say(`e15b_unchanged ${tot.unchanged}`)
  say(`e15b_T1_exceptions ${tot.T1}`)
  say(`e15b_T2_exceptions ${tot.T2}`)
  say(`e15b_T3_exceptions ${tot.T3}`)
  say(`e15b_seconds ${((now() - t0) / 1000).toFixed(1)}`)
}

// ====================================================================================================== E15c
const ATTACKS = ['true_gate', 'path_length', 'node_as_record', 'byte_changed', 'wrong_length', 'index_out_of_range', 'other_record', 'wrong_order']
// the E12c attack generator, copied unchanged from e12.mjs
function attack (rnd, hb, gate, kind) {
  const o = T.honestOpenings(pp, gate, hb.recs, hb.tree)
  const reads = T.gateReads(pp, gate)
  const t0 = gate.kind === 'T' && gate.r === 0
  const slots = o.recs.map((_, i) => i).filter(i => !(t0 && i === 0))
  const recIdx = a => reads[t0 ? a - 1 : a]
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
      recs[a] = len === 32 ? hb.tree[lvl][node] : concat(hb.tree[lvl - 1][2 * node], hb.tree[lvl - 1][2 * node + 1])
      const up = pathFrom(hb.tree, lvl, node)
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
        if (gate.kind === 'T') { let r; do r = rnd.int(pp.M); while (r === gate.r); idx = { q: 0, r } }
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
function pathFrom (tree, lvl, node) {
  const out = []; let i = node
  for (let dd = lvl; dd < tree.length - 1; dd++) { out.push(tree[dd][i ^ 1]); i >>= 1 }
  return out
}

async function e15c () {
  const per = PILOT ? 24 : 200
  const rnd = prng(`veto2/e15c/${SEED}/${SET}`)
  const hb = honest('c')
  const d = await deploy(pp, opts), c = client(d)
  const id = headerId(hb.statement, hb.C)
  const row = csv(`e15c_${SET}`, ['n', 'gate', 'kind', 'attack', 'note', 'commit', 'evm', 'mirror', 'accepted'])
  const res = {}
  let accepted = 0, total = 0, mm = 0, commitFail = 0
  await d.trial(async () => {
    d.setBlock(1)
    const p = await c.post(hb); if (!p.ok) throw new Error('post ' + p.error)
    let n = 0
    for (const kind of ['T', 'FIN', 'QI', 'PATH', 'FOLD']) {
      const pool = T.allGates(pp).filter(g => g.kind === kind)
      const atks = ATTACKS.filter(a => !(kind === 'FIN' && a === 'index_out_of_range'))
      for (let i = 0; i < per; i++) {
        const gate = pool[rnd.int(pool.length)], a = atks[i % atks.length]
        const x = attack(rnd, hb, gate, a)
        await d.trial(async () => {
          d.setBlock(2)
          const r = await c.object(id, kind, x.idx, x.recs, x.paths)
          const evm = r.reveal.ok ? 'ACCEPT' : r.reveal.error
          const mirror = T.judgeObjection(pp, hb.statement, hb.C, kind, x.idx, x.recs, x.paths)
          total++; if (r.reveal.ok) accepted++; if (mirror !== evm) mm++; if (!r.commit.ok) commitFail++
          const key = kind + '/' + a; (res[key] ??= {}); res[key][evm] = (res[key][evm] ?? 0) + 1
          row({ n: n++, gate: T.gateName(gate), kind, attack: a, note: x.note, commit: r.commit.ok ? 'ok' : r.commit.error, evm, mirror, accepted: r.reveal.ok ? 1 : 0 })
        })
      }
    }
  })
  const tbl = csv(`e15c_${SET}_summary`, ['kind', 'attack', 'outcomes'])
  for (const [k, v] of Object.entries(res)) { const [kind, a] = k.split('/'); tbl({ kind, attack: a, outcomes: Object.entries(v).map(([e, k2]) => `${e}:${k2}`).join(' ') }) }
  say(`outcomes: ${JSON.stringify(res)}`)
  say(`e15c_attempts ${total}`)
  say(`e15c_per_kind ${per}`)
  say(`e15c_commit_failed ${commitFail}`)
  say(`e15c_mirror_mismatch ${mm}`)
  say(`e15c_T4_accepted ${accepted}`)

  // ---- attacks on commit-reveal, against a FALSE header (a correct reveal by the committer would be accepted)
  const fb = falseBody(hb, rnd, 'V'), fid = headerId(fb.statement, fb.C)
  say(`commit-reveal: false body ${fb.where}, verifyRef ${fb.ref}, false gates ${fb.falseGates.map(T.gateName).slice(0, 4).join(' ')}`)
  const crRow = csv(`e15c_${SET}_commit_reveal`, ['n', 'attack', 'gate', 'note', 'result', 'allowed', 'accepted', 'wrong_error'])
  const crRes = {}
  let crN = 0, crAcc = 0, crWrong = 0, ctlN = 0, ctlFail = 0
  const rec = (attackName, g, note, r, allowed) => {
    const out = r.ok ? 'ACCEPT' : r.error, acc = r.ok ? 1 : 0, wr = !r.ok && !allowed.includes(r.error) ? 1 : 0
    crAcc += acc; crWrong += wr
    const b = crRes[attackName] ??= {}; b[out] = (b[out] ?? 0) + 1
    crRow({ n: crN++, attack: attackName, gate: T.gateName(g), note, result: out, allowed: allowed.join('|'), accepted: acc, wrong_error: wr })
    if (acc || wr) say(`UNEXPECTED ${attackName} ${T.gateName(g)} ${note}: ${out}`)
  }
  const control = (name, r, want) => { ctlN++; const ok = want === 'ok' ? r.ok : (!r.ok && r.error === want); if (!ok) { ctlFail++; say(`CONTROL FAILED ${name}: want ${want} got ${r.ok ? 'ok' : r.error}`) } }
  const onFalse = fn => d.trial(async () => { d.setBlock(1); const p = await c.post(fb); if (!p.ok) throw new Error('post ' + p.error); return fn() })
  const pickGate = () => fb.falseGates[rnd.int(fb.falseGates.length)]
  const open = g => T.honestOpenings(pp, g, fb.recs, fb.tree)
  const cOf = (g, from, salt) => commitmentOf(fid, g.kind, idxOf(g), from, salt)
  const CR = []
  CR.push(['reveal_without_commitment', async () => { const g = pickGate(), o = open(g); await onFalse(async () => { d.setBlock(2 + rnd.int(50)); rec('reveal_without_commitment', g, '', await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, c.newSalt()), ['NoCommitment']) }) }])
  CR.push(['reveal_by_other_sender', async () => {
    const g = pickGate(), o = open(g), salt = c.newSalt(), who = rnd.pick([COPIER, OTHER, PROVER])
    await onFalse(async () => { d.setBlock(2); control('commit', await c.commit(fid, cOf(g, OBJECTOR, salt)), 'ok'); d.setBlock(3); rec('reveal_by_other_sender', g, 'same salt, other sender', await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, salt, who), ['NoCommitment']) })
  }])
  CR.push(['reveal_same_block', async () => {
    const g = pickGate(), o = open(g), salt = c.newSalt(), b = 2 + rnd.int(D0 - 2)
    await onFalse(async () => { d.setBlock(b); control('commit', await c.commit(fid, cOf(g, OBJECTOR, salt)), 'ok'); rec('reveal_same_block', g, `block ${b}`, await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, salt), ['RevealTooEarly']) })
  }])
  CR.push(['reveal_after_window', async () => {
    const g = pickGate(), o = open(g), salt = c.newSalt(), late = 1 + rnd.int(20)
    await onFalse(async () => { d.setBlock(2); control('commit', await c.commit(fid, cOf(g, OBJECTOR, salt)), 'ok'); d.setBlock(2 + REVEAL + late); rec('reveal_after_window', g, `commit + ${REVEAL + late}`, await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, salt), ['RevealClosed']) })
  }])
  CR.push(['wrong_salt', async () => {
    const g = pickGate(), o = open(g), salt = c.newSalt()
    await onFalse(async () => { d.setBlock(2); control('commit', await c.commit(fid, cOf(g, OBJECTOR, salt)), 'ok'); d.setBlock(3); const bad = flip(salt, rnd.int(32), rnd.nonZeroByte()); rec('wrong_salt', g, '', await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, bad), ['NoCommitment']) })
  }])
  CR.push(['commit_after_deadline', async () => {
    const g = pickGate(), salt = c.newSalt(), late = 1 + rnd.int(20)
    await onFalse(async () => { d.setBlock(D0 + late); rec('commit_after_deadline', g, `deadline + ${late}`, await c.commit(fid, cOf(g, OBJECTOR, salt)), ['WindowClosed']) })
  }])
  CR.push(['reveal_other_gate_than_committed', async () => {
    const g = pickGate(), o = open(g), salt = c.newSalt()
    const others = T.allGates(pp).filter(x => T.gateName(x) !== T.gateName(g)), g2 = others[rnd.int(others.length)]
    await onFalse(async () => { d.setBlock(2); control('commit', await c.commit(fid, cOf(g2, OBJECTOR, salt)), 'ok'); d.setBlock(3); rec('reveal_other_gate_than_committed', g, `committed ${T.gateName(g2)}`, await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, salt), ['NoCommitment']) })
  }])
  CR.push(['reveal_other_header', async () => {
    // a commitment for the false header, revealed against another (honest) header of the same prover
    const g = pickGate(), o = T.honestOpenings(pp, g, hb.recs, hb.tree), salt = c.newSalt()
    await onFalse(async () => { control('post honest', await c.post(hb), 'ok'); d.setBlock(2); control('commit', await c.commit(fid, cOf(g, OBJECTOR, salt)), 'ok'); d.setBlock(3); rec('reveal_other_header', g, '', await c.reveal(id, g.kind, idxOf(g), o.recs, o.paths, salt), ['NoCommitment']) })
  }])
  CR.push(['copier_commits_after_seeing_reveal', async () => {
    // the copier sees the honest reveal in the mempool of block b+1, commits in that block (ordered before the
    // reveal) and reveals the copied objection in block b+2: the header is already refuted
    const g = pickGate(), o = open(g), salt = c.newSalt(), salt2 = c.newSalt()
    await onFalse(async () => {
      d.setBlock(2); control('commit', await c.commit(fid, cOf(g, OBJECTOR, salt)), 'ok')
      d.setBlock(3); control('copier commit', await c.commit(fid, cOf(g, COPIER, salt2), COPIER), 'ok')
      control('honest reveal', await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, salt), 'ok')
      d.setBlock(4); rec('copier_commits_after_seeing_reveal', g, '', await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, salt2, COPIER), ['AlreadySettled'])
    })
  }])
  CR.push(['copier_front_runs_reveal', async () => {
    // the copier sends the honest reveal's calldata from its own address, ordered before it in the same block
    const g = pickGate(), o = open(g), salt = c.newSalt()
    await onFalse(async () => {
      d.setBlock(2); control('commit', await c.commit(fid, cOf(g, OBJECTOR, salt)), 'ok')
      d.setBlock(3); rec('copier_front_runs_reveal', g, '', await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, salt, COPIER), ['NoCommitment'])
      control('honest reveal after the copier', await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, salt), 'ok')
    })
  }])
  CR.push(['duplicate_commitment', async () => {
    const g = pickGate(), salt = c.newSalt(), who = rnd.pick([OBJECTOR, COPIER])
    await onFalse(async () => { d.setBlock(2); control('commit', await c.commit(fid, cOf(g, OBJECTOR, salt)), 'ok'); d.setBlock(2 + rnd.int(3)); rec('duplicate_commitment', g, 'same c', await c.commit(fid, cOf(g, OBJECTOR, salt), who), ['AlreadyCommitted']) })
  }])
  CR.push(['reveal_after_refutation', async () => {
    const g = pickGate(), o = open(g), s1 = c.newSalt(), s2 = c.newSalt()
    await onFalse(async () => {
      d.setBlock(2); control('commit 1', await c.commit(fid, cOf(g, OBJECTOR, s1)), 'ok'); control('commit 2', await c.commit(fid, cOf(g, OTHER, s2), OTHER), 'ok')
      d.setBlock(3); control('reveal 1', await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, s1), 'ok')
      rec('reveal_after_refutation', g, 'second independent committer', await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, s2, OTHER), ['AlreadySettled'])
    })
  }])
  CR.push(['commit_unknown_header', async () => { const g = pickGate(); await onFalse(async () => { d.setBlock(2); rec('commit_unknown_header', g, '', await c.commit(rnd.word(), rnd.word()), ['UnknownHeader']) }) }])
  CR.push(['commit_settled_header', async () => {
    // an honest header settled after deadline + revealWindow; a commitment then is too late
    const g = pickGate()
    await d.trial(async () => { d.setBlock(1); control('post honest', await c.post(hb), 'ok'); d.setBlock(D0 + REVEAL + 1); control('settle', await c.settle(id), 'ok'); rec('commit_settled_header', g, '', await c.commit(id, rnd.word()), ['AlreadySettled']) })
  }])
  CR.push(['reveal_of_true_gate_on_false_header', async () => {
    // a valid commitment to a gate that is TRUE on the false body: GateHolds
    const fset = new Set(fb.falseGates.map(T.gateName)), tg = T.allGates(pp).filter(x => !fset.has(T.gateName(x)))
    const g = tg[rnd.int(tg.length)], o = open(g), salt = c.newSalt()
    await onFalse(async () => { d.setBlock(2); control('commit', await c.commit(fid, cOf(g, OBJECTOR, salt)), 'ok'); d.setBlock(3); rec('reveal_of_true_gate_on_false_header', g, '', await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, salt), ['GateHolds']) })
  }])
  const crPer = PILOT ? 4 : 24
  for (const [, fn] of CR) for (let i = 0; i < crPer; i++) await fn()
  // controls: the last allowed blocks work
  for (let i = 0; i < crPer; i++) {
    const g = pickGate(), o = open(g), salt = c.newSalt()
    await onFalse(async () => {
      d.setBlock(D0); control('commit at the deadline', await c.commit(fid, cOf(g, OBJECTOR, salt)), 'ok')
      d.setBlock(D0 + REVEAL); control('settle at deadline + revealWindow', await c.settle(fid), 'WindowOpen')
      const o0 = await d.credit(OBJECTOR)
      control('reveal at commit + revealWindow', await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, salt), 'ok')
      ctlN++; if ((await d.credit(OBJECTOR)) - o0 !== HALF) { ctlFail++; say('CONTROL FAILED bounty') }
    })
  }
  const crt = csv(`e15c_${SET}_commit_reveal_summary`, ['attack', 'attempts', 'outcomes'])
  for (const [a, v] of Object.entries(crRes)) crt({ attack: a, attempts: Object.values(v).reduce((x, y) => x + y, 0), outcomes: Object.entries(v).map(([e, k]) => `${e}:${k}`).join(' ') })
  say(`commit-reveal outcomes: ${JSON.stringify(crRes)}`)
  say(`e15c_cr_kinds ${CR.length}`)
  say(`e15c_cr_attempts ${crN}`)
  say(`e15c_cr_accepted ${crAcc}`)
  say(`e15c_cr_wrong_error ${crWrong}`)
  say(`e15c_cr_controls ${ctlN}`)
  say(`e15c_cr_controls_failed ${ctlFail}`)
}

// ====================================================================================================== E15d
async function e15d () {
  const per = PILOT ? 4 : 24
  const rnd = prng(`veto2/e15d/${SEED}/${SET}`)
  const d = await deploy(pp, opts), c = client(d)
  const hb = honest('d')
  const id = headerId(hb.statement, hb.C)
  const row = csv(`e15d_${SET}`, ['n', 'attack', 'j', 'note', 'result', 'allowed', 'accepted', 'wrong_error', 'state_changed'])
  const res = {}
  let n = 0, accepted = 0, wrong = 0, changed = 0
  const lens = T.recordLengths(pp)
  // a fingerprint of the game state of header `id` for the records js (to show a reverted batch changed nothing)
  const rec = (attackName, j, note, r, allowed, stateChanged = 0) => {
    const out = r.ok ? 'ACCEPT' : r.error
    const acc = r.ok ? 1 : 0, wr = !r.ok && !allowed.includes(r.error) ? 1 : 0
    accepted += acc; wrong += wr; changed += stateChanged
    const b = res[attackName] ??= {}; b[out] = (b[out] ?? 0) + 1
    row({ n: n++, attack: attackName, j, note, result: out, allowed: allowed.join('|'), accepted: acc, wrong_error: wr, state_changed: stateChanged })
    if (acc || wr || stateChanged) say(`UNEXPECTED ${attackName} j=${j} ${note}: ${out} (allowed ${allowed.join('|')}) changed=${stateChanged}`)
  }
  const fresh = async fn => d.trial(async () => {
    d.setBlock(1)
    const p = await c.post(hb); if (!p.ok) throw new Error('post failed ' + p.error)
    return fn()
  })
  const pathOf = j => merklePath(hb.tree, j)
  const withDemand = (j, fn) => fresh(async () => {
    d.setBlock(2)
    const r = await c.demand(id, [j]); if (!r.ok) throw new Error('demand failed ' + r.error)
    d.setBlock(3)
    return fn()
  })
  const sup1 = (j, record, path, from) => c.supply(id, [j], [record], [path], from)
  const randJ = () => rnd.int(pp.m)
  const distinct = (k, avoid = []) => { const s = new Set(avoid); const out = []; while (out.length < k) { const j = randJ(); if (!s.has(j)) { s.add(j); out.push(j) } } return out }
  const ATT = []
  // ---- the 32 E14b kinds, adapted to batches of one element
  ATT.push(['supply_byte_changed', async () => { const j = randJ(), at = rnd.int(lens[j]); await withDemand(j, async () => rec('supply_byte_changed', j, `byte ${at}`, await sup1(j, flip(hb.recs[j], at, rnd.nonZeroByte()), pathOf(j)), ['BadOpening'])) }])
  ATT.push(['supply_wrong_length', async () => {
    const j = randJ(), v = rnd.pick(['+1', '-1', '+32', '-32'])
    const r0 = hb.recs[j], rr = v[0] === '+' ? concat(r0, new Uint8Array(Number(v.slice(1))).map(() => rnd.byte())) : r0.slice(0, r0.length - Number(v.slice(1)))
    await withDemand(j, async () => rec('supply_wrong_length', j, v, await sup1(j, rr, pathOf(j)), ['WrongRecordLength']))
  }])
  ATT.push(['supply_path_short', async () => { const j = randJ(); await withDemand(j, async () => rec('supply_path_short', j, '', await sup1(j, hb.recs[j], pathOf(j).slice(0, -1)), ['WrongPathLength'])) }])
  ATT.push(['supply_path_long', async () => { const j = randJ(); await withDemand(j, async () => rec('supply_path_long', j, '', await sup1(j, hb.recs[j], pathOf(j).concat([rnd.word()])), ['WrongPathLength'])) }])
  ATT.push(['supply_node_as_record', async () => {
    const j = randJ(), lvl = 1 + rnd.int(pp.h - 1), node = j >> lvl, len = lens[j]
    const r = len === 32 ? hb.tree[lvl][node] : concat(hb.tree[lvl - 1][2 * node], hb.tree[lvl - 1][2 * node + 1])
    const up = []; let i = node; for (let dd = lvl; dd < hb.tree.length - 1; dd++) { up.push(hb.tree[dd][i ^ 1]); i >>= 1 }
    const pad = []; while (pad.length + up.length < pp.h) pad.push(len === 32 ? hb.tree[lvl - 1][(node << 1) ^ 1] : rnd.word())
    await withDemand(j, async () => rec('supply_node_as_record', j, `level ${lvl} node ${node}`, await sup1(j, r, pad.concat(up)), len === 64 || len === 32 ? ['BadOpening'] : ['WrongRecordLength']))
  }])
  ATT.push(['supply_other_record', async () => {
    const j = randJ(), same = []; for (let x = 0; x < pp.m; x++) if (x !== j && lens[x] === lens[j]) same.push(x)
    const x = same.length ? rnd.pick(same) : (j + 1) % pp.m
    await withDemand(j, async () => rec('supply_other_record', j, `record ${x}`, await sup1(j, hb.recs[x], pathOf(x)), lens[x] === lens[j] ? ['BadOpening'] : ['WrongRecordLength']))
  }])
  ATT.push(['supply_after_response_deadline', async () => { const j = randJ(), late = rnd.int(5); await withDemand(j, async () => { d.setBlock(2 + RW + 1 + late); rec('supply_after_response_deadline', j, `block +${1 + late}`, await sup1(j, hb.recs[j], pathOf(j)), ['ResponseClosed']) }) }])
  ATT.push(['supply_without_demand', async () => { const j = randJ(); await fresh(async () => { d.setBlock(3); rec('supply_without_demand', j, '', await sup1(j, hb.recs[j], pathOf(j)), ['NoOpenDemand']) }) }])
  ATT.push(['supply_other_index_demanded', async () => { const j = randJ(), x = (j + 1 + rnd.int(pp.m - 1)) % pp.m; await withDemand(j, async () => rec('supply_other_index_demanded', x, `demand open for ${j}`, await sup1(x, hb.recs[x], pathOf(x)), ['NoOpenDemand'])) }])
  ATT.push(['supply_twice', async () => { const j = randJ(); await withDemand(j, async () => { const s = await sup1(j, hb.recs[j], pathOf(j)); if (!s.ok) throw new Error('supply failed'); d.advance(1); rec('supply_twice', j, '', await sup1(j, hb.recs[j], pathOf(j)), ['NothingSupplied']) }) }])
  ATT.push(['supply_out_of_range', async () => { const j = rnd.pick([pp.m, pp.m + 1, 2 ** pp.h]); await fresh(async () => { d.setBlock(3); rec('supply_out_of_range', j, '', await sup1(j, hb.recs[0], pathOf(0)), ['NoOpenDemand']) }) }])
  ATT.push(['supply_unknown_header', async () => { const j = randJ(); await fresh(async () => { rec('supply_unknown_header', j, '', await c.supply(rnd.word(), [j], [hb.recs[j]], [pathOf(j)]), ['UnknownHeader']) }) }])
  ATT.push(['forfeit_before_response_deadline', async () => { const j = randJ(), at = 2 + rnd.int(RW + 1); await withDemand(j, async () => { d.setBlock(at); rec('forfeit_before_response_deadline', j, `block ${at}`, await c.forfeit(id, j), ['ResponseOpen']) }) }])
  ATT.push(['forfeit_without_demand', async () => { const j = randJ(); await fresh(async () => { d.setBlock(200); rec('forfeit_without_demand', j, '', await c.forfeit(id, j), ['NoOpenDemand']) }) }])
  ATT.push(['forfeit_after_supply', async () => { const j = randJ(); await withDemand(j, async () => { const s = await sup1(j, hb.recs[j], pathOf(j)); if (!s.ok) throw new Error('supply failed'); d.setBlock(2 + RW + 1); rec('forfeit_after_supply', j, '', await c.forfeit(id, j), ['NoOpenDemand']) }) }])
  ATT.push(['forfeit_twice', async () => { const j = randJ(); await withDemand(j, async () => { d.setBlock(2 + RW + 1); const f = await c.forfeit(id, j); if (!f.ok) throw new Error('forfeit failed'); rec('forfeit_twice', j, '', await c.forfeit(id, j), ['NoOpenDemand']) }) }])
  ATT.push(['forfeit_unknown_header', async () => { const j = randJ(); await fresh(async () => rec('forfeit_unknown_header', j, '', await c.forfeit(rnd.word(), j), ['UnknownHeader'])) }])
  ATT.push(['demand_wrong_bond', async () => { const j = randJ(), v = rnd.pick([0n, DBOND - 1n, DBOND + 1n, BOND, 2n * DBOND]); await fresh(async () => { d.setBlock(2); rec('demand_wrong_bond', j, `value ${v}`, await c.demand(id, [j], { value: v }), ['BadBond']) }) }])
  ATT.push(['demand_out_of_range', async () => { const j = rnd.pick([BigInt(pp.m), BigInt(pp.m) + 1n, BigInt(2 ** pp.h), 1n << 64n, (1n << 256n) - 1n]); await fresh(async () => { d.setBlock(2); rec('demand_out_of_range', String(j), '', await c.demand(id, [j]), ['IndexOutOfRange']) }) }])
  ATT.push(['demand_after_window', async () => { const j = randJ(), late = rnd.int(10); await fresh(async () => { d.setBlock(D0 + 1 + late); rec('demand_after_window', j, `block +${1 + late}`, await c.demand(id, [j]), ['WindowClosed']) }) }])
  ATT.push(['demand_settled_header', async () => { const j = randJ(); await fresh(async () => { d.setBlock(D0 + REVEAL + 1); const s = await c.settle(id); if (!s.ok) throw new Error('settle failed ' + s.error); rec('demand_settled_header', j, '', await c.demand(id, [j]), ['AlreadySettled']) }) }])
  ATT.push(['demand_refuted_header', async () => { const j = randJ(), x = (j + 1) % pp.m; await withDemand(x, async () => { d.setBlock(2 + RW + 1); const f = await c.forfeit(id, x); if (!f.ok) throw new Error('forfeit failed'); rec('demand_refuted_header', j, '', await c.demand(id, [j]), ['AlreadySettled']) }) }])
  ATT.push(['demand_duplicate', async () => { const j = randJ(); await withDemand(j, async () => rec('demand_duplicate', j, '', await c.demand(id, [j], { from: rnd.int(2) ? OBJECTOR : OTHER }), ['AlreadyDemanded'])) }])
  ATT.push(['demand_after_supply', async () => { const j = randJ(); await withDemand(j, async () => { const s = await sup1(j, hb.recs[j], pathOf(j)); if (!s.ok) throw new Error('supply failed'); d.advance(1); rec('demand_after_supply', j, '', await c.demand(id, [j]), ['AlreadySupplied']) }) }])
  ATT.push(['demand_unknown_header', async () => { const j = randJ(); await fresh(async () => rec('demand_unknown_header', j, '', await c.demand(rnd.word(), [j]), ['UnknownHeader'])) }])
  ATT.push(['reclaim_open_header', async () => { const j = randJ(); await withDemand(j, async () => { const s = await sup1(j, hb.recs[j], pathOf(j)); if (!s.ok) throw new Error('supply failed'); rec('reclaim_open_header', j, '', await c.reclaim(id, [j]), ['NotRefuted']) }) }])
  const refutedWithSupplied = (j, x, fn) => withDemand(j, async () => {
    const s = await sup1(j, hb.recs[j], pathOf(j)); if (!s.ok) throw new Error('supply failed')
    d.setBlock(4); const r = await c.demand(id, [x]); if (!r.ok) throw new Error('demand failed ' + r.error)
    d.setBlock(4 + RW + 1); const f = await c.forfeit(id, x); if (!f.ok) throw new Error('forfeit failed ' + f.error)
    return fn()
  })
  ATT.push(['reclaim_not_demander', async () => { const j = randJ(), x = (j + 1) % pp.m; await refutedWithSupplied(j, x, async () => rec('reclaim_not_demander', j, '', await c.reclaim(id, [j], OTHER), ['NothingToReclaim'])) }])
  ATT.push(['reclaim_twice', async () => { const j = randJ(), x = (j + 1) % pp.m; await refutedWithSupplied(j, x, async () => { const r = await c.reclaim(id, [j]); if (!r.ok) throw new Error('reclaim failed ' + r.error); rec('reclaim_twice', j, '', await c.reclaim(id, [j]), ['NothingToReclaim']) }) }])
  ATT.push(['reclaim_duplicate_index', async () => { const j = randJ(), x = (j + 1) % pp.m; await refutedWithSupplied(j, x, async () => rec('reclaim_duplicate_index', j, '', await c.reclaim(id, [j, j]), ['NothingToReclaim'])) }])
  ATT.push(['reclaim_forfeited_or_unsupplied', async () => { const j = randJ(), x = (j + 1) % pp.m, y = rnd.int(2) ? x : (j + 2) % pp.m; await refutedWithSupplied(j, x, async () => rec('reclaim_forfeited_or_unsupplied', y, y === x ? 'forfeited demand' : 'never demanded', await c.reclaim(id, [y]), ['NothingToReclaim'])) }])
  ATT.push(['reclaim_empty', async () => { const j = randJ(), x = (j + 1) % pp.m; await refutedWithSupplied(j, x, async () => rec('reclaim_empty', j, '', await c.reclaim(id, []), ['NothingToReclaim'])) }])
  ATT.push(['settle_with_open_demand', async () => { const j = randJ(), at = D0 + REVEAL + 1 + rnd.int(RW); await fresh(async () => { d.setBlock(D0); const r = await c.demand(id, [j]); if (!r.ok) throw new Error('demand failed'); d.setBlock(at); rec('settle_with_open_demand', j, `block ${at}`, await c.settle(id), ['DemandsOpen']) }) }])
  // ---- new kinds
  ATT.push(['demand_after_original_deadline_extended', async () => {
    // a supply extended the objection deadline; a demand between the original and the extended deadline is refused
    const j = randJ(), x = (j + 1) % pp.m, at = D0 + 1 + rnd.int(WINDOW)
    await fresh(async () => {
      d.setBlock(D0); const r = await c.demand(id, [x]); if (!r.ok) throw new Error('demand failed')
      d.setBlock(D0 + 1); const s = await sup1(x, hb.recs[x], pathOf(x)); if (!s.ok) throw new Error('supply failed ' + s.error)
      d.setBlock(at); rec('demand_after_original_deadline_extended', j, `block ${at}, extended deadline ${D0 + 1 + WINDOW}`, await c.demand(id, [j]), ['WindowClosed'])
    })
  }])
  ATT.push(['demand_batch_wrong_value', async () => {
    const k = 2 + rnd.int(63), js = distinct(k), v = rnd.pick([BigInt(k - 1) * DBOND, BigInt(k + 1) * DBOND, BigInt(k) * DBOND - 1n, BigInt(k) * DBOND + 1n, DBOND, 0n])
    await fresh(async () => { d.setBlock(2); rec('demand_batch_wrong_value', js.length, `value ${v} for ${k}`, await c.demand(id, js, { value: v }), ['BadBond']) })
  }])
  ATT.push(['demand_batch_duplicate_j', async () => {
    const k = 2 + rnd.int(31), js = distinct(k), dup = js[rnd.int(k)]; js.splice(rnd.int(k + 1), 0, dup)
    await fresh(async () => {
      d.setBlock(2); const r = await c.demand(id, js)
      // nothing of the batch may remain: every j must still be demandable
      const after = await c.demand(id, [...new Set(js)])
      rec('demand_batch_duplicate_j', dup, `batch of ${js.length} with ${dup} twice`, r, ['AlreadyDemanded'], after.ok ? 0 : 1)
    })
  }])
  ATT.push(['demand_batch_one_out_of_range', async () => {
    const k = 2 + rnd.int(31), js = distinct(k); js[rnd.int(k)] = pp.m + rnd.int(1000)
    await fresh(async () => {
      d.setBlock(2); const r = await c.demand(id, js)
      const ok = js.filter(j => j < pp.m), after = await c.demand(id, ok)
      rec('demand_batch_one_out_of_range', js.length, '', r, ['IndexOutOfRange'], after.ok ? 0 : 1)
    })
  }])
  ATT.push(['demand_empty_batch', async () => { await fresh(async () => { d.setBlock(2); rec('demand_empty_batch', 0, '', await c.demand(id, [], { value: rnd.pick([0n, DBOND]) }), ['EmptyBatch', 'BadBond']) }) }])
  ATT.push(['supply_batch_one_bad_element', async () => {
    // decision: the whole batch reverts; afterwards every good element is still open and can be supplied
    const k = 2 + rnd.int(63), js = distinct(k), bad = rnd.int(k), how = rnd.pick(['byte', 'path', 'other'])
    await fresh(async () => {
      d.setBlock(2); const r0 = await c.demand(id, js); if (!r0.ok) throw new Error('demand ' + r0.error)
      d.setBlock(3)
      const [, recs, paths] = supplyArgs(hb, js)
      if (how === 'byte') recs[bad] = flip(recs[bad], rnd.int(recs[bad].length), rnd.nonZeroByte())
      else if (how === 'path') { const at = rnd.int(pp.h); paths[bad] = paths[bad].map((w, i) => i === at ? flip(w, 0, 1) : w) }
      else { const x = (js[bad] + 1) % pp.m; recs[bad] = hb.recs[x]; paths[bad] = pathOf(x) }
      const r = await c.supply(id, js, recs, paths)
      const good = js.filter((_, i) => i !== bad), after = await c.supply(id, ...supplyArgs(hb, good))
      rec('supply_batch_one_bad_element', js[bad], `batch of ${k}, element ${bad} ${how}`, r, ['BadOpening', 'WrongRecordLength'], after.ok && after.logs.length === good.length ? 0 : 1)
    })
  }])
  ATT.push(['supply_batch_length_mismatch', async () => {
    const k = 2 + rnd.int(15), js = distinct(k)
    await fresh(async () => {
      d.setBlock(2); await c.demand(id, js); d.setBlock(3)
      const [, recs, paths] = supplyArgs(hb, js)
      const r = rnd.int(2) ? await c.supply(id, js, recs.slice(0, -1), paths) : await c.supply(id, js, recs, paths.slice(0, -1))
      rec('supply_batch_length_mismatch', k, '', r, ['BatchLengthMismatch'])
    })
  }])
  ATT.push(['supply_batch_all_already_supplied', async () => {
    const k = 1 + rnd.int(16), js = distinct(k)
    await fresh(async () => { d.setBlock(2); await c.demand(id, js); d.setBlock(3); const s = await c.supply(id, ...supplyArgs(hb, js)); if (!s.ok) throw new Error('supply ' + s.error); rec('supply_batch_all_already_supplied', k, '', await c.supply(id, ...supplyArgs(hb, js), OTHER), ['NothingSupplied']) })
  }])
  ATT.push(['supply_batch_with_undemanded_element', async () => {
    const k = 2 + rnd.int(15), js = distinct(k), x = distinct(1, js)[0]
    await fresh(async () => { d.setBlock(2); await c.demand(id, js); d.setBlock(3); const all = js.concat([x]); rec('supply_batch_with_undemanded_element', x, `batch of ${all.length}`, await c.supply(id, ...supplyArgs(hb, all)), ['NoOpenDemand']) })
  }])
  ATT.push(['supply_empty_batch', async () => { await fresh(async () => { d.setBlock(3); rec('supply_empty_batch', 0, '', await c.supply(id, [], [], []), ['EmptyBatch']) }) }])
  ATT.push(['commit_by_demander_after_deadline', async () => {
    // a griefer cannot extend anything by committing late
    await fresh(async () => { d.setBlock(D0 + 1 + rnd.int(20)); rec('commit_by_demander_after_deadline', 0, '', await c.commit(id, rnd.word(), GRIEFER), ['WindowClosed']) })
  }])
  ATT.push(['withdraw_without_credit', async () => { await fresh(async () => rec('withdraw_without_credit', 0, '', await c.withdraw(rnd.pick([OBJECTOR, OTHER, GRIEFER, COPIER])), ['NothingToWithdraw'])) }])
  for (const [, fn] of ATT) for (let i = 0; i < per; i++) await fn()

  // ---- liveness checks (must succeed) with a demander contract that reverts on receive, and front-run supplies
  const chk = csv(`e15d_${SET}_liveness`, ['contract', 'scenario', 'check', 'ok', 'detail'])
  let lchecks = 0, lfailed = 0, ctlD2 = 0
  const check = (ct, sc, name, ok, detail = '') => { lchecks++; if (!ok) { lfailed++; say(`LIVENESS FAILED ${sc}: ${name} ${detail}`) } chk({ contract: ct, scenario: sc, check: name, ok: ok ? 1 : 0, detail }) }
  const expect = (sc, name, r, want) => check('VetoV3', sc, name, want === 'ok' ? r.ok : (!r.ok && r.error === want), `want ${want} got ${r.ok ? 'ok' : r.error}`)
  const lper = PILOT ? 2 : 8
  for (let i = 0; i < lper; i++) {
    const j = randJ(), x = (j + 1) % pp.m
    await d.trial(async () => {
      // R1: a reverting demander's unanswered demand is forfeited by a third party; the header is refuted
      d.setBlock(1); expect('R1', 'post', await c.post(hb), 'ok')
      d.setBlock(2); expect('R1', 'demand by a reverting contract', await c.demand(id, [j], { from: REVERTER }), 'ok')
      expect('R1', 'demand by an EOA', await c.demand(id, [x], { from: OBJECTOR }), 'ok')
      d.setBlock(3); expect('R1', 'supply of the EOA demand', await sup1(x, hb.recs[x], pathOf(x)), 'ok')
      d.setBlock(2 + RW + 1); expect('R1', 'forfeit of the reverting demander (by a third party)', await c.forfeit(id, j, OTHER), 'ok')
      check('VetoV3', 'R1', 'reverting demander credited bond/2 + demandBond', (await d.credit(REVERTER)) === HALF + DBOND)
      expect('R1', 'withdraw by the reverting contract', await c.withdraw(REVERTER), 'TransferFailed')
      check('VetoV3', 'R1', 'its credit is kept after the failed withdraw', (await d.credit(REVERTER)) === HALF + DBOND)
      expect('R1', 'the EOA demander reclaims its escrow', await c.reclaim(id, [x]), 'ok')
      expect('R1', 'the EOA demander withdraws', await c.withdraw(OBJECTOR), 'ok')
      check('VetoV3', 'R1', 'balance = credits + burned', (await d.balance(d.contract)) === (await creditsSum(d)) + (await d.burned()))
    })
    await d.trial(async () => {
      // R2: a reverting demander whose demand is answered: settle works, the prover withdraws
      d.setBlock(1); expect('R2', 'post', await c.post(hb), 'ok')
      d.setBlock(2); expect('R2', 'demand by a reverting contract', await c.demand(id, [j], { from: REVERTER }), 'ok')
      d.setBlock(3); expect('R2', 'supply', await sup1(j, hb.recs[j], pathOf(j)), 'ok')
      d.setBlock(3 + WINDOW + REVEAL + 1); expect('R2', 'settle', await c.settle(id), 'ok')
      expect('R2', 'prover withdraws', await c.withdraw(PROVER), 'ok')
      check('VetoV3', 'R2', 'contract balance 0', (await d.balance(d.contract)) === 0n)
    })
    await d.trial(async () => {
      // R3: a reverting OBJECTOR (committer) wins a refutation: the header is refuted, only its withdraw fails
      const fb = falseBody(hb, prng(`veto2/e15d/R3/${SEED}/${SET}/${i}`), 'B'), fid = headerId(fb.statement, fb.C), g = fb.falseGates[0], o = T.honestOpenings(pp, g, fb.recs, fb.tree)
      d.setBlock(1); expect('R3', 'post false', await c.post(fb), 'ok')
      d.setBlock(2); const r = await c.object(fid, g.kind, idxOf(g), o.recs, o.paths, REVERTER)
      expect('R3', 'reverting committer reveals', r.reveal, 'ok')
      expect('R3', 'withdraw by it', await c.withdraw(REVERTER), 'TransferFailed')
      check('VetoV3', 'R3', 'burned = bond - bond/2', (await d.burned()) === BURN)
    })
    await d.trial(async () => {
      // R4: a front-runner supplies one element of the prover's batch first: the batch still succeeds (skip)
      const js = distinct(2 + rnd.int(63)), y = js[rnd.int(js.length)]
      d.setBlock(1); expect('R4', 'post', await c.post(hb), 'ok')
      d.setBlock(2); expect('R4', 'batch demand', await c.demand(id, js, { from: GRIEFER }), 'ok')
      d.setBlock(3); expect('R4', 'front-runner supplies one element', await sup1(y, hb.recs[y], pathOf(y), OTHER), 'ok')
      const s = await c.supply(id, ...supplyArgs(hb, js))
      expect('R4', 'prover batch after the front-run', s, 'ok')
      check('VetoV3', 'R4', 'only the new records are logged', s.logs.length === js.length - 1, `${s.logs.length}`)
    })
  }
  // control on VetoV2DA (D2): a reverting demander blocks forfeit and therefore settle
  {
    const dv = await deploy(pp, { ...opts, contract: 'VetoV2DA' })
    await dv.trial(async () => {
      const j = randJ()
      dv.setBlock(1); const p = await dv.tx(postCalldata(hb.statement, hb.C), { from: PROVER, value: BOND })
      dv.setBlock(2); const dm = await dv.tx(v2.demand(id, j), { from: REVERTER, value: DBOND })
      dv.setBlock(2 + RW + 1); const f = await dv.tx(v2.forfeit(id, j), { from: OTHER })
      const st = []
      for (const b of [D0 + 1, D0 + RW + 1, 10000, 1000000]) { dv.setBlock(b); const s = await dv.tx(settleCalldata(id), { from: PROVER }); st.push(`${b}:${s.ok ? 'ok' : s.error}`) }
      const late = await dv.tx(v2.supply(id, j, hb.recs[j], pathOf(j)), { from: PROVER })
      const blocked = p.ok && dm.ok && !f.ok && f.error === 'TransferFailed' && st.every(x => x.endsWith('DemandsOpen')) && !late.ok
      ctlD2 = blocked ? 1 : 0
      chk({ contract: 'VetoV2DA', scenario: 'D2', check: 'reverting demander blocks forfeit and settle forever', ok: blocked ? 1 : 0, detail: `post ${p.ok} demand ${dm.ok} forfeit ${f.ok ? 'ok' : f.error} settle ${st.join(' ')} late supply ${late.ok ? 'ok' : late.error}` })
      say(`D2 control on VetoV2DA: forfeit ${f.ok ? 'ok' : f.error}; settle ${st.join(' ')}; late supply ${late.ok ? 'ok' : late.error}; D2 holds on the old contract: ${blocked ? 1 : 0}`)
    })
  }
  const tbl = csv(`e15d_${SET}_summary`, ['attack', 'attempts', 'outcomes'])
  for (const [a, v] of Object.entries(res)) tbl({ attack: a, attempts: Object.values(v).reduce((x, y) => x + y, 0), outcomes: Object.entries(v).map(([e, k]) => `${e}:${k}`).join(' ') })
  say(`outcomes: ${JSON.stringify(res)}`)
  say(`e15d_attack_kinds ${ATT.length}`)
  say(`e15d_attempts ${n}`)
  say(`e15d_wrong_error ${wrong}`)
  say(`e15d_state_changed ${changed}`)
  say(`e15d_accepted ${accepted}`)
  say(`e15d_liveness_checks ${lchecks}`)
  say(`e15d_liveness_failed ${lfailed}`)
  say(`e15d_v2da_d2_reproduced ${ctlD2}`)
}

// ====================================================================================================== E15e
async function e15e () {
  const d = await deploy(pp, opts), c = client(d)
  const dv = await deploy(pp, { ...opts, contract: 'VetoV2DA' })
  const hb = honest('e')
  const rnd = prng(`veto2/e15e/${SEED}/${SET}`)
  const fb = falseBody(hb, rnd, 'V'), fid = headerId(fb.statement, fb.C), g = fb.falseGates[0], o = T.honestOpenings(pp, g, fb.recs, fb.tree)
  const id = headerId(hb.statement, hb.C)
  say(`false body ${fb.where}, verifyRef ${fb.ref}, first false gate ${T.gateName(g)}`)
  const row = csv(`e15e_${SET}`, ['contract', 'scenario', 'quantity', 'value', 'unit'])
  const put = (contract, scenario, quantity, value, unit = '') => { row({ contract, scenario, quantity, value: String(value), unit }); say(`${contract} ${scenario} ${quantity} = ${value} ${unit}`) }
  let violations = 0
  const inv = (name, ok, detail = '') => { put('VetoV3', 'invariant', name, ok ? 'holds' : 'VIOLATED ' + detail); if (!ok) violations++ }
  const gsum = (txs, k) => txs.reduce((x, r) => x + r[k], 0)
  const putGas = (contract, scenario, who, txs) => {
    put(contract, scenario, `${who}_txs`, txs.length)
    for (const k of ['exec', 'tx_cancun', 'tx_prague', 'tx_7976']) put(contract, scenario, `${who}_${k}`, gsum(txs, k), 'gas')
    put(contract, scenario, `${who}_failed_txs`, txs.filter(t => !t.ok).length)
  }

  // (i) copier vs honest committer
  await d.trial(async () => {
    d.setBlock(1); const p = await c.post(fb)
    const h0 = await d.balance(OBJECTOR), k0 = await d.balance(COPIER)
    const salt = c.newSalt()
    d.setBlock(2); const cm = await c.commit(fid, commitmentOf(fid, g.kind, idxOf(g), OBJECTOR, salt))
    d.setBlock(3)
    const front = await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, salt, COPIER)          // copier front-runs with the same calldata
    const kc = await c.commit(fid, commitmentOf(fid, g.kind, idxOf(g), COPIER, salt), COPIER) // copier commits in the same block
    const hr = await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, salt)                  // the honest reveal is mined
    d.setBlock(4); const kr = await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, salt, COPIER)
    const wh = await c.withdraw(OBJECTOR), wk = await c.withdraw(COPIER)
    put('VetoV3', 'i_copier', 'post/commit/copier_front_run/copier_commit/honest_reveal/copier_reveal', [p, cm, front, kc, hr, kr].map(r => r.ok ? 'ok' : r.error).join('/'))
    put('VetoV3', 'i_copier', 'honest_net_wei', (await d.balance(OBJECTOR)) - h0, 'wei')
    put('VetoV3', 'i_copier', 'copier_net_wei', (await d.balance(COPIER)) - k0, 'wei')
    put('VetoV3', 'i_copier', 'burned_wei', await d.burned(), 'wei')
    put('VetoV3', 'i_copier', 'withdraw honest/copier', `${wh.ok ? 'ok' : wh.error}/${wk.ok ? 'ok' : wk.error}`)
    inv('honest committer paid bond/2', (await d.balance(OBJECTOR)) - h0 === HALF)
    inv('copier not paid', (await d.balance(COPIER)) - k0 === 0n && !front.ok && !kr.ok)
    putGas('VetoV3', 'i_copier', 'honest', [cm, hr])
  })
  await dv.trial(async () => {
    // the same race on VetoV2DA (D1 control): the copier's copy of the objection, ordered first, is paid
    dv.setBlock(1); await dv.tx(postCalldata(fb.statement, fb.C), { from: PROVER, value: BOND })
    const h0 = await dv.balance(OBJECTOR), k0 = await dv.balance(COPIER)
    const cd = T.objection(pp, fid, g, fb.recs, fb.tree)
    dv.setBlock(2); const kr = await dv.tx(cd, { from: COPIER }); const hr = await dv.tx(cd, { from: OBJECTOR })
    put('VetoV2DA', 'i_copier', 'copier_first/honest_second', `${kr.ok ? 'ok' : kr.error}/${hr.ok ? 'ok' : hr.error}`)
    put('VetoV2DA', 'i_copier', 'honest_net_wei', (await dv.balance(OBJECTOR)) - h0, 'wei')
    put('VetoV2DA', 'i_copier', 'copier_net_wei', (await dv.balance(COPIER)) - k0, 'wei')
  })

  // (ii) self-refutation: by gate (prover's own address and a sybil) and by forfeit (sybil demands, prover never answers)
  for (const [how, who] of [['gate_self', PROVER], ['gate_sybil', OTHER], ['forfeit_sybil', OTHER]]) {
    await d.trial(async () => {
      const a0 = await d.balance(PROVER), b0 = await d.balance(OTHER)
      d.setBlock(1); const p = await c.post(fb)
      let r
      if (how.startsWith('gate')) { d.setBlock(2); r = (await c.object(fid, g.kind, idxOf(g), o.recs, o.paths, who)).reveal }
      else { d.setBlock(2); const dm = await c.demand(fid, [0], { from: who }); d.setBlock(2 + RW + 1); r = await c.forfeit(fid, 0, who); if (!dm.ok) r = dm }
      await c.withdraw(PROVER); await c.withdraw(OTHER)
      const net = (await d.balance(PROVER)) - a0 + (await d.balance(OTHER)) - b0
      put('VetoV3', 'ii_self_refutation_' + how, 'post/refutation', `${p.ok ? 'ok' : p.error}/${r.ok ? 'ok' : r.error}`)
      put('VetoV3', 'ii_self_refutation_' + how, 'prover_plus_sybil_net_wei', net, 'wei')
      inv(`self-refutation (${how}) loses bond - bond/2`, r.ok && net === -BURN, `${net}`)
    })
  }
  await dv.trial(async () => {
    const a0 = await dv.balance(PROVER)
    dv.setBlock(1); await dv.tx(postCalldata(fb.statement, fb.C), { from: PROVER, value: BOND })
    dv.setBlock(2); const r = await dv.tx(T.objection(pp, fid, g, fb.recs, fb.tree), { from: PROVER })
    put('VetoV2DA', 'ii_self_refutation_gate_self', 'refutation', r.ok ? 'ok' : r.error)
    put('VetoV2DA', 'ii_self_refutation_gate_self', 'prover_net_wei', (await dv.balance(PROVER)) - a0, 'wei')
  })

  // (iii) blind objector vs a prover that answers every demand; batch sizes 1, 16, 64
  for (const B of PILOT ? [64] : [1, 16, 64]) {
    await d.trial(async () => {
      d.setBlock(1)
      const o0 = await d.balance(OBJECTOR), p0 = await d.balance(PROVER)
      const objTx = [], provTx = [await c.post(fb)]
      const groups = chunks(range(pp.m), B)
      d.setBlock(2)
      for (const js of groups) objTx.push(await c.demand(fid, js))
      d.setBlock(3)
      const known = []
      for (const js of groups) {
        const s = await c.supply(fid, ...supplyArgs(fb, js)); provTx.push(s)
        // the objector reads the records from the Supplied logs
        for (const lg of s.logs) { const [, topics, data] = lg; const j = Number(wordToBig(topics[2])); const off = Number(wordToBig(data, 0)), len = Number(wordToBig(data, off)); known[j] = data.slice(off + 32, off + 32 + len) }
      }
      const rebuilt = known.length === pp.m && T.commit(pp, known).C
      const fg = T.evalGates(pp, fb.statement, known)
      const gg = fg[0], tree = T.commit(pp, known).tree, oo = T.honestOpenings(pp, gg, known, tree)
      d.setBlock(4); const ob = await c.object(fid, gg.kind, idxOf(gg), oo.recs, oo.paths)
      objTx.push(ob.commit, ob.reveal)
      for (const js of chunks(range(pp.m), 256)) objTx.push(await c.reclaim(fid, js))
      objTx.push(await c.withdraw(OBJECTOR))
      const sc = `iii_blind_objector_batch${B}`
      put('VetoV3', sc, 'body_rebuilt_matches_C', rebuilt && eqBytes(rebuilt, fb.C) ? 1 : 0)
      put('VetoV3', sc, 'gate_objected', T.gateName(gg))
      put('VetoV3', sc, 'refuted', ob.reveal.ok ? 1 : 0)
      putGas('VetoV3', sc, 'objector', objTx)
      putGas('VetoV3', sc, 'prover', provTx)
      put('VetoV3', sc, 'objector_net_wei', (await d.balance(OBJECTOR)) - o0, 'wei')
      put('VetoV3', sc, 'prover_net_wei', (await d.balance(PROVER)) - p0, 'wei')
      inv(`blind objector (batch ${B}) refutes and nets +bond/2`, ob.reveal.ok && (await d.balance(OBJECTOR)) - o0 === HALF)
    })
  }

  // (iv) griefer vs honest prover: all m records demanded in batches of 64 at the last block of the original window,
  // answered at the last block of the response window; settlement delay
  await d.trial(async () => {
    d.setBlock(1)
    const p0 = await d.balance(PROVER), g0 = await d.balance(GRIEFER)
    const provTx = [await c.post(hb)], grTx = []
    d.setBlock(D0)
    for (const js of chunks(range(pp.m), 64)) grTx.push(await c.demand(id, js, { from: GRIEFER }))
    d.setBlock(D0 + RW)
    for (const js of chunks(range(pp.m), 64)) provTx.push(await c.supply(id, ...supplyArgs(hb, js)))
    const bound = D0 + RW + WINDOW + REVEAL + 1
    d.setBlock(bound - 1); const early = await c.settle(id)
    d.setBlock(bound); const st = await c.settle(id); provTx.push(st)
    provTx.push(await c.withdraw(PROVER))
    put('VetoV3', 'iv_griefer', 'settle_at_bound_minus_1', early.ok ? 'ok' : early.error)
    put('VetoV3', 'iv_griefer', 'settle_at_bound', st.ok ? 'ok' : st.error)
    put('VetoV3', 'iv_griefer', 'first_settle_block', bound, 'block')
    put('VetoV3', 'iv_griefer', 'settle_block_without_demands', D0 + REVEAL + 1, 'block')
    put('VetoV3', 'iv_griefer', 'delay_beyond_no_demand_settlement', bound - (D0 + REVEAL + 1), 'blocks')
    put('VetoV3', 'iv_griefer', 'delay_beyond_original_deadline', bound - 1 - D0, 'blocks')
    putGas('VetoV3', 'iv_griefer', 'griefer', grTx)
    putGas('VetoV3', 'iv_griefer', 'prover', provTx)
    put('VetoV3', 'iv_griefer', 'prover_net_wei', (await d.balance(PROVER)) - p0, 'wei')
    put('VetoV3', 'iv_griefer', 'griefer_net_wei', (await d.balance(GRIEFER)) - g0, 'wei')
    put('VetoV3', 'iv_griefer', 'v2da_bound_m_times_rw_plus_w', pp.m * (RW + WINDOW), 'blocks')
    inv('griefer delay <= RW + W + R beyond the original deadline', !early.ok && st.ok && bound - 1 - D0 === RW + WINDOW + REVEAL)
  })
  // the blanket-commitment copier: commitments to every gate instance of one header (a weakness, priced here)
  await d.trial(async () => {
    d.setBlock(1); await c.post(fb); d.setBlock(2)
    const one = await c.commit(fid, commitmentOf(fid, g.kind, idxOf(g), COPIER, c.newSalt()), COPIER)
    const G = T.allGates(pp).length
    put('VetoV3', 'blanket_commit', 'gate_instances', G)
    put('VetoV3', 'blanket_commit', 'commit_tx_cancun', one.tx_cancun, 'gas')
    put('VetoV3', 'blanket_commit', 'all_gates_tx_cancun', G * one.tx_cancun, 'gas')
  })
  say(`e15e_invariant_violations ${violations}`)
}

// ====================================================================================================== E15f
async function e15f () {
  const hb = honest('f')
  const d = await deploy(pp, opts), c = client(d)
  const id = headerId(hb.statement, hb.C)
  const bodyBytes = T.serializeBody(hb.recs).length
  const meta = csv(`e15f_${SET}_meta`, ['set', 'n0', 'rho', 'kappa', 'M', 'D', 't', 'g', 'johnson_bits', 'capacity_bits', 'm', 'h', 'gate_instances', 'body_bytes', 'blobs', 'proof_bytes', 'prove_s', 'grind_tries', 'build_ms', 'commit_ms', 'runtime_bytes', 'deploy_exec'])
  meta({ set: SET, n0: pp.n0, rho: `1/${2 ** pp.rateBits}`, kappa: pp.kappa, M: pp.M, D: pp.D, t: pp.t, g: pp.g, johnson_bits: pp.t * pp.rateBits / 2 + pp.g, capacity_bits: pp.t * pp.rateBits + pp.g, m: pp.m, h: pp.h, gate_instances: T.allGates(pp).length, body_bytes: bodyBytes, blobs: Math.ceil(bodyBytes / BLOB), proof_bytes: conventionalProofBytes(pp), prove_s: (hb.ms.prove / 1000).toFixed(1), grind_tries: hb.pr.grindTries, build_ms: hb.ms.build.toFixed(1), commit_ms: hb.ms.commit.toFixed(1), runtime_bytes: d.runtimeBytes, deploy_exec: d.deployGas })
  say(`m ${pp.m} h ${pp.h} body ${bodyBytes} blobs ${Math.ceil(bodyBytes / BLOB)} proof ${conventionalProofBytes(pp)} prove_s ${(hb.ms.prove / 1000).toFixed(1)} timing ${JSON.stringify(hb.pr.timing)}`)
  const row = csv(`e15f_${SET}`, ['set', 'tx', 'detail', 'gate', 'r', 'q', 'n', 'ok', 'error', 'exec', 'bytes', 'zero', 'nonzero', 'std', 'tx_cancun', 'tx_prague', 'tx_7976'])
  let bad = 0, rows = 0
  const put = (tx, detail, r, extra = {}) => { rows++; if (!r.ok) { bad++; say(`FAILED ${tx} ${detail}: ${r.error}`) } row({ set: SET, tx, detail, ok: r.ok ? 1 : 0, error: r.error, exec: r.exec, bytes: r.bytes, zero: r.zero, nonzero: r.nonzero, std: r.std, tx_cancun: r.tx_cancun, tx_prague: r.tx_prague, tx_7976: r.tx_7976, gate: '', r: '', q: '', n: '', ...extra }) }
  await d.trial(async () => {
    d.setBlock(1); put('post', '', await c.post(hb))
    d.setBlock(D0 + REVEAL + 1); put('settle', 'no demands', await c.settle(id))
    put('withdraw', 'prover after settle', await c.withdraw(PROVER))
  })
  // demand and supply batches of 1, 16, 64 records spread evenly over the body
  const spread = n => Array.from({ length: n }, (_, i) => Math.floor(i * pp.m / n))
  for (const B of [1, 16, 64]) {
    await d.trial(async () => {
      const js = spread(B)
      d.setBlock(1); await c.post(hb)
      d.setBlock(2); put('demand', `batch ${B}`, await c.demand(id, js), { n: B })
      d.setBlock(3); put('supply', `batch ${B}`, await c.supply(id, ...supplyArgs(hb, js)), { n: B })
      d.setBlock(3 + WINDOW + REVEAL + 1); put('settle', `after ${B} supplied`, await c.settle(id), { n: B })
    })
  }
  // supply of one record of every kind (largest per kind), batch of one
  {
    const kinds = {}
    for (let j = 0; j < pp.m; j++) { const x = L.describe(j), k = x.kind + (['V', 'B', 'S'].includes(x.kind) ? x.r : ''); if (!(k in kinds)) kinds[k] = j }
    for (const [k, j] of Object.entries(kinds)) {
      await d.trial(async () => {
        d.setBlock(1); await c.post(hb); d.setBlock(2); await c.demand(id, [j]); d.setBlock(3)
        put('supply', `one ${k} (${hb.recs[j].length} B)`, await c.supply(id, ...supplyArgs(hb, [j])), { n: 1 })
      })
    }
  }
  // forfeit (refuting), forfeit (refund), reclaim 1/16/47, withdraw
  await d.trial(async () => {
    d.setBlock(1); await c.post(hb)
    const js = spread(65), inJs = new Set(js), other = range(pp.m).find(j => !inJs.has(j))
    d.setBlock(2); await c.demand(id, js); await c.demand(id, [other], { from: OTHER })
    d.setBlock(3); await c.supply(id, ...supplyArgs(hb, js.slice(1)))
    d.setBlock(2 + RW + 1)
    put('forfeit', 'refutes the header', await c.forfeit(id, js[0]))
    put('forfeit', 'refund after refutation', await c.forfeit(id, other, OTHER))
    put('reclaim', '1 demand bond', await c.reclaim(id, js.slice(1, 2)), { n: 1 })
    put('reclaim', '16 demand bonds', await c.reclaim(id, js.slice(2, 18)), { n: 16 })
    put('reclaim', '47 demand bonds', await c.reclaim(id, js.slice(18, 65)), { n: 47 })
    put('withdraw', 'objector credit', await c.withdraw(OBJECTOR))
  })
  await d.trial(async () => {
    d.setBlock(1); await c.post(hb)
    const js = spread(65)
    d.setBlock(2); await c.demand(id, js)
    d.setBlock(3); await c.supply(id, ...supplyArgs(hb, js.slice(1)))
    d.setBlock(2 + RW + 1); await c.forfeit(id, js[0])
    put('reclaim', '64 demand bonds', await c.reclaim(id, js.slice(1, 65)), { n: 64 })
  })
  // one commit + one accepted reveal per gate instance listed, each against a body with a minimal mutation
  const W = (b, i) => b.subarray(32 * i, 32 * i + 32)
  const nq = PILOT ? 2 : SET === 'S' ? pp.t : 16
  const qs = Array.from({ length: nq }, (_, i) => Math.floor(i * pp.t / nq))
  const targets = []
  for (let r = 0; r < pp.M; r++) targets.push({ kind: 'T', r })
  targets.push({ kind: 'FIN' })
  for (const q of qs) targets.push({ kind: 'QI', q })
  for (let r = 0; r < pp.M; r++) for (const q of qs) { targets.push({ kind: 'PATH', q, r }); targets.push({ kind: 'FOLD', q, r }) }
  for (const g of targets) {
    let i, at
    if (g.kind === 'T') { i = L.S(g.r); at = 63 }
    else if (g.kind === 'FIN') { i = L.FIN; at = 32 * pp.D + 31 }
    else if (g.kind === 'QI') { i = L.Q(g.q); at = 31 }
    else if (g.kind === 'PATH') { i = L.B(g.q, g.r); at = 31 }
    else { i = L.V(g.q, g.r); at = 31 }
    let recs = withRec(hb.recs, i, flip(hb.recs[i], at, 1))
    if (T.gateHolds(pp, hb.statement, recs, g)) recs = withRec(hb.recs, i, flip(hb.recs[i], at + 32, 1))
    if (T.gateHolds(pp, hb.statement, recs, g)) { say('could not falsify ' + T.gateName(g)); bad++; continue }
    const { C, tree } = T.commit(pp, recs), fid = headerId(hb.statement, C), o = T.honestOpenings(pp, g, recs, tree)
    await d.trial(async () => {
      d.setBlock(1); await c.post({ statement: hb.statement, C })
      d.setBlock(2)
      const r = await c.object(fid, g.kind, idxOf(g), o.recs, o.paths)
      if (g === targets[0]) put('commitObjection', '', r.commit)
      put('reveal', T.gateName(g), r.reveal, { gate: g.kind, r: g.r ?? '', q: g.q ?? '' })
      if (g === targets[0]) put('withdraw', 'objector bounty', await c.withdraw(OBJECTOR))
    })
  }
  say(`e15f_rows ${rows}`)
  say(`e15f_failed ${bad}`)
}

await ({ a: e15a, b: e15b, c: e15c, d: e15d, e: e15e, f: e15f })[SUB]()
say(`e15_seconds ${((now() - tStart) / 1000).toFixed(1)}`)
say('e15_done 1')
