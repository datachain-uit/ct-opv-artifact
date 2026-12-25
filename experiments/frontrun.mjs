// E21: front-running the demand-supply game of VetoStark (experiments/VetoStark.sol, unchanged), for Theorems 1 and 2
// of the paper when the adversary orders transactions. A copy of e16.mjs (E16's helpers, client, cheating provers and
// seeds) with one sub-experiment f; e16.mjs is not modified and subs a-e are not run from this file.
//
//   node experiments/frontrun.mjs f <Ss|Ms|Ls> <out dir>
//
//   F1 false claim, body withheld. The adversary (OTHER, the cheating prover's second account) front-runs every batched
//      demand of the watcher with a demand of one record of that batch. Under contract v4 (23/12/2026) the batch skips
//      that record and still succeeds, so the watcher's single-record fallback finds nothing left to demand; under the
//      earlier contract the batch reverted (AlreadyDemanded, E21/E25). The adversary front-runs about a quarter of any
//      fallback demands too. On chain, every record must then be demanded (demands(id, j).state). Prover modes: never answers;
//      answers every demand (the watcher rebuilds the body from the Supplied logs and reveals a false gate); answers only
//      the adversary's demands (the watcher forfeits one of its own). The claim must be refuted and never settle, and
//      the watcher's refuting transaction must pay it bond/2, and one reclaim must return all its demand deposits (v4).
//   F2 honest claim. The adversary demands every record, then front-runs every supply batch of the honest prover with a
//      supply of the first record of the batch (copied from the pending transaction), and the whole last batch once.
//      Each honest supply must succeed except NothingSupplied on the batch the adversary supplied entirely; no forfeit
//      may succeed; the claim must settle.
// LAB_PILOT=1 runs one cheating class; output in <out dir>/pilot. Last line `e21_done 1`.
// E16: VetoStark, an optimistic verifier for a complete STARK (AIR + DEEP-ALI + OOD + public inputs + FRI over an LDE
// coset), on the VetoV3 game.
//
//   node experiments/main.mjs <a|b|c|d|e> <Ss|Ms|Ls> <out dir>
//
//   a  honest proofs: verifySTARK accepts (proof and extracted proof), the prover's V[q][0] equal the DEEP values, the
//      redundant cells equal their recomputation, no gate is false, and every gate instance (Ss; Ms: all, there are
//      fewer than 500) / every non-query gate plus a random sample to >= 500 (Ls) committed and revealed on the EVM
//      reverts GateHolds; functional checks of the game; the contract's ppDigest equals the off-chain one
//   b  byte mutations, targeted cell changes, and the cheating provers (i)-(v) plus the FRI cheats A and B: T1 (every
//      body with a false gate is refuted by commit + reveal; Ss: every false gate, others: the first), T2, T3, the
//      lemma (all gates true <=> verifySTARK accepts and the redundant cells equal their recomputation), the mirror
//   c  adversarial reveals against the honest body (>= 200 per gate kind): wrong path length, a node as a record, a
//      byte changed, wrong record length, index out of range, another record, wrong order, wrong record count, another
//      gate kind, and commit-reveal misuse; plus commit-reveal attacks against a FALSE header
//   d  the data-availability game end to end with a false proof: the prover withholds the body, then never answers /
//      answers every batched demand; an honest control
//   e  gas of every transaction under the three rules, sizes, prover time, blobs, the direct-verification floors
//
// LAB_PILOT=1 reduces the counts and writes to <out dir>/pilot. Seeded (E16_SEED, default 20261220).
// The last line printed is `e16_done 1`; thresholds are printed as metrics, never turned into an exit code.
import { mkdirSync, writeFileSync, appendFileSync } from 'fs'
import { PARAM_SETS, makeParams, prove, verifySTARK, conventionalProofBytes, serializeProof } from '../src/stark.mjs'
import * as B from '../src/body.mjs'
import * as AIR from '../src/air.mjs'
import {
  deploy, commitmentOf, commitCalldata, revealCalldata, demandCalldata, supplyCalldata, forfeitCalldata, reclaimCalldata,
  withdrawCalldata, settleCalldata, postCalldata, SIGS, PROVER, OBJECTOR, OTHER, COPIER, calldataBytes
} from '../src/evm_stark.mjs'
import { prng, merklePath, H } from '../src/lib/hash.mjs'
import { P, bigToWord, wordToBig, concat, eqBytes, hex } from '../src/lib/field.mjs'

const [SUB, SET, OUT_ARG] = process.argv.slice(2)
if (!['f'].includes(SUB) || !PARAM_SETS[SET] || !OUT_ARG) {
  console.error('usage: node e21.mjs f <Ss|Ms|Ls|XLs> <out dir>'); process.exit(2)
}
const PILOT = process.env.LAB_PILOT === '1'
const OUT = PILOT ? OUT_ARG + '/pilot' : OUT_ARG
mkdirSync(OUT + '/raw', { recursive: true })
const SEED = process.env.E16_SEED ?? '20261220'
const pp = makeParams(PARAM_SETS[SET])
const TAG = `e21${SUB}_${SET}`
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
const HALF = BOND / 2n
const opts = { window: WINDOW, bond: BOND, responseWindow: RW, demandBond: DBOND, revealWindow: REVEAL }
const D0 = 1 + WINDOW
const L = B.layout(pp)
const flip = (bytes, at, x) => { const c = bytes.slice(); c[at] ^= x; return c }
const withRec = (recs, i, v) => { const c = recs.slice(); c[i] = v; return c }
const setWord = (bytes, i, w) => { const c = bytes.slice(); c.set(w, 32 * i); return c }
const idxOf = B.idxOf
const BLOB = 126976
const range = n => Array.from({ length: n }, (_, i) => i)
const chunks = (arr, n) => { const out = []; for (let i = 0; i < arr.length; i += n) out.push(arr.slice(i, i + n)); return out }
const GATE_KINDS = B.KINDS
const perQueryKind = k => ['QI', 'TPATH', 'CPATH', 'DEEP', 'PATH', 'FOLD'].includes(k)

function honest (label) {
  const t0 = now()
  const pr = prove(pp, `${SEED}/${SET}/${label}`)
  const t1 = now()
  const recs = B.buildBody(pp, pr.proof, pr.v0)
  const t2 = now()
  const { C, tree } = B.commit(pp, recs)
  const t3 = now()
  return { pr, publics: pr.publics, statement: pr.statement, recs, C, tree, ms: { prove: t1 - t0, build: t2 - t1, commit: t3 - t2 } }
}
function refOf (publics, recs) {
  try { return verifySTARK(pp, publics, B.extractProof(pp, recs)) } catch (e) { return { ok: false, code: 'throw:' + e.message } }
}

// A game client (commit + reveal one block later, as in E15)
function client (d) {
  let saltCounter = 0n
  const c = {
    post: (b, from = PROVER) => d.tx(postCalldata(b.statement, b.C), { from, value: d.bond }),
    settle: (id, from = PROVER) => d.tx(settleCalldata(id), { from }),
    withdraw: from => d.tx(withdrawCalldata(), { from }),
    demand: (id, js, { from = OBJECTOR, value } = {}) => d.tx(demandCalldata(id, js), { from, value: value ?? BigInt(js.length) * d.demandBond }),
    supply: (id, js, records, paths, from = PROVER) => d.tx(supplyCalldata(id, js, records, paths), { from }),
    forfeit: (id, j, from = OBJECTOR) => d.tx(forfeitCalldata(id, j), { from }),
    reclaim: (id, from = OBJECTOR) => d.tx(reclaimCalldata(id), { from }),
    commit: (id, cval, from = OBJECTOR) => d.tx(commitCalldata(id, cval), { from }),
    reveal: (id, kind, idx, recs, paths, salt, from = OBJECTOR) => d.tx(revealCalldata(id, kind, idx, recs, paths, salt), { from }),
    newSalt: () => bigToWord(0x5a17n * (1n << 128n) + (++saltCounter)),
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
const escrowOf = async (d, id, a) => BigInt('0x' + (hex(await d.view(SIGS.escrowed, [id, concat(new Uint8Array(12), a.bytes)])) || '0'))
const headerId = (statement, C, from = PROVER) => H(concat(statement, C, new Uint8Array(12), from.bytes))

const art0 = await deploy(pp, opts)
say(`== ${TAG} pilot=${PILOT ? 1 : 0} seed=${SEED} pp=${JSON.stringify({ logn: pp.logn, rateBits: pp.rateBits, kappa: pp.kappa, M: pp.M, D: pp.D, t: pp.t, g: pp.g })} n=${pp.n} N=${pp.N} k=${pp.k} m=${pp.m} h=${pp.h} gates=${B.allGates(pp).length} window=${WINDOW} bond=${BOND} responseWindow=${RW} demandBond=${DBOND} revealWindow=${REVEAL}`)
say(`== solc ${art0.solc} VetoStark.sol keccak ${art0.sourceKeccak} runtime ${art0.runtimeBytes} bytes warnings ${art0.warnings.length} deploy_exec ${art0.deployGas}`)
say(`== AIR width ${AIR.W} constraints ${AIR.NCONS} (2 transition, 4 boundary) max degree ${AIR.DEG} chunks ${AIR.NCHUNK} period ${AIR.PERIOD} RC_DIGEST ${hex(AIR.RC_DIGEST)} ppDigest ${hex(pp.ppDigest)}`)

// ====================================================================================================== E16a
async function e16a () {
  const nProofs = PILOT ? 1 : { Ss: 3, Ms: 2, Ls: 1, XLs: 1 }[SET]
  const d = await deploy(pp, opts), c = client(d)
  const row = csv(`e16a_${SET}`, ['proof', 'gate', 'kind', 'commit', 'evm', 'mirror', 'exec', 'tx_cancun'])
  const chk = csv(`e16a_${SET}_checks`, ['scenario', 'check', 'ok', 'detail'])
  const pr = csv(`e16a_${SET}_proofs`, ['proof', 'prove_ms', 'grind_tries', 'ref', 'ref_extracted', 'v0_equal', 'cells_match', 'false_gates', 'hdeg', 'f0deg', 'fdeg', 'reveals'])
  let refReject = 0, falseGates = 0, objections = 0, gateHolds = 0, other = 0, mirrorMismatch = 0, checks = 0, failed = 0, v0Mismatch = 0, cellsMismatch = 0
  const check = (sc, name, ok, detail = '') => { checks++; if (!ok) { failed++; say(`CHECK FAILED ${sc}: ${name} ${detail}`) } chk({ scenario: sc, check: name, ok: ok ? 1 : 0, detail }) }
  const expect = (sc, name, r, want) => check(sc, name, want === 'ok' ? r.ok : (!r.ok && r.error === want), `want ${want} got ${r.ok ? 'ok' : r.error}`)
  check('C0', 'contract ppDigest = off-chain ppDigest (binds RC, w0, SHIFT, parameters)', hex(await d.view(SIGS.ppDigest)) === hex(pp.ppDigest))
  check('C0', 'contract m and h = off-chain', BigInt('0x' + hex(await d.view(SIGS.m))) === BigInt(pp.m) && BigInt('0x' + hex(await d.view(SIGS.h))) === BigInt(pp.h))
  let hb0
  for (let p = 0; p < nProofs; p++) {
    const hb = honest('a' + p); if (p === 0) hb0 = hb
    const ref = verifySTARK(pp, hb.publics, hb.pr.proof), refBody = refOf(hb.publics, hb.recs)
    if (!ref.ok || !refBody.ok) refReject++
    const rebuilt = B.buildBody(pp, hb.pr.proof)
    const v0eq = rebuilt.every((r, i) => eqBytes(r, hb.recs[i]))
    if (!v0eq) v0Mismatch++
    const cm = B.cellsMatch(pp, hb.recs)
    if (!cm) cellsMismatch++
    const fg = B.evalGates(pp, hb.statement, hb.recs)
    falseGates += fg.length
    say(`proof ${p}: prove ${hb.ms.prove.toFixed(0)} ms, grind tries ${hb.pr.grindTries}, verifySTARK ${ref.code}/${refBody.code}, v0 equal ${v0eq}, cells ${cm}, false gates ${fg.length}, degrees ${JSON.stringify(hb.pr.info)}`)
    let gates = B.allGates(pp)
    const all = gates.length
    if (PILOT) { const r = prng('pilot'); gates = gates.filter(g => !perQueryKind(g.kind) || r.int(10) === 0) }
    else if (all > 600) {
      // every non-query gate, then a uniform sample of the per-query gates up to 520 in all
      const r = prng(`veto-stark/e16a/${SEED}/${SET}/${p}`)
      const nonq = gates.filter(g => !perQueryKind(g.kind)), pq = gates.filter(g => perQueryKind(g.kind))
      for (let i = pq.length - 1; i > 0; i--) { const j = r.int(i + 1); [pq[i], pq[j]] = [pq[j], pq[i]] }
      gates = nonq.concat(pq.slice(0, 520 - nonq.length))
    }
    const id = headerId(hb.statement, hb.C)
    let nrev = 0
    await d.trial(async () => {
      d.setBlock(1)
      const post = await c.post(hb); if (!post.ok) throw new Error('post ' + post.error)
      for (const g of gates) {
        await d.trial(async () => {
          d.setBlock(2)
          const o = B.honestOpenings(pp, g, hb.recs, hb.tree)
          const r = await c.object(id, g.kind, idxOf(g), o.recs, o.paths)
          const mirror = B.judgeObjection(pp, hb.statement, hb.C, B.GATE[g.kind], g.q ?? 0, g.r ?? 0, o.recs, o.paths)
          const evm = r.reveal.ok ? 'ACCEPT' : r.reveal.error
          objections++; nrev++
          if (evm === 'GateHolds' && r.commit.ok) gateHolds++; else { other++; say(`UNEXPECTED ${B.gateName(g)}: commit ${r.commit.ok ? 'ok' : r.commit.error} reveal ${evm}`) }
          if (mirror !== evm) mirrorMismatch++
          row({ proof: p, gate: B.gateName(g), kind: g.kind, commit: r.commit.ok ? 'ok' : r.commit.error, evm, mirror, exec: r.reveal.exec, tx_cancun: r.reveal.tx_cancun })
        })
      }
    })
    pr({ proof: p, prove_ms: hb.ms.prove.toFixed(0), grind_tries: hb.pr.grindTries, ref: ref.code, ref_extracted: refBody.code, v0_equal: v0eq ? 1 : 0, cells_match: cm ? 1 : 0, false_gates: fg.length, hdeg: hb.pr.info.hdeg, f0deg: hb.pr.info.f0deg, fdeg: hb.pr.info.fdeg, reveals: `${nrev}/${all}` })
  }
  // functional checks of the game on proof 0 (as E15a F1-F3)
  const hb = hb0, id = headerId(hb.statement, hb.C)
  await d.trial(async () => {
    d.setBlock(1)
    const p0 = await d.balance(PROVER), o0 = await d.balance(OBJECTOR)
    expect('F1', 'post', await c.post(hb), 'ok')
    d.setBlock(2)
    let allD = true, allS = true, logs = 0
    for (const js of chunks(range(pp.m), 64)) { const r = await c.demand(id, js); allD &&= r.ok; if (!r.ok) say('demand ' + r.error) }
    check('F1', `all ${pp.m} records demanded in batches of 64`, allD)
    d.setBlock(3)
    for (const js of chunks(range(pp.m), 64)) { const r = await c.supply(id, ...supplyArgs(hb, js)); allS &&= r.ok; logs += r.logs.length; if (!r.ok) say('supply ' + r.error) }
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
    d.setBlock(1)
    expect('F2', 'post', await c.post(hb), 'ok')
    const g = { kind: 'DEEP', q: 0 }, o = B.honestOpenings(pp, g, hb.recs, hb.tree), salt = c.newSalt()
    d.setBlock(D0)
    expect('F2', 'commit at the deadline', await c.commit(id, commitmentOf(id, 'DEEP', idxOf(g), OBJECTOR, salt)), 'ok')
    d.setBlock(D0 + REVEAL)
    expect('F2', 'settle at deadline + revealWindow', await c.settle(id), 'WindowOpen')
    expect('F2', 'reveal at commit + revealWindow (honest header)', await c.reveal(id, 'DEEP', idxOf(g), o.recs, o.paths, salt), 'GateHolds')
    d.setBlock(D0 + REVEAL + 1)
    expect('F2', 'settle after deadline + revealWindow', await c.settle(id), 'ok')
    check('F2', 'prover credit = bond', (await d.credit(PROVER)) === BOND)
  })
  await d.trial(async () => {
    d.setBlock(1)
    expect('F3', 'post', await c.post(hb), 'ok')
    d.setBlock(D0)
    expect('F3', 'demand at the original deadline', await c.demand(id, [0]), 'ok')
    d.setBlock(D0 + RW)
    expect('F3', 'supply at the last response block', await c.supply(id, ...supplyArgs(hb, [0])), 'ok')
    d.setBlock(D0 + RW + 1)
    expect('F3', 'demand after the original deadline (deadline extended)', await c.demand(id, [1]), 'WindowClosed')
    const salt = c.newSalt(), g = { kind: 'AIR' }
    d.setBlock(D0 + RW + WINDOW)
    expect('F3', 'commit at the extended deadline', await c.commit(id, commitmentOf(id, 'AIR', idxOf(g), OBJECTOR, salt)), 'ok')
    d.setBlock(D0 + RW + WINDOW + 1)
    expect('F3', 'commit after the extended deadline', await c.commit(id, commitmentOf(id, 'AIR', idxOf(g), OBJECTOR, c.newSalt())), 'WindowClosed')
    d.setBlock(D0 + RW + WINDOW + REVEAL)
    expect('F3', 'settle at extended deadline + revealWindow', await c.settle(id), 'WindowOpen')
    d.setBlock(D0 + RW + WINDOW + REVEAL + 1)
    expect('F3', 'settle at the bound deadline0 + RW + W + R + 1', await c.settle(id), 'ok')
  })
  // v4 game checks (23/12/2026): a batched demand skips records already demanded and refunds their deposits at once;
  // after a refutation every demander recovers all its deposits with one reclaim; forfeit only refutes
  await d.trial(async () => {
    d.setBlock(1)
    expect('F4', 'post', await c.post(hb), 'ok')
    const js = range(Math.min(64, pp.m))
    d.setBlock(2)
    expect('F4', 'another party demands record 0 first', await c.demand(id, [js[0]], { from: OTHER }), 'ok')
    const cr0 = await d.credit(OBJECTOR)
    expect('F4', 'batch with record 0 already demanded', await c.demand(id, js), 'ok')
    check('F4', 'skipped deposit credited back at once', (await d.credit(OBJECTOR)) - cr0 === DBOND)
    check('F4', 'escrowed(objector) = batch - 1', (await escrowOf(d, id, OBJECTOR)) === BigInt(js.length - 1))
    expect('F4', 'batch of records all already demanded', await c.demand(id, js.slice(0, 2)), 'NothingDemanded')
    expect('F4', 'reclaim before a refutation', await c.reclaim(id), 'NotRefuted')
    d.setBlock(2 + RW)
    expect('F4', 'forfeit inside the response period', await c.forfeit(id, js[1]), 'ResponseOpen')
    d.setBlock(2 + RW + 1)
    const o1 = await d.credit(OTHER)
    expect('F4', 'forfeit refutes the claim', await c.forfeit(id, js[0]), 'ok')
    check('F4', 'forfeit credits the demander of that record bond/2', (await d.credit(OTHER)) - o1 === HALF)
    expect('F4', 'forfeit after the refutation', await c.forfeit(id, js[1]), 'AlreadySettled')
    const cr1 = await d.credit(OBJECTOR)
    expect('F4', 'reclaim by the objector', await c.reclaim(id), 'ok')
    check('F4', 'reclaim returns every escrowed deposit', (await d.credit(OBJECTOR)) - cr1 === BigInt(js.length - 1) * DBOND)
    expect('F4', 'reclaim twice', await c.reclaim(id), 'NothingToReclaim')
    expect('F4', 'reclaim by the other demander', await c.reclaim(id, OTHER), 'ok')
    expect('F4', 'demand after the refutation', await c.demand(id, [js[2]]), 'AlreadySettled')
    expect('F4', 'withdraw objector', await c.withdraw(OBJECTOR), 'ok')
    expect('F4', 'withdraw other', await c.withdraw(OTHER), 'ok')
    check('F4', 'contract balance = burned', (await d.balance(d.contract)) === (await d.burned()))
  })
  await d.trial(async () => {
    d.setBlock(1); expect('F4', 'post (claim to be accepted)', await c.post(hb), 'ok')
    d.setBlock(2); expect('F4', 'demand one record', await c.demand(id, [0]), 'ok')
    d.setBlock(3); expect('F4', 'supply it', await c.supply(id, ...supplyArgs(hb, [0])), 'ok')
    d.setBlock(3 + WINDOW + REVEAL + 1); expect('F4', 'settle', await c.settle(id), 'ok')
    expect('F4', 'reclaim on an accepted claim', await c.reclaim(id), 'NotRefuted')
    check('F4', 'prover credit = bond + demandBond', (await d.credit(PROVER)) === BOND + DBOND)
  })
  say(`e16a_proofs ${nProofs}`)
  say(`e16a_ref_rejects ${refReject}`)
  say(`e16a_v0_mismatch ${v0Mismatch}`)
  say(`e16a_cells_mismatch ${cellsMismatch}`)
  say(`e16a_false_gates ${falseGates}`)
  say(`e16a_objections ${objections}`)
  say(`e16a_gateholds ${gateHolds}`)
  say(`e16a_other_outcomes ${other}`)
  say(`e16a_mirror_mismatch ${mirrorMismatch}`)
  say(`e16a_checks ${checks}`)
  say(`e16a_checks_failed ${failed}`)
  say(`e16a_failed ${refReject + v0Mismatch + cellsMismatch + falseGates + other + failed}`)
}

// ====================================================================================================== E16b
const TARGETED = ['pub_word', 'trace_root', 'comp_root', 'S_trace', 'S_comp', 'z', 'S_ood', 'ood_value', 'S_r', 'I_q',
  'swap_siblings', 'final_coeff', 'failing_nonce', 'copy_V', 'v0_value', 'v0_plus_p', 'trace_leaf_value', 'comp_leaf_value', 'zero_record']
const CHEATS = ['i_bad_step', 'ii_bad_step_lowdeg', 'iii_wrong_output', 'iv_ood_lie', 'v_deep_mismatch', 'fri_A', 'fri_B']
function mutate (rnd, recs, kind) {
  const { M, t, D, n0, kappa, g, k } = pp
  const Wd = (b, i) => b.subarray(32 * i, 32 * i + 32)
  const fe = () => bigToWord(rnd.big() % P)
  if (kind === 'random') {
    const total = B.bodyOffsets(pp)[pp.m]
    const off = rnd.int(total), x = rnd.nonZeroByte(), c = B.cellAt(pp, off)
    return { recs: withRec(recs, c.index, flip(recs[c.index], c.rel, x)), cell: c.cell, where: `rec ${c.index} byte ${c.rel} xor ${x}` }
  }
  switch (kind) {
    case 'pub_word': { const j = rnd.int(3); return { recs: withRec(recs, L.PUB, setWord(recs[L.PUB], j, fe())), cell: 'pub', where: `word ${j}` } }
    case 'trace_root': return { recs: withRec(recs, L.ST, setWord(recs[L.ST], 0, rnd.word())), cell: 'trace_root', where: '' }
    case 'comp_root': return { recs: withRec(recs, L.SC, setWord(recs[L.SC], 0, rnd.word())), cell: 'comp_root', where: '' }
    case 'S_trace': return { recs: withRec(recs, L.ST, setWord(recs[L.ST], 1, rnd.word())), cell: 'S_trace', where: '' }
    case 'S_comp': return { recs: withRec(recs, L.SC, setWord(recs[L.SC], 1, rnd.word())), cell: 'S_comp', where: '' }
    case 'z': return { recs: withRec(recs, L.OOD, setWord(recs[L.OOD], pp.NOOD, fe())), cell: 'z', where: '' }
    case 'S_ood': return { recs: withRec(recs, L.OOD, setWord(recs[L.OOD], pp.NOOD + 1, rnd.word())), cell: 'S_ood', where: '' }
    case 'ood_value': { const j = rnd.int(pp.NOOD); return { recs: withRec(recs, L.OOD, setWord(recs[L.OOD], j, fe())), cell: j < 4 ? 'ood_T' : 'ood_H', where: `value ${j}` } }
    case 'S_r': { const r = 1 + rnd.int(M - 1); return { recs: withRec(recs, L.S(r), setWord(recs[L.S(r)], 1, rnd.word())), cell: 'S_r', where: `r ${r}` } }
    case 'I_q': {
      const q = rnd.int(t), rg = 2 ** (n0 - kappa), old = Number(wordToBig(recs[L.Q(q)]))
      let v; do v = rnd.int(rg); while (v === old)
      return { recs: withRec(recs, L.Q(q), bigToWord(BigInt(v))), cell: 'I_q', where: `q ${q} ${old}->${v}` }
    }
    case 'swap_siblings': {
      for (;;) {
        const q = rnd.int(t), which = rnd.int(3), r = 1 + rnd.int(M - 1)
        const ix = which === 0 ? L.TB(q) : which === 1 ? L.CB(q) : L.B(q, r)
        const dep = recs[ix].length / 32
        if (dep < 2) continue
        const a = rnd.int(dep); let b; do b = rnd.int(dep); while (b === a)
        const Bv = recs[ix]
        if (eqBytes(Wd(Bv, a), Wd(Bv, b))) continue
        const nb = Bv.slice(); nb.set(Wd(Bv, b), 32 * a); nb.set(Wd(Bv, a), 32 * b)
        return { recs: withRec(recs, ix, nb), cell: ['TB', 'CB', 'B'][which], where: `q ${q} rec ${ix} swap ${a} ${b}` }
      }
    }
    case 'final_coeff': { const l = rnd.int(D); return { recs: withRec(recs, L.FIN, setWord(recs[L.FIN], l, rnd.word())), cell: 'c_l', where: `l ${l}` } }
    case 'failing_nonce': {
      const f = recs[L.FIN].slice(), Sfin = f.subarray(32 * D, 32 * D + 32)
      let Wn, Sq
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
    case 'copy_V': {
      for (;;) {
        const q = rnd.int(t), q2 = rnd.int(t), r = rnd.int(M)
        if (q === q2 || eqBytes(recs[L.V(q, r)], recs[L.V(q2, r)])) continue
        return { recs: withRec(recs, L.V(q, r), recs[L.V(q2, r)].slice()), cell: r === 0 ? 'V0' : 'V', where: `q ${q} r ${r} from q ${q2}` }
      }
    }
    case 'v0_value': { const q = rnd.int(t), j = rnd.int(k); return { recs: withRec(recs, L.V(q, 0), setWord(recs[L.V(q, 0)], j, fe())), cell: 'V0', where: `q ${q} j ${j}` } }
    case 'v0_plus_p': {
      const q = rnd.int(t), j = rnd.int(k), v = wordToBig(recs[L.V(q, 0)], 32 * j)
      return { recs: withRec(recs, L.V(q, 0), setWord(recs[L.V(q, 0)], j, bigToWord(v + P))), cell: 'V0', where: `q ${q} j ${j} +p` }
    }
    case 'trace_leaf_value': { const q = rnd.int(t), j = rnd.int(k * pp.W); return { recs: withRec(recs, L.TL(q), setWord(recs[L.TL(q)], j, fe())), cell: 'TL', where: `q ${q} word ${j}` } }
    case 'comp_leaf_value': { const q = rnd.int(t), j = rnd.int(k * pp.NCHUNK); return { recs: withRec(recs, L.CL(q), setWord(recs[L.CL(q)], j, fe())), cell: 'CL', where: `q ${q} word ${j}` } }
    case 'zero_record': { const i = rnd.int(pp.m); return { recs: withRec(recs, i, new Uint8Array(recs[i].length)), cell: 'zero:' + L.describe(i).kind, where: `rec ${i}` } }
    default: throw new Error('mutate: ' + kind)
  }
}
function cheatSpec (rnd, cls) {
  const step = () => rnd.int(pp.n - 1), col = () => rnd.int(2), fin = () => ['truncate', 'subgroup'][rnd.int(2)], lie = () => [3, 4, 5][rnd.int(3)]
  switch (cls) {
    case 'i_bad_step': return { kind: 'bad_step', step: step(), col: col(), quotient: 'full', final: fin() }
    case 'ii_bad_step_lowdeg': return { kind: 'bad_step', step: step(), col: col(), quotient: 'truncate', final: fin() }
    case 'iii_wrong_output': return { kind: 'wrong_output', which: 1 + rnd.int(2), quotient: ['full', 'truncate'][rnd.int(2)], final: fin() }
    case 'iv_ood_lie': return { kind: 'ood_lie', step: step(), col: col(), lie: lie(), final: fin() }
    case 'v_deep_mismatch': return { kind: 'deep_mismatch', step: step(), col: col(), lie: lie(), final: fin() }
    case 'fri_A': {
      const round = 1 + rnd.int(pp.M - 1), absorb = round + rnd.int(pp.M - round), nl = 2 ** pp.depth(round)
      const frac = [0, 0.01, 0.1, 0.5][rnd.int(4)], cnt = Math.max(1, Math.floor(nl * frac)), set = new Set()
      while (set.size < cnt) set.add(rnd.int(nl))
      return { kind: 'fri_A', round, leaves: [...set], absorb }
    }
    case 'fri_B': return { kind: 'fri_B', coeff: rnd.int(pp.D) }
    default: throw new Error('cheatSpec ' + cls)
  }
}

async function e16b () {
  const NMUT = PILOT ? { Ss: 100, Ms: 30, Ls: 10 }[SET] : { Ss: 1800, Ms: 740, Ls: 140 }[SET]
  const PER = PILOT ? 1 : { Ss: 30, Ms: 10, Ls: 10 }[SET]
  const everyGate = SET === 'Ss'
  const rnd = prng(`veto-stark/e16b/${SEED}/${SET}`)
  const hb = honest('b')
  say(`honest base: prove ${hb.ms.prove.toFixed(0)} ms, body ${B.bodyOffsets(pp)[pp.m]} bytes`)
  const d = await deploy(pp, opts), c = client(d)
  const row = csv(`e16b_${SET}`, ['n', 'class', 'cell', 'where', 'n_false', 'first_false', 'false_kinds', 'ref_ok', 'ref_code', 'cells_match', 'objections', 'accepted', 'evm_errors', 'mirror_mismatch', 'T1_exc', 'T2_exc', 'T3_exc', 'lemma_exc', 'prove_ms', 'cheat', 'cheat_hit_queries'])
  const tot = { n: 0, withFalse: 0, noFalse: 0, refReject: 0, T1: 0, T2: 0, T3: 0, lemma: 0, objections: 0, accepted: 0, mirror: 0, unchanged: 0 }
  const byCell = {}, byClass = {}
  const one = async (n, cls, publics, statement, recs, cell, where, extra = {}) => {
    const { C, tree } = B.commit(pp, recs)
    const fg = B.evalGates(pp, statement, recs)
    const ref = refOf(publics, recs)
    const cm = B.cellsMatch(pp, recs)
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
            const o = B.honestOpenings(pp, g, recs, tree)
            const r = await c.object(id, g.kind, idxOf(g), o.recs, o.paths)
            const evm = r.reveal.ok ? 'ACCEPT' : r.reveal.error
            const mirror = B.judgeObjection(pp, statement, C, B.GATE[g.kind], g.q ?? 0, g.r ?? 0, o.recs, o.paths)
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
    const lem = (fg.length === 0) !== (ref.ok && cm)
    tot.n++; if (fg.length) tot.withFalse++; else tot.noFalse++
    if (!ref.ok) tot.refReject++
    tot.T1 += t1; tot.T2 += t2; tot.T3 += t3; tot.lemma += lem; tot.objections += objs; tot.accepted += acc; tot.mirror += mm
    const key = cls === 'random' ? 'random:' + cell : CHEATS.includes(cls) ? 'cheat:' + cls : 'targeted:' + cls
    const b = byCell[key] ??= { n: 0, gateFalse: 0, refReject: 0, falseButRefAccepts: 0, neither: 0, both: 0 }
    b.n++
    if (fg.length && ref.ok) b.falseButRefAccepts++
    if (fg.length) b.gateFalse++
    if (!ref.ok) b.refReject++
    if (!fg.length && ref.ok) b.neither++
    if (fg.length && !ref.ok) b.both++
    if (CHEATS.includes(cls)) {
      const k = byClass[cls] ??= { n: 0, withFalse: 0, refReject: 0, refuted: 0, neither: 0, first: {}, kinds: {}, refCodes: {} }
      k.n++; if (fg.length) k.withFalse++; if (!ref.ok) k.refReject++; if (fg.length && acc === objs) k.refuted++; if (!fg.length && ref.ok) k.neither++
      if (fg.length) k.first[fg[0].kind] = (k.first[fg[0].kind] ?? 0) + 1
      for (const kk of new Set(fg.map(g => g.kind))) k.kinds[kk] = (k.kinds[kk] ?? 0) + 1
      k.refCodes[ref.code] = (k.refCodes[ref.code] ?? 0) + 1
    }
    row({ n, class: cls, cell, where, n_false: fg.length, first_false: fg.length ? B.gateName(fg[0]) : '', false_kinds: [...new Set(fg.map(g => g.kind))].join('|'), ref_ok: ref.ok ? 1 : 0, ref_code: ref.code, cells_match: cm ? 1 : 0, objections: objs, accepted: acc, evm_errors: [...errs].join('|'), mirror_mismatch: mm, T1_exc: +t1, T2_exc: +t2, T3_exc: +t3, lemma_exc: +lem, ...extra })
    if (t1 || t2 || t3 || lem) say(`EXCEPTION n=${n} class=${cls} cell=${cell} where=${where} false=${fg.map(B.gateName).slice(0, 6).join(' ')} ref=${ref.code} cells=${cm} acc=${acc}/${objs} errs=${[...errs].join('|')}`)
    if (CHEATS.includes(cls) && !fg.length && ref.ok) say(`cheat ${cls} accepted by both (no false gate, verifySTARK accepts): ${where} ${JSON.stringify(extra)}`)
  }
  const t0 = now()
  for (let n = 0; n < NMUT; n++) {
    const cls = rnd.int(100) < 75 ? 'random' : TARGETED[rnd.int(TARGETED.length)]
    const m = mutate(rnd, hb.recs, cls)
    let changed = false
    for (let i = 0; i < pp.m; i++) if (!eqBytes(m.recs[i], hb.recs[i])) { changed = true; break }
    if (!changed) { tot.unchanged++; say(`mutation ${n} left the body unchanged (${cls} ${m.where})`) }
    await one(n, cls, hb.publics, hb.statement, m.recs, m.cell, m.where)
    if ((n + 1) % 250 === 0) say(`.. ${n + 1}/${NMUT} mutations, ${((now() - t0) / 1000).toFixed(0)} s`)
  }
  let n = NMUT
  for (const cls of CHEATS) {
    for (let a = 0; a < PER; a++) {
      const spec = cheatSpec(rnd, cls)
      const tp = now()
      const cp = prove(pp, `${SEED}/${SET}/b/${cls}/${a}`, spec)
      const prMs = now() - tp
      const recs = B.buildBody(pp, cp.proof, cp.v0)
      let hit = ''
      if (spec.kind === 'fri_A') {
        const set = new Set(spec.leaves), dep = pp.depth(spec.round)
        hit = 0
        for (let q = 0; q < pp.t; q++) if (set.has(Number(wordToBig(recs[L.Q(q)]) % (2n ** BigInt(dep))))) hit++
      }
      const where = JSON.stringify(spec.kind === 'fri_A' ? { ...spec, leaves: spec.leaves.length } : spec)
      await one(n++, cls, cp.publics, cp.statement, recs, 'cheat', where, { prove_ms: prMs.toFixed(0), cheat: where, cheat_hit_queries: hit })
    }
    say(`.. class ${cls} done, ${((now() - t0) / 1000).toFixed(0)} s`)
  }
  const tbl = csv(`e16b_${SET}_by_cell`, ['class_cell', 'n', 'gate_false', 'ref_reject', 'gate_false_ref_accepts', 'both', 'neither'])
  for (const [k, b] of Object.entries(byCell).sort()) tbl({ class_cell: k, n: b.n, gate_false: b.gateFalse, ref_reject: b.refReject, gate_false_ref_accepts: b.falseButRefAccepts, both: b.both, neither: b.neither })
  const ctb = csv(`e16b_${SET}_classes`, ['class', 'n', 'with_false_gate', 'refuted', 'ref_rejects', 'accepted_by_both', 'first_false_gate_kind', 'false_gate_kinds', 'verifySTARK_codes'])
  const fmt = o => Object.entries(o).sort((a, b) => b[1] - a[1]).map(([k, v]) => `${k}:${v}`).join(' ')
  for (const cls of CHEATS) { const k = byClass[cls]; if (k) ctb({ class: cls, n: k.n, with_false_gate: k.withFalse, refuted: k.refuted, ref_rejects: k.refReject, accepted_by_both: k.neither, first_false_gate_kind: fmt(k.first), false_gate_kinds: fmt(k.kinds), verifySTARK_codes: fmt(k.refCodes) }) }
  say(`by cell: ${JSON.stringify(byCell)}`)
  say(`by class: ${JSON.stringify(byClass)}`)
  say(`e16b_mutations ${NMUT}`)
  say(`e16b_cheating_proofs ${n - NMUT}`)
  say(`e16b_total ${tot.n}`)
  say(`e16b_with_false_gate ${tot.withFalse}`)
  say(`e16b_no_false_gate ${tot.noFalse}`)
  say(`e16b_ref_rejects ${tot.refReject}`)
  say(`e16b_objections ${tot.objections}`)
  say(`e16b_accepted ${tot.accepted}`)
  say(`e16b_mirror_mismatch ${tot.mirror}`)
  say(`e16b_unchanged ${tot.unchanged}`)
  say(`e16b_T1_exceptions ${tot.T1}`)
  say(`e16b_T2_exceptions ${tot.T2}`)
  say(`e16b_T3_exceptions ${tot.T3}`)
  say(`e16b_lemma_exceptions ${tot.lemma}`)
  say(`e16b_seconds ${((now() - t0) / 1000).toFixed(1)}`)
}

// ====================================================================================================== E16c
const ATTACKS = ['true_gate', 'path_length', 'node_as_record', 'byte_changed', 'wrong_length', 'index_out_of_range', 'other_record', 'wrong_order', 'wrong_count', 'other_kind']
const CR_ATTACKS = { reveal_without_commit: ['NoCommitment'], reveal_by_other_sender: ['NoCommitment'], reveal_same_block: ['RevealTooEarly'], reveal_after_window: ['RevealClosed'], wrong_salt: ['NoCommitment'], other_gate_than_committed: ['NoCommitment'] }
function pathFrom (tree, lvl, node) { const out = []; let i = node; for (let dd = lvl; dd < tree.length - 1; dd++) { out.push(tree[dd][i ^ 1]); i >>= 1 } return out }
function attack (rnd, hb, gate, kind) {
  const o = B.honestOpenings(pp, gate, hb.recs, hb.tree)
  const reads = B.gateReads(pp, gate)
  const slots = o.recs.map((_, i) => i)
  let recs = o.recs.map(b => b.slice()), per = o.per.map(p => p.slice()), idx = idxOf(gate), gk = B.GATE[gate.kind], note = ''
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
      const a = pick(slots), ix = reads[a], lvl = 1 + rnd.int(pp.h - 1), node = ix >> lvl, len = recs[a].length
      recs[a] = len === 32 ? hb.tree[lvl][node] : concat(hb.tree[lvl - 1][2 * node], hb.tree[lvl - 1][2 * node + 1])
      const up = pathFrom(hb.tree, lvl, node)
      const pad = []; while (pad.length + up.length < pp.h) pad.push(len === 32 ? hb.tree[lvl - 1][(node << 1) ^ 1] : rnd.word())
      per[a] = pad.concat(up)
      note = `slot ${a} level ${lvl} node ${node}`
      break
    }
    case 'byte_changed': { const a = pick(slots), at = rnd.int(recs[a].length); recs[a] = flip(recs[a], at, rnd.nonZeroByte()); note = `slot ${a} byte ${at}`; break }
    case 'wrong_length': {
      const a = pick(slots), v = pick(['+1', '-1', '+32', '-32'])
      if (v[0] === '+') recs[a] = concat(recs[a], new Uint8Array(Number(v.slice(1))).map(() => rnd.byte()))
      else recs[a] = recs[a].slice(0, -Number(v.slice(1)))
      note = `slot ${a} ${v}`
      break
    }
    case 'index_out_of_range': {
      const huge = [(1n << 256n) - 1n, 1n << 255n, 1n << 64n, 1n << 32n]
      const bad = w => pick([BigInt(w), BigInt(w) + 1n, BigInt(w) * 2n, ...huge])
      const k = gate.kind
      if (k === 'T' || k === 'PATH') idx = rnd.int(3) === 0 ? { q: k === 'T' ? bad(1) : idx.q, r: idx.r } : { q: idx.q, r: rnd.int(2) ? 0n : bad(pp.M) }
      else if (k === 'FOLD') idx = rnd.int(2) ? { q: bad(pp.t), r: idx.r } : { q: idx.q, r: bad(pp.M) }
      else if (perQueryKind(k)) idx = rnd.int(2) ? { q: bad(pp.t), r: 0 } : { q: idx.q, r: bad(1) }
      else idx = rnd.int(2) ? { q: bad(1), r: 0 } : { q: 0, r: bad(1) }
      note = `q ${idx.q} r ${idx.r}`
      break
    }
    case 'other_record': {
      if (rnd.int(3) === 0 && (perQueryKind(gate.kind) || gate.kind === 'T')) {
        if (gate.kind === 'T') { let r; do r = 1 + rnd.int(pp.M - 1); while (r === gate.r && pp.M > 2); idx = { q: 0, r } }
        else if (gate.kind === 'PATH') { let q, r; do { q = rnd.int(pp.t); r = 1 + rnd.int(pp.M - 1) } while (q === gate.q && r === gate.r); idx = { q, r } }
        else if (gate.kind === 'FOLD') { let q, r; do { q = rnd.int(pp.t); r = rnd.int(pp.M) } while (q === gate.q && r === gate.r); idx = { q, r } }
        else { let q; do q = rnd.int(pp.t); while (q === gate.q); idx = { q, r: 0 } }
        note = `claims ${idx.q},${idx.r}`
        break
      }
      const a = pick(slots), ix = reads[a], len = recs[a].length
      const lens = B.recordLengths(pp)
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
    case 'wrong_count': {
      if (recs.length > 1 && rnd.int(2)) { const a = pick(slots); recs.splice(a, 1); per.splice(a, 1); note = `drop slot ${a}` }
      else { const j = rnd.int(pp.m); recs.push(hb.recs[j]); per.push(merklePath(hb.tree, j)); note = `extra record ${j}` }
      break
    }
    case 'other_kind': {
      const v = rnd.int(4)
      if (v === 0) gk = pick([0, 14, 15, 255])
      else { let x; do x = 1 + rnd.int(13); while (x === gk); gk = x }
      const nk = B.GATE_NAME[gk]
      if (nk) idx = { q: perQueryKind(nk) ? rnd.int(pp.t) : 0, r: (nk === 'T' || nk === 'PATH') ? 1 + rnd.int(pp.M - 1) : nk === 'FOLD' ? rnd.int(pp.M) : 0 }
      note = `claims kind ${gk} (${nk ?? 'unknown'}) q ${idx.q} r ${idx.r}`
      break
    }
    default: throw new Error('attack ' + kind)
  }
  return { kind: gk, idx, recs, paths: per.flat(), note }
}

async function e16c () {
  const per = PILOT ? 16 : 200
  const rnd = prng(`veto-stark/e16c/${SEED}/${SET}`)
  const hb = honest('c')
  const d = await deploy(pp, opts), c = client(d)
  const id = headerId(hb.statement, hb.C)
  const row = csv(`e16c_${SET}`, ['n', 'gate', 'kind', 'attack', 'note', 'commit', 'evm', 'mirror', 'expected', 'accepted'])
  const res = {}
  let accepted = 0, total = 0, mm = 0, crWrong = 0, commitFail = 0, n = 0
  const allAtt = [...ATTACKS, ...Object.keys(CR_ATTACKS)]
  await d.trial(async () => {
    d.setBlock(1)
    const p = await c.post(hb); if (!p.ok) throw new Error('post ' + p.error)
    for (const kind of GATE_KINDS) {
      const pool = B.allGates(pp).filter(g => g.kind === kind)
      const atks = allAtt.filter(a => !(a === 'wrong_order' && B.gatePlan(pp, pool[0]).length < 2))
      for (let i = 0; i < per; i++) {
        const gate = pool[rnd.int(pool.length)], a = atks[i % atks.length]
        const isCR = a in CR_ATTACKS
        const x = attack(rnd, hb, gate, isCR ? 'true_gate' : a)
        await d.trial(async () => {
          let r, cm = 'none'
          const salt = c.newSalt()
          d.setBlock(2)
          if (!isCR) { const o = await c.object(id, x.kind, x.idx, x.recs, x.paths); r = o.reveal; cm = o.commit.ok ? 'ok' : o.commit.error; if (!o.commit.ok) commitFail++ }
          else if (a === 'reveal_without_commit') { d.setBlock(2 + rnd.int(50)); r = await c.reveal(id, x.kind, x.idx, x.recs, x.paths, salt) }
          else if (a === 'reveal_by_other_sender') { const cc = await c.commit(id, commitmentOf(id, x.kind, x.idx, OBJECTOR, salt)); cm = cc.ok ? 'ok' : cc.error; d.setBlock(3); r = await c.reveal(id, x.kind, x.idx, x.recs, x.paths, salt, rnd.pick([COPIER, OTHER, PROVER])) }
          else if (a === 'reveal_same_block') { const cc = await c.commit(id, commitmentOf(id, x.kind, x.idx, OBJECTOR, salt)); cm = cc.ok ? 'ok' : cc.error; r = await c.reveal(id, x.kind, x.idx, x.recs, x.paths, salt) }
          else if (a === 'reveal_after_window') { const cc = await c.commit(id, commitmentOf(id, x.kind, x.idx, OBJECTOR, salt)); cm = cc.ok ? 'ok' : cc.error; d.setBlock(2 + REVEAL + 1 + rnd.int(20)); r = await c.reveal(id, x.kind, x.idx, x.recs, x.paths, salt) }
          else if (a === 'wrong_salt') { const cc = await c.commit(id, commitmentOf(id, x.kind, x.idx, OBJECTOR, salt)); cm = cc.ok ? 'ok' : cc.error; d.setBlock(3); r = await c.reveal(id, x.kind, x.idx, x.recs, x.paths, flip(salt, rnd.int(32), rnd.nonZeroByte())) }
          else { const others = B.allGates(pp).filter(y => B.gateName(y) !== B.gateName(gate)), g2 = others[rnd.int(others.length)]; const cc = await c.commit(id, commitmentOf(id, g2.kind, idxOf(g2), OBJECTOR, salt)); cm = cc.ok ? 'ok' : cc.error; d.setBlock(3); r = await c.reveal(id, x.kind, x.idx, x.recs, x.paths, salt) }
          const evm = r.ok ? 'ACCEPT' : r.error
          let mirror = '', expected = ''
          if (!isCR) { mirror = B.judgeObjection(pp, hb.statement, hb.C, x.kind, x.idx.q, x.idx.r, x.recs, x.paths); if (mirror !== evm) mm++ } else { expected = CR_ATTACKS[a].join('|'); if (!CR_ATTACKS[a].includes(evm)) { crWrong++; say(`CR UNEXPECTED ${a} ${B.gateName(gate)}: ${evm}`) } }
          total++; if (r.ok) { accepted++; say(`ACCEPTED ${a} ${B.gateName(gate)} ${x.note}`) }
          const key = kind + '/' + a; (res[key] ??= {}); res[key][evm] = (res[key][evm] ?? 0) + 1
          row({ n: n++, gate: B.gateName(gate), kind, attack: a, note: x.note, commit: cm, evm, mirror, expected, accepted: r.ok ? 1 : 0 })
        })
      }
    }
  })
  const tbl = csv(`e16c_${SET}_summary`, ['kind', 'attack', 'outcomes'])
  for (const [k, v] of Object.entries(res)) { const [kind, a] = k.split('/'); tbl({ kind, attack: a, outcomes: Object.entries(v).map(([e, k2]) => `${e}:${k2}`).join(' ') }) }
  say(`outcomes: ${JSON.stringify(res)}`)
  say(`e16c_attempts ${total}`)
  say(`e16c_per_kind ${per}`)
  say(`e16c_gate_kinds ${GATE_KINDS.length}`)
  say(`e16c_commit_failed ${commitFail}`)
  say(`e16c_mirror_mismatch ${mm}`)
  say(`e16c_cr_wrong_error ${crWrong}`)
  say(`e16c_T4_accepted ${accepted}`)

  // commit-reveal misuse against a FALSE header (where a correct reveal by the committer is accepted)
  const cp = prove(pp, `${SEED}/${SET}/c/false`, { kind: 'bad_step', step: 1, col: 0, quotient: 'truncate' })
  const frecs = B.buildBody(pp, cp.proof, cp.v0), fc = B.commit(pp, frecs), fg = B.evalGates(pp, cp.statement, frecs)
  const fb = { statement: cp.statement, recs: frecs, C: fc.C, tree: fc.tree }, fid = headerId(fb.statement, fb.C)
  say(`commit-reveal on a false header: bad_step (ii), false gates ${fg.map(B.gateName).join(' ')}`)
  const crRow = csv(`e16c_${SET}_commit_reveal`, ['n', 'attack', 'gate', 'result', 'allowed', 'accepted', 'wrong_error'])
  const crRes = {}
  let crN = 0, crAcc = 0, crW2 = 0, ctlN = 0, ctlFail = 0
  const rec = (a, g, r, allowed) => {
    const out = r.ok ? 'ACCEPT' : r.error, wr = !r.ok && !allowed.includes(r.error) ? 1 : 0
    crAcc += r.ok ? 1 : 0; crW2 += wr
    const b = crRes[a] ??= {}; b[out] = (b[out] ?? 0) + 1
    crRow({ n: crN++, attack: a, gate: B.gateName(g), result: out, allowed: allowed.join('|'), accepted: r.ok ? 1 : 0, wrong_error: wr })
    if (r.ok || wr) say(`CR-FALSE UNEXPECTED ${a}: ${out}`)
  }
  const control = (name, r, want) => { ctlN++; const ok = want === 'ok' ? r.ok : (!r.ok && r.error === want); if (!ok) { ctlFail++; say(`CONTROL FAILED ${name}: want ${want} got ${r.ok ? 'ok' : r.error}`) } }
  const g = fg[0], o = B.honestOpenings(pp, g, fb.recs, fb.tree), cOf = (from, salt, gg = g) => commitmentOf(fid, gg.kind, idxOf(gg), from, salt)
  const onFalse = fn => d.trial(async () => { d.setBlock(1); const p = await c.post(fb); if (!p.ok) throw new Error('post ' + p.error); return fn() })
  const reps = PILOT ? 2 : 10
  for (let i = 0; i < reps; i++) {
    await onFalse(async () => { d.setBlock(2); rec('reveal_without_commitment', g, await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, c.newSalt()), ['NoCommitment']) })
    await onFalse(async () => { const s = c.newSalt(); d.setBlock(2); control('commit', await c.commit(fid, cOf(OBJECTOR, s)), 'ok'); d.setBlock(3); rec('copier_front_runs_reveal', g, await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, s, COPIER), ['NoCommitment']); control('honest reveal after the copier', await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, s), 'ok') })
    await onFalse(async () => { const s = c.newSalt(); d.setBlock(2); control('commit', await c.commit(fid, cOf(OBJECTOR, s)), 'ok'); rec('reveal_same_block', g, await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, s), ['RevealTooEarly']) })
    await onFalse(async () => { const s = c.newSalt(); d.setBlock(2); control('commit', await c.commit(fid, cOf(OBJECTOR, s)), 'ok'); d.setBlock(2 + REVEAL + 1 + i); rec('reveal_after_window', g, await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, s), ['RevealClosed']) })
    await onFalse(async () => { const s = c.newSalt(); d.setBlock(2); control('commit', await c.commit(fid, cOf(OBJECTOR, s)), 'ok'); d.setBlock(3); rec('wrong_salt', g, await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, flip(s, i % 32, 1)), ['NoCommitment']) })
    await onFalse(async () => { const s = c.newSalt(), g2 = { kind: 'PUB' }; d.setBlock(2); control('commit', await c.commit(fid, cOf(OBJECTOR, s, g2)), 'ok'); d.setBlock(3); rec('reveal_other_gate_than_committed', g, await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, s), ['NoCommitment']) })
    await onFalse(async () => { d.setBlock(D0 + 1 + i); rec('commit_after_deadline', g, await c.commit(fid, cOf(OBJECTOR, c.newSalt())), ['WindowClosed']) })
    await onFalse(async () => { d.setBlock(D0 + 1 + i); const s = c.newSalt(), yb = { statement: fb.statement, C: flip(fb.C, 0, 1) }; control('post another claim', await c.post(yb, OTHER), 'ok'); control('commit through the other claim', await c.commit(headerId(yb.statement, yb.C, OTHER), cOf(OBJECTOR, s)), 'ok'); d.setBlock(D0 + 2 + i); rec('commit_through_other_claim_after_deadline', g, await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, s), ['NoCommitment']) })
    await onFalse(async () => { const s1 = c.newSalt(), s2 = c.newSalt(); d.setBlock(2); control('commit 1', await c.commit(fid, cOf(OBJECTOR, s1)), 'ok'); control('commit 2', await c.commit(fid, cOf(OTHER, s2), OTHER), 'ok'); d.setBlock(3); control('reveal 1', await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, s1), 'ok'); rec('reveal_after_refutation', g, await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, s2, OTHER), ['AlreadySettled']) })
    await onFalse(async () => { const s = c.newSalt(); d.setBlock(D0); control('commit at the deadline', await c.commit(fid, cOf(OBJECTOR, s)), 'ok'); d.setBlock(D0 + REVEAL); control('settle at deadline + revealWindow', await c.settle(fid), 'WindowOpen'); const c0 = await d.credit(OBJECTOR); control('reveal at commit + revealWindow', await c.reveal(fid, g.kind, idxOf(g), o.recs, o.paths, s), 'ok'); ctlN++; if ((await d.credit(OBJECTOR)) - c0 !== HALF) { ctlFail++; say('CONTROL FAILED bounty') } })
  }
  say(`commit-reveal (false header) outcomes: ${JSON.stringify(crRes)}`)
  say(`e16c_cr_attempts ${crN}`)
  say(`e16c_cr_accepted ${crAcc}`)
  say(`e16c_cr_false_wrong_error ${crW2}`)
  say(`e16c_cr_controls ${ctlN}`)
  say(`e16c_cr_controls_failed ${ctlFail}`)
}

// ====================================================================================================== E16d
async function e16d () {
  const sources = PILOT ? ['ii_bad_step_lowdeg', 'mutation'] : ['i_bad_step', 'ii_bad_step_lowdeg', 'iii_wrong_output', 'iv_ood_lie', 'v_deep_mismatch', 'fri_B', 'mutation']
  const rnd = prng(`veto-stark/e16d/${SEED}/${SET}`)
  const d = await deploy(pp, opts), c = client(d)
  const row = csv(`e16d_${SET}`, ['game', 'source', 'mode', 'false_gates', 'ref', 'steps', 'refuted', 'settle_attempts', 'settle_ok', 'rebuilt_matches_C', 'objected_gate', 'objector_net_wei', 'prover_net_wei', 'objector_gas_cancun', 'prover_gas_cancun'])
  let games = 0, notRefuted = 0, falseSettled = 0, rebuildFailed = 0, controlFailed = 0, econ = 0
  const hb = honest('d')
  const sumGas = txs => txs.reduce((a, r) => a + r.tx_cancun, 0)
  async function play (src, mode, b, fg, refCode) {
    const id = headerId(b.statement, b.C)
    return d.trial(async () => {
      const steps = [], settles = [], objTx = [], provTx = []
      const st = (name, r) => { steps.push(`${name}:${r.ok ? 'ok' : r.error}`); return r }
      const trySettle = async blk => { d.setBlock(blk); const r = await c.settle(id); settles.push(`${blk}:${r.ok ? 'ok' : r.error}`); provTx.push(r); return r }
      const o0 = await d.balance(OBJECTOR), p0 = await d.balance(PROVER)
      d.setBlock(1); provTx.push(st('post', await c.post(b)))
      d.setBlock(2)
      const demanded = mode === 'never' ? range(Math.min(64, pp.m)) : range(pp.m)
      for (const js of chunks(demanded, 64)) objTx.push(st('demand', await c.demand(id, js)))
      await trySettle(3)
      let refuted = false, rebuilt = '', gname = ''
      if (mode === 'never') {
        await trySettle(2 + RW + 1)
        await trySettle(D0 + REVEAL + 1)
        d.setBlock(D0 + REVEAL + 1)
        const f = st('forfeit', await c.forfeit(id, 0)); objTx.push(f); refuted = f.ok
        objTx.push(st('reclaim', await c.reclaim(id)))
        await trySettle(D0 + REVEAL + 2)
        await trySettle(1000000)
      } else {
        d.setBlock(3)
        const known = []
        for (const js of chunks(range(pp.m), 64)) {
          const s = st('supply', await c.supply(id, ...supplyArgs(b, js))); provTx.push(s)
          for (const lg of s.logs) { const [, topics, data] = lg; const j = Number(wordToBig(topics[2])); const off = Number(wordToBig(data, 0)), len = Number(wordToBig(data, off)); known[j] = data.slice(off + 32, off + 32 + len) }
        }
        const complete = known.length === pp.m && known.every(x => x)
        const tr = complete ? B.commit(pp, known) : null
        rebuilt = tr && eqBytes(tr.C, b.C) ? 1 : 0
        if (!rebuilt) rebuildFailed++
        await trySettle(4)
        if (complete) {
          const fgo = B.evalGates(pp, b.statement, known)
          if (fgo.length) {
            const gg = fgo[0], oo = B.honestOpenings(pp, gg, known, tr.tree)
            gname = B.gateName(gg)
            d.setBlock(4)
            const ob = await c.object(id, gg.kind, idxOf(gg), oo.recs, oo.paths)
            objTx.push(st('commit', ob.commit), st('reveal ' + gname, ob.reveal))
            refuted = ob.reveal.ok
          }
        }
        await trySettle(6)
        await trySettle(3 + WINDOW + REVEAL + 1)
        await trySettle(1000000)
        objTx.push(st('reclaim', await c.reclaim(id)))
      }
      objTx.push(st('withdraw objector', await c.withdraw(OBJECTOR)))
      await c.withdraw(PROVER)
      const settleOk = settles.filter(s => s.endsWith(':ok')).length
      const on = (await d.balance(OBJECTOR)) - o0
      if (on !== HALF) { econ++; say(`ECON objector net ${on} != bond/2 (${src} ${mode})`) }
      return { refuted, settles, settleOk, rebuilt, gname, steps, on, pn: (await d.balance(PROVER)) - p0, og: sumGas(objTx), pg: sumGas(provTx) }
    })
  }
  for (const src of sources) {
    let b, fg, ref
    if (src === 'mutation') {
      for (;;) {
        const off = rnd.int(B.bodyOffsets(pp)[pp.m]), cc = B.cellAt(pp, off)
        const recs = withRec(hb.recs, cc.index, flip(hb.recs[cc.index], cc.rel, rnd.nonZeroByte()))
        fg = B.evalGates(pp, hb.statement, recs); ref = refOf(hb.publics, recs)
        if (fg.length && !ref.ok) { const cm = B.commit(pp, recs); b = { statement: hb.statement, recs, C: cm.C, tree: cm.tree, where: `rec ${cc.index} byte ${cc.rel} (${cc.cell})` }; break }
      }
    } else {
      for (let a = 0; ; a++) {
        const cp = prove(pp, `${SEED}/${SET}/d/${src}/${a}`, cheatSpec(rnd, src))
        const recs = B.buildBody(pp, cp.proof, cp.v0)
        fg = B.evalGates(pp, cp.statement, recs); ref = refOf(cp.publics, recs)
        if (fg.length) { const cm = B.commit(pp, recs); b = { statement: cp.statement, recs, C: cm.C, tree: cm.tree, where: src }; break }
      }
    }
    for (const mode of ['never', 'answers_all']) {
      const r = await play(src, mode, b, fg, ref.code)
      games++
      if (!r.refuted) { notRefuted++; say(`GAME NOT REFUTED ${src} ${mode}: ${r.steps.join(' ')}`) }
      falseSettled += r.settleOk
      if (r.settleOk) say(`FALSE HEADER SETTLED ${src} ${mode}: ${r.settles.join(' ')}`)
      row({ game: games, source: src, mode, false_gates: fg.length, ref: ref.code, steps: r.steps.join(' '), refuted: r.refuted ? 1 : 0, settle_attempts: r.settles.join(' '), settle_ok: r.settleOk, rebuilt_matches_C: r.rebuilt, objected_gate: r.gname, objector_net_wei: r.on, prover_net_wei: r.pn, objector_gas_cancun: r.og, prover_gas_cancun: r.pg })
      say(`game ${games} ${src} ${mode} (${b.where}): refuted ${r.refuted} settles ${r.settles.join(' ')} objected ${r.gname} objector net ${r.on}`)
    }
  }
  // control: an honest prover that withholds and answers every demand settles, and the objector finds no false gate
  {
    const id = headerId(hb.statement, hb.C)
    await d.trial(async () => {
      d.setBlock(1); await c.post(hb)
      d.setBlock(2); for (const js of chunks(range(pp.m), 64)) await c.demand(id, js)
      d.setBlock(3)
      const known = []
      for (const js of chunks(range(pp.m), 64)) { const s = await c.supply(id, ...supplyArgs(hb, js)); for (const lg of s.logs) { const [, topics, data] = lg; const j = Number(wordToBig(topics[2])); const off = Number(wordToBig(data, 0)), len = Number(wordToBig(data, off)); known[j] = data.slice(off + 32, off + 32 + len) } }
      const fgo = B.evalGates(pp, hb.statement, known)
      d.setBlock(3 + WINDOW + REVEAL + 1)
      const s = await c.settle(id)
      const ok = fgo.length === 0 && s.ok
      if (!ok) { controlFailed++; say(`CONTROL FAILED honest game: false gates ${fgo.length} settle ${s.ok ? 'ok' : s.error}`) }
      row({ game: 'control', source: 'honest', mode: 'answers_all', false_gates: fgo.length, ref: 'accept', steps: '', refuted: 0, settle_attempts: `${3 + WINDOW + REVEAL + 1}:${s.ok ? 'ok' : s.error}`, settle_ok: s.ok ? 1 : 0, rebuilt_matches_C: B.commit(pp, known).C && eqBytes(B.commit(pp, known).C, hb.C) ? 1 : 0 })
    })
  }
  say(`e16d_games ${games}`)
  say(`e16d_not_refuted ${notRefuted}`)
  say(`e16d_false_settled ${falseSettled}`)
  say(`e16d_rebuild_failed ${rebuildFailed}`)
  say(`e16d_control_failed ${controlFailed}`)
  say(`e16d_objector_not_paid_half_bond ${econ}`)
}

// ====================================================================================================== E16e
async function e16e () {
  const hb = honest('e')
  const d = await deploy(pp, opts), c = client(d)
  const id = headerId(hb.statement, hb.C)
  const bodyBytes = B.serializeBody(hb.recs).length
  const proofSer = serializeProof(hb.pr.proof), pcb = calldataBytes(hex(proofSer))
  const proofBytes = conventionalProofBytes(pp)
  const meta = csv(`e16e_${SET}_meta`, ['set', 'logn', 'n', 'rho', 'N', 'kappa', 'M', 'D', 't', 'g', 'width', 'constraints', 'chunks', 'johnson_bits', 'capacity_bits', 'm', 'h', 'gate_instances', 'max_records_per_gate', 'body_bytes', 'blobs', 'proof_bytes', 'proof_zero', 'proof_nonzero', 'floor_7976', 'floor_7623', 'proof_std_calldata', 'prove_s', 'grind_tries', 'build_ms', 'commit_ms', 'runtime_bytes', 'deploy_exec', 'prover_timing'])
  const maxRec = Math.max(...B.allGates(pp).map(g => B.gatePlan(pp, g).length))
  meta({ set: SET, logn: pp.logn, n: pp.n, rho: `1/${pp.blowup}`, N: pp.N, kappa: pp.kappa, M: pp.M, D: pp.D, t: pp.t, g: pp.g, width: AIR.W, constraints: AIR.NCONS, chunks: AIR.NCHUNK, johnson_bits: pp.t * pp.rateBits / 2 + pp.g, capacity_bits: pp.t * pp.rateBits + pp.g, m: pp.m, h: pp.h, gate_instances: B.allGates(pp).length, max_records_per_gate: maxRec, body_bytes: bodyBytes, blobs: Math.ceil(bodyBytes / BLOB), proof_bytes: proofBytes, proof_zero: pcb.zero, proof_nonzero: pcb.nonzero, floor_7976: 21000 + 64 * proofBytes, floor_7623: 21000 + 40 * pcb.nonzero + 10 * pcb.zero, proof_std_calldata: 16 * pcb.nonzero + 4 * pcb.zero, prove_s: (hb.ms.prove / 1000).toFixed(1), grind_tries: hb.pr.grindTries, build_ms: hb.ms.build.toFixed(1), commit_ms: hb.ms.commit.toFixed(1), runtime_bytes: d.runtimeBytes, deploy_exec: d.deployGas, prover_timing: JSON.stringify(Object.fromEntries(Object.entries(hb.pr.timing).map(([k, v]) => [k, Math.round(v)]))) })
  say(`m ${pp.m} h ${pp.h} body ${bodyBytes} blobs ${Math.ceil(bodyBytes / BLOB)} proof ${proofBytes} (serialized ${proofSer.length}, zero ${pcb.zero}) prove_s ${(hb.ms.prove / 1000).toFixed(1)} timing ${JSON.stringify(hb.pr.timing)}`)
  if (proofSer.length !== proofBytes) say(`WARNING serialized proof ${proofSer.length} != conventionalProofBytes ${proofBytes}`)
  const row = csv(`e16e_${SET}`, ['set', 'tx', 'detail', 'gate', 'r', 'q', 'n', 'ok', 'error', 'exec', 'refund', 'bytes', 'zero', 'nonzero', 'std', 'tx_cancun', 'tx_prague', 'tx_7976'])
  let bad = 0, rows = 0
  const put = (tx, detail, r, extra = {}) => { rows++; const want = extra.expectFail; delete extra.expectFail; if (want ? (r.ok || r.error !== want) : !r.ok) { bad++; say(`FAILED ${tx} ${detail}: ${r.ok ? 'ok' : r.error}`) } row({ set: SET, tx, detail, ok: r.ok ? 1 : 0, error: r.error, exec: r.exec, refund: r.refund, bytes: r.bytes, zero: r.zero, nonzero: r.nonzero, std: r.std, tx_cancun: r.tx_cancun, tx_prague: r.tx_prague, tx_7976: r.tx_7976, gate: '', r: '', q: '', n: '', ...extra }) }
  await d.trial(async () => {
    d.setBlock(1); put('post', '', await c.post(hb))
    d.setBlock(D0 + REVEAL + 1); put('settle', 'no demands', await c.settle(id))
    put('withdraw', 'prover after settle', await c.withdraw(PROVER))
  })
  const spread = n => Array.from({ length: n }, (_, i) => Math.floor(i * pp.m / n))
  for (const Bn of [1, 16, 64]) {
    await d.trial(async () => {
      const js = spread(Bn)
      d.setBlock(1); await c.post(hb)
      d.setBlock(2); put('demand', `batch ${Bn}`, await c.demand(id, js), { n: Bn })
      d.setBlock(3); put('supply', `batch ${Bn}`, await c.supply(id, ...supplyArgs(hb, js)), { n: Bn })
      d.setBlock(3 + WINDOW + REVEAL + 1); put('settle', `after ${Bn} supplied`, await c.settle(id), { n: Bn })
    })
  }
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
  await d.trial(async () => {
    d.setBlock(1); await c.post(hb)
    const js = spread(65), inJs = new Set(js), other = range(pp.m).find(j => !inJs.has(j))
    d.setBlock(2); await c.demand(id, js); await c.demand(id, [other], { from: OTHER })
    d.setBlock(3); await c.supply(id, ...supplyArgs(hb, js.slice(1)))
    d.setBlock(2 + RW + 1)
    put('forfeit', 'refutes the header', await c.forfeit(id, js[0]))
    put('forfeit', 'after refutation (v4: refused)', await c.forfeit(id, other, OTHER), { expectFail: 'AlreadySettled' })
    put('reclaim', '1 demand bond', await c.reclaim(id, OTHER), { n: 1 })
    put('reclaim', '65 demand bonds', await c.reclaim(id), { n: 65 })
    put('withdraw', 'objector credit', await c.withdraw(OBJECTOR))
  })
  await d.trial(async () => {
    d.setBlock(1); await c.post(hb)
    const js = spread(64)
    d.setBlock(2); await c.demand(id, [js[js.length - 1]], { from: OTHER })
    put('demand', 'batch 64, 1 already demanded (v4: skipped)', await c.demand(id, js), { n: 64 })
  })
  // one commit + one accepted reveal per gate instance listed, each against a body with a minimal mutation
  const nq = PILOT ? 2 : SET === 'Ss' ? pp.t : 16
  const qs = Array.from({ length: nq }, (_, i) => Math.floor(i * pp.t / nq))
  const targets = [{ kind: 'PUB' }, { kind: 'TTR' }, { kind: 'TCO' }, { kind: 'TOOD' }]
  for (let r = 1; r < pp.M; r++) targets.push({ kind: 'T', r })
  targets.push({ kind: 'FIN' }, { kind: 'AIR' })
  for (const q of qs) targets.push({ kind: 'QI', q }, { kind: 'TPATH', q }, { kind: 'CPATH', q }, { kind: 'DEEP', q })
  for (let r = 1; r < pp.M; r++) for (const q of qs) targets.push({ kind: 'PATH', q, r })
  for (let r = 0; r < pp.M; r++) for (const q of qs) targets.push({ kind: 'FOLD', q, r })
  let first = true
  for (const g of targets) {
    let i, at
    switch (g.kind) {
      case 'PUB': i = L.PUB; at = 95; break
      case 'TTR': i = L.ST; at = 63; break
      case 'TCO': i = L.SC; at = 63; break
      case 'TOOD': i = L.OOD; at = 32 * (pp.NOOD + 2) - 1; break
      case 'T': i = L.S(g.r); at = 63; break
      case 'FIN': i = L.FIN; at = 32 * pp.D + 31; break
      case 'AIR': i = L.OOD; at = 32 * (pp.NOOD - 1) + 31; break
      case 'QI': i = L.Q(g.q); at = 31; break
      case 'TPATH': i = L.TB(g.q); at = 31; break
      case 'CPATH': i = L.CB(g.q); at = 31; break
      case 'DEEP': i = L.V(g.q, 0); at = 31; break
      case 'PATH': i = L.B(g.q, g.r); at = 31; break
      case 'FOLD': i = L.V(g.q, g.r); at = 31; break
    }
    let recs = withRec(hb.recs, i, flip(hb.recs[i], at, 1))
    if (B.gateHolds(pp, hb.statement, recs, g)) recs = withRec(hb.recs, i, flip(hb.recs[i], at + 32, 1))
    if (B.gateHolds(pp, hb.statement, recs, g)) { say('could not falsify ' + B.gateName(g)); bad++; continue }
    const { C, tree } = B.commit(pp, recs), fid = headerId(hb.statement, C), o = B.honestOpenings(pp, g, recs, tree)
    await d.trial(async () => {
      d.setBlock(1); await c.post({ statement: hb.statement, C })
      d.setBlock(2)
      const r = await c.object(fid, g.kind, idxOf(g), o.recs, o.paths)
      if (first) put('commitObjection', '', r.commit)
      put('reveal', B.gateName(g), r.reveal, { gate: g.kind, r: g.r ?? '', q: g.q ?? '' })
      if (first) put('withdraw', 'objector bounty', await c.withdraw(OBJECTOR))
      first = false
    })
  }
  say(`e16e_rows ${rows}`)
  say(`e16e_failed ${bad}`)
}

// ====================================================================================================== E21f
async function e21f () {
  const sources = PILOT ? ['ii_bad_step_lowdeg'] : ['i_bad_step', 'ii_bad_step_lowdeg', 'iii_wrong_output', 'iv_ood_lie', 'v_deep_mismatch', 'mutation']
  const rnd = prng(`veto-stark/e21f/${SEED}/${SET}`)
  const d = await deploy(pp, opts), c = client(d)
  const ADV = OTHER
  const DSIG = 'demands(bytes32,uint256)'
  const stateOf = async (id, j) => Number(wordToBig((await d.view(DSIG, [id, bigToWord(BigInt(j))])).slice(64, 96)))
  const row = csv(`e21f_${SET}`, ['game', 'kind', 'source', 'mode', 'watcher_batches', 'watcher_batches_failed', 'watcher_singles', 'watcher_singles_failed', 'adversary_demands', 'demanded_on_chain', 'refuted', 'refuted_by', 'watcher_paid', 'settle_ok', 'supply_batches', 'supply_failed_unexpected', 'supply_nothing', 'forfeit_ok'])
  let games = 0, notRefuted = 0, falseSettled = 0, coverageFail = 0, unpaid = 0, batchFrontRunMissed = 0, watcherBatchFailed = 0
  let honestGames = 0, honestRefuted = 0, honestNotSettled = 0, honestSupplyBad = 0, honestForfeitOk = 0
  const hb = honest('f')
  const fromLogs = (s, known) => { for (const lg of s.logs) { const [, topics, data] = lg; const j = Number(wordToBig(topics[2])); const off = Number(wordToBig(data, 0)), len = Number(wordToBig(data, off)); known[j] = data.slice(off + 32, off + 32 + len) } }
  async function playFalse (src, mode, b) {
    const id = headerId(b.statement, b.C)
    return d.trial(async () => {
      d.setBlock(1); await c.post(b)
      const mine = new Set(), adv = new Set()
      let wb = 0, wbf = 0, ws = 0, wsf = 0, ad = 0, afr = 0
      d.setBlock(2)
      for (const js of chunks(range(pp.m), 64)) {
        const pick = js[rnd.int(js.length)]
        const a = await c.demand(id, [pick], { from: ADV }); if (a.ok) { adv.add(pick); ad++; afr++ }
        wb++
        const r = await c.demand(id, js)
        if (r.ok) js.forEach(j => { if (!adv.has(j)) mine.add(j) }); else { wbf++; say(`UNEXPECTED batch error ${r.error}`) }
      }
      if (afr !== wb) batchFrontRunMissed++
      watcherBatchFailed += wbf
      d.setBlock(3)
      for (const j of range(pp.m)) {
        if (mine.has(j) || adv.has(j)) continue
        if (rnd.int(4) === 0) { const a = await c.demand(id, [j], { from: ADV }); if (a.ok) { adv.add(j); ad++ } }
        ws++
        const r = await c.demand(id, [j]); if (r.ok) mine.add(j); else wsf++
      }
      let onChain = 0
      for (const j of range(pp.m)) if ((await stateOf(id, j)) === 1) onChain++
      if (onChain !== pp.m) coverageFail++
      let refuted = false, by = '', paid = 0, settleOk = 0
      const trySettle = async blk => { d.setBlock(blk); const r = await c.settle(id); if (r.ok) settleOk++ }
      await trySettle(4)
      const w0 = await d.credit(OBJECTOR)
      if (mode === 'never' || mode === 'answers_adversary_only') {
        if (mode === 'answers_adversary_only') {
          d.setBlock(4)
          for (const js of chunks([...adv], 64)) await c.supply(id, ...supplyArgs(b, js))
        }
        await trySettle(3 + RW)
        d.setBlock(3 + RW + 1)
        const own = [...mine][0]
        const f = await c.forfeit(id, own)
        refuted = f.ok; by = 'forfeit'
        paid = (await d.credit(OBJECTOR)) - w0 === HALF ? 1 : 0
      } else {
        d.setBlock(4)
        const known = []
        for (const js of chunks(range(pp.m), 64)) { const s = await c.supply(id, ...supplyArgs(b, js)); fromLogs(s, known) }
        const complete = known.length === pp.m && known.every(x => x)
        if (complete) {
          const tr = B.commit(pp, known)
          const fgo = B.evalGates(pp, b.statement, known)
          if (fgo.length && eqBytes(tr.C, b.C)) {
            const gg = fgo[0], oo = B.honestOpenings(pp, gg, known, tr.tree)
            d.setBlock(5)
            const ob = await c.object(id, gg.kind, idxOf(gg), oo.recs, oo.paths)
            refuted = ob.reveal.ok; by = 'reveal ' + B.gateName(gg)
            paid = (await d.credit(OBJECTOR)) - w0 === HALF ? 1 : 0
          }
        }
      }
      if (refuted) {
        const r0 = await d.credit(OBJECTOR)
        const rc = await c.reclaim(id)
        if (!rc.ok || (await d.credit(OBJECTOR)) - r0 !== BigInt(mine.size) * DBOND) { paid = 0; say(`RECLAIM WRONG ${src} ${mode}: ${rc.ok ? 'amount' : rc.error}`) }
      }
      await trySettle(D0 + WINDOW + REVEAL + 2)
      await trySettle(1000000)
      return { wb, wbf, ws, wsf, ad, onChain, refuted, by, paid, settleOk }
    })
  }
  for (const src of sources) {
    let b
    if (src === 'mutation') {
      for (;;) {
        const off = rnd.int(B.bodyOffsets(pp)[pp.m]), cc = B.cellAt(pp, off)
        const recs = withRec(hb.recs, cc.index, flip(hb.recs[cc.index], cc.rel, rnd.nonZeroByte()))
        const fg = B.evalGates(pp, hb.statement, recs), ref = refOf(hb.publics, recs)
        if (fg.length && !ref.ok) { const cm = B.commit(pp, recs); b = { statement: hb.statement, recs, C: cm.C, tree: cm.tree, where: `rec ${cc.index} byte ${cc.rel}` }; break }
      }
    } else {
      for (let a = 0; ; a++) {
        const cp = prove(pp, `${SEED}/${SET}/f/${src}/${a}`, cheatSpec(rnd, src))
        const recs = B.buildBody(pp, cp.proof, cp.v0)
        if (B.evalGates(pp, cp.statement, recs).length) { const cm = B.commit(pp, recs); b = { statement: cp.statement, recs, C: cm.C, tree: cm.tree, where: src }; break }
      }
    }
    for (const mode of ['never', 'answers_all', 'answers_adversary_only']) {
      const r = await playFalse(src, mode, b)
      games++
      if (!r.refuted) { notRefuted++; say(`GAME NOT REFUTED ${src} ${mode}`) }
      if (r.settleOk) { falseSettled += r.settleOk; say(`FALSE HEADER SETTLED ${src} ${mode}`) }
      if (!r.paid) { unpaid++; say(`WATCHER NOT PAID ${src} ${mode} ${r.by}`) }
      row({ game: games, kind: 'false', source: src, mode, watcher_batches: r.wb, watcher_batches_failed: r.wbf, watcher_singles: r.ws, watcher_singles_failed: r.wsf, adversary_demands: r.ad, demanded_on_chain: r.onChain, refuted: r.refuted ? 1 : 0, refuted_by: r.by, watcher_paid: r.paid, settle_ok: r.settleOk })
      say(`game ${games} ${src} ${mode}: batches ${r.wbf}/${r.wb} failed, singles ${r.wsf}/${r.ws} failed, adversary ${r.ad}, on chain ${r.onChain}/${pp.m}, refuted ${r.refuted} by ${r.by}, paid ${r.paid}, settles ${r.settleOk}`)
    }
  }
  // F2: honest claim under front-run supplies
  for (const variant of PILOT ? ['first_record'] : ['first_record', 'first_record_and_whole_last_batch']) {
    const id = headerId(hb.statement, hb.C)
    const r = await d.trial(async () => {
      d.setBlock(1); await c.post(hb)
      d.setBlock(2); for (const js of chunks(range(pp.m), 64)) await c.demand(id, js, { from: ADV })
      d.setBlock(3)
      const batches = chunks(range(pp.m), 64)
      let sb = 0, bad = 0, nothing = 0
      for (let i = 0; i < batches.length; i++) {
        const js = batches[i]
        const whole = variant === 'first_record_and_whole_last_batch' && i === batches.length - 1
        await c.supply(id, ...supplyArgs(hb, whole ? js : [js[0]]), ADV)
        sb++
        const s = await c.supply(id, ...supplyArgs(hb, js))
        if (!s.ok) { if (whole && s.error === 'NothingSupplied') nothing++; else { bad++; say(`HONEST SUPPLY FAILED ${variant} batch ${i}: ${s.error}`) } }
      }
      let forfeitOk = 0
      d.setBlock(3 + RW + 1)
      for (const j of range(pp.m)) { const f = await c.forfeit(id, j, ADV); if (f.ok) forfeitOk++ }
      d.setBlock(3 + WINDOW + REVEAL + 1)
      const st = await c.settle(id)
      return { sb, bad, nothing, forfeitOk, settled: st.ok ? 1 : 0, err: st.ok ? '' : st.error }
    })
    honestGames++
    if (r.bad) honestSupplyBad += r.bad
    if (r.forfeitOk) { honestRefuted++; honestForfeitOk += r.forfeitOk }
    if (!r.settled) { honestNotSettled++; say(`HONEST NOT SETTLED ${variant}: ${r.err}`) }
    row({ game: `honest ${variant}`, kind: 'honest', source: 'honest', mode: variant, refuted: r.forfeitOk ? 1 : 0, settle_ok: r.settled, supply_batches: r.sb, supply_failed_unexpected: r.bad, supply_nothing: r.nothing, forfeit_ok: r.forfeitOk })
    say(`honest ${variant}: supply batches ${r.sb}, unexpected failures ${r.bad}, NothingSupplied ${r.nothing}, forfeits ok ${r.forfeitOk}, settled ${r.settled}`)
  }
  say(`e21f_games ${games}`)
  say(`e21f_not_refuted ${notRefuted}`)
  say(`e21f_false_settled ${falseSettled}`)
  say(`e21f_coverage_fail ${coverageFail}`)
  say(`e21f_watcher_unpaid ${unpaid}`)
  say(`e21f_batch_frontrun_missed ${batchFrontRunMissed}`)
  say(`e21f_watcher_batch_failed ${watcherBatchFailed}`)
  say(`e21f_honest_games ${honestGames}`)
  say(`e21f_honest_refuted ${honestRefuted}`)
  say(`e21f_honest_not_settled ${honestNotSettled}`)
  say(`e21f_honest_supply_unexpected ${honestSupplyBad}`)
}

await ({ f: e21f })[SUB]()
say(`e21_seconds ${((now() - tStart) / 1000).toFixed(1)}`)
say('e21_done 1')
