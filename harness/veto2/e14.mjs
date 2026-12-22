// E14: the data-availability game of VetoV2DA (demand / supply / forfeit), hashes only.
//
//   node harness/veto2/e14.mjs <a|b|c|d> <S|Mid|L> <out dir>
//
//   a  functional: an honest prover answers a demand for every record of the body (every kind, every round), then
//      settles; settle is blocked while a demand is open; a gate objection built from supplied records is accepted
//      after the original window because the supply extended it; an unanswered demand is forfeited (refutes, pays
//      the demander); a demand left open when the header is refuted by a gate objection is refunded; a third party
//      may supply; supplied demand bonds are escrowed (paid to the prover at settle, reclaimed by the demanders when
//      the header ends refuted). Every expectation is one check; e14a_failed counts the checks that failed.
//   b  adversarial: wrong supplies, early forfeits, bad demands; every attempt must revert (e14b_accepted) with the
//      predicted error (e14b_wrong_error).
//   c  end-to-end soundness (S): a malicious prover posts a header for a FALSE proof and publishes nothing. (i) it
//      never answers -> forfeit; (i') it answers some demands and then stops -> forfeit; (ii) it answers every demand:
//      the objector reads each record from the Supplied log and its path from the supply calldata, demands in index
//      order and stops as soon as the records of a false gate are known, then objects; (ii-all) the objector demands
//      every record, rebuilds the whole body, and objects. After a refutation the objector reclaims the escrowed bonds
//      of its supplied demands.
//   d  gas: post, settle, demand, supply (every record kind; B and V in every round), forfeit, and the same gate
//      objection on VetoV2 and VetoV2DA (overhead), under the three transaction-gas rules of evm.mjs.
//
// LAB_PILOT=1 reduces the counts and writes to <out dir>/pilot. Seeded (E14_SEED, default 20261220).
// The last line printed is `e14_done 1`; thresholds are printed as metrics, never turned into an exit code.
import { mkdirSync, writeFileSync, appendFileSync } from 'fs'
import { PARAM_SETS, makeParams, prove, verifyRef } from './fri.mjs'
import * as T from './trace.mjs'
import { deploy, compile, demandCalldata, supplyCalldata, forfeitCalldata, reclaimCalldata, decodeSupplied, decodeSupplyCalldata, PROVER, OBJECTOR, OTHER, calldataBytes, txGas } from './evm_da.mjs'
import { prng, merklePath, H } from './hash.mjs'
import { concat, eqBytes, hex } from './field.mjs'

const [SUB, SET, OUT_ARG] = process.argv.slice(2)
if (!['a', 'b', 'c', 'd'].includes(SUB) || !PARAM_SETS[SET] || !OUT_ARG) {
  console.error('usage: node e14.mjs <a|b|c|d> <S|Mid|L> <out dir>'); process.exit(2)
}
const PILOT = process.env.LAB_PILOT === '1'
const OUT = PILOT ? OUT_ARG + '/pilot' : OUT_ARG
mkdirSync(OUT + '/raw', { recursive: true })
const SEED = process.env.E14_SEED ?? '20261220'
const pp = makeParams(PARAM_SETS[SET])
const TAG = `e14${SUB}_${SET}`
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
const WINDOW = 100, BOND = 10n ** 16n, RW = 50, DBOND = 10n ** 15n
const art = compile('VetoV2DA'), artV2 = compile('VetoV2')
say(`== ${TAG} pilot=${PILOT ? 1 : 0} seed=${SEED} pp=${JSON.stringify({ n0: pp.n0, rateBits: pp.rateBits, kappa: pp.kappa, M: pp.M, D: pp.D, t: pp.t, g: pp.g })} m=${pp.m} h=${pp.h} window=${WINDOW} bond=${BOND} responseWindow=${RW} demandBond=${DBOND}`)
say(`== solc ${art.solc} VetoV2DA.sol keccak ${art.sourceKeccak} runtime ${art.runtimeBytes} bytes warnings ${art.warnings.length}; VetoV2.sol keccak ${artV2.sourceKeccak} runtime ${artV2.runtimeBytes} bytes`)

const L = T.layout(pp)
const flip = (bytes, at, x) => { const c = bytes.slice(); c[at] ^= x; return c }
const withRec = (recs, i, v) => { const c = recs.slice(); c[i] = v; return c }
const headerId = (statement, C, from = PROVER) => H(concat(statement, C, new Uint8Array(12), from.bytes))
const kindOf = j => { const x = L.describe(j); return x.kind + (x.r !== undefined && (x.kind === 'V' || x.kind === 'B' || x.kind === 'S') ? x.r : '') }
const opts = { window: WINDOW, bond: BOND, responseWindow: RW, demandBond: DBOND }

function honest (label) {
  const pr = prove(pp, `${SEED}/${SET}/${label}`)
  const recs = T.buildBody(pp, pr.root0, pr.proof)
  const { C, tree } = T.commit(pp, recs)
  return { statement: pr.root0, recs, C, tree }
}
// A false proof: a byte of one cell flipped (cell class `cls`), drawn until verifyRef rejects and some gate is false.
function falseBody (hb, rnd, cls) {
  const offs = T.bodyOffsets(pp)
  for (let tries = 0; tries < 10000; tries++) {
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

// One game client per deployment: thin wrappers, every result with its transaction gas under the three rules.
function client (d) {
  const g = r => ({ ...r, ...txGas(calldataBytes(r.cd), r.exec) })
  return {
    post: async (b, from = PROVER) => g(await d.tx(T.postCalldata(b.statement, b.C), { from, value: d.bond })),
    settle: async id => g(await d.tx(T.settleCalldata(id), { from: PROVER })),
    demand: async (id, j, { from = OBJECTOR, value = d.demandBond } = {}) => g(await d.tx(demandCalldata(id, j), { from, value })),
    supply: async (id, j, record, path, from = PROVER) => g(await d.tx(supplyCalldata(id, j, record, path), { from })),
    forfeit: async (id, j, from = OBJECTOR) => g(await d.tx(forfeitCalldata(id, j), { from })),
    object: async (cd, from = OBJECTOR) => g(await d.tx(cd, { from })),
    reclaim: async (id, js, from = OBJECTOR) => g(await d.tx(reclaimCalldata(id, js), { from }))
  }
}

// ====================================================================================================== E14a
async function e14a () {
  const d = await deploy(pp, opts), c = client(d)
  const hb = honest('a')
  const id = headerId(hb.statement, hb.C)
  const chk = csv(`e14a_${SET}_checks`, ['scenario', 'check', 'ok', 'detail'])
  let checks = 0, failed = 0
  const check = (scenario, name, ok, detail = '') => { checks++; if (!ok) { failed++; say(`CHECK FAILED ${scenario}: ${name} ${detail}`) } chk({ scenario, check: name, ok: ok ? 1 : 0, detail }) }
  const expect = (scenario, name, r, want) => check(scenario, name, want === 'ok' ? r.ok : (!r.ok && r.error === want), `want ${want} got ${r.ok ? 'ok' : r.error}`)

  // A1: every record demanded and supplied, then settle
  const kinds = csv(`e14a_${SET}_supply_by_kind`, ['kind', 'n', 'ok', 'log_matches', 'exec_min', 'exec_max'])
  await d.trial(async () => {
    d.setBlock(1)
    const p0 = await d.balance(PROVER), o0 = await d.balance(OBJECTOR)
    expect('A1', 'post', await c.post(hb), 'ok')
    const by = {}
    for (let j = 0; j < pp.m; j++) {
      d.advance(1)
      const dm = await c.demand(id, j)
      if (!dm.ok) expect('A1', `demand ${j}`, dm, 'ok')
      d.advance(1)
      const s = await c.supply(id, j, hb.recs[j], merklePath(hb.tree, j))
      const ev = s.logs.map(decodeSupplied).find(x => x)
      const match = !!ev && eqBytes(ev.id, id) && ev.j === j && eqBytes(ev.record, hb.recs[j])
      const k = kindOf(j), b = by[k] ??= { n: 0, ok: 0, log: 0, min: Infinity, max: 0 }
      b.n++; if (s.ok) b.ok++; if (match) b.log++
      b.min = Math.min(b.min, s.exec); b.max = Math.max(b.max, s.exec)
      if (!s.ok || !match) check('A1', `supply ${j}`, false, s.error)
    }
    for (const [k, b] of Object.entries(by)) kinds({ kind: k, n: b.n, ok: b.ok, log_matches: b.log, exec_min: b.min, exec_max: b.max })
    const allOk = Object.values(by).every(b => b.ok === b.n && b.log === b.n)
    check('A1', `all ${pp.m} supplies accepted and logged`, allOk, JSON.stringify(Object.fromEntries(Object.entries(by).map(([k, b]) => [k, `${b.ok}/${b.n}`]))))
    const lastSupply = d.block
    expect('A1', 'settle inside the extended window', await c.settle(id), 'WindowOpen')
    d.setBlock(lastSupply + BigInt(WINDOW))
    expect('A1', 'settle at the last block of the extended window', await c.settle(id), 'WindowOpen')
    d.advance(1)
    expect('A1', 'settle after the extended window', await c.settle(id), 'ok')
    const dp = (await d.balance(PROVER)) - p0, dob = (await d.balance(OBJECTOR)) - o0
    check('A1', 'prover net = m * demandBond', dp === BigInt(pp.m) * DBOND, `${dp}`)
    check('A1', 'objector net = -m * demandBond', dob === -BigInt(pp.m) * DBOND, `${dob}`)
    check('A1', 'contract balance 0', (await d.balance(d.contract)) === 0n)
  })

  // A2: settle is blocked while a demand is open, even after the deadline
  await d.trial(async () => {
    d.setBlock(1)
    expect('A2', 'post', await c.post(hb), 'ok')
    const D0 = 1 + WINDOW, j = pp.m - 1
    d.setBlock(D0)
    expect('A2', 'demand at the last block of the window', await c.demand(id, j), 'ok')
    d.setBlock(D0 + 1)
    expect('A2', 'settle after the deadline with a demand open', await c.settle(id), 'DemandsOpen')
    d.setBlock(D0 + RW)
    expect('A2', 'supply at the last block of the response window', await c.supply(id, j, hb.recs[j], merklePath(hb.tree, j)), 'ok')
    d.setBlock(D0 + RW + 1)
    expect('A2', 'settle inside the extended window', await c.settle(id), 'WindowOpen')
    d.setBlock(D0 + RW + WINDOW + 1)
    expect('A2', 'settle after the extended window', await c.settle(id), 'ok')
  })

  // A3: a gate objection built from supplied records, after the original window, accepted because of the extension
  const fb = falseBody(hb, prng(`veto2/e14a/${SEED}/${SET}`), 'V')
  const fid = headerId(fb.statement, fb.C), gate = fb.falseGates[0], reads = T.gateReads(pp, gate)
  say(`A3: false body ${fb.where}, verifyRef ${fb.ref}, first false gate ${T.gateName(gate)} reads ${reads.join(' ')}`)
  const objectionFromChain = (supplies) => {
    // the objector knows only what the chain shows: records from the Supplied logs, paths from the supply calldata
    const known = {}
    for (const s of supplies) {
      const ev = s.logs.map(decodeSupplied).find(x => x), cd = decodeSupplyCalldata(s.cd)
      known[ev.j] = { record: ev.record, path: cd.path }
    }
    const recs = reads.map(ix => known[ix].record), per = reads.map(ix => known[ix].path)
    if (gate.kind === 'T' && gate.r === 0) { recs.unshift(new Uint8Array(0)); per.unshift([]) }
    return T.objectionRaw(fid, gate.kind, { q: gate.q ?? 0, r: gate.r ?? 0 }, recs, per.flat())
  }
  await d.trial(async () => {
    d.setBlock(1)
    expect('A3', 'post false header', await c.post(fb), 'ok')
    const D0 = 1 + WINDOW
    d.setBlock(D0)
    for (const j of reads) expect('A3', `demand ${j}`, await c.demand(fid, j), 'ok')
    d.setBlock(D0 + RW)
    const sup = []
    for (const j of reads) { const s = await c.supply(fid, j, fb.recs[j], merklePath(fb.tree, j)); sup.push(s); expect('A3', `supply ${j}`, s, 'ok') }
    d.setBlock(D0 + RW + 1)
    const o0 = await d.balance(OBJECTOR)
    expect('A3', `objection ${T.gateName(gate)} after the original window`, await c.object(objectionFromChain(sup)), 'ok')
    check('A3', 'objector received the bond', (await d.balance(OBJECTOR)) - o0 === BOND)
    expect('A3', 'reclaim by a non-demander', await c.reclaim(fid, reads, OTHER), 'NothingToReclaim')
    expect('A3', 'reclaim of the supplied demand bonds', await c.reclaim(fid, reads), 'ok')
    check('A3', 'objector received bond + its demand bonds', (await d.balance(OBJECTOR)) - o0 === BOND + BigInt(reads.length) * DBOND)
    expect('A3', 'reclaim twice', await c.reclaim(fid, reads.slice(0, 1)), 'NothingToReclaim')
    check('A3', 'contract balance 0', (await d.balance(d.contract)) === 0n)
  })
  await d.trial(async () => {
    // control: the same objection after the original window, with no supply, is too late
    d.setBlock(1)
    expect('A3c', 'post false header', await c.post(fb), 'ok')
    d.setBlock(1 + WINDOW + 1)
    expect('A3c', 'objection after the original window without extension', await c.object(T.objection(pp, fid, gate, fb.recs, fb.tree)), 'WindowClosed')
  })

  // A4: an unanswered demand is forfeited; a third party calls forfeit, the demander is paid
  await d.trial(async () => {
    d.setBlock(1)
    const p0 = await d.balance(PROVER), o0 = await d.balance(OBJECTOR), x0 = await d.balance(OTHER)
    expect('A4', 'post', await c.post(hb), 'ok')
    d.setBlock(2)
    const j = Math.floor(pp.m / 2)
    expect('A4', 'demand', await c.demand(id, j), 'ok')
    d.setBlock(2 + RW)
    expect('A4', 'forfeit at the response deadline', await c.forfeit(id, j, OTHER), 'ResponseOpen')
    d.setBlock(2 + RW + 1)
    expect('A4', 'forfeit after the response deadline (by a third party)', await c.forfeit(id, j, OTHER), 'ok')
    check('A4', 'demander net = +bond', (await d.balance(OBJECTOR)) - o0 === BOND, `${(await d.balance(OBJECTOR)) - o0}`)
    check('A4', 'prover net = -bond', (await d.balance(PROVER)) - p0 === -BOND)
    check('A4', 'third party net = 0', (await d.balance(OTHER)) - x0 === 0n)
    check('A4', 'contract balance 0', (await d.balance(d.contract)) === 0n)
    expect('A4', 'supply after forfeit', await c.supply(id, j, hb.recs[j], merklePath(hb.tree, j)), 'AlreadySettled')
    d.setBlock(1 + WINDOW + RW + 10)
    expect('A4', 'settle after forfeit', await c.settle(id), 'AlreadySettled')
  })

  // A5: a demand open when a gate objection refutes the header is refunded through forfeit
  await d.trial(async () => {
    d.setBlock(1)
    expect('A5', 'post false header', await c.post(fb), 'ok')
    d.setBlock(2)
    const j = 0
    const o0 = await d.balance(OTHER)
    expect('A5', 'demand by a third party', await c.demand(fid, j, { from: OTHER }), 'ok')
    d.setBlock(3)
    expect('A5', 'gate objection while the demand is open', await c.object(T.objection(pp, fid, gate, fb.recs, fb.tree)), 'ok')
    expect('A5', 'supply on a refuted header', await c.supply(fid, j, fb.recs[j], merklePath(fb.tree, j)), 'AlreadySettled')
    expect('A5', 'refund before the response deadline', await c.forfeit(fid, j, OTHER), 'ResponseOpen')
    d.setBlock(2 + RW + 1)
    const r = await c.forfeit(fid, j, OTHER)
    expect('A5', 'refund after the response deadline', r, 'ok')
    check('A5', 'third-party demander net = 0', (await d.balance(OTHER)) - o0 === 0n)
    check('A5', 'contract balance 0', (await d.balance(d.contract)) === 0n)
  })

  // A6: a third party supplies with a correct opening; the demand bond still goes to the prover
  await d.trial(async () => {
    d.setBlock(1)
    expect('A6', 'post', await c.post(hb), 'ok')
    d.setBlock(2)
    const j = pp.M
    expect('A6', 'demand', await c.demand(id, j), 'ok')
    const p0 = await d.balance(PROVER), x0 = await d.balance(OTHER)
    d.setBlock(3)
    expect('A6', 'supply by a third party', await c.supply(id, j, hb.recs[j], merklePath(hb.tree, j), OTHER), 'ok')
    check('A6', 'nothing paid at supply', (await d.balance(PROVER)) - p0 === 0n && (await d.balance(OTHER)) - x0 === 0n)
    expect('A6', 'demand of a supplied record', await c.demand(id, j), 'AlreadySupplied')
    expect('A6', 'reclaim on an open header', await c.reclaim(id, [j]), 'NotRefuted')
    d.setBlock(3 + WINDOW + 1)
    expect('A6', 'settle', await c.settle(id), 'ok')
    check('A6', 'prover received bond + demandBond at settle', (await d.balance(PROVER)) - p0 === BOND + DBOND)
    check('A6', 'third party net = 0', (await d.balance(OTHER)) - x0 === 0n)
    expect('A6', 'reclaim on an accepted header', await c.reclaim(id, [j]), 'NotRefuted')
    check('A6', 'contract balance 0', (await d.balance(d.contract)) === 0n)
  })

  say(`e14a_records_supplied ${pp.m}`)
  say(`e14a_checks ${checks}`)
  say(`e14a_failed ${failed}`)
}

// ====================================================================================================== E14b
async function e14b () {
  const per = PILOT ? 4 : 24
  const rnd = prng(`veto2/e14b/${SEED}/${SET}`)
  const d = await deploy(pp, opts), c = client(d)
  const hb = honest('b')
  const id = headerId(hb.statement, hb.C)
  const row = csv(`e14b_${SET}`, ['n', 'attack', 'j', 'note', 'result', 'allowed', 'accepted', 'wrong_error'])
  const res = {}
  let n = 0, accepted = 0, wrong = 0
  const lens = T.recordLengths(pp)
  const rec = (attack, j, note, r, allowed) => {
    const out = r.ok ? 'ACCEPT' : r.error
    const acc = r.ok ? 1 : 0, wr = !r.ok && !allowed.includes(r.error) ? 1 : 0
    accepted += acc; wrong += wr
    const b = res[attack] ??= {}; b[out] = (b[out] ?? 0) + 1
    row({ n: n++, attack, j, note, result: out, allowed: allowed.join('|'), accepted: acc, wrong_error: wr })
    if (acc || wr) say(`UNEXPECTED ${attack} j=${j} ${note}: ${out} (allowed ${allowed.join('|')})`)
  }
  // base state: header posted at block 1 (deadline 101)
  const fresh = async fn => d.trial(async () => {
    d.setBlock(1)
    const p = await c.post(hb); if (!p.ok) throw new Error('post failed ' + p.error)
    return fn()
  })
  const pathOf = j => merklePath(hb.tree, j)
  // with demand j open (made at block 2, response deadline 52), block 3
  const withDemand = (j, fn) => fresh(async () => {
    d.setBlock(2)
    const r = await c.demand(id, j); if (!r.ok) throw new Error('demand failed ' + r.error)
    d.setBlock(3)
    return fn()
  })
  const randJ = () => rnd.int(pp.m)
  const ATT = []
  // ---- supply
  ATT.push(['supply_byte_changed', async () => { const j = randJ(), at = rnd.int(lens[j]); await withDemand(j, async () => rec('supply_byte_changed', j, `byte ${at}`, await c.supply(id, j, flip(hb.recs[j], at, rnd.nonZeroByte()), pathOf(j)), ['BadOpening'])) }])
  ATT.push(['supply_wrong_length', async () => {
    const j = randJ(), v = rnd.pick(['+1', '-1', '+32', '-32'])
    const r0 = hb.recs[j], rr = v[0] === '+' ? concat(r0, new Uint8Array(Number(v.slice(1))).map(() => rnd.byte())) : r0.slice(0, r0.length - Number(v.slice(1)))
    await withDemand(j, async () => rec('supply_wrong_length', j, v, await c.supply(id, j, rr, pathOf(j)), ['WrongRecordLength']))
  }])
  ATT.push(['supply_path_short', async () => { const j = randJ(); await withDemand(j, async () => rec('supply_path_short', j, '', await c.supply(id, j, hb.recs[j], pathOf(j).slice(0, -1)), ['WrongPathLength'])) }])
  ATT.push(['supply_path_long', async () => { const j = randJ(); await withDemand(j, async () => rec('supply_path_long', j, '', await c.supply(id, j, hb.recs[j], pathOf(j).concat([rnd.word()])), ['WrongPathLength'])) }])
  ATT.push(['supply_node_as_record', async () => {
    // an internal node (32-byte records) or the two children of one (other lengths), with its true path upwards,
    // padded at the bottom to h siblings: only the domain separation (and the length) can stop it
    const j = randJ(), lvl = 1 + rnd.int(pp.h - 1), node = j >> lvl, len = lens[j]
    const r = len === 32 ? hb.tree[lvl][node] : concat(hb.tree[lvl - 1][2 * node], hb.tree[lvl - 1][2 * node + 1])
    const up = []; let i = node; for (let dd = lvl; dd < hb.tree.length - 1; dd++) { up.push(hb.tree[dd][i ^ 1]); i >>= 1 }
    const pad = []; while (pad.length + up.length < pp.h) pad.push(len === 32 ? hb.tree[lvl - 1][(node << 1) ^ 1] : rnd.word())
    await withDemand(j, async () => rec('supply_node_as_record', j, `level ${lvl} node ${node}`, await c.supply(id, j, r, pad.concat(up)), len === 64 || len === 32 ? ['BadOpening'] : ['WrongRecordLength']))
  }])
  ATT.push(['supply_other_record', async () => {
    const j = randJ(), same = []; for (let x = 0; x < pp.m; x++) if (x !== j && lens[x] === lens[j]) same.push(x)
    const x = same.length ? rnd.pick(same) : (j + 1) % pp.m
    await withDemand(j, async () => rec('supply_other_record', j, `record ${x}`, await c.supply(id, j, hb.recs[x], pathOf(x)), lens[x] === lens[j] ? ['BadOpening'] : ['WrongRecordLength']))
  }])
  ATT.push(['supply_after_response_deadline', async () => { const j = randJ(), late = rnd.int(5); await withDemand(j, async () => { d.setBlock(2 + RW + 1 + late); rec('supply_after_response_deadline', j, `block +${1 + late}`, await c.supply(id, j, hb.recs[j], pathOf(j)), ['ResponseClosed']) }) }])
  ATT.push(['supply_without_demand', async () => { const j = randJ(); await fresh(async () => { d.setBlock(3); rec('supply_without_demand', j, '', await c.supply(id, j, hb.recs[j], pathOf(j)), ['NoOpenDemand']) }) }])
  ATT.push(['supply_other_index_demanded', async () => { const j = randJ(), x = (j + 1 + rnd.int(pp.m - 1)) % pp.m; await withDemand(j, async () => rec('supply_other_index_demanded', x, `demand open for ${j}`, await c.supply(id, x, hb.recs[x], pathOf(x)), ['NoOpenDemand'])) }])
  ATT.push(['supply_twice', async () => { const j = randJ(); await withDemand(j, async () => { const s = await c.supply(id, j, hb.recs[j], pathOf(j)); if (!s.ok) throw new Error('supply failed'); d.advance(1); rec('supply_twice', j, '', await c.supply(id, j, hb.recs[j], pathOf(j)), ['NoOpenDemand']) }) }])
  ATT.push(['supply_out_of_range', async () => { const j = rnd.pick([pp.m, pp.m + 1, 2 ** pp.h]); await fresh(async () => { d.setBlock(3); rec('supply_out_of_range', j, '', await c.supply(id, j, hb.recs[0], pathOf(0)), ['NoOpenDemand']) }) }])
  ATT.push(['supply_unknown_header', async () => { const j = randJ(); await fresh(async () => { rec('supply_unknown_header', j, '', await c.supply(rnd.word(), j, hb.recs[j], pathOf(j)), ['UnknownHeader']) }) }])
  // ---- forfeit
  ATT.push(['forfeit_before_response_deadline', async () => { const j = randJ(), at = 2 + rnd.int(RW + 1); await withDemand(j, async () => { d.setBlock(at); rec('forfeit_before_response_deadline', j, `block ${at}`, await c.forfeit(id, j), ['ResponseOpen']) }) }])
  ATT.push(['forfeit_without_demand', async () => { const j = randJ(); await fresh(async () => { d.setBlock(200); rec('forfeit_without_demand', j, '', await c.forfeit(id, j), ['NoOpenDemand']) }) }])
  ATT.push(['forfeit_after_supply', async () => { const j = randJ(); await withDemand(j, async () => { const s = await c.supply(id, j, hb.recs[j], pathOf(j)); if (!s.ok) throw new Error('supply failed'); d.setBlock(2 + RW + 1); rec('forfeit_after_supply', j, '', await c.forfeit(id, j), ['NoOpenDemand']) }) }])
  ATT.push(['forfeit_twice', async () => { const j = randJ(); await withDemand(j, async () => { d.setBlock(2 + RW + 1); const f = await c.forfeit(id, j); if (!f.ok) throw new Error('forfeit failed'); rec('forfeit_twice', j, '', await c.forfeit(id, j), ['NoOpenDemand']) }) }])
  ATT.push(['forfeit_unknown_header', async () => { const j = randJ(); await fresh(async () => rec('forfeit_unknown_header', j, '', await c.forfeit(rnd.word(), j), ['UnknownHeader'])) }])
  // ---- demand
  ATT.push(['demand_wrong_bond', async () => { const j = randJ(), v = rnd.pick([0n, DBOND - 1n, DBOND + 1n, BOND, 2n * DBOND]); await fresh(async () => { d.setBlock(2); rec('demand_wrong_bond', j, `value ${v}`, await c.demand(id, j, { value: v }), ['BadBond']) }) }])
  ATT.push(['demand_out_of_range', async () => { const j = rnd.pick([BigInt(pp.m), BigInt(pp.m) + 1n, BigInt(2 ** pp.h), 1n << 64n, (1n << 256n) - 1n]); await fresh(async () => { d.setBlock(2); rec('demand_out_of_range', String(j), '', await c.demand(id, j), ['IndexOutOfRange']) }) }])
  ATT.push(['demand_after_window', async () => { const j = randJ(), late = rnd.int(10); await fresh(async () => { d.setBlock(1 + WINDOW + 1 + late); rec('demand_after_window', j, `block +${1 + late}`, await c.demand(id, j), ['WindowClosed']) }) }])
  ATT.push(['demand_settled_header', async () => { const j = randJ(); await fresh(async () => { d.setBlock(1 + WINDOW + 1); const s = await c.settle(id); if (!s.ok) throw new Error('settle failed ' + s.error); rec('demand_settled_header', j, '', await c.demand(id, j), ['AlreadySettled']) }) }])
  ATT.push(['demand_refuted_header', async () => { const j = randJ(), x = (j + 1) % pp.m; await withDemand(x, async () => { d.setBlock(2 + RW + 1); const f = await c.forfeit(id, x); if (!f.ok) throw new Error('forfeit failed'); rec('demand_refuted_header', j, '', await c.demand(id, j), ['AlreadySettled']) }) }])
  ATT.push(['demand_duplicate', async () => { const j = randJ(); await withDemand(j, async () => rec('demand_duplicate', j, '', await c.demand(id, j, { from: rnd.int(2) ? OBJECTOR : OTHER }), ['AlreadyDemanded'])) }])
  ATT.push(['demand_after_supply', async () => { const j = randJ(); await withDemand(j, async () => { const s = await c.supply(id, j, hb.recs[j], pathOf(j)); if (!s.ok) throw new Error('supply failed'); d.advance(1); rec('demand_after_supply', j, '', await c.demand(id, j), ['AlreadySupplied']) }) }])
  ATT.push(['demand_unknown_header', async () => { const j = randJ(); await fresh(async () => rec('demand_unknown_header', j, '', await c.demand(rnd.word(), j), ['UnknownHeader'])) }])
  // ---- reclaim
  ATT.push(['reclaim_open_header', async () => { const j = randJ(); await withDemand(j, async () => { const s = await c.supply(id, j, hb.recs[j], pathOf(j)); if (!s.ok) throw new Error('supply failed'); rec('reclaim_open_header', j, '', await c.reclaim(id, [j]), ['NotRefuted']) }) }])
  const refutedWithSupplied = (j, x, fn) => withDemand(j, async () => {
    // j supplied, then demand x left unanswered and forfeited: the header is refuted with j's bond escrowed
    const s = await c.supply(id, j, hb.recs[j], pathOf(j)); if (!s.ok) throw new Error('supply failed')
    d.setBlock(4); const r = await c.demand(id, x); if (!r.ok) throw new Error('demand failed ' + r.error)
    d.setBlock(4 + RW + 1); const f = await c.forfeit(id, x); if (!f.ok) throw new Error('forfeit failed ' + f.error)
    return fn()
  })
  ATT.push(['reclaim_not_demander', async () => { const j = randJ(), x = (j + 1) % pp.m; await refutedWithSupplied(j, x, async () => rec('reclaim_not_demander', j, '', await c.reclaim(id, [j], OTHER), ['NothingToReclaim'])) }])
  ATT.push(['reclaim_twice', async () => { const j = randJ(), x = (j + 1) % pp.m; await refutedWithSupplied(j, x, async () => { const r = await c.reclaim(id, [j]); if (!r.ok) throw new Error('reclaim failed ' + r.error); rec('reclaim_twice', j, '', await c.reclaim(id, [j]), ['NothingToReclaim']) }) }])
  ATT.push(['reclaim_duplicate_index', async () => { const j = randJ(), x = (j + 1) % pp.m; await refutedWithSupplied(j, x, async () => rec('reclaim_duplicate_index', j, '', await c.reclaim(id, [j, j]), ['NothingToReclaim'])) }])
  ATT.push(['reclaim_forfeited_or_unsupplied', async () => { const j = randJ(), x = (j + 1) % pp.m, y = rnd.int(2) ? x : (j + 2) % pp.m; await refutedWithSupplied(j, x, async () => rec('reclaim_forfeited_or_unsupplied', y, y === x ? 'forfeited demand' : 'never demanded', await c.reclaim(id, [y]), ['NothingToReclaim'])) }])
  ATT.push(['reclaim_empty', async () => { const j = randJ(), x = (j + 1) % pp.m; await refutedWithSupplied(j, x, async () => rec('reclaim_empty', j, '', await c.reclaim(id, []), ['NothingToReclaim'])) }])
  // ---- settle
  ATT.push(['settle_with_open_demand', async () => { const j = randJ(), at = 1 + WINDOW + 1 + rnd.int(RW); await fresh(async () => { d.setBlock(1 + WINDOW); const r = await c.demand(id, j); if (!r.ok) throw new Error('demand failed'); d.setBlock(at); rec('settle_with_open_demand', j, `block ${at}`, await c.settle(id), ['DemandsOpen']) }) }])

  for (const [, fn] of ATT) for (let i = 0; i < per; i++) await fn()
  const tbl = csv(`e14b_${SET}_summary`, ['attack', 'attempts', 'outcomes'])
  for (const [a, v] of Object.entries(res)) tbl({ attack: a, attempts: Object.values(v).reduce((x, y) => x + y, 0), outcomes: Object.entries(v).map(([e, k]) => `${e}:${k}`).join(' ') })
  say(`outcomes: ${JSON.stringify(res)}`)
  say(`e14b_attack_kinds ${ATT.length}`)
  say(`e14b_attempts ${n}`)
  say(`e14b_wrong_error ${wrong}`)
  say(`e14b_accepted ${accepted}`)
}

// ====================================================================================================== E14c
async function e14c () {
  const d = await deploy(pp, opts), c = client(d)
  const hb = honest('c')
  const rnd = prng(`veto2/e14c/${SEED}/${SET}`)
  const CASES = PILOT ? ['V', 'B'] : ['V', 'B', 'c_l', 'root_r']
  const PARTIAL = 10
  const row = csv(`e14c_${SET}`, ['case', 'where', 'ref', 'n_false', 'first_false', 'scenario', 'demands', 'supplies', 'outcome', 'located_gate',
    'objector_exec', 'objector_cancun', 'objector_prague', 'objector_7976', 'prover_exec', 'prover_cancun', 'prover_prague', 'prover_7976',
    'objector_net_wei', 'prover_net_wei', 'objector_net_if_paid_at_supply', 'prover_net_if_paid_at_supply', 'settle_after', 'blocks'])
  let falseAccepted = 0, scen = 0, scenOk = 0
  const sum = (arr, k) => arr.reduce((x, r) => x + r[k], 0)
  for (const cls of CASES) {
    const fb = falseBody(hb, rnd, cls), fid = headerId(fb.statement, fb.C)
    say(`case ${cls}: ${fb.where}, verifyRef ${fb.ref}, false gates ${fb.falseGates.length}, first ${T.gateName(fb.falseGates[0])}`)
    const base = { case: cls, where: fb.where, ref: fb.ref, n_false: fb.falseGates.length, first_false: T.gateName(fb.falseGates[0]) }
    const finish = async (scenario, objTx, provTx, outcome, extra) => {
      // the same game had the demand bond been paid to the prover at each supply (the rule this contract rejects):
      // every supplied demand bond moves from the objector to the prover and is never reclaimed
      const moved = BigInt(extra.supplies) * DBOND
      extra.objector_net_if_paid_at_supply = String(BigInt(extra.objector_net_wei) - moved)
      extra.prover_net_if_paid_at_supply = String(BigInt(extra.prover_net_wei) + moved)
      // after the game, try to settle the false header: it must never be accepted
      d.advance(BigInt(WINDOW + RW + 2))
      const st = await c.settle(fid)
      if (st.ok) falseAccepted++
      row({ ...base, scenario, outcome, settle_after: st.ok ? 'ACCEPTED' : st.error,
        objector_exec: sum(objTx, 'exec'), objector_cancun: sum(objTx, 'tx_cancun'), objector_prague: sum(objTx, 'tx_prague'), objector_7976: sum(objTx, 'tx_7976'),
        prover_exec: sum(provTx, 'exec'), prover_cancun: sum(provTx, 'tx_cancun'), prover_prague: sum(provTx, 'tx_prague'), prover_7976: sum(provTx, 'tx_7976'), ...extra })
      say(`  ${scenario}: ${outcome}, settle afterwards ${st.ok ? 'ACCEPTED' : st.error}, ${JSON.stringify(extra)}`)
    }
    // (i) the prover never answers; (i') it answers PARTIAL demands, then stops
    for (const answered of [0, PARTIAL]) {
      scen++
      await d.trial(async () => {
        d.setBlock(1)
        const o0 = await d.balance(OBJECTOR), p0 = await d.balance(PROVER)
        const post = await c.post(fb), objTx = [], provTx = [post]
        let j = 0
        for (; j < answered; j++) {
          d.advance(1); const dm = await c.demand(fid, j); objTx.push(dm)
          d.advance(1); const s = await c.supply(fid, j, fb.recs[j], merklePath(fb.tree, j)); provTx.push(s)
          if (!dm.ok || !s.ok) throw new Error('partial answer failed')
        }
        d.advance(1); const dm = await c.demand(fid, j); objTx.push(dm)
        const start = d.block
        d.advance(BigInt(RW + 1))
        const f = await c.forfeit(fid, j); objTx.push(f)
        if (f.ok) scenOk++
        if (answered) { const rc = await c.reclaim(fid, Array.from({ length: answered }, (_, i) => i)); objTx.push(rc); if (!rc.ok) say('  reclaim failed ' + rc.error) }
        await finish(answered ? `i_partial_${answered}` : 'i_never', objTx, provTx, f.ok ? 'forfeit: refuted' : 'forfeit failed: ' + f.error,
          { demands: answered + 1, supplies: answered, objector_net_wei: String((await d.balance(OBJECTOR)) - o0), prover_net_wei: String((await d.balance(PROVER)) - p0), blocks: String(start + BigInt(RW + 1) - 1n) })
      })
    }
    // (ii) the prover answers every demand
    for (const all of [false, true]) {
      scen++
      await d.trial(async () => {
        d.setBlock(1)
        const o0 = await d.balance(OBJECTOR), p0 = await d.balance(PROVER)
        const post = await c.post(fb), objTx = [], provTx = [post]
        const known = {}                                       // j -> { record, path }, from the chain only
        const gates = T.allGates(pp)
        let located = null, demands = 0
        for (let j = 0; j < pp.m; j++) {
          d.advance(1); const dm = await c.demand(fid, j); objTx.push(dm); demands++
          if (!dm.ok) throw new Error('demand failed ' + dm.error)
          d.advance(1); const s = await c.supply(fid, j, fb.recs[j], merklePath(fb.tree, j)); provTx.push(s)
          if (!s.ok) throw new Error('supply failed ' + s.error)
          const ev = s.logs.map(decodeSupplied).find(x => x)
          known[ev.j] = { record: ev.record, path: decodeSupplyCalldata(s.cd).path }
          if (!all && !located) {
            const sparse = []; for (const [k, v] of Object.entries(known)) sparse[k] = v.record
            located = gates.find(g => T.gateReads(pp, g).every(ix => known[ix]) && !T.gateHolds(pp, fb.statement, sparse, g)) ?? null
            if (located) break
          }
        }
        let rebuiltOk = ''
        if (all) {
          const recs = []; for (let j = 0; j < pp.m; j++) recs.push(known[j].record)
          rebuiltOk = T.commit(pp, recs).C.every((x, i) => x === fb.C[i]) ? 'body rebuilt, C matches' : 'REBUILT C MISMATCH'
          located = T.evalGates(pp, fb.statement, recs)[0] ?? null
        }
        let outcome
        if (!located) outcome = 'no false gate found'
        else {
          const reads = T.gateReads(pp, located)
          const recs = reads.map(ix => known[ix].record), per = reads.map(ix => known[ix].path)
          if (located.kind === 'T' && located.r === 0) { recs.unshift(new Uint8Array(0)); per.unshift([]) }
          d.advance(1)
          const o = await c.object(T.objectionRaw(fid, located.kind, { q: located.q ?? 0, r: located.r ?? 0 }, recs, per.flat()))
          objTx.push(o)
          outcome = o.ok ? 'objection accepted' : 'objection rejected: ' + o.error
          if (o.ok) scenOk++
          const rc = await c.reclaim(fid, Object.keys(known).map(Number)); objTx.push(rc)
          outcome += rc.ok ? '; reclaimed ' + Object.keys(known).length : '; reclaim failed ' + rc.error
        }
        if (rebuiltOk) outcome += '; ' + rebuiltOk
        await finish(all ? 'ii_all' : 'ii_index_order_stop', objTx, provTx, outcome,
          { demands, supplies: demands, located_gate: located ? T.gateName(located) : '', objector_net_wei: String((await d.balance(OBJECTOR)) - o0), prover_net_wei: String((await d.balance(PROVER)) - p0), blocks: String(d.block) })
      })
    }
  }
  say(`e14c_cases ${CASES.length}`)
  say(`e14c_scenarios ${scen}`)
  say(`e14c_scenarios_refuted ${scenOk}`)
  say(`e14c_scenarios_not_refuted ${scen - scenOk}`)
  say(`e14c_false_accepted ${falseAccepted}`)
}

// ====================================================================================================== E14d
async function e14d () {
  const da = await deploy(pp, opts), v2 = await deploy(pp, { ...opts, contract: 'VetoV2' })
  const cd = client(da), cv = client(v2)
  const hb = honest('d')
  const id = headerId(hb.statement, hb.C)
  const meta = csv(`e14d_${SET}_meta`, ['set', 'm', 'h', 'runtime_v2', 'runtime_da', 'deploy_exec_v2', 'deploy_exec_da'])
  meta({ set: SET, m: pp.m, h: pp.h, runtime_v2: v2.runtimeBytes, runtime_da: da.runtimeBytes, deploy_exec_v2: v2.deployGas, deploy_exec_da: da.deployGas })
  const row = csv(`e14d_${SET}`, ['set', 'contract', 'tx', 'detail', 'j', 'record_bytes', 'ok', 'error', 'exec', 'bytes', 'zero', 'nonzero', 'std', 'tx_cancun', 'tx_prague', 'tx_7976'])
  let bad = 0, rows = 0
  const rec = (contract, tx, detail, j, recordBytes, r) => {
    const cb = calldataBytes(r.cd)
    row({ set: SET, contract, tx, detail, j, record_bytes: recordBytes, ok: r.ok ? 1 : 0, error: r.error, exec: r.exec, bytes: cb.bytes, zero: cb.zero, nonzero: cb.nonzero, std: r.std, tx_cancun: r.tx_cancun, tx_prague: r.tx_prague, tx_7976: r.tx_7976 })
    rows++; if (!r.ok) { bad++; say(`FAILED ${contract} ${tx} ${detail}: ${r.error}`) }
  }
  // post and settle, both contracts, no demands
  for (const [name, d, c] of [['VetoV2', v2, cv], ['VetoV2DA', da, cd]]) {
    await d.trial(async () => {
      d.setBlock(1)
      rec(name, 'post', '', '', '', await c.post(hb))
      d.setBlock(1 + WINDOW + 1)
      rec(name, 'settle', 'no demands', '', '', await c.settle(id))
    })
  }
  // demand + supply of every record kind (S, V and B in every round), each on a fresh header; then forfeit
  const picks = []
  for (let r = 0; r < pp.M; r++) picks.push(L.S(r))
  picks.push(L.FIN, L.Q(0))
  for (let r = 0; r < pp.M; r++) { picks.push(L.V(0, r)); picks.push(L.B(0, r)) }
  for (const j of picks) {
    await da.trial(async () => {
      da.setBlock(1); await cd.post(hb)
      da.setBlock(2)
      rec('VetoV2DA', 'demand', kindOf(j), j, '', await cd.demand(id, j))
      da.setBlock(3)
      rec('VetoV2DA', 'supply', kindOf(j), j, hb.recs[j].length, await cd.supply(id, j, hb.recs[j], merklePath(hb.tree, j)))
    })
  }
  // the largest record of B: supplied by a third party (the prover's account is then cold)
  {
    const j = L.B(0, 0)
    await da.trial(async () => {
      da.setBlock(1); await cd.post(hb); da.setBlock(2); await cd.demand(id, j); da.setBlock(3)
      rec('VetoV2DA', 'supply', kindOf(j) + ' by third party', j, hb.recs[j].length, await cd.supply(id, j, hb.recs[j], merklePath(hb.tree, j), OTHER))
    })
  }
  // settle after one demand + supply (the deadline was extended); forfeit (refutes); forfeit as a refund
  await da.trial(async () => {
    da.setBlock(1); await cd.post(hb); da.setBlock(2); await cd.demand(id, 0); da.setBlock(3)
    await cd.supply(id, 0, hb.recs[0], merklePath(hb.tree, 0))
    da.setBlock(3 + WINDOW + 1)
    rec('VetoV2DA', 'settle', 'after one demand and supply', '', '', await cd.settle(id))
  })
  await da.trial(async () => {
    da.setBlock(1); await cd.post(hb); da.setBlock(2); await cd.demand(id, 0); da.setBlock(2 + RW + 1)
    rec('VetoV2DA', 'forfeit', 'refutes the header', 0, '', await cd.forfeit(id, 0))
  })
  // reclaim of 1 and of every supplied demand bond after a refutation by forfeit (demands 0..n-1 supplied, n forfeited)
  for (const n of [1, Math.min(16, pp.m - 1), pp.m - 1]) {
    await da.trial(async () => {
      da.setBlock(1); await cd.post(hb)
      for (let j = 0; j < n; j++) { await cd.demand(id, j); await cd.supply(id, j, hb.recs[j], merklePath(hb.tree, j)) }
      await cd.demand(id, n); da.advance(RW + 1)
      const f = await cd.forfeit(id, n); if (!f.ok) { bad++; say('forfeit failed ' + f.error) }
      rec('VetoV2DA', 'reclaim', `${n} demand bonds`, '', '', await cd.reclaim(id, Array.from({ length: n }, (_, i) => i)))
    })
  }
  // gate objections with the same inputs on both contracts (minimal mutation falsifying the gate, as in E12d)
  const targets = [{ kind: 'T', r: 0 }, { kind: 'T', r: pp.M - 1 }, { kind: 'FIN' }, { kind: 'QI', q: 0 }]
  for (const r of [0, pp.M - 1]) { targets.push({ kind: 'PATH', q: 0, r }); targets.push({ kind: 'FOLD', q: 0, r }) }
  for (const g of targets) {
    let i, at
    if (g.kind === 'T') { i = L.S(g.r); at = 63 } else if (g.kind === 'FIN') { i = L.FIN; at = 32 * pp.D + 31 } else if (g.kind === 'QI') { i = L.Q(g.q); at = 31 } else if (g.kind === 'PATH') { i = L.B(g.q, g.r); at = 31 } else { i = L.V(g.q, g.r); at = 31 }
    let recs = withRec(hb.recs, i, flip(hb.recs[i], at, 1))
    if (T.gateHolds(pp, hb.statement, recs, g)) recs = withRec(hb.recs, i, flip(hb.recs[i], at + 32, 1))
    if (T.gateHolds(pp, hb.statement, recs, g)) { say('could not falsify ' + T.gateName(g)); bad++; continue }
    const { C, tree } = T.commit(pp, recs), fid = headerId(hb.statement, C)
    const ocd = T.objection(pp, fid, g, recs, tree)
    for (const [name, d, c] of [['VetoV2', v2, cv], ['VetoV2DA', da, cd]]) {
      await d.trial(async () => {
        d.setBlock(1); await c.post({ statement: hb.statement, C }); d.setBlock(2)
        rec(name, 'object', T.gateName(g), '', '', await c.object(ocd))
      })
    }
  }
  say(`e14d_rows ${rows}`)
  say(`e14d_failed ${bad}`)
}

await ({ a: e14a, b: e14b, c: e14c, d: e14d })[SUB]()
say(`e14_seconds ${((now() - tStart) / 1000).toFixed(1)}`)
say('e14_done 1')
