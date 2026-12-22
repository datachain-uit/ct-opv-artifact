// Development self-test of the STARK, the body and VetoStark.sol (not an experiment; prints what it checked).
//   node experiments/selftest.mjs [Ss|Ms|Ls]
import { PARAM_SETS, makeParams, prove, verifySTARK, conventionalProofBytes, serializeProof } from '../src/stark.mjs'
import * as B from '../src/body.mjs'
import { deploy, commitmentOf, commitCalldata, revealCalldata, postCalldata, SIGS, PROVER, OBJECTOR } from '../src/evm_stark.mjs'
import { hex, eqBytes, concat } from '../src/lib/field.mjs'
import { H } from '../src/lib/hash.mjs'

const SET = process.argv[2] ?? 'Ss'
const pp = makeParams(PARAM_SETS[SET])
let fails = 0
const ok = (name, c, extra = '') => { if (!c) fails++; console.log((c ? 'ok   ' : 'FAIL ') + name + (extra ? ' ' + extra : '')) }
console.log(`set ${SET}: n ${pp.n} N ${pp.N} k ${pp.k} M ${pp.M} D ${pp.D} t ${pp.t} g ${pp.g} m ${pp.m} h ${pp.h} gates ${B.allGates(pp).length} proof bytes ${conventionalProofBytes(pp)}`)
const t0 = Date.now()
const pr = prove(pp, 'selftest')
console.log('prove ms', Date.now() - t0, JSON.stringify(pr.timing), JSON.stringify(pr.info), 'grind', pr.grindTries)
ok('verifySTARK honest', verifySTARK(pp, pr.publics, pr.proof).ok)
ok('serialized proof size', serializeProof(pr.proof).length === conventionalProofBytes(pp), `${serializeProof(pr.proof).length}`)
const recs = B.buildBody(pp, pr.proof)
const recsV = B.buildBody(pp, pr.proof, pr.v0)
ok('v0 = rebuilt', recs.every((r, i) => eqBytes(r, recsV[i])))
ok('no false gate', B.evalGates(pp, pr.statement, recs).length === 0)
ok('cells match', B.cellsMatch(pp, recs))
ok('verifySTARK extracted', verifySTARK(pp, pr.publics, B.extractProof(pp, recs)).ok)
const cheats = [
  { kind: 'bad_step', step: 5, col: 0, quotient: 'full', final: 'truncate' },
  { kind: 'bad_step', step: 7, col: 1, quotient: 'truncate' },
  { kind: 'wrong_output', which: 1, quotient: 'full', final: 'subgroup' },
  { kind: 'wrong_output', which: 2, quotient: 'truncate' },
  { kind: 'ood_lie', step: 3, col: 0, lie: 4, final: 'truncate' },
  { kind: 'ood_lie', step: 3, col: 1, lie: 3, final: 'subgroup' },
  { kind: 'deep_mismatch', step: 9, col: 0, lie: 5 },
  { kind: 'fri_A', round: 1, leaves: [0, 1, 2, 3, 4, 5, 6, 7], absorb: pp.M - 1 },
  { kind: 'fri_B', coeff: 1 }
]
const falseBodies = []
for (const ch of cheats) {
  const cp = prove(pp, 'selftest', ch)
  const rb = B.buildBody(pp, cp.proof, cp.v0)
  const fg = B.evalGates(pp, cp.statement, rb)
  const ref = verifySTARK(pp, cp.publics, B.extractProof(pp, rb))
  const kinds = [...new Set(fg.map(g => g.kind))].join('|')
  ok(`cheat ${JSON.stringify(ch)} false gates ${fg.length} [${kinds}] ref ${ref.code} info ${JSON.stringify(cp.info)}`, fg.length > 0 && !ref.ok)
  falseBodies.push({ statement: cp.statement, recs: rb, fg })
}
// contract
const d = await deploy(pp)
console.log('runtime bytes', d.runtimeBytes, 'deploy exec', d.deployGas, 'solc', d.solc, 'warnings', d.warnings.length)
for (const w of d.warnings) console.log(w)
ok('ppDigest on chain', hex(await d.view(SIGS.ppDigest)) === hex(pp.ppDigest))
let saltN = 0n
async function object (id, g, o, from = OBJECTOR) {
  const salt = H(new TextEncoder().encode('salt' + (++saltN)))
  const cm = await d.tx(commitCalldata(id, commitmentOf(id, g.kind, B.idxOf(g), from, salt)), { from })
  d.advance(1)
  const rv = await d.tx(revealCalldata(id, g.kind, B.idxOf(g), o.recs, o.paths, salt), { from })
  return { cm, rv }
}
{
  const { C, tree } = B.commit(pp, recs), id = d.headerId(pr.statement, C)
  await d.trial(async () => {
    d.setBlock(1)
    const p = await d.tx(postCalldata(pr.statement, C), { from: PROVER, value: d.bond })
    ok('post', p.ok, p.error)
    const counts = {}
    let mm = 0
    for (const g of B.allGates(pp)) {
      await d.trial(async () => {
        d.setBlock(2)
        const o = B.honestOpenings(pp, g, recs, tree)
        const r = await object(id, g, o)
        const evm = r.rv.ok ? 'ACCEPT' : r.rv.error
        const mir = B.judgeObjection(pp, pr.statement, C, B.GATE[g.kind], g.q ?? 0, g.r ?? 0, o.recs, o.paths)
        if (mir !== evm) mm++
        counts[g.kind + ':' + evm] = (counts[g.kind + ':' + evm] ?? 0) + 1
        counts['gas:' + g.kind] = Math.max(counts['gas:' + g.kind] ?? 0, r.rv.tx_cancun)
      })
    }
    console.log(JSON.stringify(counts))
    ok('honest: every reveal GateHolds', Object.keys(counts).filter(k => !k.startsWith('gas:')).every(k => k.endsWith(':GateHolds')))
    ok('honest: mirror', mm === 0, `${mm}`)
  })
}
for (const fb of falseBodies) {
  const { C, tree } = B.commit(pp, fb.recs), id = d.headerId(fb.statement, C)
  await d.trial(async () => {
    d.setBlock(1)
    await d.tx(postCalldata(fb.statement, C), { from: PROVER, value: d.bond })
    let acc = 0, mm = 0
    for (const g of fb.fg) {
      await d.trial(async () => {
        d.setBlock(2)
        const o = B.honestOpenings(pp, g, fb.recs, tree)
        const r = await object(id, g, o)
        const mir = B.judgeObjection(pp, fb.statement, C, B.GATE[g.kind], g.q ?? 0, g.r ?? 0, o.recs, o.paths)
        if (r.rv.ok) acc++; else console.log('  not accepted', B.gateName(g), r.rv.error)
        if (mir !== (r.rv.ok ? 'ACCEPT' : r.rv.error)) mm++
      })
    }
    ok(`false body: ${acc}/${fb.fg.length} objections accepted, mirror mismatches ${mm}`, acc === fb.fg.length && mm === 0)
  })
}
console.log(fails === 0 ? 'SELFTEST OK' : `SELFTEST FAILED ${fails}`)
