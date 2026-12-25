// Gas check: every kind of transaction of the dispute is replayed through VM.runTx, the transaction pipeline of the
// same pinned library (intrinsic gas, EIP-2929 warm set, per-transaction original storage, refunds), on a second
// deployment in the same state, and compared with what the harness reports. A mismatch means the harness does not
// charge a transaction as a chain would.
//   node experiments/gascheck.mjs <Ss|Ms|Ls|XLs|Mw|Lw> <out dir>
// Metrics: gascheck_compared, gascheck_exec_mismatch, gascheck_charged_mismatch, gascheck_failed. Needs the
// development packages @ethereumjs/vm and @ethereumjs/block (npm ci installs them).
import { mkdirSync, writeFileSync } from 'fs'
const [SET, OUT_ARG] = process.argv.slice(2)
const OUT = OUT_ARG && process.env.LAB_PILOT === '1' ? OUT_ARG + '/pilot' : OUT_ARG
const WIDE = /w$/.test(SET ?? '')
if (!SET || !OUT) { console.error('usage: node gascheck.mjs <set> <out dir>'); process.exit(2) }
const S = await import(WIDE ? '../src/starkW.mjs' : '../src/stark.mjs')
const B = await import(WIDE ? '../src/bodyW.mjs' : '../src/body.mjs')
const E = await import(WIDE ? '../src/evm_starkW.mjs' : '../src/evm_stark.mjs')
const { H, merklePath } = await import('../src/lib/hash.mjs')
const { requireEvm: rq } = await import('../src/lib/hash.mjs')
const { VM } = rq('@ethereumjs/vm'); const { LegacyTransaction } = rq('@ethereumjs/tx'); const { Block } = rq('@ethereumjs/block')
const { Common, Chain, Hardfork } = rq('@ethereumjs/common'); const { hexToBytes } = rq('@ethereumjs/util')
const { PROVER, OBJECTOR, OTHER } = E
if (!S.PARAM_SETS[SET]) { console.error('unknown set ' + SET); process.exit(2) }
mkdirSync(OUT, { recursive: true })
const say = s => console.log(s)
const pp = S.makeParams(S.PARAM_SETS[SET])
const t0 = Date.now()
const honest = S.prove(pp, 'gascheck'); const recsH = B.buildBody(pp, honest.proof, honest.v0); const cH = B.commit(pp, recsH)
// one body per kind of check in which that check is false (the byte flips of main.mjs e)
const L = B.layout(pp)
const flip = (rec, at) => { const r = rec.slice(); r[at] ^= 1; return r }
const cases = [['PUB', { kind: 'PUB' }, L.PUB, 95], ['TTR', { kind: 'TTR' }, L.ST, 63], ['TCO', { kind: 'TCO' }, L.SC, 63],
  ['TOOD', { kind: 'TOOD' }, L.OOD, 32 * (pp.NOOD + 2) - 1], ['T', { kind: 'T', r: 1 }, L.S(1), 63], ['FIN', { kind: 'FIN' }, L.FIN, 32 * pp.D + 31],
  ['QI', { kind: 'QI', q: 0 }, L.Q(0), 31], ['AIR', { kind: 'AIR' }, L.OOD, 32 * (pp.NOOD - 1) + 31], ['TPATH', { kind: 'TPATH', q: 0 }, L.TB(0), 31],
  ['CPATH', { kind: 'CPATH', q: 0 }, L.CB(0), 31], ['DEEP', { kind: 'DEEP', q: 0 }, L.V(0, 0), 31], ['PATH', { kind: 'PATH', q: 0, r: 1 }, L.B(0, 1), 31],
  ['FOLD', { kind: 'FOLD', q: 0, r: 0 }, L.V(0, 0), 31]].map(([kind, g, i, at]) => {
  let recs
  for (const a of [at, at + 32]) { recs = recsH.slice(); recs[i] = flip(recsH[i], a); if (!B.gateHolds(pp, honest.statement, recs, g)) break }
  if (B.gateHolds(pp, honest.statement, recs, g)) throw new Error('could not make ' + kind + ' false')
  return { kind, g, recs, ...B.commit(pp, recs) }
})
say(`== gascheck_${SET} m ${pp.m} kinds ${cases.length} prove_s ${((Date.now() - t0) / 1000).toFixed(1)}`)
const common = new Common({ chain: Chain.Mainnet, hardfork: Hardfork.Cancun })
// The same scripted sequence on two deployments: mode 'harness' uses d.tx inside trial() as the experiments do, mode 'vm' uses VM.runTx.
async function run (mode) {
  const d = await E.deploy(pp)
  const vm = mode === 'vm' ? await VM.create({ common, evm: d.evm, stateManager: d.evm.stateManager }) : null
  let blockN = 1n
  const out = []
  const T = async (name, dataHex, from, value = 0n) => {
    let r
    if (mode === 'vm') {
      const tx = LegacyTransaction.fromTxData({ to: d.contract, data: hexToBytes('0x' + dataHex.replace(/^0x/, '')), value, gasLimit: 30000000n, gasPrice: 7n, nonce: 0n }, { common, freeze: false })
      tx.getSenderAddress = () => from; tx.isSigned = () => true
      const block = Block.fromBlockData({ header: { number: blockN, baseFeePerGas: 7n, gasLimit: 60000000n } }, { common, skipConsensusFormatValidation: true })
      const x = await vm.runTx({ tx, block, skipNonce: true, skipBalance: true, skipBlockGasLimitValidation: true, skipHardForkValidation: true })
      r = { ok: !x.execResult.exceptionError, exec: Number(x.execResult.executionGasUsed), charged: Number(x.totalGasSpent) }
    } else {
      d.setBlock(blockN); const x = await d.tx(dataHex, { from, value }); r = { ok: x.ok, exec: x.exec, charged: x.tx_cancun, err: x.error }
    }
    out.push({ name, ...r })
  }
  const W = Number(d.window), RW = Number(d.revealWindow), R = Number(d.responseWindow)
  const body = async () => {
    // 1. accept an honest claim
    const idH = d.headerId(honest.statement, cH.C)
    blockN = 1n; await T('post', E.postCalldata(honest.statement, cH.C), PROVER, d.bond)
    blockN = BigInt(1 + W + RW + 1); await T('settle', E.settleCalldata(idH), PROVER)
    await T('withdraw (prover)', E.withdrawCalldata(), PROVER)
    // 2. refute one false claim per kind of check
    let n = 0
    for (const { kind, g, recs, C, tree } of cases) {
      n++
      const poster = kind === 'FOLD' ? OTHER : PROVER, id = d.headerId(honest.statement, C, poster)   // DEEP and FOLD share a body
      blockN = 300n + BigInt(10 * n); await T(`post (false ${kind})`, E.postCalldata(honest.statement, C), poster, d.bond)
      const salt = H(new TextEncoder().encode('gascheck' + n)); const o = B.honestOpenings(pp, g, recs, tree)
      blockN += 1n; await T('commit', E.commitCalldata(id, E.commitmentOf(id, g.kind, B.idxOf(g), OBJECTOR, salt)), OBJECTOR)
      blockN += 1n; await T(`reveal ${kind}`, E.revealCalldata(id, g.kind, B.idxOf(g), o.recs, o.paths, salt), OBJECTOR)
      await T('withdraw (objector)', E.withdrawCalldata(), OBJECTOR)
    }
    // 3. demands, supplies, settle after supplies (honest body, a third posting)
    const P3 = E.COPIER; const id3 = d.headerId(honest.statement, cH.C, P3)
    blockN = 1000n; await T('post (3)', E.postCalldata(honest.statement, cH.C), P3, d.bond)
    const pth = j => merklePath(cH.tree, j)
    for (const [k, js] of [[1, [0]], [16, Array.from({ length: 16 }, (_, i) => 1 + i)], [64, Array.from({ length: Math.min(64, pp.m - 20) }, (_, i) => 20 + i)]]) {
      blockN += 1n; await T(`demand batch ${js.length}`, E.demandCalldata(id3, js), OBJECTOR, BigInt(js.length) * d.demandBond)
      blockN += 1n; await T(`supply batch ${js.length}`, E.supplyCalldata(id3, js, js.map(j => recsH[j]), js.map(pth)), P3)
    }
    blockN += 1n; await T('demand batch, some already demanded', E.demandCalldata(id3, [0, 1, pp.m - 1, pp.m - 2]), OTHER, 4n * d.demandBond)
    blockN += 1n; await T('supply rest', E.supplyCalldata(id3, [pp.m - 1, pp.m - 2], [recsH[pp.m - 1], recsH[pp.m - 2]], [pth(pp.m - 1), pth(pp.m - 2)]), OTHER)
    blockN += BigInt(W + RW + 1); await T('settle (after supplies)', E.settleCalldata(id3), OTHER)
    await T('withdraw (prover 3)', E.withdrawCalldata(), P3)
    await T('withdraw (other: skipped deposits)', E.withdrawCalldata(), OTHER)
    // 4. a withheld body: demands, a forfeit, reclaims, withdrawals
    const P4 = E.GRIEFER; const id4 = d.headerId(honest.statement, cases[0].C, P4)
    blockN = 5000n; await T('post (4)', E.postCalldata(honest.statement, cases[0].C), P4, d.bond)
    blockN += 1n; await T('demand batch 8 (other)', E.demandCalldata(id4, [0, 1, 2, 3, 4, 5, 6, 7]), OTHER, 8n * d.demandBond)
    blockN += 1n; await T('demand batch 16, 8 skipped', E.demandCalldata(id4, Array.from({ length: 16 }, (_, i) => i)), OBJECTOR, 16n * d.demandBond)
    blockN += BigInt(R + 1); await T('forfeit', E.forfeitCalldata(id4, 9), OBJECTOR)
    await T('reclaim (objector, holds a credit)', E.reclaimCalldata(id4), OBJECTOR)
    await T('reclaim (other, no credit)', E.reclaimCalldata(id4), OTHER)
    await T('withdraw (objector 4)', E.withdrawCalldata(), OBJECTOR)
    await T('withdraw (other 4)', E.withdrawCalldata(), OTHER)
  }
  if (mode === 'vm') await body(); else await d.trial(body)
  return out
}
const a = await run('harness'), b = await run('vm')
let execBad = 0, chargedBad = 0, failed = 0
const lines = ['tx,ok,harness_exec,vm_exec,harness_charged,vm_charged']
for (let i = 0; i < a.length; i++) {
  const x = a[i], y = b[i]
  if (!x.ok || !y.ok) { failed++; say(`FAILED ${x.name}: harness ${x.ok ? 'ok' : x.err} vm ${y.ok ? 'ok' : 'error'}`) }
  if (x.exec !== y.exec) { execBad++; say(`EXEC MISMATCH ${x.name}: harness ${x.exec} vm ${y.exec}`) }
  if (x.charged !== y.charged) { chargedBad++; say(`CHARGED MISMATCH ${x.name}: harness ${x.charged} vm ${y.charged}`) }
  lines.push([x.name.replace(/,/g, ';'), x.ok && y.ok ? 1 : 0, x.exec, y.exec, x.charged, y.charged].join(','))
}
writeFileSync(`${OUT}/gascheck_${SET}.csv`, lines.join('\n') + '\n')
say(`gascheck_compared ${a.length}`)
say(`gascheck_exec_mismatch ${execBad}`)
say(`gascheck_charged_mismatch ${chargedBad}`)
say(`gascheck_failed ${failed}`)
say(`gascheck_seconds ${((Date.now() - t0) / 1000).toFixed(1)}`)
say('gascheck_done 1')
