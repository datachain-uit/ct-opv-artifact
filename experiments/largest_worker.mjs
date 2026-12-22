// E18 proof worker: one STARK proof in its own process (so several ~15 min XLs proofs can run at once), with exactly
// the calls E16 makes for a proof: prove(pp, seed, spec) and B.buildBody(pp, proof, v0).
//   node experiments/largest_worker.mjs <set> <job.json> <out.json>     job = { label, seed, spec (null = honest) }
// Writes { publics, statement, recs (hex), prove_ms, grindTries, info, timing } to out.json.
import { readFileSync, writeFileSync } from 'fs'
import { PARAM_SETS, makeParams, prove } from '../src/stark.mjs'
import * as B from '../src/body.mjs'
import { hex } from '../src/lib/field.mjs'

const [SET, jobPath, outPath] = process.argv.slice(2)
const job = JSON.parse(readFileSync(jobPath, 'utf8'))
const pp = makeParams(PARAM_SETS[SET])
const now = () => Number(process.hrtime.bigint()) / 1e6
const t0 = now()
const pr = job.spec ? prove(pp, job.seed, job.spec) : prove(pp, job.seed)
const proveMs = now() - t0
const recs = B.buildBody(pp, pr.proof, pr.v0)
writeFileSync(outPath, JSON.stringify({
  label: job.label, publics: pr.publics.map(hex), statement: hex(pr.statement), recs: recs.map(hex),
  prove_ms: proveMs, grindTries: pr.grindTries, info: pr.info, timing: pr.timing
}))
