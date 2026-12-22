// E8: the pre-registered threshold test of SQ2, and the experimental evidence for Proposition 1 of
// design/CONSTRUCTION.md. One valid proof body is built, every byte of it is mutated, the reference verifier is run
// on the mutated body, and for every rejection a refutation is built and sent to the contract. The threshold,
// written before the run: no exception. An exception is a rejection for which no objection the contract accepts
// could be built.
//
// The reference verifier below mirrors the contract's arithmetic exactly, reductions included: a byte the predicate
// never sees (the high bytes of a field element, say) leaves the verdict unchanged, and that is a result, not a miss.
//
// The run also carries a negative control for Proposition 2: against the unmutated body, which the reference
// verifier accepts, no objection may be accepted. This is the direction that catches a predicate whose inputs are
// not all committed.
import { EVM } from '@ethereumjs/evm'
import { Common, Chain, Hardfork } from '@ethereumjs/common'
import { hexToBytes, bytesToHex, Address } from '@ethereumjs/util'
import { keccak256 } from 'ethereum-cryptography/keccak.js'
import { readFileSync, mkdirSync, writeFileSync } from 'fs'
import { execSync } from 'child_process'
import { createRequire } from 'module'
const solc = createRequire(import.meta.url)('solc')
const here = new URL('.', import.meta.url).pathname

const MODE = process.argv[2] ?? 'pilot'                 // pilot: one mutation a byte. full: three a byte.
const OUT = process.argv[3] ?? null                     // directory for the CSV and the summary
const SEED = process.env.E8_SEED ?? '20261219'
const MOD = (1n << 64n) - (1n << 32n) + 1n              // Goldilocks, the field the STIR harness works over
const LOGM = 16, M = 1 << LOGM                          // depth 16, the depth E7 reports gas at
const K_FOLD = 8, DEG = 8, GRIND_BITS = 8

const art = JSON.parse(solc.compile(JSON.stringify({
  language: 'Solidity', sources: { 'Veto.sol': { content: readFileSync(here + 'Veto.sol', 'utf8') } },
  settings: { viaIR: true, optimizer: { enabled: true, runs: 200 }, outputSelection: { '*': { '*': ['evm.bytecode.object'] } } }
})))
for (const e of art.errors || []) if (e.severity === 'error') throw new Error(e.formattedMessage)
const code = art.contracts['Veto.sol'].Veto.evm.bytecode.object

const K = h => bytesToHex(keccak256(hexToBytes('0x' + h))).slice(2)
const sel = s => bytesToHex(keccak256(new TextEncoder().encode(s))).slice(0, 10)
const w = x => BigInt(x).toString(16).padStart(64, '0')
let ctr = 0
const rnd = () => K(w(++ctr) + K(SEED.split('').map(c => c.charCodeAt(0).toString(16)).join('')))
const fe = () => (BigInt('0x' + rnd()) % MOD).toString()
const arr = a => w(a.length) + a.join('')

// ------------------------------------------------------------------ the proof body, record by record
// Every record's committed leaf is keccak of the record's own bytes, because the byte layout below is exactly the
// abi.encodePacked layout each predicate reads. That is the fixed layout Proposition 1 relies on.
const REC = []
let bodyHex = ''
const push = (kind, hex, note) => { REC.push({ kind, off: bodyHex.length / 2, len: hex.length / 2, note }); bodyHex += hex }

function grind (state) {                                 // a nonce that meets the difficulty, so A3 holds
  for (let n = 0; ; n++) {
    if (BigInt('0x' + K(state + w(n))) < (1n << BigInt(256 - GRIND_BITS))) return w(n)
  }
}

for (let copy = 0; copy < 2; copy++) {                   // two of each kind, so an index-dependent slip shows up
  const prev = rnd(), rec = rnd()
  push('a5a', prev, 'transcript state s_{j-1}')
  push('a5b', rec + K(prev + rec), 'record and s_j')     // A5 holds: s_j = H(s_{j-1} || rec_j)
  const lower = rnd(), sib = rnd()
  push('a1', lower + sib + K(lower + sib) + '00', 'path step, left side')   // A1 holds
  const gs = rnd()
  push('a3', gs + grind(gs) + w(GRIND_BITS).slice(62), 'grinding')          // A3 holds
  const fl = Array.from({ length: K_FOLD }, fe), ch = fe()
  let f = 0n; for (let i = K_FOLD; i > 0; i--) f = (f * BigInt(ch) + BigInt(fl[i - 1])) % MOD
  push('a2', fl.map(w).join('') + w(ch) + w(f), 'fold')                     // A2 holds
  const co = Array.from({ length: DEG }, fe), pt = fe()
  let e = 0n; for (let i = DEG; i > 0; i--) e = (e * BigInt(pt) + BigInt(co[i - 1])) % MOD
  push('a4', co.map(w).join('') + w(pt) + w(e) + w(DEG - 1).slice(60), 'final polynomial')  // A4 holds
}
const BODY_BYTES = bodyHex.length / 2

const slice = (hx, r) => hx.slice(r.off * 2, (r.off + r.len) * 2)
const leafOf = (hx, r) => K(slice(hx, r))
const recAt = byteOff => REC.findIndex(r => byteOff >= r.off && byteOff < r.off + r.len)

// ------------------------------------------------------------------ the reference verifier
// V(x, pi) accepts iff every predicate instance holds. Returns the indices of the records that fail.
function verify (hx) {
  const bad = []
  for (let i = 0; i < REC.length; i++) {
    const r = REC[i], s = slice(hx, r)
    if (r.kind === 'a5a') {                               // checked with its partner, at i+1
      const prev = s, nxt = slice(hx, REC[i + 1])
      if (K(prev + nxt.slice(0, 64)) !== nxt.slice(64, 128)) bad.push(i)
    } else if (r.kind === 'a1') {
      const lower = s.slice(0, 64), sib = s.slice(64, 128), up = s.slice(128, 192), side = s.slice(192, 194) !== '00'
      if ((side ? K(sib + lower) : K(lower + sib)) !== up) bad.push(i)
    } else if (r.kind === 'a3') {
      const st = s.slice(0, 64), nonce = s.slice(64, 128), bits = parseInt(s.slice(128, 130), 16)
      if (!(BigInt('0x' + K(st + nonce)) < (1n << BigInt(256 - bits)))) bad.push(i)
    } else if (r.kind === 'a2') {
      const ls = [], n = K_FOLD
      for (let j = 0; j < n; j++) ls.push(BigInt('0x' + s.slice(j * 64, j * 64 + 64)))
      const ch = BigInt('0x' + s.slice(n * 64, n * 64 + 64)), cl = BigInt('0x' + s.slice(n * 64 + 64, n * 64 + 128))
      let f = 0n; for (let j = n; j > 0; j--) f = (f * ch + (ls[j - 1] % MOD)) % MOD
      if (f !== cl % MOD) bad.push(i)
    } else if (r.kind === 'a4') {
      const cs = [], n = DEG
      for (let j = 0; j < n; j++) cs.push(BigInt('0x' + s.slice(j * 64, j * 64 + 64)))
      const pt = BigInt('0x' + s.slice(n * 64, n * 64 + 64)), cl = BigInt('0x' + s.slice(n * 64 + 64, n * 64 + 128))
      const db = parseInt(s.slice(n * 64 + 128, n * 64 + 132), 16)
      let ok = true
      for (let j = db + 1; j < n; j++) if (cs[j] % MOD !== 0n) { ok = false; break }
      let e = 0n; for (let j = n; j > 0; j--) e = (e * pt + (cs[j - 1] % MOD)) % MOD
      if (!(ok && e === cl % MOD)) bad.push(i)
    }
  }
  return bad
}

// ------------------------------------------------------------------ the commitment, with an overlay for one leaf
const base = [[]]
for (let i = 0; i < REC.length; i++) base[0].push(leafOf(bodyHex, REC[i]))
while (base[0].length < M) base[0].push(rnd())
while (base[base.length - 1].length > 1) {
  const c = base[base.length - 1], n = []
  for (let i = 0; i < c.length; i += 2) n.push(K(c[i] + (c[i + 1] ?? c[i])))
  base.push(n)
}
let ov = new Map()
const node = (d, i) => ov.get(d + ':' + i) ?? base[d][i]
function setLeaf (index, leaf) {                          // O(log M): rewrite one leaf and its ancestors
  ov.set('0:' + index, leaf)
  let i = index
  for (let d = 0; d < base.length - 1; d++) {
    const l = i & ~1, sib = node(d, l + 1) ?? node(d, l)
    ov.set((d + 1) + ':' + (i >> 1), K(node(d, l) + sib))
    i >>= 1
  }
  return node(base.length - 1, 0)
}
const pathFor = index => {
  const p = []; let i = index
  for (let d = 0; d < base.length - 1; d++) { p.push(node(d, i ^ 1) ?? node(d, i)); i >>= 1 }
  return p
}

// ------------------------------------------------------------------ the chain
const evm = await EVM.create({ common: new Common({ chain: Chain.Mainnet, hardfork: Hardfork.Cancun }) })
const addr = new Address(hexToBytes('0x' + '55'.repeat(20)))
const dep = await evm.runCall({ data: hexToBytes('0x' + code + w(64) + w(MOD)), gasLimit: 200000000n })
if (dep.execResult.exceptionError) throw new Error('deploy: ' + dep.execResult.exceptionError)
await evm.stateManager.putContractCode(addr, dep.execResult.returnValue)
// A transaction warms its sender and its target before the first opcode runs (EIP-2929), so a refutation sent on
// chain never pays the cold-access price for either. Driving the EVM with runCall does not do that, and the first
// call of a fresh instance was paying 2,500 gas extra: 2,600 for a cold account access against 100 warm, charged
// when `_win` pays the objector. That is a cost of the harness, not of the contract, so it is warmed away here.
// It is why the first E7 numbers of 19 December read 2,500 high for every objection.
const SENDER = '0x' + '00'.repeat(20)
for (const a of [addr.toString(), SENDER]) evm.journal.addAlwaysWarmAddress(a)
// A refutation is a different transaction from the posting: the challenge window sits between them, so the header
// slots an objection reads are cold again when it runs, and EIP-2929 charges 2,100 for each instead of 100. Driving
// one EVM instance through post and objection back to back leaves them warm and understates every objection by
// 6,000 gas, three slots. The access list is therefore reset between the two, and the sender and the target are
// warmed again, which is the state a transaction starts in.
const txBoundary = () => {
  evm.journal.cleanJournal()
  for (const a of [addr.toString(), SENDER]) evm.journal.addAlwaysWarmAddress(a)
}

const price = hex => { const b = hexToBytes(hex); let z = 0; for (const x of b) if (x === 0) z++; return (b.length - z) * 16 + z * 4 }
async function call (hex) {
  const r = await evm.runCall({ to: addr, data: hexToBytes(hex), gasLimit: 300000000n })
  const err = r.execResult.exceptionError ? String(r.execResult.exceptionError.error ?? r.execResult.exceptionError) : null
  return { err, gas: Number(r.execResult.executionGasUsed) + price(hex), ret: bytesToHex(r.execResult.returnValue).slice(0, 10) }
}
let postCtr = 0
async function post (root) {
  const statement = w(++postCtr)
  let hex = sel('post(bytes32,bytes32,uint64,bytes32[])') + statement + root + w(M) + w(0x80) + w(5)
  for (let i = 0; i < 5; i++) hex += rnd()
  const r = await call(hex)
  if (r.err) throw new Error('post: ' + r.err)
  return bytesToHex(keccak256(hexToBytes('0x' + statement + root + w(M).slice(48) + '00'.repeat(20)))).slice(2)
}

// ------------------------------------------------------------------ building a refutation from a broken record
function objection (hx, i, id) {
  const r = REC[i], s = slice(hx, r)
  if (r.kind === 'a5a') {
    const nxt = slice(hx, REC[i + 1])
    return { tag: 'A5_transcript',
      data: sel('objectTranscript(bytes32,uint64,bytes32,bytes32,bytes32,bytes32[],bytes32[])') + id + w(i) +
        s + nxt.slice(0, 64) + nxt.slice(64, 128) + w(32 * 7) + w(32 * 7 + 32 * (1 + LOGM)) +
        arr(pathFor(i)) + arr(pathFor(i + 1)) }
  }
  if (r.kind === 'a1') {
    return { tag: 'A1_path_step',
      data: sel('objectPathStep(bytes32,uint64,bytes32,bytes32,bytes32,uint8,bytes32[])') + id + w(i) +
        s.slice(0, 64) + s.slice(64, 128) + s.slice(128, 192) + w(parseInt(s.slice(192, 194), 16)) +
        w(32 * 7) + arr(pathFor(i)) }
  }
  if (r.kind === 'a3') {
    return { tag: 'A3_grinding',
      data: sel('objectGrinding(bytes32,uint64,bytes32,uint256,uint8,bytes32[])') + id + w(i) +
        s.slice(0, 64) + s.slice(64, 128) + w(parseInt(s.slice(128, 130), 16)) + w(32 * 6) + arr(pathFor(i)) }
  }
  if (r.kind === 'a2') {
    const n = K_FOLD, ls = []
    for (let j = 0; j < n; j++) ls.push(s.slice(j * 64, j * 64 + 64))
    return { tag: 'A2_fold',
      data: sel('objectFold(bytes32,uint64,uint256,uint256,uint256[],bytes32[])') + id + w(i) +
        s.slice(n * 64, n * 64 + 64) + s.slice(n * 64 + 64, n * 64 + 128) +
        w(32 * 6) + w(32 * 6 + 32 * (1 + n)) + arr(ls) + arr(pathFor(i)) }
  }
  if (r.kind === 'a4') {
    const n = DEG, cs = []
    for (let j = 0; j < n; j++) cs.push(s.slice(j * 64, j * 64 + 64))
    return { tag: 'A4_final_poly',
      data: sel('objectFinalPoly(bytes32,uint64,uint256,uint256,uint16,uint256[],bytes32[])') + id + w(i) +
        s.slice(n * 64, n * 64 + 64) + s.slice(n * 64 + 64, n * 64 + 128) +
        w(parseInt(s.slice(n * 64 + 128, n * 64 + 132), 16)) + w(32 * 7) + w(32 * 7 + 32 * (1 + n)) +
        arr(cs) + arr(pathFor(i)) }
  }
  return null
}

// ------------------------------------------------------------------ the sweep
const MUT = MODE === 'full' ? [1, 0x80, null] : [1]
const rows = ['id,mode,stratum,record,record_kind,byte_off,old_byte,new_byte,v_verdict,tag,objection_accepted,gas,exception,note']
const exceptions = []
const tagGas = {}
let n = 0, rejected = 0, accepted = 0, nochange = 0

if (verify(bodyHex).length !== 0) throw new Error('the unmutated body must be accepted by the reference verifier')

for (let off = 0; off < BODY_BYTES; off++) {
  const ri = recAt(off), r = REC[ri]
  const old = parseInt(bodyHex.slice(off * 2, off * 2 + 2), 16)
  for (const m of MUT) {
    const nb = m === null ? (old ^ (1 + (parseInt(rnd().slice(0, 2), 16) % 255))) & 0xff : (old ^ m) & 0xff
    if (nb === old) continue
    n++
    const hx = bodyHex.slice(0, off * 2) + nb.toString(16).padStart(2, '0') + bodyHex.slice(off * 2 + 2)
    ov = new Map()
    const root = setLeaf(ri, leafOf(hx, r))
    const bad = verify(hx)
    const row = [n, MODE, r.kind, ri, r.note.replace(/,/g, ';'), off, old, nb]
    if (bad.length === 0) {
      nochange++
      rows.push(row.concat(['accept', '', '', '', 'false', 'byte the predicates do not read']).join(','))
      continue
    }
    rejected++
    const id = await post(root)
    txBoundary()
    const ob = objection(hx, bad[0], id)
    if (!ob) {
      exceptions.push(row.concat(['reject', '', 'false', '', 'true', 'no objection builder for this record kind']).join(','))
      rows.push(exceptions[exceptions.length - 1]); continue
    }
    const res = await call(ob.data)
    if (res.err) {
      exceptions.push(row.concat(['reject', ob.tag, 'false', '', 'true', 'contract reverted: ' + res.err + ' ' + res.ret]).join(','))
      rows.push(exceptions[exceptions.length - 1]); continue
    }
    accepted++
    ;(tagGas[ob.tag] ??= []).push(res.gas)
    rows.push(row.concat(['reject', ob.tag, 'true', res.gas, 'false', '']).join(','))
  }
}

// ------------------------------------------------------------------ negative control for Proposition 2
ov = new Map()
const goodRoot = base[base.length - 1][0]
const control = []
for (let i = 0; i < REC.length; i++) {
  const ob = objection(bodyHex, i, await post(goodRoot))
  txBoundary()
  if (!ob) continue
  const res = await call(ob.data)
  control.push({ case: 'honest_record_' + REC[i].kind + '_' + i, tag: ob.tag, accepted: !res.err, err: res.err ?? '', ret: res.ret })
}
{ // A1 with the side flipped: the side is committed, so the opening must fail rather than the predicate
  const i = REC.findIndex(r => r.kind === 'a1'), s = slice(bodyHex, REC[i])
  const data = sel('objectPathStep(bytes32,uint64,bytes32,bytes32,bytes32,uint8,bytes32[])') + (await post(goodRoot)) +
    w(i) + s.slice(0, 64) + s.slice(64, 128) + s.slice(128, 192) + w(parseInt(s.slice(192, 194), 16) === 0 ? 1 : 0) +
    w(32 * 7) + arr(pathFor(i))
  txBoundary()
  const res = await call(data)
  control.push({ case: 'a1_side_flipped', tag: 'A1_path_step', accepted: !res.err, err: res.err ?? '', ret: res.ret })
}
{ // an index past the number of records
  const i = REC.findIndex(r => r.kind === 'a3'), s = slice(bodyHex, REC[i])
  const data = sel('objectGrinding(bytes32,uint64,bytes32,uint256,uint8,bytes32[])') + (await post(goodRoot)) +
    w(M + 1) + s.slice(0, 64) + s.slice(64, 128) + w(GRIND_BITS) + w(32 * 6) + arr(pathFor(i))
  txBoundary()
  const res = await call(data)
  control.push({ case: 'index_out_of_range', tag: 'A3_grinding', accepted: !res.err, err: res.err ?? '', ret: res.ret })
}
const controlFailures = control.filter(c => c.accepted)

const med = a => { const b = a.slice().sort((x, y) => x - y); return b.length ? b[b.length >> 1] : null }
const iqr = a => { const b = a.slice().sort((x, y) => x - y); return b.length ? [b[Math.floor(b.length * 0.25)], b[Math.floor(b.length * 0.75)]] : null }
const summary = {
  mode: MODE, seed: SEED, body_bytes: BODY_BYTES, records: REC.length, depth: LOGM,
  mutations_per_byte: MUT.length, sample_size: n,
  verifier_rejected: rejected, objections_accepted: accepted, verdict_unchanged: nochange,
  exceptions: exceptions.length,
  gas_by_tag: Object.fromEntries(Object.entries(tagGas).map(([k, v]) => [k, { n: v.length, median: med(v), iqr: iqr(v) }])),
  negative_control: { cases: control.length, accepted_against_a_valid_proof: controlFailures.length, detail: control }
}
if (OUT) {
  // The commit is part of the file name. The construction is what E8 tests, so a second run on a corrected
  // construction must not overwrite the data of the first: both are results, and the first is the one that found
  // the condition Proposition 1 was missing.
  let commit = 'nogit'
  try { commit = execSync('git rev-parse --short=7 HEAD', { encoding: 'utf8' }).trim() } catch {}
  summary.commit = commit
  const tag = MODE + '_' + commit
  mkdirSync(OUT, { recursive: true })
  writeFileSync(OUT + '/e8_mutations_' + tag + '.csv', rows.join('\n') + '\n')
  writeFileSync(OUT + '/e8_summary_' + tag + '.json', JSON.stringify(summary, null, 2) + '\n')
  writeFileSync(OUT + '/e8_exceptions_' + tag + '.csv', [rows[0]].concat(exceptions).join('\n') + '\n')
}
console.log(JSON.stringify(summary.gas_by_tag))
console.log('e8_sample_size ' + n)
console.log('e8_rejections ' + rejected)
console.log('e8_objections_accepted ' + accepted)
console.log('e8_verdict_unchanged ' + nochange)
console.log('e8_exceptions ' + exceptions.length)
console.log('e8_control_false_accepts ' + controlFailures.length)
console.log('e8_mutations_ok ' + (exceptions.length === 0 && controlFailures.length === 0 ? 1 : 0))
