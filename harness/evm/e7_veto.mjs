// E7: what VETO costs on chain. The optimistic path posts a header; an objection checks one atomic predicate.
// Every opening is built from a real Merkle tree so the contract's checks run in full, as in a real refutation.
// The leaf content is drawn from a seeded stream, not from the system RNG: calldata gas depends on how many zero
// bytes the payload happens to contain, so an unseeded run moves the reported gas by a few tens of gas.
import { EVM } from '@ethereumjs/evm'
import { Common, Chain, Hardfork } from '@ethereumjs/common'
import { hexToBytes, bytesToHex, Address } from '@ethereumjs/util'
import { keccak256 } from 'ethereum-cryptography/keccak.js'
import { readFileSync } from 'fs'
import { createRequire } from 'module'
const solc = createRequire(import.meta.url)('solc')
const here = new URL('.', import.meta.url).pathname

const art = JSON.parse(solc.compile(JSON.stringify({
  language: 'Solidity', sources: { 'Veto.sol': { content: readFileSync(here + 'Veto.sol', 'utf8') } },
  settings: { viaIR: true, optimizer: { enabled: true, runs: 200 }, outputSelection: { '*': { '*': ['evm.bytecode.object'] } } }
})))
for (const e of art.errors || []) if (e.severity === 'error') throw new Error(e.formattedMessage)
const code = art.contracts['Veto.sol'].Veto.evm.bytecode.object

const K = h => bytesToHex(keccak256(hexToBytes('0x' + h))).slice(2)
const sel = s => bytesToHex(keccak256(new TextEncoder().encode(s))).slice(0, 10)
const w = x => BigInt(x).toString(16).padStart(64, '0')
const SEED = 'e7'.repeat(32)                 // fixed, so every run of this script reports the same gas
let ctr = 0
const rnd = () => K(w(++ctr) + SEED)
const MOD = (1n << 64n) - (1n << 32n) + 1n   // Goldilocks, the field the STIR harness works over
const fe = () => (BigInt('0x' + rnd()) % MOD).toString()

// Merkle tree over leaf hashes, duplicating the last node on an odd level, as the contract's walk assumes
function build (leaves) {
  const lv = [leaves.slice()]
  while (lv[lv.length - 1].length > 1) {
    const c = lv[lv.length - 1], n = []
    for (let i = 0; i < c.length; i += 2) n.push(K(c[i] + (c[i + 1] ?? c[i])))
    lv.push(n)
  }
  return lv
}
const proofFor = (lv, index) => {
  const p = []; let i = index
  for (let d = 0; d < lv.length - 1; d++) { p.push(lv[d][i ^ 1] ?? lv[d][i]); i >>= 1 }
  return p
}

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

const price = hex => { const b = hexToBytes(hex); let z = 0; for (const x of b) if (x === 0) z++; return { cd: (b.length - z) * 16 + z * 4, len: b.length } }
const call = async (hex, label, value = 0n) => {
  const r = await evm.runCall({ to: addr, data: hexToBytes(hex), gasLimit: 300000000n, value })
  if (r.execResult.exceptionError) throw new Error(label + ': ' + r.execResult.exceptionError + ' ' + bytesToHex(r.execResult.returnValue).slice(0, 20))
  const p = price(hex)
  return { exec: Number(r.execResult.executionGasUsed), cd: p.cd, total: Number(r.execResult.executionGasUsed) + p.cd, len: p.len }
}
// A refutation is a different transaction from the posting: the challenge window sits between them, so the header
// slots an objection reads are cold again when it runs, and EIP-2929 charges 2,100 for each instead of 100. Driving
// one EVM instance through post and objection back to back leaves them warm and understates every objection by
// 6,000 gas, three slots. The access list is therefore reset between the two, and the sender and the target are
// warmed again, which is the state a transaction starts in.
const txBoundary = () => {
  evm.journal.cleanJournal()
  for (const a of [addr.toString(), SENDER]) evm.journal.addAlwaysWarmAddress(a)
}
const arr = a => w(a.length) + a.join('')

const LOGM = 16, M = 1 << LOGM
console.log('step,predicate,depth,exec_gas,calldata_gas,total_gas,calldata_bytes')

// One proof body. Each record below is the preimage of its leaf, exactly as the matching predicate reads it.
const prevState = rnd(), record = rnd(), curState = rnd()                       // A5, two consecutive records
const lower = rnd(), sibling = rnd(), upper = rnd()                             // A1, one path step
const gState = rnd(), nonce = w(7), bits = 24                                   // A3, one grinding check
const K_FOLD = 8                                                                // folding factor 8, as the k8 shapes of E4
const foldLeaves = Array.from({ length: K_FOLD }, fe)
const challenge = fe()
const trueFold = (() => { let f = 0n; for (let i = K_FOLD; i > 0; i--) f = (f * BigInt(challenge) + BigInt(foldLeaves[i - 1])) % MOD; return f })()
const claimed = ((trueFold + 1n) % MOD).toString()                              // off by one: the fold predicate is false
const DEG = 8, degreeBound = DEG - 1                                            // A4, the final polynomial
const coeffs = Array.from({ length: DEG }, fe)
const point = fe()
const trueEval = (() => { let e = 0n; for (let i = DEG; i > 0; i--) e = (e * BigInt(point) + BigInt(coeffs[i - 1])) % MOD; return e })()
const claimedEval = ((trueEval + 1n) % MOD).toString()                          // off by one: the final check is false

const leaves = [
  K(prevState),                                                   // 0: A5 first record, the previous state
  K(record + curState),                                           // 1: A5 second record
  K(lower + sibling + upper + '00'),                              // 2: A1, rightSide is committed as one byte
  K(gState + nonce + w(bits).slice(62)),                          // 3: A3
  K(foldLeaves.map(w).join('') + w(challenge) + w(claimed)),      // 4: A2
  K(coeffs.map(w).join('') + w(point) + w(claimedEval) + w(degreeBound).slice(60))  // 5: A4
]
while (leaves.length < M) leaves.push(rnd())
const lv = build(leaves)
const root = lv[lv.length - 1][0]

async function postOne () {
  const statement = rnd()
  let hex = sel('post(bytes32,bytes32,uint64,bytes32[])') + statement + root + w(M) + w(0x80) + w(5)
  for (let i = 0; i < 5; i++) hex += rnd()
  const r = await call(hex, 'post')
  const sender = '00'.repeat(20)
  const id = bytesToHex(keccak256(hexToBytes('0x' + statement + root + w(M).slice(48) + sender))).slice(2)
  return { r, id }
}

const first = await postOne()
console.log(['post', 'optimistic', LOGM, first.r.exec, first.r.cd, first.r.total, first.r.len].join(','))

const cases = [
  ['A1_path_step', sel('objectPathStep(bytes32,uint64,bytes32,bytes32,bytes32,uint8,bytes32[])'),
    id => id + w(2) + lower + sibling + upper + w(0) + w(32 * 7) + arr(proofFor(lv, 2))],
  ['A2_fold', sel('objectFold(bytes32,uint64,uint256,uint256,uint256[],bytes32[])'),
    id => id + w(4) + w(challenge) + w(claimed) + w(32 * 6) + w(32 * 6 + 32 * (1 + K_FOLD)) +
          arr(foldLeaves.map(w)) + arr(proofFor(lv, 4))],
  ['A3_grinding', sel('objectGrinding(bytes32,uint64,bytes32,uint256,uint8,bytes32[])'),
    id => id + w(3) + gState + nonce + w(bits) + w(32 * 6) + arr(proofFor(lv, 3))],
  ['A4_final_poly', sel('objectFinalPoly(bytes32,uint64,uint256,uint256,uint16,uint256[],bytes32[])'),
    id => id + w(4 + 1) + w(point) + w(claimedEval) + w(degreeBound) + w(32 * 7) + w(32 * 7 + 32 * (1 + DEG)) +
          arr(coeffs.map(w)) + arr(proofFor(lv, 5))],
  ['A5_transcript', sel('objectTranscript(bytes32,uint64,bytes32,bytes32,bytes32,bytes32[],bytes32[])'),
    id => id + w(0) + prevState + record + curState + w(32 * 7) + w(32 * 7 + 32 * (1 + LOGM)) +
          arr(proofFor(lv, 0)) + arr(proofFor(lv, 1))]
]
for (const [name, s, enc] of cases) {
  const p = await postOne()
  txBoundary()
  try {
    const r = await call(s + enc(p.id), name)
    console.log(['object', name, LOGM, r.exec, r.cd, r.total, r.len].join(','))
  } catch (e) { console.log(['object', name, LOGM, 'ERROR', String(e.message).slice(0, 70)].join(',')) }
}
console.log('e7_veto_ok 1')
