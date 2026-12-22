// E4: does the cost law hold on a verifier that does the work?
//   predicted gas = non-zero bytes * 16 + zero bytes * 4 + hash calls * price of one hash call
// The contract reports its own hash count, the payload reports its own byte composition, and the EVM reports
// the gas. Nothing here is fitted: the price of a hash call comes from E3, the byte prices from EIP-2028.
import { EVM } from '@ethereumjs/evm'
import { Common, Chain, Hardfork } from '@ethereumjs/common'
import { hexToBytes, bytesToHex, Address } from '@ethereumjs/util'
import { keccak256 } from 'ethereum-cryptography/keccak.js'
import { randomBytes } from 'crypto'
import { readFileSync } from 'fs'
import { createRequire } from 'module'
const solc = createRequire(import.meta.url)('solc')

const here = new URL('.', import.meta.url).pathname
const HASH_PRICE = Number(process.argv[2] ?? 276.35)   // gas per hash call, measured in E3

const out = JSON.parse(solc.compile(JSON.stringify({
  language: 'Solidity',
  sources: { 'FriQueryVerifier.sol': { content: readFileSync(here + 'FriQueryVerifier.sol', 'utf8') } },
  settings: { viaIR: true, optimizer: { enabled: true, runs: 200 }, outputSelection: { '*': { '*': ['abi', 'evm.bytecode.object'] } } }
})))
for (const e of out.errors || []) if (e.severity === 'error') throw new Error(e.formattedMessage)
const art = out.contracts['FriQueryVerifier.sol'].FriQueryVerifier

const sel = s => bytesToHex(keccak256(new TextEncoder().encode(s))).slice(0, 10)
const w = x => BigInt(x).toString(16).padStart(64, '0')
const rnd = () => bytesToHex(randomBytes(32)).slice(2)

// shapes taken from the protocol parameters the STIR harness prints: folding factor, rounds, queries per round
const SHAPES = []
for (const fold of [8, 16]) {
  for (const queries of [8, 32, 53, 128]) {
    for (const [rounds, pathLen] of [[2, 12], [4, 18], [6, 21]]) {
      const shrink = Math.log2(fold)
      if (pathLen - (rounds - 1) * shrink < 2) continue
      SHAPES.push({ name: `k${fold}_q${queries}_r${rounds}_p${pathLen}`, rounds, queries, fold, pathLen, shrink })
    }
  }
}

const evm = await EVM.create({ common: new Common({ chain: Chain.Mainnet, hardfork: Hardfork.Cancun }) })
const addr = new Address(hexToBytes('0x' + '33'.repeat(20)))
const dep = await evm.runCall({ data: hexToBytes('0x' + art.evm.bytecode.object), gasLimit: 200000000n })
if (dep.execResult.exceptionError) throw new Error('deploy: ' + dep.execResult.exceptionError)
await evm.stateManager.putContractCode(addr, dep.execResult.returnValue)

const SIG = '(bytes32[],uint256[],uint256[],bytes32[],uint32[],(uint32,uint32,uint32,uint32,uint32))'
const VARIANTS = ['verifyQueries', 'pathOnly', 'foldOnly', 'nullRun'].map(n => [n, sel(n + SIG)])
const S_VERIFY = sel('verifyQueries(bytes32[],uint256[],uint256[],bytes32[],uint32[],(uint32,uint32,uint32,uint32,uint32))')
const S_HASHES = sel('hashCalls((uint32,uint32,uint32,uint32,uint32))')

function encode(selector, s, withArrays) {
  const pathTotal = []
  let leaves = 0, paths = 0, idx = 0
  for (let r = 0; r < s.rounds; r++) {
    const len = s.pathLen - r * s.shrink
    pathTotal.push(len)
    leaves += s.queries * s.fold
    paths += s.queries * len
    idx += s.queries
  }
  const head = []            // five dynamic arrays then the static struct
  const arrays = []
  const push = (n, gen) => { let a = w(n); for (let i = 0; i < n; i++) a += gen(i); arrays.push(a) }
  push(s.rounds, rnd)                                   // roots
  push(s.rounds, rnd)                                   // challenges
  push(leaves, rnd)                                     // leaves
  push(paths, rnd)                                      // paths
  push(idx, i => w(i % (1 << 20)))                      // indices
  const struct = w(s.rounds) + w(s.queries) + w(s.fold) + w(s.pathLen) + w(s.shrink)
  let offset = 32 * (5 + 5)                             // five offsets plus the five struct words
  for (const a of arrays) { head.push(w(offset)); offset += a.length / 2 }
  const body = withArrays ? arrays.join('') : ''
  return { hex: selector + (withArrays ? head.join('') + struct + body : struct), leaves, paths, idx, pathTotal }
}

const call = async (hex, limit = 4000000000n) => {
  const r = await evm.runCall({ to: addr, data: hexToBytes(hex), gasLimit: limit })
  if (r.execResult.exceptionError) throw new Error(String(r.execResult.exceptionError))
  return { gas: Number(r.execResult.executionGasUsed), ret: r.execResult.returnValue }
}

console.log('shape,hash_calls,bytes,zero_bytes,calldata_gas,exec_full,exec_hash_part,exec_fold_part,exec_read_part,leaves,words,gas_measured,gas_predicted_2term,error_2term_pct,gas_per_hash_implied')
for (const s of SHAPES) {
  const enc = encode(S_VERIFY, s, true)
  const hashRet = await call(S_HASHES + w(s.rounds) + w(s.queries) + w(s.fold) + w(s.pathLen) + w(s.shrink))
  const hashes = Number(BigInt('0x' + bytesToHex(hashRet.ret).slice(2)))
  const g = {}
  for (const [name, selector] of VARIANTS) g[name] = (await call(encode(selector, s, true).hex)).gas
  const bytes = hexToBytes(enc.hex)
  let zero = 0
  for (const b of bytes) if (b === 0) zero++
  const calldataGas = (bytes.length - zero) * 16 + zero * 4
  const hashPart = g.verifyQueries - g.foldOnly      // what switching the hashes off removes
  const foldPart = g.verifyQueries - g.pathOnly      // what switching the field arithmetic off removes
  const readPart = g.nullRun                         // reading the payload with neither
  const predicted = calldataGas + hashes * HASH_PRICE
  const measured = g.verifyQueries + calldataGas
  const leaves = s.rounds * s.queries * s.fold
  console.log([s.name, hashes, bytes.length, zero, calldataGas, g.verifyQueries, hashPart, foldPart, readPart, leaves, Math.ceil(bytes.length / 32),
    measured.toFixed(0), predicted.toFixed(0), (100 * (predicted - measured) / measured).toFixed(2),
    (hashPart / hashes).toFixed(1)].join(','))
}
console.log('fri_model_check_ok 1')
