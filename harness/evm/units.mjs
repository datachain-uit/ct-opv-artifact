// Unit prices of the on-chain cost model, measured on a pinned EVM.
//   gas per level of a keccak Merkle authentication path (execution work),
//   gas per level of the same path as calldata, under Cancun and under Prague (EIP-7623),
//   gas of one hash call, keccak against Blake2s, to price the hash choice.
// Every number is read from the EVM; the only arithmetic here is a least-squares slope over depths.
import { EVM } from '@ethereumjs/evm'
import { Common, Chain, Hardfork } from '@ethereumjs/common'
import { hexToBytes, bytesToHex, Address } from '@ethereumjs/util'
import { keccak256 } from 'ethereum-cryptography/keccak.js'
import { randomBytes } from 'crypto'
import { readFileSync } from 'fs'
import { createRequire } from 'module'
const require_ = createRequire(import.meta.url)
const solc = require_('solc')

const DEPTHS = [1, 4, 8, 12, 16, 20, 24, 28, 32]
const here = new URL('.', import.meta.url).pathname
const src = n => readFileSync(here + n, 'utf8')

function compile (entry, extra = []) {
  const sources = { [entry]: { content: src(entry) } }
  for (const e of extra) sources[e] = { content: src(e) }
  const out = JSON.parse(solc.compile(JSON.stringify({
    language: 'Solidity',
    sources,
    settings: { optimizer: { enabled: true, runs: 200 }, outputSelection: { '*': { '*': ['evm.bytecode.object'] } } }
  })))
  for (const e of out.errors || []) if (e.severity === 'error') throw new Error(e.formattedMessage)
  const file = out.contracts[entry]
  const name = Object.keys(file)[0]
  return file[name].evm.bytecode.object
}

const sel = s => bytesToHex(keccak256(new TextEncoder().encode(s))).slice(0, 10)
const w = x => BigInt(x).toString(16).padStart(64, '0')
const rnd = () => bytesToHex(randomBytes(32)).slice(2)

// intrinsic transaction cost: the price of putting the proof on the chain
const intrinsicCancun = b => { let g = 21000n; for (const x of b) g += (x === 0 ? 4n : 16n); return g }
const intrinsicPrague = b => {               // EIP-7623: max(standard, floor)
  let t = 0n; for (const x of b) t += (x === 0 ? 1n : 4n)
  const standard = 21000n + t * 4n, floor = 21000n + t * 10n
  return standard > floor ? standard : floor
}

function slope (xs, ys) {                    // least squares, y = a*x + b -> a
  const n = xs.length, sx = xs.reduce((p, c) => p + c, 0), sy = ys.reduce((p, c) => p + c, 0)
  const sxx = xs.reduce((p, c) => p + c * c, 0), sxy = xs.reduce((p, c, i) => p + c * ys[i], 0)
  return (n * sxy - sx * sy) / (n * sxx - sx * sx)
}

async function deploy (evm, code, addrByte) {
  const addr = new Address(hexToBytes('0x' + addrByte.repeat(20)))
  const dep = await evm.runCall({ data: hexToBytes('0x' + code), gasLimit: 80000000n })
  await evm.stateManager.putContractCode(addr, dep.execResult.returnValue)
  return addr
}
const callGas = async (evm, to, hex) => {
  const r = await evm.runCall({ to, data: hexToBytes(hex), gasLimit: 400000000n })
  if (r.execResult.exceptionError) return null
  return Number(r.execResult.executionGasUsed)
}

const probeCode = compile('probe.sol')
const cmpCode = compile('hashcmp.sol', ['Blake2s.sol'])
const S_MERKLE = sel('merkleKeccak(bytes32,bytes32[],uint256)')
const S_NULL = sel('nullArg(bytes32,bytes32[],uint256)')
const encPath = (s, d) => { let a = w(d); for (let i = 0; i < d; i++) a += rnd(); return s + rnd() + w(0x60) + w(0b101010101010101010101) + a }

for (const [hf, intr, tag] of [[Hardfork.Cancun, intrinsicCancun, 'cancun'], [Hardfork.Prague, intrinsicPrague, 'prague']]) {
  const evm = await EVM.create({ common: new Common({ chain: Chain.Mainnet, hardfork: hf }) })
  const probe = await deploy(evm, probeCode, '11')
  const work = [], data = []
  for (const d of DEPTHS) {
    const hex = encPath(S_MERKLE, d)
    const g = await callGas(evm, probe, hex)
    const nul = await callGas(evm, probe, encPath(S_NULL, d))
    work.push(g - nul)
    data.push(Number(intr(hexToBytes(hex))))
  }
  console.log(`${tag}_work_gas_per_level ${slope(DEPTHS, work).toFixed(2)}`)
  console.log(`${tag}_calldata_gas_per_level ${slope(DEPTHS, data).toFixed(2)}`)
  console.log(`${tag}_gas_per_nonzero_byte ${(slope(DEPTHS, data) / 32).toFixed(3)}`)
}

// price of one hash call, and the price of choosing a circuit-friendly hash instead of keccak
{
  const evm = await EVM.create({ common: new Common({ chain: Chain.Mainnet, hardfork: Hardfork.Cancun }) })
  const cmp = await deploy(evm, cmpCode, '22')
  const K = sel('keccakPath(bytes32,bytes32[])'), B = sel('blakePath(bytes32,bytes32[])'), N = sel('nullPath(bytes32,bytes32[])')
  const enc = (s, d) => { let a = w(d); for (let i = 0; i < d; i++) a += rnd(); return s + rnd() + w(0x40) + a }
  const ds = [1, 4, 8, 16], kk = [], bb = []
  for (const d of ds) {
    const n = await callGas(evm, cmp, enc(N, d))
    kk.push(await callGas(evm, cmp, enc(K, d)) - n)
    const b = await callGas(evm, cmp, enc(B, d))
    bb.push(b === null ? NaN : b - n)
  }
  const ks = slope(ds, kk), bs = slope(ds, bb)
  console.log(`keccak_gas_per_level ${ks.toFixed(2)}`)
  console.log(`blake2s_gas_per_level ${Number.isNaN(bs) ? 'revert' : bs.toFixed(2)}`)
  if (!Number.isNaN(bs)) console.log(`blake2s_over_keccak ${(bs / ks).toFixed(1)}`)
}
console.log('evm_units_ok 1')
