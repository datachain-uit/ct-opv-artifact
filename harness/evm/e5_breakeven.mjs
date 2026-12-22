// E5: where the pairing-based route stops being the cheaper one.
// The hash-based route is priced with the four-term law validated in E4; the pairing route is measured on the
// same pinned EVM, with the precompiles doing the real work. Both include what the payload costs to post.
import { EVM } from '@ethereumjs/evm'
import { Common, Chain, Hardfork } from '@ethereumjs/common'
import { hexToBytes, bytesToHex, Address } from '@ethereumjs/util'
import { keccak256 } from 'ethereum-cryptography/keccak.js'
import { randomBytes } from 'crypto'
import { readFileSync } from 'fs'
import { createRequire } from 'module'
const solc = createRequire(import.meta.url)('solc')

const PRICE = { hash: 312.94, folded: 382.57, word: 163.54 }   // measured in E4
const BYTE = { cancun: [16, 4], prague: [40, 10] }             // EIP-2028, EIP-7623

const here = new URL('.', import.meta.url).pathname
const out = JSON.parse(solc.compile(JSON.stringify({
  language: 'Solidity',
  sources: { 'PairingRoute.sol': { content: readFileSync(here + 'PairingRoute.sol', 'utf8') } },
  settings: { viaIR: true, optimizer: { enabled: true, runs: 200 }, outputSelection: { '*': { '*': ['evm.bytecode.object'] } } }
})))
for (const e of out.errors || []) if (e.severity === 'error') throw new Error(e.formattedMessage)
const code = out.contracts['PairingRoute.sol'].PairingRoute.evm.bytecode.object

const sel = s => bytesToHex(keccak256(new TextEncoder().encode(s))).slice(0, 10)
const w = x => BigInt(x).toString(16).padStart(64, '0')
const S = sel('verify(uint256[2],uint256[2][2],uint256[2],uint256[])')
const Q = 21888242871839275222246405745257275088696311157297823662689037894645226208583n
const G2 = [11559732032986387107991004021392285783925812861821192530917403151452391805634n,
            10857046999023057135944570762232829481370756359578518086990519993285655852781n,
            4082367875863433681332203403145435568316851327593401208105741076214120093531n,
            8495653923123431417604973247489272438418190587263600148770280649306958101930n]

const evm = await EVM.create({ common: new Common({ chain: Chain.Mainnet, hardfork: Hardfork.Cancun }) })
const addr = new Address(hexToBytes('0x' + '44'.repeat(20)))
const dep = await evm.runCall({ data: hexToBytes('0x' + code), gasLimit: 200000000n })
if (dep.execResult.exceptionError) throw new Error('deploy: ' + dep.execResult.exceptionError)
await evm.stateManager.putContractCode(addr, dep.execResult.returnValue)

const intrinsic = (bytes, fork) => {
  const [nz, z] = BYTE[fork]
  let zeros = 0
  for (const b of bytes) if (b === 0) zeros++
  return (bytes.length - zeros) * nz + zeros * z
}

console.log('public_inputs,calldata_bytes,exec_gas,pairing_total_cancun,pairing_total_prague')
const pairing = {}
for (const n of [1, 2, 4, 8, 16, 32, 64, 128, 192, 256, 384, 512]) {
  // a = G1, b = G2, c = G1, then n public inputs
  let hex = S + w(1) + w(2) + w(G2[0]) + w(G2[1]) + w(G2[2]) + w(G2[3]) + w(1) + w(2) + w(0x100 + 0x80)
  // the dynamic array sits after the four static words of b plus a and c: recompute the offset properly
  const head = w(1) + w(2) + w(G2[0]) + w(G2[1]) + w(G2[2]) + w(G2[3]) + w(1) + w(2)
  const offset = 32 * 9                          // a(2) + b(4) + c(2) + the offset word itself
  let arr = w(n)
  for (let i = 0; i < n; i++) arr += bytesToHex(randomBytes(32)).slice(2)
  hex = S + head + w(offset) + arr
  const r = await evm.runCall({ to: addr, data: hexToBytes(hex), gasLimit: 400000000n })
  if (r.execResult.exceptionError) throw new Error(`n=${n}: ${r.execResult.exceptionError}`)
  const bytes = hexToBytes(hex)
  const exec = Number(r.execResult.executionGasUsed)
  pairing[n] = { cancun: exec + intrinsic(bytes, 'cancun'), prague: exec + intrinsic(bytes, 'prague') }
  console.log([n, bytes.length, exec, pairing[n].cancun, pairing[n].prague].join(','))
}
console.log('e5_pairing_ok 1')
