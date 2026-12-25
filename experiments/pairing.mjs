// The pairing baseline: a Groth16-style check (four pairs) on the pinned EVM, for 1 to 512 public inputs.
// Each call is charged as one transaction: 21000 + calldata + execution, with the caller, the contract and every
// precompile warm from the start (EIP-2929), and the floors of EIP-7623 and EIP-7976 applied.
// The proof points A and C are fixed multiples of the G1 generator and the public inputs are fixed field elements,
// all derived from the labels below, so the calldata has the size and the byte mix of a real proof and every run
// gives the same numbers. B is the G2 generator.
// Every row is also replayed through VM.runTx of the same library; a difference is reported as pairing_vm_mismatch.
//   node experiments/pairing.mjs [out dir]
import { EVM } from '@ethereumjs/evm'
import { Common, Chain, Hardfork } from '@ethereumjs/common'
import { hexToBytes, bytesToHex, Address } from '@ethereumjs/util'
import { keccak256 } from 'ethereum-cryptography/keccak.js'
import { readFileSync, mkdirSync, writeFileSync } from 'fs'
import { createRequire } from 'module'
const rq = createRequire(import.meta.url)
const solc = rq('solc')
const { VM } = rq('@ethereumjs/vm'); const { LegacyTransaction } = rq('@ethereumjs/tx'); const { Block } = rq('@ethereumjs/block')

const here = new URL('../contracts/', import.meta.url).pathname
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
const R = 21888242871839275222246405745257275088548364400416034343698204186575808495617n
const G2 = [11559732032986387107991004021392285783925812861821192530917403151452391805634n,
            10857046999023057135944570762232829481370756359578518086990519993285655852781n,
            4082367875863433681332203403145435568316851327593401208105741076214120093531n,
            8495653923123431417604973247489272438418190587263600148770280649306958101930n]
const fe = label => BigInt(bytesToHex(keccak256(new TextEncoder().encode(label)))) % R

const common = new Common({ chain: Chain.Mainnet, hardfork: Hardfork.Cancun })
const evm = await EVM.create({ common })
const addr = new Address(hexToBytes('0x' + '44'.repeat(20)))
const caller = new Address(hexToBytes('0x' + 'a11ce00000000000000000000000000000000001'))
const dep = await evm.runCall({ data: hexToBytes('0x' + code), gasLimit: 200000000n })
if (dep.execResult.exceptionError) throw new Error('deploy: ' + dep.execResult.exceptionError)
await evm.stateManager.putContractCode(addr, dep.execResult.returnValue)
const vm = await VM.create({ common, evm, stateManager: evm.stateManager })

// one transaction: fresh access list; caller, contract and precompiles warm; original storage values reset
async function tx (data) {
  evm.journal.cleanJournal()
  evm.stateManager.originalStorageCache.clear()
  for (const [a] of evm.precompiles.entries()) evm.journal.addAlwaysWarmAddress(a)
  evm.journal.addAlwaysWarmAddress(addr.toString())
  evm.journal.addAlwaysWarmAddress(caller.toString())
  const r = await evm.runCall({ to: addr, caller, origin: caller, data, gasLimit: 400000000n })
  if (r.execResult.exceptionError) throw new Error(String(r.execResult.exceptionError))
  return Number(r.execResult.executionGasUsed)
}
async function viaVM (data) {
  const t = LegacyTransaction.fromTxData({ to: addr, data, gasLimit: 400000000n, gasPrice: 7n, nonce: 0n }, { common, freeze: false })
  t.getSenderAddress = () => caller; t.isSigned = () => true
  const block = Block.fromBlockData({ header: { number: 1n, baseFeePerGas: 7n, gasLimit: 800000000n } }, { common, skipConsensusFormatValidation: true })
  const x = await vm.runTx({ tx: t, block, skipNonce: true, skipBalance: true, skipBlockGasLimitValidation: true, skipHardForkValidation: true })
  if (x.execResult.exceptionError) throw new Error(String(x.execResult.exceptionError))
  return Number(x.totalGasSpent)
}
const mulG1 = async s => {   // [s]G1 by the ecMul precompile
  const r = await evm.runCall({ to: new Address(hexToBytes('0x' + '00'.repeat(19) + '07')), data: hexToBytes('0x' + w(1) + w(2) + w(s)), gasLimit: 100000n })
  if (r.execResult.exceptionError) throw new Error('ecMul')
  return bytesToHex(r.execResult.returnValue).slice(2)
}
const A = await mulG1(fe('ct-opv pairing baseline: proof point A'))
const C = await mulG1(fe('ct-opv pairing baseline: proof point C'))

const fees = (bytes, exec) => {
  const zeros = bytes.filter(b => b === 0).length, nz = bytes.length - zeros, std = 16 * nz + 4 * zeros
  return [zeros, 21000 + std + exec, 21000 + Math.max(std + exec, 40 * nz + 10 * zeros), 21000 + Math.max(std + exec, 64 * bytes.length)]
}

const lines = ['public_inputs,calldata_bytes,zero_bytes,exec_gas,tx_cancun,tx_7623,tx_7976']
let mismatch = 0
for (const n of [1, 2, 4, 8, 16, 32, 64, 128, 192, 256, 384, 512]) {
  // a(2 words) + b(4) + c(2) + the offset of the dynamic array, then its length and the n inputs
  let arr = w(n)
  for (let i = 0; i < n; i++) arr += w(fe('ct-opv pairing baseline: public input ' + i))
  const data = hexToBytes(S + A + w(G2[0]) + w(G2[1]) + w(G2[2]) + w(G2[3]) + C + w(32 * 9) + arr)
  const exec = await tx(data)
  const f = fees(data, exec)
  const charged = await viaVM(data)
  if (charged !== f[1]) { mismatch++; console.log(`VM MISMATCH n=${n}: harness ${f[1]} vm ${charged}`) }
  lines.push([n, data.length, exec === undefined ? '' : f[0], exec, f[1], f[2], f[3]].join(','))
}
console.log(lines.join('\n'))
console.log(`pairing_rows ${lines.length - 1}`)
console.log(`pairing_vm_mismatch ${mismatch}`)
console.log('pairing_done 1')
const OUT = process.argv[2] && process.env.LAB_PILOT === '1' ? process.argv[2] + '/pilot' : process.argv[2]
if (OUT) { mkdirSync(OUT, { recursive: true }); writeFileSync(`${OUT}/pairing.csv`, lines.join('\n') + '\n') }
