// NOTE: kept from an earlier version for its helpers (accounts, ABI encoding, calldata counts). Its deploy() needs an earlier
// contract that is not in this repository and is not used by any experiment. CT-OPV is deployed by src/evm_stark.mjs.
// VETO v2: the pinned EVM (@ethereumjs/evm at Cancun, the same packages as ../evm) with VetoV2.sol deployed on it.
//
// Every call made through `tx` is treated as one transaction: the access list is emptied first and only the sender
// and the contract are warm, which is the state EIP-2929 gives a transaction. A header posted in one transaction is
// therefore cold again when an objection or a settlement reads it, as on chain. Senders are funded accounts with a
// non-zero nonce, so paying a bond to one never creates an account.
//
// Gas is reported as the EVM reports it (executionGasUsed, no intrinsic gas, no calldata gas) together with the
// number of zero and non-zero calldata bytes; `txGas` turns that into the gas of the transaction under three rules.
import { readFileSync } from 'fs'
import { requireEvm, H } from './hash.mjs'
import { P, hex, unhex, bigToWord, concat } from './field.mjs'
const { EVM } = requireEvm('@ethereumjs/evm')
const { Common, Chain, Hardfork } = requireEvm('@ethereumjs/common')
const { Address, Account } = requireEvm('@ethereumjs/util')
const solc = requireEvm('solc')
const here = new URL('.', import.meta.url).pathname

export const SOLC_SETTINGS = { viaIR: true, optimizer: { enabled: true, runs: 200 }, evmVersion: 'cancun' }
const ERRORS = ['BadParameters', 'BadBond', 'AlreadyPosted', 'UnknownHeader', 'AlreadySettled', 'WindowClosed', 'WindowOpen',
  'IndexOutOfRange', 'WrongRecordLength', 'WrongPathLength', 'BadOpening', 'GateHolds', 'TransferFailed']
const ERR_BY_SELECTOR = Object.fromEntries(ERRORS.map(e => [hex(H(new TextEncoder().encode(e + '()'))).slice(0, 8), e]))

let compiled = null
export function compileVetoV2 () {
  if (compiled) return compiled
  const source = readFileSync(here + 'VetoV2.sol', 'utf8')
  const out = JSON.parse(solc.compile(JSON.stringify({
    language: 'Solidity',
    sources: { 'VetoV2.sol': { content: source } },
    settings: { ...SOLC_SETTINGS, outputSelection: { '*': { '*': ['evm.bytecode.object', 'evm.deployedBytecode.object'] } } }
  })))
  const errs = (out.errors || []).filter(e => e.severity === 'error')
  if (errs.length) throw new Error(errs.map(e => e.formattedMessage).join('\n'))
  const warnings = (out.errors || []).filter(e => e.severity !== 'error').map(e => e.formattedMessage)
  const c = out.contracts['VetoV2.sol'].VetoV2
  compiled = {
    bytecode: c.evm.bytecode.object,
    runtimeBytes: c.evm.deployedBytecode.object.length / 2,
    solc: solc.version(),
    sourceKeccak: hex(H(new TextEncoder().encode(source))),
    warnings
  }
  return compiled
}

// Decode a revert: a custom error by its selector, Panic(uint256), Error(string), or the raw bytes.
export function decodeRevert (ret) {
  const h = hex(ret)
  if (h.length === 0) return 'revert()'
  const sel = h.slice(0, 8)
  if (ERR_BY_SELECTOR[sel] && h.length === 8) return ERR_BY_SELECTOR[sel]
  if (sel === '4e487b71') return 'Panic(0x' + BigInt('0x' + h.slice(8)).toString(16) + ')'
  if (sel === '08c379a0') return 'Error(string)'
  return 'revert(0x' + h.slice(0, 16) + (h.length > 16 ? '..' : '') + ')'
}

export function calldataBytes (dataHex) {
  const b = unhex(dataHex)
  let zero = 0
  for (const x of b) if (x === 0) zero++
  return { bytes: b.length, zero, nonzero: b.length - zero }
}
// The gas of a transaction with this calldata and this execution gas, under three rules.
//   std        = 16*nonzero + 4*zero                                  calldata gas, EIP-2028
//   tx_cancun  = 21000 + std + exec
//   tx_prague  = 21000 + max(std + exec, 40*nonzero + 10*zero)        EIP-7623: a floor, not a surcharge
//   tx_7976    = 21000 + max(std + exec, 64*bytes)                    EIP-7976
export function txGas ({ zero, nonzero, bytes }, exec) {
  const std = 16 * nonzero + 4 * zero
  return {
    std,
    tx_cancun: 21000 + std + exec,
    tx_prague: 21000 + Math.max(std + exec, 40 * nonzero + 10 * zero),
    tx_7976: 21000 + Math.max(std + exec, 64 * bytes)
  }
}

const addr = n => new Address(unhex(n.toString(16).padStart(40, '0')))
export const PROVER = addr(0xa11ce00000000000000000000000000000000001n)
export const OBJECTOR = addr(0xb0b0000000000000000000000000000000000002n)
export const OTHER = addr(0xca11e70000000000000000000000000000000003n)

// deploy(pp, { window, bond }) -> a handle on one deployment of VetoV2 for the parameter set pp.
export async function deploy (pp, { window = 100, bond = 10n ** 16n } = {}) {
  const art = compileVetoV2()
  const evm = await EVM.create({ common: new Common({ chain: Chain.Mainnet, hardfork: Hardfork.Cancun }) })
  const fund = async a => evm.stateManager.putAccount(a, Account.fromAccountData({ nonce: 1n, balance: 10n ** 30n }))
  for (const a of [PROVER, OBJECTOR, OTHER]) await fund(a)
  const ctor = [pp.n0, pp.kappa, pp.M, pp.t, pp.g, pp.D, pp.w0, window, bond].map(x => hex(bigToWord(BigInt(x)))).join('')
  const dep = await evm.runCall({ caller: PROVER, data: unhex(art.bytecode + ctor), gasLimit: 100000000n })
  if (dep.execResult.exceptionError) throw new Error('deploy: ' + dep.execResult.exceptionError.error + ' ' + decodeRevert(dep.execResult.returnValue))
  const contract = dep.createdAddress
  const state = { block: 1n }
  const blockEnv = () => ({
    header: {
      number: state.block, cliqueSigner: () => Address.zero(), coinbase: Address.zero(), timestamp: 0n, difficulty: 0n,
      prevRandao: new Uint8Array(32), gasLimit: 0n, baseFeePerGas: undefined, getBlobGasPrice: () => undefined
    }
  })
  // one transaction: fresh access list, sender and target warm
  async function tx (dataHex, { from = OBJECTOR, value = 0n, gasLimit = 30000000n } = {}) {
    evm.journal.cleanJournal()
    evm.journal.addAlwaysWarmAddress(contract.toString())
    evm.journal.addAlwaysWarmAddress(from.toString())
    const r = await evm.runCall({ to: contract, caller: from, origin: from, data: unhex(dataHex), value, gasLimit, block: blockEnv() })
    const e = r.execResult
    const ok = !e.exceptionError
    return {
      ok,
      error: ok ? '' : (e.exceptionError.error === 'revert' ? decodeRevert(e.returnValue) : 'evm:' + e.exceptionError.error),
      exec: Number(e.executionGasUsed),
      refund: Number(e.gasRefund ?? 0n),
      ret: e.returnValue,
      logs: (e.logs ?? []).length
    }
  }
  // A transaction whose effects are thrown away afterwards: the state is checkpointed before and reverted after, so
  // one posted header can receive any number of objections, accepted or not, and stay open for the next one.
  async function trial (fn) {
    await evm.stateManager.checkpoint()
    try { return await fn() } finally { await evm.stateManager.revert() }
  }
  const balance = async a => (await evm.stateManager.getAccount(a))?.balance ?? 0n
  const headerId = (statement, C, from = PROVER) => H(concat(statement, C, new Uint8Array(12), from.bytes))
  return {
    evm, contract, tx, trial, balance, headerId, fund, window: BigInt(window), bond: BigInt(bond),
    deployGas: Number(dep.execResult.executionGasUsed), runtimeBytes: art.runtimeBytes,
    get block () { return state.block },
    setBlock: n => { state.block = BigInt(n) },
    advance: n => { state.block += BigInt(n) }
  }
}
export { P }
