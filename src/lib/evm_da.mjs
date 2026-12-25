// NOTE: kept from an earlier version for its helpers (accounts, ABI encoding, calldata counts). Its deploy() needs an earlier
// contract that is not in this repository and is not used by any experiment. CT-OPV is deployed by src/evm_stark.mjs.
// E14: the pinned EVM (the same packages and the same transaction model as evm.mjs) with VetoV2DA.sol deployed on it,
// and VetoV2.sol beside it for the overhead comparison. evm.mjs is left unchanged so that E12 stays reproducible; this
// file differs from it in three points only: it compiles either contract, it passes the two extra constructor
// arguments of VetoV2DA (responseWindow, demandBond), and `tx` returns the logs, so that an objector can read a
// supplied record from the `Supplied` event as an off-chain client would.
import { readFileSync } from 'fs'
import { requireEvm, H } from './hash.mjs'
import { hex, unhex, bigToWord, wordToBig } from './field.mjs'
import { SOLC_SETTINGS, PROVER, OBJECTOR, OTHER, calldataBytes, txGas } from './evm.mjs'
import { abiEncode } from './trace.mjs'
const { EVM } = requireEvm('@ethereumjs/evm')
const { Common, Chain, Hardfork } = requireEvm('@ethereumjs/common')
const { Address, Account } = requireEvm('@ethereumjs/util')
const solc = requireEvm('solc')
const here = new URL('.', import.meta.url).pathname

const ERRORS = ['BadParameters', 'BadBond', 'AlreadyPosted', 'UnknownHeader', 'AlreadySettled', 'WindowClosed', 'WindowOpen',
  'IndexOutOfRange', 'WrongRecordLength', 'WrongPathLength', 'BadOpening', 'GateHolds', 'TransferFailed',
  'AlreadyDemanded', 'AlreadySupplied', 'NoOpenDemand', 'ResponseClosed', 'ResponseOpen', 'DemandsOpen', 'NotRefuted',
  'NothingToReclaim']
const ERR_BY_SELECTOR = Object.fromEntries(ERRORS.map(e => [hex(H(new TextEncoder().encode(e + '()'))).slice(0, 8), e]))
export function decodeRevert (ret) {
  const h = hex(ret)
  if (h.length === 0) return 'revert()'
  const sel = h.slice(0, 8)
  if (ERR_BY_SELECTOR[sel] && h.length === 8) return ERR_BY_SELECTOR[sel]
  if (sel === '4e487b71') return 'Panic(0x' + BigInt('0x' + h.slice(8)).toString(16) + ')'
  if (sel === '08c379a0') return 'Error(string)'
  return 'revert(0x' + h.slice(0, 16) + (h.length > 16 ? '..' : '') + ')'
}

const compiled = {}
export function compile (name) {
  if (compiled[name]) return compiled[name]
  const source = readFileSync(here + name + '.sol', 'utf8')
  const out = JSON.parse(solc.compile(JSON.stringify({
    language: 'Solidity',
    sources: { [name + '.sol']: { content: source } },
    settings: { ...SOLC_SETTINGS, outputSelection: { '*': { '*': ['evm.bytecode.object', 'evm.deployedBytecode.object'] } } }
  })))
  const errs = (out.errors || []).filter(e => e.severity === 'error')
  if (errs.length) throw new Error(errs.map(e => e.formattedMessage).join('\n'))
  const c = out.contracts[name + '.sol'][name]
  compiled[name] = {
    bytecode: c.evm.bytecode.object,
    runtimeBytes: c.evm.deployedBytecode.object.length / 2,
    solc: solc.version(),
    sourceKeccak: hex(H(new TextEncoder().encode(source))),
    warnings: (out.errors || []).filter(e => e.severity !== 'error').map(e => e.formattedMessage)
  }
  return compiled[name]
}

export const SIG_DA = {
  demand: 'demand(bytes32,uint256)',
  supply: 'supply(bytes32,uint256,bytes,bytes32[])',
  forfeit: 'forfeit(bytes32,uint256)',
  reclaim: 'reclaim(bytes32,uint256[])'
}
export const demandCalldata = (id, j) => abiEncode(SIG_DA.demand, [{ w: id }, { w: BigInt(j) }])
export const supplyCalldata = (id, j, record, path) => abiEncode(SIG_DA.supply, [{ w: id }, { w: BigInt(j) }, { b: record }, { a: path }])
export const forfeitCalldata = (id, j) => abiEncode(SIG_DA.forfeit, [{ w: id }, { w: BigInt(j) }])
export const reclaimCalldata = (id, js) => abiEncode(SIG_DA.reclaim, [{ w: id }, { a: js.map(j => bigToWord(BigInt(j))) }])
const SUPPLIED_TOPIC = hex(H(new TextEncoder().encode('Supplied(bytes32,uint256,bytes)')))
// Decode a `Supplied` log: topics [sig, id, j], data abi.encode(bytes record). Returns { id, j, record } or null.
export function decodeSupplied (log) {
  const [, topics, data] = log
  if (topics.length !== 3 || hex(topics[0]) !== SUPPLIED_TOPIC) return null
  const off = Number(wordToBig(data, 0)), len = Number(wordToBig(data, off))
  return { id: topics[1], j: Number(wordToBig(topics[2])), record: data.slice(off + 32, off + 32 + len) }
}
// Decode the calldata of a `supply` transaction (public on chain): { id, j, record, path }.
export function decodeSupplyCalldata (dataHex) {
  const b = unhex(dataHex).slice(4)
  const id = b.slice(0, 32), j = Number(wordToBig(b, 32))
  const ro = Number(wordToBig(b, 64)), po = Number(wordToBig(b, 96))
  const rl = Number(wordToBig(b, ro)), record = b.slice(ro + 32, ro + 32 + rl)
  const pl = Number(wordToBig(b, po)), path = []
  for (let i = 0; i < pl; i++) path.push(b.slice(po + 32 + 32 * i, po + 64 + 32 * i))
  return { id, j, record, path }
}

// deploy(pp, { contract, window, bond, responseWindow, demandBond }) -> a handle like evm.mjs's deploy.
export async function deploy (pp, { contract: name = 'VetoV2DA', window = 100, bond = 10n ** 16n, responseWindow = 50, demandBond = 10n ** 15n } = {}) {
  const art = compile(name)
  const evm = await EVM.create({ common: new Common({ chain: Chain.Mainnet, hardfork: Hardfork.Cancun }) })
  const fund = async a => evm.stateManager.putAccount(a, Account.fromAccountData({ nonce: 1n, balance: 10n ** 30n }))
  for (const a of [PROVER, OBJECTOR, OTHER]) await fund(a)
  const args = [pp.n0, pp.kappa, pp.M, pp.t, pp.g, pp.D, pp.w0, window, bond]
  if (name === 'VetoV2DA') args.push(responseWindow, demandBond)
  const ctor = args.map(x => hex(bigToWord(BigInt(x)))).join('')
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
      ret: e.returnValue,
      logs: e.logs ?? [],
      cd: dataHex,
      gas: { ...calldataBytes(dataHex) }
    }
  }
  async function trial (fn) {
    await evm.stateManager.checkpoint()
    try { return await fn() } finally { await evm.stateManager.revert() }
  }
  const balance = async a => (await evm.stateManager.getAccount(a))?.balance ?? 0n
  return {
    evm, contract, tx, trial, balance, fund, name,
    window: BigInt(window), bond: BigInt(bond), responseWindow: BigInt(responseWindow), demandBond: BigInt(demandBond),
    deployGas: Number(dep.execResult.executionGasUsed), runtimeBytes: art.runtimeBytes,
    get block () { return state.block },
    setBlock: n => { state.block = BigInt(n) },
    advance: n => { state.block += BigInt(n) }
  }
}
export { PROVER, OBJECTOR, OTHER, calldataBytes, txGas }
