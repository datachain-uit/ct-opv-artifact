// E16: the pinned EVM (the packages and the transaction model of src/lib/evm.mjs: Cancun, the three gas rules)
// with VetoStark.sol deployed on it. Nothing in harness/veto2 is modified; this file imports its helpers.
import { readFileSync } from 'fs'
import { requireEvm, H } from './lib/hash.mjs'
import { hex, unhex, bigToWord, concat } from './lib/field.mjs'
import { SOLC_SETTINGS, PROVER, OBJECTOR, OTHER, calldataBytes, txGas } from './lib/evm.mjs'
import { enc, REVERTER, COPIER, GRIEFER } from './lib/evm_v3.mjs'
import { GATE } from './body.mjs'
const { EVM } = requireEvm('@ethereumjs/evm')
const { Common, Chain, Hardfork } = requireEvm('@ethereumjs/common')
const { Address, Account } = requireEvm('@ethereumjs/util')
const solc = requireEvm('solc')
const here = new URL('../contracts/', import.meta.url).pathname

const ERRORS = ['BadParameters', 'BadBond', 'AlreadyPosted', 'UnknownHeader', 'AlreadySettled', 'WindowClosed', 'WindowOpen',
  'IndexOutOfRange', 'WrongRecordLength', 'WrongPathLength', 'BadOpening', 'GateHolds', 'TransferFailed',
  'AlreadyDemanded', 'AlreadySupplied', 'NoOpenDemand', 'ResponseClosed', 'ResponseOpen', 'DemandsOpen', 'NotRefuted',
  'NothingToReclaim', 'EmptyBatch', 'BatchLengthMismatch', 'NothingSupplied', 'AlreadyCommitted', 'NoCommitment',
  'RevealTooEarly', 'RevealClosed', 'NothingToWithdraw', 'UnknownGate', 'WrongRecordCount', 'NothingDemanded']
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

let compiled = null
export function compile () {
  if (compiled) return compiled
  const source = readFileSync(here + 'VetoStark.sol', 'utf8')
  const out = JSON.parse(solc.compile(JSON.stringify({
    language: 'Solidity',
    sources: { 'VetoStark.sol': { content: source } },
    settings: { ...SOLC_SETTINGS, outputSelection: { '*': { '*': ['evm.bytecode.object', 'evm.deployedBytecode.object'] } } }
  })))
  const errs = (out.errors || []).filter(e => e.severity === 'error')
  if (errs.length) throw new Error(errs.map(e => e.formattedMessage).join('\n'))
  const c = out.contracts['VetoStark.sol'].VetoStark
  compiled = {
    bytecode: c.evm.bytecode.object,
    runtimeBytes: c.evm.deployedBytecode.object.length / 2,
    solc: solc.version(),
    sourceKeccak: hex(H(new TextEncoder().encode(source))),
    warnings: (out.errors || []).filter(e => e.severity !== 'error').map(e => e.formattedMessage)
  }
  return compiled
}

const selector = sig => hex(H(new TextEncoder().encode(sig))).slice(0, 8)
const Wd = x => (x instanceof Uint8Array ? x : bigToWord(BigInt(x)))
export const SIGS = {
  post: 'post(bytes32,bytes32)',
  settle: 'settle(bytes32)',
  withdraw: 'withdraw()',
  commit: 'commitObjection(bytes32,bytes32)',
  reveal: 'reveal(bytes32,uint8,uint256,uint256,bytes[],bytes32[],bytes32)',
  demand: 'demand(bytes32,uint256[])',
  supply: 'supply(bytes32,uint256[],bytes[],bytes32[][])',
  forfeit: 'forfeit(bytes32,uint256)',
  reclaim: 'reclaim(bytes32)',
  escrowed: 'escrowed(bytes32,address)',
  credits: 'credits(address)',
  burned: 'burned()',
  ppDigest: 'ppDigest()',
  m: 'm()',
  h: 'h()'
}
// c = keccak256(abi.encode(id, uint8 gate, q, r, sender, salt)); kind is a gate name or a uint8
export const gateNum = kind => (typeof kind === 'number' ? kind : GATE[kind])
export const commitmentOf = (id, kind, idx, sender, salt) =>
  H(concat(Wd(id), Wd(gateNum(kind)), Wd(BigInt(idx.q ?? 0)), Wd(BigInt(idx.r ?? 0)), concat(new Uint8Array(12), sender.bytes), Wd(salt)))
export const commitCalldata = (id, c) => enc(SIGS.commit, [{ w: id }, { w: c }])
export const revealCalldata = (id, kind, idx, recs, paths, salt) =>
  enc(SIGS.reveal, [{ w: id }, { w: gateNum(kind) }, { w: BigInt(idx.q ?? 0) }, { w: BigInt(idx.r ?? 0) }, { ab: recs }, { a: paths }, { w: salt }])
export const demandCalldata = (id, js) => enc(SIGS.demand, [{ w: id }, { a: js.map(j => BigInt(j)) }])
export const supplyCalldata = (id, js, records, paths) => enc(SIGS.supply, [{ w: id }, { a: js.map(j => BigInt(j)) }, { ab: records }, { aa: paths }])
export const forfeitCalldata = (id, j) => enc(SIGS.forfeit, [{ w: id }, { w: BigInt(j) }])
export const reclaimCalldata = id => enc(SIGS.reclaim, [{ w: id }])
export const withdrawCalldata = () => selector(SIGS.withdraw)
export const settleCalldata = id => enc(SIGS.settle, [{ w: id }])
export const postCalldata = (s, C) => enc(SIGS.post, [{ w: s }, { w: C }])

// The gas a transaction is charged under the three rules, refund included:
//   used       = 21000 + 16*nonzero + 4*zero + exec
//   charged    = used - min(refund, floor(used / 5))                  EIP-3529
//   tx_cancun  = charged
//   tx_prague  = max(charged, 21000 + 40*nonzero + 10*zero)           EIP-7623: a floor, not a surcharge
//   tx_7976    = max(charged, 21000 + 64*bytes)                       EIP-7976
export function txGasCharged ({ zero, nonzero, bytes }, exec, refund = 0) {
  const std = 16 * nonzero + 4 * zero
  const used = 21000 + std + exec
  const charged = used - Math.min(refund, Math.floor(used / 5))
  return { std, tx_cancun: charged, tx_prague: Math.max(charged, 21000 + 40 * nonzero + 10 * zero), tx_7976: Math.max(charged, 21000 + 64 * bytes) }
}

export async function deploy (pp, { window = 100, bond = 10n ** 16n, responseWindow = 50, demandBond = 10n ** 15n, revealWindow = 50 } = {}) {
  const art = compile()
  const evm = await EVM.create({ common: new Common({ chain: Chain.Mainnet, hardfork: Hardfork.Cancun }) })
  const fund = async a => evm.stateManager.putAccount(a, Account.fromAccountData({ nonce: 1n, balance: 10n ** 30n }))
  for (const a of [PROVER, OBJECTOR, OTHER, COPIER, GRIEFER, REVERTER]) await fund(a)
  await evm.stateManager.putContractCode(REVERTER, unhex('60006000fd'))
  const args = [pp.logn, pp.rateBits, pp.kappa, pp.M, pp.t, pp.g, window, bond, responseWindow, demandBond, revealWindow]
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
  // One transaction, charged as on chain:
  //  - a fresh access list with the sender and the target warm (EIP-2929; the contract calls no precompile);
  //  - the original value of every storage slot is its value at the start of THIS transaction (EIP-2200). The state
  //    manager resets these only when its outermost checkpoint closes, and trial() keeps one open, so without the
  //    reset below a slot written by an earlier transaction of the same trial was charged as dirty, 2,800 gas too little;
  //  - the refund is subtracted, up to one fifth of the gas used (EIP-3529), before the floors apply (EIP-7623).
  async function tx (dataHex, { from = OBJECTOR, value = 0n, gasLimit = 30000000n } = {}) {
    evm.journal.cleanJournal()
    evm.stateManager.originalStorageCache.clear()
    evm.journal.addAlwaysWarmAddress(contract.toString())
    evm.journal.addAlwaysWarmAddress(from.toString())
    const r = await evm.runCall({ to: contract, caller: from, origin: from, data: unhex(dataHex), value, gasLimit, block: blockEnv() })
    const e = r.execResult
    const ok = !e.exceptionError
    const cb = calldataBytes(dataHex)
    const exec = Number(e.executionGasUsed), refund = ok ? Number(e.gasRefund ?? 0n) : 0
    return {
      ok,
      error: ok ? '' : (e.exceptionError.error === 'revert' ? decodeRevert(e.returnValue) : 'evm:' + e.exceptionError.error),
      exec, refund, ret: e.returnValue, logs: e.logs ?? [], cd: dataHex, ...cb, ...txGasCharged(cb, exec, refund)
    }
  }
  async function trial (fn) {
    await evm.stateManager.checkpoint()
    try { return await fn() } finally { await evm.stateManager.revert() }
  }
  const balance = async a => (await evm.stateManager.getAccount(a))?.balance ?? 0n
  const view = async (sig, args = []) => {
    const r = await tx(enc(sig, args.map(w => ({ w }))), { from: OTHER })
    if (!r.ok) throw new Error('view ' + sig + ': ' + r.error)
    return r.ret
  }
  const credit = async a => BigInt('0x' + (hex(await view(SIGS.credits, [concat(new Uint8Array(12), a.bytes)])) || '0'))
  const burned = async () => BigInt('0x' + (hex(await view(SIGS.burned)) || '0'))
  const headerId = (statement, C, from = PROVER) => H(concat(statement, C, new Uint8Array(12), from.bytes))
  return {
    evm, contract, tx, trial, balance, credit, burned, view, headerId, fund,
    window: BigInt(window), bond: BigInt(bond), responseWindow: BigInt(responseWindow), demandBond: BigInt(demandBond), revealWindow: BigInt(revealWindow),
    deployGas: Number(dep.execResult.executionGasUsed), runtimeBytes: art.runtimeBytes, solc: art.solc, sourceKeccak: art.sourceKeccak, warnings: art.warnings,
    get block () { return state.block },
    setBlock: n => { state.block = BigInt(n) },
    advance: n => { state.block += BigInt(n) }
  }
}
export { PROVER, OBJECTOR, OTHER, REVERTER, COPIER, GRIEFER, calldataBytes, txGas }
