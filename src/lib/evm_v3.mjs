// NOTE: kept from an earlier version for its helpers (accounts, ABI encoding, calldata counts). Its deploy() needs an earlier
// contract that is not in this repository and is not used by any experiment. CT-OPV is deployed by src/evm_stark.mjs.
// E15: the pinned EVM (same packages, same transaction model as evm.mjs / evm_da.mjs) with VetoV3.sol deployed on it;
// VetoV2DA.sol can be deployed beside it for the controls that show the defects D1 and D2 on the old contract.
// evm.mjs and evm_da.mjs are left unchanged so that E12 and E14 stay reproducible.
import { requireEvm, H } from './hash.mjs'
import { hex, unhex, bigToWord, concat } from './field.mjs'
import { PROVER, OBJECTOR, OTHER, calldataBytes, txGas } from './evm.mjs'
import { compile } from './evm_da.mjs'
import { abiEncode } from './trace.mjs'
const { EVM } = requireEvm('@ethereumjs/evm')
const { Common, Chain, Hardfork } = requireEvm('@ethereumjs/common')
const { Address, Account } = requireEvm('@ethereumjs/util')

const ERRORS = ['BadParameters', 'BadBond', 'AlreadyPosted', 'UnknownHeader', 'AlreadySettled', 'WindowClosed', 'WindowOpen',
  'IndexOutOfRange', 'WrongRecordLength', 'WrongPathLength', 'BadOpening', 'GateHolds', 'TransferFailed',
  'AlreadyDemanded', 'AlreadySupplied', 'NoOpenDemand', 'ResponseClosed', 'ResponseOpen', 'DemandsOpen', 'NotRefuted',
  'NothingToReclaim', 'EmptyBatch', 'BatchLengthMismatch', 'NothingSupplied', 'AlreadyCommitted', 'NoCommitment',
  'RevealTooEarly', 'RevealClosed', 'NothingToWithdraw']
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
const selector = sig => hex(H(new TextEncoder().encode(sig))).slice(0, 8)
const W = x => (x instanceof Uint8Array ? x : bigToWord(BigInt(x)))
const padTo32 = b => concat(b, new Uint8Array((32 - (b.length % 32)) % 32))
// ABI encoding of one dynamic value: bytes, bytes32[], uint256[], bytes[], bytes32[][]
function encDyn (a) {
  if ('b' in a) return concat(W(a.b.length), padTo32(a.b))
  if ('a' in a) return concat(W(a.a.length), ...a.a.map(W))
  if ('ab' in a || 'aa' in a) {
    const items = 'ab' in a ? a.ab.map(b => encDyn({ b })) : a.aa.map(x => encDyn({ a: x }))
    const heads = []; let off = 32 * items.length
    for (const it of items) { heads.push(W(off)); off += it.length }
    return concat(W(items.length), ...heads, ...items)
  }
  throw new Error('encDyn: unknown shape')
}
export function enc (sig, args) {
  const heads = [], tails = []; let off = 32 * args.length
  for (const a of args) {
    if ('w' in a) { heads.push(W(a.w)); continue }
    const t = encDyn(a); heads.push(W(off)); tails.push(t); off += t.length
  }
  return selector(sig) + hex(concat(...heads, ...tails))
}

export const GATE_NUM = { T: 1, FIN: 2, QI: 3, PATH: 4, FOLD: 5 }
export const SIG3 = {
  post: 'post(bytes32,bytes32)',
  settle: 'settle(bytes32)',
  withdraw: 'withdraw()',
  commit: 'commitObjection(bytes32,bytes32)',
  T: 'objectT(bytes32,uint256,bytes,bytes,bytes32[],bytes32)',
  FIN: 'objectFin(bytes32,bytes,bytes,bytes32[],bytes32)',
  QI: 'objectQI(bytes32,uint256,bytes,bytes,bytes32[],bytes32)',
  PATH: 'objectPath(bytes32,uint256,uint256,bytes,bytes,bytes,bytes,bytes32[],bytes32)',
  FOLD: 'objectFold(bytes32,bytes32,uint256,uint256,bytes,bytes,bytes,bytes,bytes32[])',
  demand: 'demand(bytes32,uint256[])',
  supply: 'supply(bytes32,uint256[],bytes[],bytes32[][])',
  forfeit: 'forfeit(bytes32,uint256)',
  reclaim: 'reclaim(bytes32,uint256[])',
  credits: 'credits(address)',
  burned: 'burned()'
}
// c = keccak256(abi.encode(id, uint8 kind, q, r, sender, salt))
export const commitmentOf = (id, kind, idx, sender, salt) =>
  H(concat(W(id), W(GATE_NUM[kind]), W(BigInt(idx.q ?? 0)), W(BigInt(idx.r ?? 0)), concat(new Uint8Array(12), sender.bytes), W(salt)))
export const commitCalldata = (id, c) => enc(SIG3.commit, [{ w: id }, { w: c }])
// the reveal: the VetoV2 objection arguments plus the salt. q, r as uint256 words (any value, for range attacks)
export function revealCalldata (id, kind, idx, recs, paths, salt) {
  const R = recs.map(b => ({ b })), Pth = { a: paths }, S = { w: salt }
  switch (kind) {
    case 'T': return enc(SIG3.T, [{ w: id }, { w: idx.r }, ...R, Pth, S])
    case 'FIN': return enc(SIG3.FIN, [{ w: id }, ...R, Pth, S])
    case 'QI': return enc(SIG3.QI, [{ w: id }, { w: idx.q }, ...R, Pth, S])
    case 'PATH': return enc(SIG3.PATH, [{ w: id }, { w: idx.q }, { w: idx.r }, ...R, Pth, S])
    case 'FOLD': return enc(SIG3.FOLD, [{ w: id }, S, { w: idx.q }, { w: idx.r }, ...R, Pth])
    default: throw new Error('revealCalldata: unknown gate kind')
  }
}
export const demandCalldata = (id, js) => enc(SIG3.demand, [{ w: id }, { a: js.map(j => BigInt(j)) }])
export const supplyCalldata = (id, js, records, paths) => enc(SIG3.supply, [{ w: id }, { a: js.map(j => BigInt(j)) }, { ab: records }, { aa: paths }])
export const forfeitCalldata = (id, j) => enc(SIG3.forfeit, [{ w: id }, { w: BigInt(j) }])
export const reclaimCalldata = (id, js) => enc(SIG3.reclaim, [{ w: id }, { a: js.map(j => BigInt(j)) }])
export const withdrawCalldata = () => selector(SIG3.withdraw)
export const settleCalldata = id => enc(SIG3.settle, [{ w: id }])
export const postCalldata = (s, C) => enc(SIG3.post, [{ w: s }, { w: C }])
// VetoV2DA calldata for the controls (the old interface)
export const v2 = {
  demand: (id, j) => abiEncode('demand(bytes32,uint256)', [{ w: id }, { w: BigInt(j) }]),
  forfeit: (id, j) => abiEncode('forfeit(bytes32,uint256)', [{ w: id }, { w: BigInt(j) }]),
  supply: (id, j, record, path) => abiEncode('supply(bytes32,uint256,bytes,bytes32[])', [{ w: id }, { w: BigInt(j) }, { b: record }, { a: path }])
}

// An account whose code reverts on every call (PUSH1 0 PUSH1 0 REVERT): a demander or objector that cannot receive.
export const REVERTER = new Address(unhex('dead00000000000000000000000000000000beef'))
export const COPIER = new Address(unhex('c0b1e00000000000000000000000000000000004'))
export const GRIEFER = new Address(unhex('9e1ef00000000000000000000000000000000005'))

// deploy(pp, opts) -> handle. contract 'VetoV3' (default) or 'VetoV2DA'.
export async function deploy (pp, { contract: name = 'VetoV3', window = 100, bond = 10n ** 16n, responseWindow = 50, demandBond = 10n ** 15n, revealWindow = 50 } = {}) {
  const art = compile(name)
  const evm = await EVM.create({ common: new Common({ chain: Chain.Mainnet, hardfork: Hardfork.Cancun }) })
  const fund = async a => evm.stateManager.putAccount(a, Account.fromAccountData({ nonce: 1n, balance: 10n ** 30n }))
  for (const a of [PROVER, OBJECTOR, OTHER, COPIER, GRIEFER, REVERTER]) await fund(a)
  await evm.stateManager.putContractCode(REVERTER, unhex('60006000fd'))
  const args = [pp.n0, pp.kappa, pp.M, pp.t, pp.g, pp.D, pp.w0, window, bond, responseWindow, demandBond]
  if (name === 'VetoV3') args.push(revealWindow)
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
    const cb = calldataBytes(dataHex)
    return {
      ok,
      error: ok ? '' : (e.exceptionError.error === 'revert' ? decodeRevert(e.returnValue) : 'evm:' + e.exceptionError.error),
      exec: Number(e.executionGasUsed),
      ret: e.returnValue,
      logs: e.logs ?? [],
      cd: dataHex,
      ...cb,
      ...txGas(cb, Number(e.executionGasUsed))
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
    return BigInt('0x' + (hex(r.ret) || '0'))
  }
  const credit = a => view(SIG3.credits, [concat(new Uint8Array(12), a.bytes)])
  const burned = () => view(SIG3.burned)
  const headerId = (statement, C, from = PROVER) => H(concat(statement, C, new Uint8Array(12), from.bytes))
  return {
    evm, contract, tx, trial, balance, credit, burned, headerId, fund, name,
    window: BigInt(window), bond: BigInt(bond), responseWindow: BigInt(responseWindow), demandBond: BigInt(demandBond), revealWindow: BigInt(revealWindow),
    deployGas: Number(dep.execResult.executionGasUsed), runtimeBytes: art.runtimeBytes, solc: art.solc, sourceKeccak: art.sourceKeccak, warnings: art.warnings,
    get block () { return state.block },
    setBlock: n => { state.block = BigInt(n) },
    advance: n => { state.block += BigInt(n) }
  }
}
export { PROVER, OBJECTOR, OTHER, calldataBytes, txGas }
