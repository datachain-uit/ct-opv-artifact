// E10: what batching the openings of a round removes from the on-chain bill.
//
// The two verifiers do the same query phase at the same depths with the same queries, so the only
// difference between them is how the openings are carried: one sibling per level per query, or each
// distinct node once. Gas comes from the same pinned EVM as E3 and E4, and the calldata of each call
// is counted byte by byte, so the comparison needs no model.
//
// Usage: node e10_multiproof.mjs <rounds.json> [hardfork]
// rounds.json: [{config, proto, folding, rounds: [[depth, queries], ...]}, ...]
import { EVM } from '@ethereumjs/evm'
import { Common, Chain, Hardfork } from '@ethereumjs/common'
import { hexToBytes, bytesToHex, Address } from '@ethereumjs/util'
import { keccak256 } from 'ethereum-cryptography/keccak.js'
import { randomBytes } from 'crypto'
import { readFileSync } from 'fs'
import { createRequire } from 'module'
const solc = createRequire(import.meta.url)('solc')
const here = new URL('.', import.meta.url).pathname

const SOURCES = {
  'FriQueryVerifier.sol': { content: readFileSync(here + 'FriQueryVerifier.sol', 'utf8') },
  'MultiproofVerifier.sol': { content: readFileSync(here + 'MultiproofVerifier.sol', 'utf8') },
}
const out = JSON.parse(solc.compile(JSON.stringify({
  language: 'Solidity', sources: SOURCES,
  settings: { viaIR: true, optimizer: { enabled: true, runs: 200 }, outputSelection: { '*': { '*': ['abi', 'evm.bytecode.object'] } } },
})))
for (const e of out.errors || []) if (e.severity === 'error') throw new Error(e.formattedMessage)

const sel = s => bytesToHex(keccak256(new TextEncoder().encode(s))).slice(0, 10)
const w = x => BigInt(x).toString(16).padStart(64, '0')
const h2 = (a, b) => bytesToHex(keccak256(hexToBytes('0x' + a.slice(2) + b.slice(2))))

// one round's tree, built for real over 2^depth leaves
function round(depth, queries, fold) {
  const N = 2 ** depth
  const q = Math.min(queries, N)
  const leafHash = new Map()                      // only the leaves we touch, plus their ancestors
  const picked = new Set()
  while (picked.size < q) picked.add(Math.floor(Math.random() * N))
  const idx = [...picked].sort((a, b) => a - b)
  // a full tree of 2^depth is too large to build at depth 22, so hash lazily: every node not on a
  // touched path is a fresh random digest, which is what a real sibling looks like to the verifier.
  const node = new Map()
  const get = (lvl, i) => {
    const k = lvl + ':' + i
    if (!node.has(k)) node.set(k, bytesToHex(randomBytes(32)))
    return node.get(k)
  }
  // The contract derives a leaf's digest from the field elements it reads, so the tree must be built
  // over those same digests, not over independent random leaves.
  const leafValues = []
  idx.forEach(i => {
    const vals = []
    for (let f = 0; f < fold; f++) vals.push(bytesToHex(randomBytes(32)))
    leafValues.push(vals)
    node.set('0:' + i, bytesToHex(keccak256(hexToBytes('0x' + vals.map(v => v.slice(2)).join('')))))
  })

  // per-query paths
  const paths = []
  for (const i0 of idx) {
    let i = i0
    for (let d = 0; d < depth; d++) { paths.push(get(d, i ^ 1)); i >>= 1 }
  }
  // batched: walk the levels exactly as the contract does
  const nodes = []
  let cur = idx.slice(), curH = idx.map(i => node.get('0:' + i))
  for (let d = 0; d < depth; d++) {
    const ni = [], nh = []
    let i = 0
    while (i < cur.length) {
      const c = cur[i]
      let parent
      if (i + 1 < cur.length && c % 2 === 0 && cur[i + 1] === c + 1) {
        parent = h2(curH[i], curH[i + 1]); i += 2
      } else {
        const sib = get(d, c ^ 1); nodes.push(sib)
        parent = c % 2 === 0 ? h2(curH[i], sib) : h2(sib, curH[i]); i += 1
      }
      ni.push(c >> 1); nh.push(parent)
    }
    cur = ni; curH = nh
  }
  if (cur.length !== 1) throw new Error('did not collapse')
  return { idx, q, paths, nodes, root: curH[0], leafValues }
}

const common = new Common({ chain: Chain.Mainnet, hardfork: Hardfork[process.argv[3] ?? 'Cancun'] })
const evm = await EVM.create({ common })
const addrs = {}
for (const [file, name] of [['FriQueryVerifier.sol', 'FriQueryVerifier'], ['MultiproofVerifier.sol', 'MultiproofVerifier']]) {
  const art = out.contracts[file][name]
  const a = new Address(hexToBytes('0x' + (name === 'FriQueryVerifier' ? '33' : '44').repeat(20)))
  const d = await evm.runCall({ data: hexToBytes('0x' + art.evm.bytecode.object), gasLimit: 400000000n })
  if (d.execResult.exceptionError) throw new Error('deploy ' + name + ': ' + d.execResult.exceptionError)
  await evm.stateManager.putContractCode(a, d.execResult.returnValue)
  addrs[name] = a
}

const SIG = '(bytes32[],uint256[],uint256[],bytes32[],uint32[],(uint32,uint32,uint32,uint32,uint32))'
const S_PATHS = sel('verifyQueries' + SIG)
const S_BATCH = sel('verifyBatched' + SIG)
const S_ROOT = sel('rootOfRound(uint256[],bytes32[],uint32[],uint32,uint32)')

const enc = (sig, roots, challenges, leaves, nodes, indices, shape) => {
  // six head words: five dynamic offsets then the inline struct of five uint32
  const arrs = [roots, challenges, leaves, nodes, indices]
  let head = '', tail = '', off = 32 * 5 + 32 * 5
  for (const a of arrs) { head += w(off); const body = w(a.length) + a.map(x => (typeof x === 'string' ? x.slice(2) : w(x))).join(''); tail += body; off += body.length / 2 }
  head += shape.map(w).join('')
  return sig + head + tail
}

const call = async (to, data, gasLimit = 4000000000n) => {
  const r = await evm.runCall({ to, data: hexToBytes(data), gasLimit })
  if (r.execResult.exceptionError) throw new Error(r.execResult.exceptionError.error ?? r.execResult.exceptionError)
  return { gas: Number(r.execResult.executionGasUsed), ret: bytesToHex(r.execResult.returnValue) }
}
const cdBytes = data => { const b = hexToBytes(data); let nz = 0; for (const x of b) if (x !== 0) nz++; return { total: b.length, nz, z: b.length - nz } }

const PRICE = { cancun: [16, 4], glamsterdam: [64, 64] }
const rows = []
for (const cfg of JSON.parse(readFileSync(process.argv[2], 'utf8'))) {
  const rs = cfg.rounds.map(([d, q]) => round(d, q, cfg.folding))
  const fold = cfg.folding
  const roots = rs.map(r => r.root)
  const challenges = rs.map(() => '0x' + bytesToHex(randomBytes(32)).slice(2))
  const leaves = [], paths = [], nodes = [], indices = []
  for (const r of rs) {
    paths.push(...r.paths); nodes.push(...r.nodes); indices.push(...r.idx)
  }
  // the two verifiers index their payload by a single pathLen and a constant shrink, so measure each
  // round on its own and add: that keeps every round at its true depth.
  let gPaths = 0, gBatch = 0, bPaths = 0, bBatch = 0, nzP = 0, zP = 0, nzB = 0, zB = 0, sibP = 0, sibB = 0
  for (let i = 0; i < rs.length; i++) {
    const r = rs[i], depth = cfg.rounds[i][0]
    const lv = r.leafValues.flat()
    const shape = [1, r.q, fold, depth, 0]
    const dP = enc(S_PATHS, [r.root], [challenges[i]], lv, r.paths, r.idx, shape)
    const dB = enc(S_BATCH, [r.root], [challenges[i]], lv, r.nodes, r.idx, shape)
    const cP = await call(addrs.FriQueryVerifier, dP), cB = await call(addrs.MultiproofVerifier, dB)
    // correctness: the batched walk must rebuild the real root and consume every node it was given
    const dR = S_ROOT + w(32 * 5) + w(32 * 5 + 32 + lv.length * 32) + w(32 * 5 + 32 + lv.length * 32 + 32 + r.nodes.length * 32) + w(fold) + w(depth)
      + w(lv.length) + lv.map(x => x.slice(2)).join('') + w(r.nodes.length) + r.nodes.map(x => x.slice(2)).join('') + w(r.idx.length) + r.idx.map(w).join('')
    const cR = await call(addrs.MultiproofVerifier, dR)
    const gotRoot = '0x' + cR.ret.slice(2, 66), consumed = parseInt(cR.ret.slice(66, 130), 16)
    if (gotRoot !== r.root) throw new Error(`${cfg.config} ${cfg.proto} round ${i}: rebuilt root ${gotRoot} != ${r.root}`)
    if (consumed !== r.nodes.length) throw new Error(`${cfg.config} ${cfg.proto} round ${i}: consumed ${consumed} of ${r.nodes.length}`)
    const xP = cdBytes(dP), xB = cdBytes(dB)
    gPaths += cP.gas; gBatch += cB.gas
    bPaths += xP.total; bBatch += xB.total; nzP += xP.nz; zP += xP.z; nzB += xB.nz; zB += xB.z
    sibP += r.paths.length; sibB += r.nodes.length
  }
  rows.push({ config: cfg.config, proto: cfg.proto, folding: fold,
    siblings_paths: sibP, siblings_batched: sibB,
    exec_paths: gPaths, exec_batched: gBatch,
    cd_bytes_paths: bPaths, cd_bytes_batched: bBatch,
    cd_nz_paths: nzP, cd_z_paths: zP, cd_nz_batched: nzB, cd_z_batched: zB })
}
console.log(JSON.stringify(rows, null, 1))
