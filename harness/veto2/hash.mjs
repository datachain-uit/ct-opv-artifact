// VETO v2, off-chain reference code: hashing, Merkle trees with domain separation, and a seeded random stream.
//
// H = keccak256. Both the FRI round trees and the body commitment use the same two domain-separated hashes:
//   leaf hash = H(0x00 || bytes)            node hash = H(0x01 || left || right)
// so a 64-byte record can never be opened as the pair of children of an internal node, and the other way round.
//
// The packages are the ones pinned for the EVM harness in ../evm (package-lock.json). They are loaded through
// createRequire anchored there, so this folder needs no node_modules and no symlink of its own.
import { createRequire } from 'module'
import { wordToBig, bigToWord, concat } from './field.mjs'
export const requireEvm = createRequire(new URL('../evm/package.json', import.meta.url))
const { keccak256 } = requireEvm('ethereum-cryptography/keccak.js')

export const H = bytes => keccak256(bytes)
export const ZERO32 = new Uint8Array(32)

export function leafHash (bytes) {
  const b = new Uint8Array(bytes.length + 1)      // b[0] = 0x00
  b.set(bytes, 1)
  return keccak256(b)
}
export function nodeHash (left, right) {
  const b = new Uint8Array(65)
  b[0] = 0x01
  b.set(left, 1)
  b.set(right, 33)
  return keccak256(b)
}

// levels[0] = the leaf hashes (length a power of two), levels[d+1][i] = nodeHash(levels[d][2i], levels[d][2i+1]).
export function merkleBuild (leafHashes) {
  const n = leafHashes.length
  if (n === 0 || (n & (n - 1))) throw new Error('merkleBuild: the number of leaves must be a power of two')
  const levels = [leafHashes]
  while (levels[levels.length - 1].length > 1) {
    const c = levels[levels.length - 1], nx = new Array(c.length >> 1)
    for (let i = 0; i < nx.length; i++) nx[i] = nodeHash(c[2 * i], c[2 * i + 1])
    levels.push(nx)
  }
  return levels
}
export const merkleRoot = levels => levels[levels.length - 1][0]
// The siblings of leaf `index`, bottom-up.
export function merklePath (levels, index) {
  const path = []
  let i = index
  for (let d = 0; d < levels.length - 1; d++) { path.push(levels[d][i ^ 1]); i >>= 1 }
  return path
}
// Recompute the root from a leaf hash, its position and its siblings (bottom-up).
export function merkleRootFromPath (leaf, index, siblings) {
  let node = leaf, i = BigInt(index)
  for (const s of siblings) {
    node = (i & 1n) ? nodeHash(s, node) : nodeHash(node, s)
    i >>= 1n
  }
  return node
}

export function u64be (q) {
  const b = new Uint8Array(8)
  let x = BigInt(q)
  if (x < 0n || x >> 64n) throw new Error('u64be: out of range')
  for (let i = 7; i >= 0; i--) { b[i] = Number(x & 0xffn); x >>= 8n }
  return b
}

// A deterministic stream: word number c of seed s is H(H(s) || c). Every experiment draws from one of these, so a
// run is reproducible from its seed and its commit.
export function prng (seed) {
  const s = keccak256(new TextEncoder().encode(String(seed)))
  let c = 0n
  const word = () => keccak256(concat(s, bigToWord(c++)))
  const big = () => wordToBig(word())
  return {
    word,
    big,
    int: n => Number(big() % BigInt(n)),          // bias below 2^-200 for every n used here
    byte: () => word()[0],
    nonZeroByte: () => 1 + Number(big() % 255n),
    pick: arr => arr[Number(big() % BigInt(arr.length))]
  }
}
