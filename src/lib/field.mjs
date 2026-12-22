// VETO v2, off-chain reference code, part 1: the field.
//
// F_p with p the scalar field modulus of BLS12-381 (2-adicity 32, multiplicative generator 7). Everything is BigInt:
// this is reference code whose job is to be obviously right, not fast.
//
// A field element travels as a 32-byte big-endian word. A word is reduced mod p wherever arithmetic is done and is
// never rejected for being >= p; it is hashed as its raw 32 bytes. The helpers at the bottom convert between the two.

export const P = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n
export const GENERATOR = 7n
export const TWO_ADICITY = 32

export const mod = a => { const r = a % P; return r < 0n ? r + P : r }
export const add = (a, b) => { const r = a + b; return r >= P ? r - P : r }
export const sub = (a, b) => { const r = a - b; return r < 0n ? r + P : r }
export const mul = (a, b) => (a * b) % P
export const neg = a => (a === 0n ? 0n : P - a)

export function pow (base, e) {
  if (e < 0n) throw new Error('pow: negative exponent')
  let r = 1n, b = mod(base)
  while (e > 0n) {
    if (e & 1n) r = (r * b) % P
    b = (b * b) % P
    e >>= 1n
  }
  return r
}

// Inverse by Fermat. inv(0) throws: no caller may rely on a silent zero.
export function inv (a) {
  a = mod(a)
  if (a === 0n) throw new Error('inv: zero has no inverse')
  return pow(a, P - 2n)
}

// Montgomery's trick: all inverses for one field inversion. Every entry must be non-zero.
export function batchInv (xs) {
  const n = xs.length, pre = new Array(n)
  let acc = 1n
  for (let i = 0; i < n; i++) { pre[i] = acc; acc = (acc * xs[i]) % P }
  let ia = inv(acc)
  const out = new Array(n)
  for (let i = n - 1; i >= 0; i--) { out[i] = (ia * pre[i]) % P; ia = (ia * xs[i]) % P }
  return out
}

// A root of unity of exact order 2^s: 7^((p-1)/2^s).
export function rootOfUnity (s) {
  if (s < 0 || s > TWO_ADICITY) throw new Error('rootOfUnity: order 2^' + s + ' does not divide p-1 as a power of two')
  return pow(GENERATOR, (P - 1n) >> BigInt(s))
}

// Horner evaluation of sum_l c[l] x^l.
export function evalPoly (c, x) {
  let r = 0n
  for (let l = c.length - 1; l >= 0; l--) r = (r * x + c[l]) % P
  return r
}

// Iterative radix-2 number-theoretic transform, in place. a.length = n = 2^s, w a root of unity of exact order n.
// On return a[i] = sum_j a_in[j] * w^(i*j): the evaluations of the polynomial with coefficients a_in on <w>, in the
// natural order w^0, w^1, ...
export function ntt (a, w) {
  const n = a.length
  if (n & (n - 1)) throw new Error('ntt: length is not a power of two')
  for (let i = 1, j = 0; i < n; i++) {           // bit-reversal permutation
    let bit = n >> 1
    for (; j & bit; bit >>= 1) j ^= bit
    j ^= bit
    if (i < j) { const t = a[i]; a[i] = a[j]; a[j] = t }
  }
  const half = n >> 1
  const tw = new Array(half)                      // tw[i] = w^i
  let c = 1n
  for (let i = 0; i < half; i++) { tw[i] = c; c = (c * w) % P }
  for (let len = 2; len <= n; len <<= 1) {
    const h = len >> 1, step = n / len
    for (let s = 0; s < n; s += len) {
      for (let j = 0; j < h; j++) {
        const u = a[s + j], v = (a[s + j + h] * tw[j * step]) % P
        let x = u + v; if (x >= P) x -= P
        let y = u - v; if (y < 0n) y += P
        a[s + j] = x; a[s + j + h] = y
      }
    }
  }
  return a
}

// Inverse transform: from the evaluations on <w> back to the coefficients.
export function intt (a, w) {
  const n = a.length
  ntt(a, inv(w))
  const ni = inv(BigInt(n))
  for (let i = 0; i < n; i++) a[i] = (a[i] * ni) % P
  return a
}

// ------------------------------------------------------------------ words and bytes
const HEX = Array.from({ length: 256 }, (_, i) => i.toString(16).padStart(2, '0'))
export function hex (bytes) { let s = ''; for (let i = 0; i < bytes.length; i++) s += HEX[bytes[i]]; return s }
const NIB = new Uint8Array(128).fill(255)
for (let i = 0; i < 10; i++) NIB[48 + i] = i
for (let i = 0; i < 6; i++) { NIB[97 + i] = 10 + i; NIB[65 + i] = 10 + i }
export function unhex (s) {
  if (s.startsWith('0x')) s = s.slice(2)
  if (s.length & 1) throw new Error('unhex: odd length')
  const out = new Uint8Array(s.length / 2)
  for (let i = 0; i < out.length; i++) {
    const a = NIB[s.charCodeAt(2 * i)], b = NIB[s.charCodeAt(2 * i + 1)]
    if (a === undefined || b === undefined || a > 15 || b > 15) throw new Error('unhex: not hex')
    out[i] = (a << 4) | b
  }
  return out
}
// 32-byte big-endian word <-> integer in [0, 2^256). No reduction here: reduce with mod() where arithmetic starts.
export function wordToBig (bytes, off = 0) {
  let s = '0x'
  for (let i = 0; i < 32; i++) s += HEX[bytes[off + i]]
  return BigInt(s)
}
export function bigToWord (x) {
  if (x < 0n) throw new Error('bigToWord: negative')
  const s = x.toString(16), out = new Uint8Array(32)
  if (s.length > 64) throw new Error('bigToWord: out of range')
  let i = 31, j = s.length
  for (; j >= 2; j -= 2) out[i--] = (NIB[s.charCodeAt(j - 2)] << 4) | NIB[s.charCodeAt(j - 1)]
  if (j === 1) out[i] = NIB[s.charCodeAt(0)]
  return out
}
export function concat (...parts) {
  let n = 0
  for (const p of parts) n += p.length
  const out = new Uint8Array(n)
  let o = 0
  for (const p of parts) { out.set(p, o); o += p.length }
  return out
}
export function eqBytes (a, b) {
  if (a.length !== b.length) return false
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false
  return true
}
