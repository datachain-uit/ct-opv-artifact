// Writes the round-constant coefficients of air.mjs into the contract source, or checks that they are there.
//   node harness/stark/gen_rc.mjs check                    exit 0 iff VetoStark.sol's RC equals AIR.RC_BYTES
//   node harness/stark/gen_rc.mjs write <template> <out>   replace __RC__ in <template> by the hex of AIR.RC_BYTES
import { readFileSync, writeFileSync } from 'fs'
import { RC_BYTES } from './air.mjs'
import { hex } from '../veto2/field.mjs'
const here = new URL('.', import.meta.url).pathname
const want = hex(RC_BYTES)
const [mode, a, b] = process.argv.slice(2)
if (mode === 'write') {
  const src = readFileSync(a, 'utf8')
  if (!src.includes('hex"__RC__"')) { console.error('no placeholder'); process.exit(1) }
  writeFileSync(b, src.replace('hex"__RC__"', `hex"${want}"`))
  console.log('written', b, want.length / 2, 'bytes of coefficients')
} else {
  const src = readFileSync(here + 'VetoStark.sol', 'utf8')
  const m = src.match(/bytes internal constant RC = hex"([0-9a-f]*)";/)
  const okk = m && m[1] === want
  console.log(okk ? 'rc_check ok' : 'rc_check MISMATCH')
  process.exit(okk ? 0 : 1)
}
