# CT-OPV artifact

Code, contracts, specifications and raw results for *Post-Quantum Rollup Settlement: Optimistic Proof Verification Based on Committed Transcripts* (Khoa Tan Vo, Tu-Anh Nguyen-Hoang).

CT-OPV lets an Ethereum contract accept a complete STARK without a pairing. The contract accepts a claim unless someone objects within a waiting period, and it settles any dispute by redoing one small check of the verifier.

> The contracts are a research prototype. They have not been audited. Do not use them to secure real assets.

## Names

The code was written before the paper fixed its terms.

| In the paper | In the code |
|---|---|
| CT-OPV contract, two columns / eight columns | `VetoStark.sol` / `VetoStarkW.sol` |
| body, record, check | body or trace, record, gate |
| demand-supply game (DSG) | data-availability game, `demand` / `supply` / `forfeit` |
| watcher or objector | `OBJECTOR` |
| FRI-only predecessor (supplement, S-D) | `harness/veto2/`, contract `VetoV3.sol` |

## Contents

| Path | Content |
|---|---|
| `harness/stark/` | The STARK prover and independent reference verifier (`stark.mjs`), the body and its thirteen kinds of check (`body.mjs`), the contracts, and the experiment drivers |
| `harness/veto2/` | Field, hash and FRI code shared by the STARK, and the FRI-only predecessors |
| `harness/evm/` | Pinned EVM and compiler (`package-lock.json`), the pairing baseline, and earlier measurements |
| `harness/e17_winterfell/` | Production-format proof sizes with winterfell 0.13.1 (Rust) |
| `harness/bench.py` | Runner: pilot first, then the full run, with one verdict per run |
| `specs/` | One specification per experiment, with its thresholds |
| `jobs/local/` | One script per experiment: pilot, then full run |
| `results/` | Raw results, logs, metadata and verdicts, as the runs wrote them |
| `figures/` | Script and data of Fig. 7 |
| `docs/REPRODUCE.md` | From each result of the paper to its run, code and data |
| `docs/PROVENANCE.md` | Commits of the original experiment repository |

## Requirements

- Linux, Node.js 18 (the paper used 18.20.8), Python 3.11 or later (standard library; matplotlib for the figure only)
- Rust and cargo, for the winterfell comparison only
- 24 GB of free memory for the largest set (XLs); 8 GB for the others

## Quick start

```bash
cd harness/evm && npm ci && cd ../..

# honest proof, cheating proofs and the contract, smallest set (under a minute)
node harness/stark/selftest.mjs Ss

# sizes and gas of every transaction, smallest set
mkdir -p out && node harness/stark/e16.mjs e Ss out

# estimated security of the FRI query phase, from the stored parameters
python3 harness/stark/qsec.py XLs results/ad-Precision-7920-Tower/E22 out

# Fig. 7
python3 figures/fig_eval.py
```

To rerun an experiment with its thresholds, commit your checkout and run its job, for example `bash jobs/local/e22.sh`. The full series E22 to E25 took about 3.6, 1.7, 1.1 and 0.3 hours on two Intel Xeon Platinum 8173M processors with 62 GB of memory.

## Notes on the results

- Gas on the pinned EVM is deterministic. Times depend on the machine.
- Blob transactions were not executed. The blob part of the acceptance cost is derived from EIP-4844, EIP-7594 and EIP-7918.
- One pre-registered check of the quantum-level estimate (E26) was not met; see `docs/REPRODUCE.md`.
- The quantum level is an estimate for the FRI query phase, not a proven level of the whole STARK.
- Files under `results/` are kept as written, including host names, absolute paths and superseded figures. Corrections are listed in `docs/REPRODUCE.md`.

## License

Apache License 2.0, see `LICENSE`. Dependencies keep their own licenses.
