# CT-OPV

Code and data of the paper *Post-Quantum Rollup Settlement: Optimistic STARK Verification Based on Committed Transcripts* (Khoa Tan Vo, Tu-Anh Nguyen-Hoang).

CT-OPV lets an Ethereum contract accept a complete STARK without a pairing. The contract accepts a claim unless someone objects within a waiting period, and it settles an objection by redoing one small check.

> Research prototype, not audited. Do not use it to secure real assets.

## Layout

| Folder | Content |
|---|---|
| `contracts/` | `VetoStark.sol` is the CT-OPV contract. `VetoStarkW.sol` is the same contract for eight columns. `PairingRoute.sol` is the pairing baseline. |
| `src/` | STARK prover and reference verifier (`stark.mjs`), body and checks (`body.mjs`), contract calls (`evm_stark.mjs`). Files ending in `W` are for eight columns. |
| `experiments/` | One script per experiment |
| `specs/` | Settings and thresholds, fixed before each run |
| `results/` | Measured data, one folder per experiment |
| `figures/` | Script of Fig. 7 |

`Veto` is the name the contract had before the paper. In the code, a *gate* is a check of the paper and an *objector* is a watcher.

## Where each result comes from

| Paper | Script | Data |
|---|---|---|
| Experiment 1, Fig. 7a: cheating provers | `main.mjs` a, b; `largest.mjs` b | `results/main/e16a_*`, `e16b_*`; `results/largest/e18b_*` |
| Experiment 2: attacks, withheld proofs | `main.mjs` c, d; `largest.mjs` c | `results/main/e16c_*`, `e16d_*`; `results/largest/e18c_*` |
| Experiment 2: front-running | `frontrun.mjs` | `results/frontrun/` |
| Experiments 3 and 4, Fig. 7b to 7d: gas and sizes | `main.mjs` e | `results/main/e16e_*` |
| Eight columns | `wide.mjs` | `results/wide/` |
| Production-format proofs | `winterfell/` | `results/winterfell/` |
| Pairing check | `pairing.mjs` | `results/pairing/` |
| Quantum level (Section VII-E) | `quantum_level.py` | `results/quantum_level/` |
| Sensitivity to the constant of the quantum bound (Section VII-E) | `quantum_level.py` with a fourth argument, log2 of the constant | `results/quantum_constant/` |
| Sizes and level at 100 classical bits | as above, with 56 and 80 queries | `results/classical_level/` |

The sets Ss, Ms, Ls and XLs have 2^6, 2^12, 2^16 and 2^20 trace rows. Mw and Lw have eight columns.

## Run

Needs Node.js 18 and Python 3.11 or later, plus Rust for winterfell and matplotlib for the figure. XLs needs about 24 GB of memory.

```bash
npm ci
npm test                                  # smallest set, about 20 seconds

node experiments/main.mjs e Ss out        # gas and sizes, set Ss
node experiments/main.mjs b Ms out        # cheating provers, set Ms
node experiments/largest.mjs b XLs out    # largest size
node experiments/wide.mjs e Lw out        # eight columns
node experiments/frontrun.mjs f Ms out    # front-running
node experiments/pairing.mjs              # pairing check
python3 experiments/quantum_level.py XLs results/main out
bash experiments/winterfell/run.sh build && bash experiments/winterfell/run.sh 12 out
python3 figures/fig7.py                   # writes figures/fig7.pdf
```

## Notes

- The results in `main`, `largest`, `wide` and `frontrun` come from the final contract. In it, a batched demand skips records that are already demanded and refunds their deposits at once, each demander recovers all its deposits after a refutation with one `reclaim`, commitments are kept per claim, the public inputs must be below p, and both deposits must be positive.

- Gas is deterministic. Times depend on the machine.
- Blob transactions were not executed. Their cost is derived from EIP-4844, EIP-7594 and EIP-7918.
- All thresholds in `specs/` were met except one, `johnson_mismatch` in `quantum_level.toml`. For Ls and XLs the bound we use lies 2.1 and 4.2 bits below a simpler estimate, and the check allowed 1. The paper reports the lower values.
- The `specs/` files are kept as registered, so they name the scripts by their earlier paths.

License: Apache 2.0.
