# CT-OPV

Code and data of the paper *Post-Quantum Rollup Settlement: Optimistic STARK Verification Based on Committed Transcripts* (Khoa Tan Vo, Tu-Anh Nguyen-Hoang).

CT-OPV lets an Ethereum contract accept a complete STARK without a pairing. The contract accepts a claim unless someone objects within a waiting period, and it settles an objection by redoing one small check.

> Research prototype, not audited. Do not use it to secure real assets.

## Layout

| Folder | Content |
|---|---|
| `contracts/` | `VetoStark.sol` is the CT-OPV contract. `VetoStarkW.sol` is the same contract for eight columns. `PairingRoute.sol` is the pairing baseline. |
| `src/` | STARK prover and reference verifier (`stark.mjs`), body and checks (`body.mjs`), contract calls (`evm_stark.mjs`). Files ending in `W` are for eight columns. |
| `experiments/` | One script per experiment, and `gascheck.mjs`, which compares the gas the scripts report with the transaction pipeline of the same EVM library |
| `specs/` | Settings and thresholds, fixed before each run |
| `results/` | Measured data, one folder per experiment. Files whose names start with a date are run records (status, wall time, memory); `logs/` holds what each script printed |
| `figures/` | Script of Fig. 7 |

## Names in the code and in the paper

`Veto` is the name the contract had before the paper.

| Code, logs and data | Paper |
|---|---|
| gate | check |
| header, `headerId` | claim |
| objector (account `OBJECTOR`) | any party that objects; the paper calls an honest one a watcher |
| `window`, `revealWindow`, `responseWindow` | waiting, reveal and response period |
| `bond`, `demandBond` | deposit per claim, deposit per demanded record |
| availability game, DA game | demand-supply game (DSG) |
| redundant cells | stored hashes, challenges, positions and DEEP values |
| mirror | the off-chain prediction, by `src/body.mjs`, of what the contract answers |
| `GateHolds` | the objection is rejected because the check is true |
| `true_gate` | an objection to a true check |
| `verifySTARK` | reference verifier |
| `commitObjection` | commit |
| `forfeit, refutes the header` | forfeit on an unanswered demand |
| `tx_cancun`, `tx_prague`, `tx_7976` | gas without a floor, under EIP-7623, under EIP-7976 |
| `johnson_bits` | query-phase accounting |
| `i_bad_step`, `ii_bad_step_lowdeg` | wrong step; wrong step, low-degree quotient |
| `iii_wrong_output`, `iv_ood_lie` | wrong output; false values at z |
| `v_deep_mismatch`, `fri_A`, `fri_B` | DEEP mismatch; corrupted FRI leaves; FRI layer far from code |

File names begin with an experiment number (`e16`, `e18`, ...). `specs/README.md` maps the numbers to scripts and folders, and says where the text of the specifications differs from the final runs.

## Where each result comes from

| Paper | Script | Data |
|---|---|---|
| Experiment 1, Fig. 7a: cheating provers | `main.mjs` a, b; `largest.mjs` b | `results/main/e16a_*`, `e16b_*`; `results/largest/e18b_*` |
| Experiment 2: attacks, withheld proofs | `main.mjs` c, d; `largest.mjs` c | `results/main/e16c_*`, `e16d_*`; `results/largest/e18c_*` |
| Experiment 2: front-running | `frontrun.mjs` | `results/frontrun/` |
| Experiments 3 and 4, Fig. 7b to 7d: gas and sizes | `main.mjs` e; `figures/fig7.py` | `results/main/e16e_*`; also `results/pairing/` and `results/winterfell/` (7b, 7c), `results/wide/e19e_Lw.csv` (7d) |
| Tables S7 and S8, ratios of Experiments 3 and 4 | `derived.py` | computed from the files above |
| Eight columns | `wide.mjs` | `results/wide/` |
| Production-format proofs | `winterfell/` | `results/winterfell/` |
| Pairing check | `pairing.mjs` | `results/pairing/` |
| Gas check of the test harness | `gascheck.mjs` | `results/gascheck/`, all six sets |
| Quantum level (Section VII-E) | `quantum_level.py` | `results/quantum_level/` |
| Sensitivity to the constant of the quantum bound (Section VII-E) | `quantum_level.py` with a fourth argument, log2 of the constant | `results/quantum_constant/` (`e27_<set>_c<k>.csv` is the output for constant 2^k) |
| Level with 56 and 80 queries | `quantum_level.py <set> results/classical_level out` | `results/classical_level/`. The `_meta.csv` files are kept from the earlier runs with these queries; to produce them, set `t` to 56 (Ms) or 80 (Ls, XLs) in `PARAM_SETS` of `src/stark.mjs` and run `main.mjs e` |

The sets Ss, Ms, Ls and XLs have 2^6, 2^12, 2^16 and 2^20 trace rows. Mw and Lw have eight columns.

## Run

Needs Node.js 18 and Python 3.11 or later, plus Rust for winterfell and matplotlib for the figure. The commands below take seconds to a few minutes, except where a time is given. Times are from the paper's workstation.

```bash
npm ci
npm test                                  # smallest set, about 20 seconds

node experiments/main.mjs e Ss out        # gas and sizes, set Ss
node experiments/main.mjs b Ms out        # corrupted bodies and cheating provers, set Ms: 50 minutes (Ls: 110)
node experiments/main.mjs e XLs out       # gas and sizes, largest set: 21 minutes, 10 GB of memory
node experiments/largest.mjs b XLs out    # largest set: 85 minutes; runs 4 provers at once, set E18_CONC=1 if memory is short
node experiments/wide.mjs e Lw out        # eight columns
node experiments/frontrun.mjs f Ms out    # front-running
node experiments/pairing.mjs out          # pairing check
node experiments/gascheck.mjs Ss out      # the harness charges what VM.runTx charges
python3 experiments/quantum_level.py XLs results/main out
bash experiments/winterfell/run.sh build && bash experiments/winterfell/run.sh 12 out
python3 experiments/derived.py            # Tables S7 and S8 and the ratios
python3 figures/fig7.py                   # writes figures/fig7.pdf
```

## Notes

- The results in `main`, `largest`, `wide` and `frontrun` come from the final contract. In it, a batched demand skips records that are already demanded and refunds their deposits at once, each demander recovers all its deposits after a refutation with one `reclaim`, commitments are kept per claim, the public inputs must be below p, and both deposits must be positive.

- Gas is deterministic. Times depend on the machine, so a rerun reproduces every result file except its timing columns and `results/winterfell` (see below).
- Gas is what a transaction is charged: 21,000, calldata and execution, less the refund (EIP-3529), and then the floor of EIP-7623 or EIP-7976 in the columns of those rules. Each transaction starts with a fresh access list (EIP-2929) and with the original storage values of its own start (EIP-2200). `gascheck.mjs` replays every kind of transaction, including a reveal of each of the thirteen checks, through `VM.runTx` under the Cancun rules and must report no mismatch; the floors of EIP-7623 and EIP-7976 are then applied by formula. It was run at all six sets.
- The pairing check uses fixed inputs: the proof points A and C are fixed multiples of the generator, B is the G2 generator, and the public inputs are fixed field elements.
- Blob transactions were not executed. Their cost is derived from EIP-4844, EIP-7594 and EIP-7918.
- All thresholds in `specs/` were met except one, `johnson_mismatch` in `quantum_level.toml`. For Ls and XLs the bound we use lies 2.0 and 3.8 bits below a simpler estimate, and the check allowed 1. The paper reports the lower values.
- The `specs/` files are kept as registered. `specs/README.md` lists where their text differs from the final runs.
- In `e16c_*`, `e18c_*` and `e19c_*`, the `mirror` column is empty for misuse of commit and reveal, which the off-chain prediction does not cover; those rows are compared with the column `expected`.
- Correction of 25 December 2026. Before that date the scripts charged two things differently from a chain: within one scripted dispute the original value of a storage slot was kept across transactions, so a slot rewritten by a later transaction was charged 2,800 gas too little (for example, settle 50,721 instead of 53,521), and the pairing check paid for three cold precompiles in its first call, 7,500 gas too much. The harness (`src/evm_stark.mjs`, `src/evm_starkW.mjs`) and `pairing.mjs` now charge each call as one transaction, and `gascheck.mjs` tests this against `VM.runTx`. The files that record gas were measured again: benches a, d and e in `results/main` and `results/wide`, `results/pairing` and the new `results/gascheck`. The files of benches b and c, `results/largest` and `results/frontrun` record no gas and are unchanged. The files of `results/quantum_level`, `quantum_constant` and `classical_level` were written again after `quantum_level.py` was changed to minimize the bound over every integer m; before, it searched a coarse grid and its estimates were up to 0.2 bits too low.
- winterfell proof sizes vary between runs of one configuration, by up to about 9 percent at 2^12 rows and 3.4 percent at 2^20 in our reruns; `results/winterfell/e17_all.csv` is the recorded run.

License: Apache 2.0, except the three contracts in `contracts/`, which are under the MIT license as their headers state.
