# Specifications

These files fix the thresholds of each experiment. They are kept exactly as they were registered on 22 December 2026 (`winterfell.toml` on 20 December), so parts of their text describe the state of that day and not the runs in `results/`. This page says what differs. The thresholds themselves did not change, and all were met except `johnson_mismatch` (see the main README).

## What differs from the runs in `results/`

| File | The text says | The runs in `results/` |
|---|---|---|
| all | "same code" as the original experiment | The contract was revised on 23 December, and the gas accounting of the scripts was corrected on 25 December |
| `main.toml` | t = 56 and 80; Ms reveals all 399 checks | t = 112 (Ms) and 172 (Ls, XLs); Ms has 791 checks, of which 520 per proof are revealed |
| `largest.toml` | t = 80, 968 records, 889 checks; 8 commit-reveal attacks | t = 172, 2,072 records, 1,901 checks; 9 commit-reveal attacks, 10 times each |
| `wide.toml` | t = 56 (Mw) and 80 (Lw); all 399 checks; 8 commit-reveal attacks | t = 112 (Mw) and 172 (Lw); 520 checks per proof; 9 commit-reveal attacks, 10 times each |
| `frontrun.toml` | FR: a front-run makes every batched demand of the watcher fail | In the final contract the batch skips the record demanded first and succeeds. `batch_frontrun_missed` counts batches that the adversary did not front-run; `watcher_batches_failed` in the data is 0 |
| `frontrun.toml` | the adversary also front-runs single demands of the watcher | no batch fails, so the watcher makes none |
| `quantum_level.toml` | inputs of an earlier run | the `_meta.csv` files of `results/main`, whose hashes the result files record |
| `winterfell.toml` | no threshold | a measurement without a pass or fail criterion |

`results/pairing`, `results/gascheck`, `results/quantum_constant` and `results/classical_level` have no file here. The scripts `pairing.mjs` and `gascheck.mjs` report mismatches with `VM.runTx`, and the required number is 0.

## Names

The files use experiment numbers and earlier script paths.

| Number in specs, file names and comments | Number in the run records (`exp`) | Script here | Folder in `results/` |
|---|---|---|---|
| E16, E22 | E28; E33 and E34 for the files with gas | `experiments/main.mjs` (was `harness/stark/e16.mjs`) | `main` |
| E18, E23 | E29 | `experiments/largest.mjs` (was `e18.mjs`) | `largest` |
| E19, E24 | E30; E33 for the files with gas | `experiments/wide.mjs` (was `e19.mjs`) | `wide` |
| E21, E25 | E31 | `experiments/frontrun.mjs` (was `e21.mjs`) | `frontrun` |
| E20, E26 | none | `experiments/quantum_level.py` (was `qsec.py`) | `quantum_level`, `classical_level` |
| E27 | none | `experiments/quantum_level.py` | `quantum_constant` |
| E17 | none | `experiments/winterfell/` | `winterfell` |

E9 to E15 are experiments on earlier versions that the paper does not report.

The labels T1 to T4 in these files are thresholds, not the attacks T1 to T6 of Table II in the paper:

- **T1**: every body with a false check is refuted on chain.
- **T2**: a body without a false check is accepted by the reference verifier.
- **T3**: a body that the reference verifier rejects has a false check.
- **T4**: no objection against an honest body succeeds.
- In `frontrun.toml`, T1 and T2 stand for Theorems 1 and 2 of the paper.
