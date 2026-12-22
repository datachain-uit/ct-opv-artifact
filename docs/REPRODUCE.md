# From the paper to the code and data

`R` stands for `results/ad-Precision-7920-Tower`. Each run folder holds the CSV files, `raw/` logs, `*.meta.json` and `*.verdict.json`.

## Results of the main paper

| Result | Run | Specification | Driver | Data |
|---|---|---|---|---|
| Experiment 1, Fig. 7a: checks against the reference verifier, cheating provers (Ss, Ms, Ls) | E22 | `specs/e22_stark_q.toml` | `harness/stark/e16.mjs` a, b | `R/E22` |
| Experiment 1, Fig. 7a: the same at XLs | E23 | `specs/e23_xls_q.toml` | `harness/stark/e18.mjs` b | `R/E23` |
| Experiment 2: adversarial objections, withheld bodies | E22, E23 | as above | `e16.mjs` c, d; `e18.mjs` c | `R/E22`, `R/E23` |
| Experiment 2: front-running | E25 | `specs/e25_frontrun_q.toml` | `harness/stark/e21.mjs` | `R/E25` |
| Experiment 3, Fig. 7d: gas of every objection and transaction | E22 | as above | `e16.mjs` e | `R/E22/e16e_*.csv` |
| Experiments 1 to 3 with eight columns | E24 | `specs/e24_wide_q.toml` | `harness/stark/e19.mjs` | `R/E24` |
| Experiment 4, Fig. 7b and 7c: sizes and acceptance cost | E22 | as above | `e16.mjs` e | `R/E22/e16e_*_meta.csv` |
| Experiment 4: production-format proofs | E17 | `specs/e17_winterfell.toml` | `harness/e17_winterfell/` | `R/E17` |
| Experiment 4: pairing check | E5 | none | `harness/evm/e5_breakeven.mjs` | `results/workstation/E5/20261218-e5-pairing_V2.csv` |
| Quantum level of the query phase | E26 | `specs/e26_qsec_q.toml` | `harness/stark/qsec.py` | `R/E26` |

## Results of the supplement only

| Section | Runs |
|---|---|
| S-C, all measurements | E22 to E24, E17 |
| S-D, first optimistic verifier | E7, E8 (`results/workstation`) |
| S-D, FRI-only verifier with static layout, and its corrected version | E12, E14; E15 |
| S-E, correction of the data-fee model | `harness/floor_fix.py`, `results/FLOOR_FIX_REPORT.md`, and the `*_V2.csv` tables |

E1 to E4, E9, E11 and E11b are earlier cost measurements that S-E corrects.

## Earlier parameters

E16, E18, E19, E20 and E21 are the first series, at the usual parameters for 100 classical bits: 56 queries for Ms and Mw, 80 for Ls, XLs and Lw. E22 to E26 repeat them with 112 and 172 queries. The driver files keep the name of the first series, so `e16.mjs` also produces E22.

The code in this repository has the later parameters. To rerun the first series, set `t` back to 56 and 80 in `PARAM_SETS` of `harness/stark/stark.mjs` and `starkW.mjs`. Nothing else changed.

## Corrections

- **Data floor.** Tables written before 20 December 2026 add the data floor of EIP-7623 or EIP-7976 to the computation gas. The standards take the larger of the two. Use the `*_V2.csv` tables. In particular, the pairing check costs 221,804 gas including the 21,000 base; the column `pairing_total_prague` of `20261218-e5-pairing.csv` is superseded.
- **E5 count.** See `results/workstation/E5/CORRECTION.md`.

## Thresholds

The runs listed above met every threshold in their specifications, with one exception. E26 carries over a consistency check from E20: the bound of Block et al. should lie within 1 bit of the simpler Johnson-bound count (`johnson_mismatch = 0`). At 172 queries it lies 2.09 bits (Ls) and 4.24 bits (XLs) below that count, so the check fails for these two sets; Ms passes. The paper reports the lower values, from the bound itself.

`verdict.json` says `ok` when every repetition ran, passed its output check and produced its metrics. It does not compare the metrics with the thresholds, so the E26 verdict is `ok` as well. To compare them, read the metric columns of the run CSV files and the `raw/` logs.
