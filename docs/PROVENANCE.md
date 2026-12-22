# Provenance

The experiments ran from a private repository of the authors, and this artifact is an export of it. The commit identifiers in the supplement, in `results/**/*.meta.json` and in the logs belong to that repository, so they do not resolve here.

| Run | Started from commit | Pilot | Full run |
|---|---|---|---|
| E12 | `e4c9fa4` | `20261220-101234-pilot` | `20261220-102055` |
| E15 | `b3e7f29` | `20261220-132249-pilot` | `20261220-135508` |
| E16 | `1e634e8` | `20261220-155145-pilot` | `20261220-164458` |
| E17 | `fc9ab3a` | `20261220-202348-pilot` | `20261220-202626` |
| E22 | `7fc6818` | `20261222-142528-pilot` | `20261222-152224` |
| E23 | `7fc6818` | `20261222-142530-pilot` | `20261222-151001` |
| E24 | `7fc6818` | `20261222-142532-pilot` | `20261222-145513` |
| E25 | `7fc6818` | `20261222-142534-pilot` | `20261222-143107` |
| E26 | `5afee62` | `20261222-193045-pilot` | `20261222-193046` |

The export leaves out only the scripts that queue jobs on our machines, internal notes, backup files and one empty smoke test. No result file was changed.

## Commit history of the original repository

Short identifier, date and message, oldest first. Automatic result uploads are left out.

```
c3d5ef2 2026-12-16T10:39:45+00:00 Lab skeleton from PaperOrchestra
f507e2a 2026-12-16T19:30:11+07:00 E1 spec: STIR and FRI workload vector at matched parameters, plus the pinned commits of the two reference implementations
f60a92e 2026-12-16T20:26:37+07:00 E1 jobs and the pilot request; stwo-verifier pinned for the Blake2s probe and the FRI verifier of E4
3654274 2026-12-16T20:26:40+07:00 workstation: 0001-e1-pilot (2026-12-16T20:26:40+07:00)
e27ae57 2026-12-16T20:28:43+07:00 E3: unit prices of the cost model measured on a pinned EVM (node 18.20.8, ethereumjs 3.1.1, solc 0.8.39)
2257839 2026-12-16T20:31:22+07:00 E1 pilot and E3 results, and the model that joins them: the CPU ordering and the gas ordering disagree in all 18 measured cells
188a608 2026-12-17T06:35:15+07:00 E1: run the pilot and the full run in one frozen copy, so the agent committing results cannot invalidate the pilot
07f2eea 2026-12-17T06:35:18+07:00 workstation: 0002-e1-full (2026-12-17T06:35:18+07:00)
991e8ad 2026-12-17T06:43:08+07:00 E2: WHIR at parameters matched to the STIR harness, with the patch that makes its counters exact
cd88e84 2026-12-17T06:55:02+07:00 workstation: 0003-e2-whir (2026-12-17T06:55:02+07:00)
76d12de 2026-12-17T06:57:01+07:00 E1 full run: 3 repetitions of 9 cells. Bytes and hash counts do not vary between runs (0.00 percent); CPU time varies up to 16.7 percent. The gas ordering and the CPU ordering disagree in all 18 cells, by 25.7 to 46.0 percent
bf4b747 2026-12-17T06:58:33+07:00 E2 full run and the three-protocol model: across 18 configurations the protocol that is cheapest on a chain is never the fastest on a CPU
b8d152d 2026-12-17T07:05:45+07:00 Measure the share of zero bytes in every proof instead of pricing all bytes as non-zero: 3.6 to 3.7 percent for STIR, 5.9 to 6.3 percent for FRI, which moves the two protocols by different amounts. Byte prices now come from EIP-2028 and EIP-7623 and are cross-checked against E3
47497a6 2026-12-17T07:05:48+07:00 workstation: 0004-rerun-zero-bytes (2026-12-17T07:05:48+07:00)
706bbcf 2026-12-17T07:22:47+07:00 E4: a FRI query-phase verifier in Solidity and the script that tests the cost law against it, with shapes taken from the protocol parameters the STIR harness prints
b7d5aa2 2026-12-17T07:24:08+07:00 PLAN.md: the five experiments against the three sub-questions, with the thresholds written before the runs
6b7220a 2026-12-18T01:04:48+07:00 E4: the two-term cost law underpredicts measured gas by 35 percent. Splitting the verifier by switching each kind of work off gives three measured coefficients (313 gas a hash call, 382.57 a folded element, 163.5 a payload word) which together with calldata predict gas within 2.47 percent median and 12.09 percent worst over 19 shapes. Calldata is 50 percent of the gas, not 75
7b157d1 2026-12-18T01:05:51+07:00 Protocol comparison redone with the validated four-term law: savings 24.9 to 46.2 percent, the two orderings still disagree in all 18 cells, and the absolute gas is 1.6 times what the two-term law said
6397a3e 2026-12-18T01:06:36+07:00 Hash accounting with the path length of each round computed, not approximated: queries times depth overestimates the measured hash calls by 1.36 times for STIR and 1.63 for FRI, which supersedes the 1.4 and 2.3 to 2.9 of the first pass
3904852 2026-12-18T12:04:00+07:00 E5: the pairing route measured on the same pinned EVM, 200804 gas at one public input rising to 4219436 at 512. Against the hash route it crosses at 218 to 469 public inputs, inside the measured range in 12 of 18 configuration and fork combinations
3658109 2026-12-18T12:04:37+07:00 Correct the count in the E5 commit message: the crossing is inside the measured range in 11 of 18 combinations, not 12
dd781d2 2026-12-18T14:13:55+07:00 Add the Glamsterdam byte price (EIP-7976, 64 gas a byte with no zero-byte discount) and the EIP-7825 per-transaction gas cap to the model: under Glamsterdam FRI exceeds the cap at degree 2^22 rate 1/2
a9d1014 2026-12-18T18:17:25+07:00 VETO: the contract and the first measurement. Posting a header costs 189,385 gas against 1.9 to 21.5 million for full on-chain verification. The objection path is not measured yet: the hand-rolled ABI for the opening structs is wrong and the call reverts at the opening check
effe831 2026-12-18T19:45:39+07:00 E7: VETO measured. Optimistic path 189,359 gas, objections 40,483 to 59,595, worst case 248,954. Full on-chain verification is 1.9 to 21.5 million, and a Groth16 verification at one public input is 200,804
ec5524e 2026-12-19T07:03:31+07:00 Veto: add A4, commit the path side, fix the modulus, and add E8, the refuter-completeness threshold test
57412d2 2026-12-19T07:04:09+07:00 Code freeze: point the frozen copy at the clone's node_modules
a6ff2a6 2026-12-19T07:24:12+07:00 E7 and E8 measured: the pre-registered threshold of SQ2 is refuted, 4 exceptions in 5,400 mutations
9bee116 2026-12-19T07:24:26+07:00 Keep today's results under results/workstation/, the label E1 to E5 already use
0f6f772 2026-12-19T07:24:39+07:00 Make every committed field presentable: the path side becomes a uint8, which closes the four E8 exceptions
c30a955 2026-12-19T07:44:11+07:00 E8 after the correction: zero exceptions in 5,400 mutations, in all eleven repetitions
862538a 2026-12-19T09:01:34+07:00 Measure an objection as its own transaction: every objection was understated by 6,000 gas
8ea442e 2026-12-19T09:20:38+07:00 E7 and E8 re-measured per-transaction: the reported figures and the closed discrepancy
cafaa8e 2026-12-19T16:33:37+07:00 E9: spec and jobs for the grinding sweep at fixed claimed security, pilot and full grid
8e027da 2026-12-19T20:00:27+07:00 E9: cut the grid to 0-24 grinding bits plus one 28-bit tail point. --pilot runs every bench once and reps is 1, so the old 81-point grid cost the whole sweep twice, about 9.6 hours. The 32-bit point is already measured in the pilot spec at this commit and machine
c3c8086 2026-12-19T20:49:00+07:00 E9: grinding sweep, collected and priced
6d4df9a 2026-12-19T21:06:13+07:00 E9: drop the duplicate points from the published curve
7638c37 2026-12-19T21:40:44+07:00 E10 and E11: the batching lever is already taken, so measure the surface instead
555970f 2026-12-19T22:04:47+07:00 E11b: the folding factors at the ends of the range, where the two objectives part
13a37e2 2026-12-19T22:31:08+07:00 E11: the cost surface, and the objective the literature optimises is not the chain's
66fe3c0 2026-12-19T22:57:05+07:00 E11b: the ends of the folding range, and the surface is complete at 336 points
663b423 2026-12-19T23:34:52+07:00 E11: the surface measured a second time
73b72ee 2026-12-20T09:06:19+07:00 Floor fix: price calldata floors as an alternative, not a surcharge
1fa9f07 2026-12-20T09:23:23+07:00 E12: VETO v2, an optimistic verifier for a real FRI low-degree test, and its pre-registered experiment
e4c9fa4 2026-12-20T10:12:28+07:00 E12c: fix an attack generator that could not terminate, and keep the aborted first run
b2656a5 2026-12-20T12:10:46+07:00 E12: VETO v2 full run, all eleven benches ok, zero exceptions to T1-T4
9872377 2026-12-20T12:16:17+07:00 E12: REPORT.md from the committed files of run 20261220-102055, generated by e12_report.py
b521311 2026-12-20T12:29:23+07:00 E14: VetoV2DA, a hash-only data-availability game for VETO v2, and its pre-registered experiment
bdc0eb4 2026-12-20T12:37:15+07:00 E14: full run 20261220-123229 of the VetoV2DA data-availability game, verdict ok, every threshold met, and REPORT.md
b3e7f29 2026-12-20T13:22:43+07:00 E15: VetoV3 (pull payments, commit-reveal objections, split bond, demands bounded by the original deadline) and its pre-registered experiment
4c903a4 2026-12-20T14:58:33+07:00 E15: full run 20261220-135508 of VetoV3, verdict ok, every pre-registered threshold met, and REPORT.md
1e634e8 2026-12-20T15:51:38+07:00 E16: VetoStark, an optimistic verifier for a complete STARK (AIR, DEEP-ALI, OOD, public inputs, FRI over an LDE coset), and its pre-registered experiment
b4f61b1 2026-12-20T19:48:33+07:00 E16: full run 20261220-164458 of VetoStark, verdict ok, every pre-registered threshold met, and REPORT.md
fc9ab3a 2026-12-20T20:23:46+07:00 E17: proof sizes of a production-format STARK (winterfell 0.13.1) for the E16 computation, and its pre-registered spec (a measurement, no thresholds)
dd82b14 2026-12-20T20:35:18+07:00 E18: E16b/E16c (mutations, cheating provers, adversarial reveals) at XLs with E16's driver logic (e18.mjs, proofs in child processes), and its pre-registered spec
7a8632a 2026-12-20T20:35:18+07:00 E19: VetoStarkW, the E16 construction for an AIR of width W = 8 (4 MiMC-style lanes with a mix + 4 running sums, 24 constraints), and its pre-registered spec
e49fc1d 2026-12-20T20:46:46+07:00 E17: full run 20261220-202626 (winterfell 0.13.1, 828 configurations, all verified), report generator and REPORT.md
ae0c7d1 2026-12-20T22:17:10+07:00 E19: full run 20261220-211831 of VetoStarkW (W = 8), verdict ok, every pre-registered threshold met, report generator and REPORT.md
011bd20 2026-12-20T23:07:39+07:00 E18: full run 20261220-213033 of E16b/E16c at XLs, verdict ok, every pre-registered threshold met, report generator and REPORT.md
44a2e3c 2026-12-22T13:40:56+07:00 E20: provable FRI query-phase security of E16's sets against classical and quantum provers (Block et al. 2023 bound), pre-registered spec and job
ff4711e 2026-12-22T13:42:36+07:00 E20: full run 20261222-134134 (pilot ok), verdict ok: FRI query-phase bits against classical and quantum provers for Ms, Ls, XLs
3419631 2026-12-22T13:46:39+07:00 E21: front-running the demand-supply game (false claims under front-run demands, honest claim under front-run supplies), pre-registered spec and job
bcbc1fe 2026-12-22T14:06:04+07:00 E21: full run 20261222-135002 (pilot 20261222-134642 ok), verdict ok, every pre-registered threshold met
7fc6818 2026-12-22T14:25:25+07:00 Quantum-level parameter sets: t = 112 (Ms, Mw), 172 (Ls, XLs, Lw); specs and jobs E22 (E16), E23 (E18), E24 (E19), E25 (E21), E26 (E20) rerun at these parameters
5afee62 2026-12-22T19:30:42+07:00 E22-E25: quantum-level reruns (t = 112 / 172), full runs 20261222-152224, -151001, -145513, -143107, all pilots and verdicts ok
cbd8609 2026-12-22T19:31:27+07:00 E26: quantum-level estimate on the E22 parameter sets, run 20261222-193046, verdict ok
```
