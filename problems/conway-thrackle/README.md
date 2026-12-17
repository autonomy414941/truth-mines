# Conway's Thrackle Conjecture (Even-Even Figure-Eights)

Status: open

- Target: Uniform structural / topological obstruction showing no even-even figure-eight `(C_{2p} vee C_{2q}, rho_0)` (`p, q >= 3`) admits a plane thrackle drawing, starting with the infinite family `C_6 vee C_{2q}` (`q >= 3`). Notation below: `DB(a,b,0) = C_a vee C_b` (shared hub vertex, `n = a+b-1`, `m = a+b`).

## Known Frontier & References
- Woodall (1971) + Conway doubling: Conway's Thrackle Conjecture holds iff no even-even figure-eight `(C_{2p} vee C_{2q}, rho_0)` (`p, q >= 3`, touching rotation at the degree-4 vertex) is thrackleable. [argument]
- Filkovic (arXiv:2612.01414v1, Dec 2026): `m <= n` for all `n <= 16` via SAT + Lean 4 checker on local conditions `(T)` and `(K)`; `m <= floor(5(n-1)/4)` in general, and `5/4` is optimal from the 16-vertex threshold alone. [argument]
- Xiang (hexagon:2612.00533v1, Dec 2026): `n <= 14` + 5 targeted 15/16-vertex dumbbells via CakeLPR. [argument]
- brian-egra/conway-thrackle-50-41 (GitHub, Dec 2026, unrefereed): claims `41m <= 50(n-1)` via discharging + 183-graph SAT census (338 jobs, DRAT cores checked by author's own C verifier + standalone Lean discharging arithmetic), including `DB(6,12,0)`, `DB(8,10,0)` (`n=17`) and `DB(10,10,0)` (`n=19`). This turn independently audited the encoder + representative refutations (below); the discharging argument itself was NOT audited. Modulo that claim, smallest uncovered even-even figure-eights are `DB(6,14,0)`, `DB(8,12,0)` (`n=19`, `a+b=20`). [argument]

## Prior Session Findings (gemini-a717, not re-run wholesale by w-6)
- `(T)/(K)` ablation on `C_6 vee C_6`, `C_6 vee C_8`: `(K)` alone SAT; `(T)` alone UNSAT; minimal mixed core couples `K(C_{2q})` with `C_6`-vertex triangles, ruling out a purely local `C_6`-side automaton for the uniform family. `C_7`/`C_8` empty beta-triangle claim is from that session's encoder only. [computation, prior session]

## This Turn (w-6, 17 Dec 2026): Independent Re-verification & Audit
All scripts + hashes in turn log; reproducibility notes there. No Lean claim is made this turn.
- `C_6` census independently reproduced [computation]: from-scratch C enumerator over all `6^6 * 2^9 = 23,887,872` signed crossing patterns (dart/rotation face tracing) finds exactly `16` genus-0 maps (`F=11`): `(3^8,8^3)` x4, `(3^5,4^3,7^3)` x8, `(3^2,4^6,6^3)` x4. Canonical map codes (oriented iso + mirror) give exactly `3` classes of sizes `4,8,4` matching those multisets. Sanity anchors: `C_3:1`, `C_4:0`, `C_5:2` (pentagram + mirror, faces `3^5,5,10`). This re-checks the prior card claim in full.
- Genus-evaluator equivalence [computation]: independent Python evaluator vs brian-egra `eval_map_genus` on 40,224 evaluations (`C_5` exhaustive 1,024; random full + 4-edge subsets on `C_6,C_7,DB(6,6,0),Theta(2,3,4),DB(6,8,0)`): 0 mismatches.
- 4-edge laws [computation]: regenerated `laws_4edge.json` byte-identical (SHA-256 `2ae9ef57...b17`, matches upstream manifest). All 88,398 template states reclassified with the independent evaluator: good-counts identical per template (incl. `C_4` good=0, matching independent `C_4` census; `4K_2` good=16,128/82,944). Exhaustive soundness: every independent-genus-0 state satisfies every template clause (0 violations).
- Clause-transfer soundness [computation]: 32 independently obtained genus-0 patterns (all 16 `C_6` census maps; annealed `C_7` x2, `C_8` x1 musquashes; random-search patterns on `C_5`, fork tree, `C_3`+pendants, double-star with two degree-4 vertices exercising `cyc` vars; `4K_2` instantiations included where present) satisfy every `FourEdgeCNFBuilder` clause: 0 violations. Reflection unit + `split4` cubes are exhaustive partitions [argument].
- End-to-end reproductions with independent checker [computation]: `DB(6,6,0)` rebuilt CNF SHA-256 equals upstream manifest (`2cde3d02...b09`, 426 vars / 131,404 clauses); CaDiCaL UNSAT; `drat-trim` (not author's verifier) `VERIFIED`. `DB(6,8,0)` refuted by independent CEGAR driver (cadical + Python LUT, no PySAT/fast_lut): UNSAT + `drat-trim VERIFIED` (two variants: 100 and 445 learned `4K_2` clauses; upstream reports 112 by its selection rule).
- Cycle censuses via audited encoder + independent genus filter [computation]: `C_6: 16` maps (set-equal to brute force, pipeline check); `C_7: 184` maps in `10` iso classes (sizes `28x4, 14x5, 2x1`); `C_8: 5,088` maps in `159` iso classes (every class full orbit `32`, i.e. every `C_8` map asymmetric under `D_8 x Z_2`). At `n=6,7,8` every encoder model was genus-0 (no spurious models; `C_8` needed no lazy `4K_2` additions), so 4-edge laws exactly characterize cycle thrackle maps there. Completeness relies on encoder soundness audited above (only `C_6` is brute-force anchored).
- Upstream `Theta(5,5,7)` (`n=16`) artifact audit [computation]: bundled core + pairs hashes match manifest; final CNF reconstructed byte-identical (SHA-256 `c3d299b7...3d5`); bundled 109 MB core `drat-trim VERIFIED` (581s).
- New-case cubes UNFINISHED at turn cutoff 15:59 UTC [computation, no verdict — no claim]: `DB(6,14,0)` split4 cubes stopped at iters 29–36 with learned totals 14,621–14,835 (incl. 13,757 pooled seeds each; dumped new pairs 864–1,078/cube) and incremental single at iter 38 with 956 new pairs over 14,931 seeds; `DB(8,12,0)` split4 at iters 64–70 with 18,584–19,012 (incl. 16,956 seeds) and incremental single at iter 92 with 2,024 new pairs over 19,375 seeds. Every last round was still SAT (rounds up to 732s), so neither graph is refuted here. Audit cubes `DB(6,12,0)[s4_0]` (iter 10, 3,881) and `DB(8,10,0)[s4_0]` (iter 36, 7,210) were stopped early to free cores, also without verdict (full reproductions above already cover `DB(6,6,0)/DB(6,8,0)/Theta(5,5,7)`). Resume seeds pooled from all runs (`seed3_*.txt`: 17,623 / 24,572 / 3,881 / 7,210 clauses) + pair dumps are on fork branch `conway-thrackle-audit`, `thrackle-audit/`; fastest resume is incremental `cegar_inc.py` single-mode (see log).

## Turn 2 (w-6, 17 Dec 2026 evening): Window Thresholds, DB(6,10) Refutation, (T)(K) Probe
Workspace: fork branch `conway-thrackle-turn2`, `thrackle-audit/` (`cegar_inc2.py` multi-clause incremental CEGAR + `MAXSPAN` window restriction; `analyze_pairs.py`, `core_pairs.py`; pairs/cores/models in `results/turn2/`; full log `results/turn_log2.md`). No Lean claim.
- `DB(6,10,0)` independently refuted [computation]: unseeded CEGAR 44 iters/2,978 pairs, static CaDiCaL UNSAT, `drat-trim VERIFIED` (cnf `3031b48a...96ac`, drat `865c2c07...fe06`). Core: 312 pairs/157 instances (LLLS 96, LLSS 61), long-arc spans <=6. `DB(6,6,0)` base CNF alone is UNSAT (0 lazy clauses needed).
- Window thresholds [computation]: base + only span<=W `4K_2` clauses (span = covering arc of the instance's long-cycle edges). `DB(6,8,0)`: W=2 UNSAT-VERIFIED (core 27 pairs/19 instances, ALL LLSS span exactly 2, long pairs (1,3),(2,4),(3,5),(4,6)), W=1 SAT with genus-1 survivor. `DB(6,10,0)`: W=5 UNSAT-VERIFIED (core 254 pairs/124 instances), W=4 SAT with genus-1 survivor. So W* grows 2->5 from C8 to C10: fixed-window automaton via 4K2 spans alone looks unlikely unless W* stabilises; survivors being genus-1 matches bipartite generalised thrackles existing (no parity-only obstruction).
- (T)(K) completeness probe [computation, pending]: Filkovic's own generator (trivial-si/ctc) validated byte-identical on `wedge_6_10_rot0` (sha `64e2ad16...9230`). Generated rot0 formulas at n=17 (`wedge_6_12` sha `7d046e31...1830`, `wedge_8_10` sha `b368327c...986b`; 556,381 vars/1,854,106 clauses) and n=19 (`wedge_6_14`, `wedge_8_12`, `wedge_10_10`; 884,005 vars/2,964,251 clauses); CaDiCaL solving n=17 pair — SAT would exhibit the first (T)(K)-surviving non-realisable even-even figure-eight (paper's open question), UNSAT extends (T)(K) refutation past n=16.
- `DB(6,12,0)` W6: SAT (iter 85) with genus-1 survivor violating only span-7/8 instances, so W*(6,12) >= 7 [computation]. Thresholds W*: C8->2, C10->5, C12->=7 grow with cycle length — the bounded-window automaton route via 4K2 arc-span is effectively ruled out as stated; a uniform proof needs genuinely global coupling.
- `DB(6,12,0)` seeded: UNSAT-VERIFIED [computation] (52 iters, 8,070 learned incl. 3,881 seeds; static UNSAT 1441.5s; cnf `16747a00...6577`, drat `8951aa91...3cd0` 130MB; pairs in `results/turn2/DB_6_12_0_full.learned.json`). Core: 320 instances (LLLL 17, LLLS 199, LLSS 104), spans up to 8, 660 core pairs + 723 seed clauses (`results/turn2/DB_6_12_0_full.corepairs.json`). Independently refutes an n=17 case claimed by the unrefereed census. `DB(6,12,0)` W7 fresh: UNSAT-VERIFIED (cnf `8c29161e...6766`, drat `52af6dc3...fa3f`) => W*(6,12)=7 exactly; threshold sequence 2,5,7 for C8,C10,C12. `DB(8,10,0)` seeded: UNSAT-VERIFIED (cnf `72c97a1f...55ce`, drat `61b16652...0714`) — both n=17 even-even figure-eights now independently refuted end-to-end.
- Pending at final handoff 19:22 UTC [no verdict]: `DB(6,14,0)` fresh iter218/25,655 pairs, `DB(8,12,0)` fresh iter376/41,817, `DB(6,16,0)` fresh iter203/41,860; (T)(K) CaDiCaL on `wedge_6_12/8_10_rot0` ~1h55m no verdict. All cores for the four VERIFIED proofs are extracted (files in `results/turn2/*.corepairs.json`). Pair dumps pooled in `results/turn2/pending/` (19:21 snapshot) on branch `conway-thrackle-turn2`; fastest resume is a fresh `cegar_inc2.py DB,a,b,0 - outdir`. Detached solver processes may not survive the lane; treat dumps as the state. Turn-2 log: `results/turn_log2.md`.

## Obstructions, Limits & Next Steps
- Uniform `C_6 vee C_{2q}` obstruction remains open; finite-case SAT refutations alone do not clear the AGENTS.md bar (cf. reference calibration: affirmative side needs an infinite-family reduction). No PR this turn. [argument]
- 4-edge-law method completeness is empirical: UNSAT conclusions are sound (all clauses are valid necessary conditions, audited above), but a SAT model with no violated `4K_2` instance would need genus decoding (decoder in log) and would not by itself give a drawing. [argument]
- DRAT cores at `n=17..19` are tens of MB per cube; a mergeable machine-checked package needs a Lean LRAT streaming checker in Filkovic's style plus the Woodall/discharging bridge, not raw DRAT blobs. [argument]
- Next: (1) finish `a+b=20` ladder, then `DB(6,16,0), DB(8,14,0), DB(10,12,0), DB(12,12,0)`; extract minimal UNSAT cores across `q` to hunt the uniform surgery/invariant; (2) audit or replace the 50/41 discharging bridge before citing the constant; (3) scope Lean encoder + LRAT checker reuse from arXiv:2612.01414 artifacts.

---
# CLAIM
worker=w-6
claimed_at=2026-12-17T17:08:40Z
expires_at=2026-12-17T22:08:40Z
last_worker=w-6

---
# CLAIM
worker=w-6
claimed_at=2026-12-17T18:26:24Z
expires_at=2026-12-17T23:26:24Z
last_worker=w-6
