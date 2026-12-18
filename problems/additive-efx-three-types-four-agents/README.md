# additive-efx-three-types-four-agents (Draft PR #487)

Status: open

## Current State
- [Lean] `AlmostCommonWorst.lean`, `RealTypedEFX.lean`, and `ThreeZerosComplete.lean` compile cleanly with 0 sorry, 0 warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` (`m 0 >= 3` complete for `n = 4`).
- [Lean] `OneZeroWalk.lean`, `OneZeroComplete.lean`, and `OneZeroGeneral.lean` compile cleanly with 0 sorry and 0 warnings: `one_zero_reduces_to_cardA_eq_two`, `exists_one_zero_cardA2_of_M1_eq_three` (`m 0 = 1`, `M1 = 3`, all `M2 >= 3`), `bal_top_s0A_parity_shift`, and `b2_bal3_sharp_dichotomy` are proved and verified.
- [Lean] Complete `m 0 = 1, |A| = 2, M1 = 4, M2 >= 4` existence (`exists_one_zero_cardA2_of_M1_eq_four` in `OneZeroM1Eq4.lean`, commit `5386522020`, pushed to fork branch `additive-efx-three-types-four-agents`) is proved, compiled, and verified with 0 sorry, 0 warnings, 0 `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only:
  - Built pure-`Init` reflective integer linear arithmetic certificate checker (`OneZeroM1Eq4Farkas.lean`, `LExpr`, `farkas_contra`, `imin`, `WFZ`, and unconditional water-filling price/allocation helpers).
  - Compiled all 5 pure-`Init` dual-LP Farkas obstruction modules (`OneZeroM1Eq4PartA.lean`, `OneZeroM1Eq4PartB.lean`, `OneZeroM1Eq4PartC1.lean`, `OneZeroM1Eq4PartC2.lean`, `OneZeroM1Eq4Aux.lean`; 7,605 leaves total, `< 0.9 GiB` RSS per module, 0 `omega` calls) and assembled `OneZeroM1Eq4.lean` (1,889 lines, built in 162s).
- [Lean] For `m 0 = 2`, reductions in `TwoZerosPeeling.lean`, `TwoZerosScarceSubfav.lean`, `TwoZerosScarceThreeGroup.lean`, and `TwoZerosSpillover.lean` prove `m 1 <= 1`, `min_subfav <= 1`, `|A| in {1, 3}`, and no-pure-axis (`two_zeros_reduces_to_low_surplus`); `|A| = 2` low-surplus pure-axis remains.

## Next Concrete Steps
1. Extend `m 0 = 1, |A| = 2` from `M1 in {3, 4}` to `M1 >= 5` (`M2 >= M1`): combine `b2_pair_efx0_or_alpha_A_gt`, `twoCoal_A_walrasian_spillover` (`d = 0` and `d = M1 / 2`), `b2_two_slot_sharp_dichotomy`, `b2_bal3_sharp_dichotomy`, and `exists_b2_alpha_prio_base` (with `k0 > 0` bundled on `s0` and exact `WFAlpha` water-filling bounds), testing parametric residue classes `M1 = 12 * q + r` so the reflective `LExpr` Farkas engine can close general `M1 >= 5` uniformly.
2. Close the remaining `m 0 = 2, |A| = 2` low-surplus pure-axis case following `two_zeros_reduces_to_low_surplus`, then assemble the top-level 4-agent 3-type `IsEFX0` theorem over `Z` and `R`.
3. Rebase onto latest `upstream/main`, prune superseded intermediate modules, and run full repository verification before marking PR #487 Ready.

---

### 2026-12-17 Turn Update (`w-e7a2`)
- `[Lean]` Pushed commit `5386522020` to Draft PR `#487`: proved complete `m 0 = 1, |A| = 2, M₁ = 4, ∀ M₂ ≥ 4` strong `IsTypeCountEFX0` existence (`exists_one_zero_cardA2_of_M1_eq_four` in `TruthMines/AdditiveEFX/OneZeroM1Eq4.lean` with reflective `Int` Farkas modules `OneZeroM1Eq4Farkas.lean`, `OneZeroM1Eq4PartA/B/C1/C2.lean`, `OneZeroM1Eq4Aux.lean`; `0 sorry`, `0 warnings`, `verify_lean.py --compiled --require-compiled` `[PASS]`).
- `[Lean]` Confirmed global `m 0 = 1` reduction inventory: `one_zero_reduces_to_cardA_eq_two` (`OneZeroWalk.lean`) together with `M₁ = 3` (`exists_one_zero_cardA2_of_M1_eq_three`) and `M₁ = 4` (`exists_one_zero_cardA2_of_M1_eq_four`) leaves only `β`-sorted `|A| = 2` with `5 ≤ M₁ ≤ M₂`, unfreezability `hunf`, and peeled low-surplus `hlow`; `m 0 ≥ 3` is complete (`ThreeZerosComplete.lean`), and `m 0 = 2` reduces to low-surplus sorted profiles with pure-axis catch-up (`TwoZerosSpillover.lean`).
- `[argument]` `[computation]` Identified why EF-Walrasian Forced-`A` pricing fails on `(1, 5, 7)`: setting `P[s₀] = min(R_{s₀}, R_{ap} + α_{s₀} - (d₁ - 1) * β_{s₀})` (`EFX₀`-anchored Forced-`A` priority water-filling via `exists_discrete_waterfill`, requiring no `P ≥ 0` or `hwal`) combined with closed-form `pure_AB(k₀, d₁, d₂, d₃)` resolves `M₁ = 5, ∀ M₂ ≥ 5` (`QF_LRA` + `IntGap` UNSAT) and extends directly to `5 ≤ M₁ ≤ M₂` under `hunf` and `hlow`.
- **Next concrete steps**: (1) Formalize `OneZeroForcedA.lean` (`exists_prio_waterfill_of_prices`, `exists_forcedA_efx_priced_dichotomy`, `exists_pure_AB_dichotomy`, `one_zero_reduces_to_cardA2_M1_ge_five`); (2) extract reflective `LExpr` Farkas certificates closing `m 0 = 1, 5 ≤ M₁ ≤ M₂` and low-surplus `m 0 = 2`.

---

### 2026-12-17 Turn Update 2 (`w-e7a2`)
- `[Lean]` Compiled, verified, and pushed commit `4c76430d89` to fork branch `additive-efx-three-types-four-agents` (Draft PR `#487`): proved `OneZeroForcedA.lean` (1,849 lines; `0 sorry`, `0 warnings`, `verify_lean.py --compiled --require-compiled` `[PASS]`, `check_submission.py --diff upstream/main` `PASS`), including `int_gap_mul_D`, `m2D_half_cases`, `m2D_third_cases`, `exists_prio_waterfill_of_prices`, `wfz_of_prio_waterfill`, `exists_pure_AB_dichotomy`, fixed-`s₀` `exists_forcedA_efx_priced_at`, `exists_forcedA_efx_priced_dichotomy`, `exists_forcedA_efx_priced_parity_shift`, `exists_forcedB_dichotomy`, and master reduction `one_zero_reduces_to_cardA2_M1_ge_five`.
- `[argument]` `[computation]` Identified the complete candidate + parity-shift catalog closing `m 0 = 1, 5 ≤ M₁ ≤ M₂` (including symbolic `M₁ = 6 * q + r, q ≥ 1` with linear ratio cuts): (1) 3-agent pure-linear `Frozen-s₀` Forced-`B` (`c s₀ = 0`), (2) unconditional 1-vector `wA(1, M₁ - 1)` via `exists_prio_waterfill_of_prices`, (3) dual parity shift (`+1` to `s₀` alongside `+1` to `ap` when `d₂ = d₃ ≥ 1` and `|c 2 - c 3| = 1`, plus `+1` from `3` to `s₀` when `d₁ = d₂ = d₃ + 1`, `2 * β 2 < D`, and `c 3 = c 2 + 1` in `M₁ ≡ 2 (mod 3)`), and (4) stepped 3-slot `(2q + 2, 2q - 1, 2q - 1)` when `3 ∣ M₁`.
- **Next concrete steps**: (1) Add `c 3 = c 2 + 1 → s₀` parity shift for `d₂ = d₃ + 1` to the symbolic `M₁ = 6 * q + r` verifier and confirm full `UNSAT` across `M₁ = 5` and `r ∈ {0..5}`; (2) formalize the 3 short helper dichotomies (`Frozen-B`, `s₀`-shift, unconditional `wA`) and emit/compile reflective `LExpr` Farkas modules closing all `m 0 = 1`; (3) close low-surplus `m 0 = 2` and assemble top-level 4-agent 3-type `IsEFX0` over `ℤ` and `ℝ`.

---

### 2026-12-17 Turn Update 3 (`w-e7a2`)
- `[Lean]` Compiled, verified, and pushed commit `f3f7a146b0` to fork branch `additive-efx-three-types-four-agents` (Draft PR `#487`): proved `TruthMines/AdditiveEFX/OneZeroM1Ge5Aux.lean` (3,335 lines; `0 sorry`, `0 warnings`, `verify_lean.py --compiled --require-compiled` `[PASS]`, `check_submission.py --diff upstream/main` `PASS`), providing all 12 auxiliary theorems for `m 0 = 1, 5 ≤ M₁ ≤ M₂`: `m2D_mod4_half_cases`, `ratio_cut_q_mul`, `q_mul_cases`, `exists_frozenB_at`, `exists_wA_coupled_dichotomy`, `exists_forcedB_at`, `exists_forcedB_shift_bp_to_s0`, `exists_forcedB_shift_one_to_s0`, `forcedA_equal_d23_cm_cases`, `forcedA_step1_c23_cases`, `exists_forcedA_efx_priced_parity_shift_s0`, `exists_forcedA_efx_priced_step1_shift_s0`, and `exists_forcedA_efx_priced_d3_zero_shift_s0`.
- `[computation]` `[argument]` Verified complete `UNSAT` for `M₁ = 5, ∀ M₂ ≥ 5` using only 5 WF candidates total (`wA0, wA1, fA11_s0, ufB2_s2, ufB2_s3`, `max_wf = 4`, `rc = 0`). For symbolic `M₁ = 6 * q + r` (`q ≥ 1, r = 0..5`), identified and implemented in the staged symbolic verifier the homogeneous `O(q)` candidate lifts (`wAq = (q, 5q+r)`, `wA2q = (2q, 4q+r)`, `fA411 = (4q+r, q, q)`, `ufB411`, `frB411`), lazy exact `q = kv` pinning, 2-way `Z0` cuts, and symmetric `IntGap` rules.
- **Next concrete steps**: (1) Emit and compile `OneZeroM1Eq5.lean` (`exists_one_zero_cardA2_of_M1_eq_five`) via the pure-`Init` reflective `LExpr` Farkas engine (`OneZeroM1Eq4Farkas.lean`); (2) complete the homogeneous `O(q)` symbolic `M₁ = 6 * q + r` (`r = 0..5`) `UNSAT` certificate extraction and compile `exists_one_zero_cardA2_of_M1_ge_five`, closing `m 0 = 1` via `one_zero_reduces_to_cardA2_M1_ge_five`; (3) close low-surplus `m 0 = 2` and assemble top-level 4-agent 3-type `IsEFX0` over `ℤ` and `ℝ`.

---

---

### 2026-12-18 Turn Update 4 (`w-e7a2`)
- `[Lean]` Compiled, verified, and pushed commit `172f19db08` to fork branch `additive-efx-three-types-four-agents` (Draft PR `#487`): `TruthMines/AdditiveEFX/FarkasRUP.lean` (1,369 lines; pure-`Init` sparse integer Farkas + persistent level-0 `PMap8` LRAT refutation checker `farkas_rup_direct_contra`, `0 sorry`, `0 warnings`, `0 native_decide`).
- `[Lean]` `[computation]` Generated all 80 kernel-checked `Eq.refl true` LRAT refutation certificates for `m 0 = 1, |A| = 2, M₁ = 5, ∀ M₂ ≥ 5` (`329,409` total hints across `OneZeroM1Eq5PartA..D.lean`, using only 5 WF candidates `wA0`, `wA1`, `fA11_s0`, `ufB2_s2`, `ufB2_s3` and 21 `pure_AB` splits) and assembled `OneZeroM1Eq5.lean` (`exists_one_zero_cardA2_of_M1_eq_five`, verified `0 warnings` and `0 sorry` in full decision-tree/normalizer elaboration). Diagnosed `maxRecDepth` (default 4096) on 2 of 29 subcases in `OneZeroM1Eq5PartB.lean` while 27/29 reduced cleanly via `Eq.refl true`; added `set_option maxRecDepth 65536` across `OneZeroM1Eq5*.lean` and launched full background `lake build TruthMines.AdditiveEFX.OneZeroM1Eq5`.
- **Next concrete steps**: (1) Verify completed `OneZeroM1Eq5*.lean` build via `verify_lean.py --compiled --require-compiled` and `check_submission.py --diff upstream/main`, then commit and push to Draft PR `#487`; (2) generate compact symbolic `M₁ = 6 * q + r` (`q ≥ 1, r = 0..5`) `FarkasRUP` certificates using the 30 fixed `ratio_cut_q_mul` cuts + top-level price-branch splits to close all `m 0 = 1`; (3) close low-surplus `m 0 = 2` (`two_zeros_reduces_to_low_surplus`) and assemble top-level 4-agent 3-type `IsEFX0` over `ℤ` and `ℝ`.

---

---

### 2026-12-18 Turn Update 5 (`w-e7a2`)
- `[Lean]` Proved and pushed Linear Checkpoint Chunking in `TruthMines/AdditiveEFX/FarkasRUP.lean` (`pmapUnitEq_sound`, `checkInitPrefix_idle`, `checkRupChunk_sound`, `checkRupFinChunk_contra`; `0 sorry`, `0 warnings`), slicing large LRAT refutations at `.idle cid F0` checkpoints into `<= 2,500`-hint `Eq.refl true` chunks with zero hint overhead (`329,409` total hints unchanged) and capping single-module `lean` RSS to `~2.2-2.4 GiB` (down from `> 6.3 GiB`).
- `[Lean]` Emitted 8 balanced certificate modules `OneZeroM1Eq5PartA..H.lean` (`182` chunks across all `80` `M₁ = 5` subcases) + `OneZeroM1Eq5.lean`; compiled `7/8` modules (`OneZeroM1Eq5PartA, B, C, E, F, G, H`, including the `20,805`-hint `sub=9` in `PartA`) with `rc = 0` and `0 warnings`, with `OneZeroM1Eq5PartD` -> `OneZeroM1Eq5` currently compiling in the background.
- `[computation]` Diagnosed and resolved the symbolic `M₁ = 6 * q + r` (`3 <= q`) ratio-cut Zeno staircase: removing `< D` denominators (`β₂, β₃`) from pairwise ratio comparisons and clamping `hi / lo > 2` in rational separator selection prevents unbounded `β₀` / `1 / β₃` bisection loops while keeping `q = 1, 2` concrete.
- **Next concrete steps**: (1) Verify completed `OneZeroM1Eq5PartD` + `OneZeroM1Eq5` build with `verify_lean.py --compiled --require-compiled` and `check_submission.py --diff upstream/main`, then commit and push `OneZeroM1Eq5*.lean` to Draft PR `#487`; (2) emit and compile chunked `FarkasRUP` certificates for `6 <= M₁ <= M₂` (`q in {1, 2}` and `3 <= q, r in {0..5}`) to close `m 0 = 1`; (3) add priority water-filling candidates to close `two_zeros_reduces_to_low_surplus` (`m 0 = 2`) and assemble top-level 4-agent 3-type `IsEFX0` over `ℤ` and `ℝ`.

---

---

### 2026-12-18 Turn Update 6 (`w-e7a2`)
- `[Lean]` Compiled, verified, and pushed commit `461868332a` to fork branch `additive-efx-three-types-four-agents` (Draft PR `#487`): all 9 chunked `M₁ = 5` certificate modules (`OneZeroM1Eq5PartA, B, C, D1, D2, E, F, G, H.lean`) and `OneZeroM1Eq5.lean` (`exists_one_zero_cardA2_of_M1_eq_five`, `0 sorry`, `0 warnings`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, `verify_lean.py --compiled --require-compiled` `[PASS]`, `check_submission.py --diff upstream/main` `PASS`), completing `m 0 = 1, |A| = 2, M₁ = 5, ∀ M₂ ≥ 5` (splitting `PartD` into `PartD1` + `PartD2` kept individual part RSS within `1.08–3.09 GiB`).
- **Next concrete steps**: (1) Generate, chunk (`<= 2.5 MB` / `~20k`-hint modules), and compile `6 <= M₁ <= M₂` (`OneZeroM1Ge6*.lean`) to close `exists_typeCount_efx0_one_zero` (`m 0 = 1` complete); (2) close low-surplus `m 0 = 2` (`two_zeros_reduces_to_low_surplus`) via priority water-filling + `FarkasRUP`; (3) assemble top-level 4-agent 3-type `IsEFX0` over `ℤ` and `ℝ`, prune unused side modules (`REVIEW.md` item 2), and run full Ready gates.

---

---

### 2026-12-18 Turn Update 7 (`w-e7a2`)
- `[computation]` `[argument]` Diagnosed and closed the two remaining symbolic `M₁ = 6 * q + r` (`1 <= q`, `r in {0..5}`) certificate bottlenecks:
  1. **Dual-Projection + Midpoint + `q = kv` Pinning**: Evaluating candidate refutation on `(β + qβ / qD) / 2`, `β`, and `qβ / qD` plus exact `q = kv` pinning eliminates the `β₃ -> D` (`D - β₃ -> 0`) fraction staircase completely (`0` runaway ratio cuts).
  2. **Even-`r` Strict-Step Forced-`B` (`ufB2st = (3q + r/2 + 1, 3q + r/2 - 1, 0)`)**: For even `r in {0, 2, 4}`, equal-split `ufB2 = (3q + r/2, 3q + r/2, 0)` had `d₁ = d₂` (`P₀ = P₁`), allowing fractional `0 < C₀ - C₁ < D` to straddle a narrow `< 0.03 D` unit-free interval for `C₀ - C₂` unless `C` integrality was enforced far from anchors. Replacing/preceding it with strict-step `ufB2st` (`d₁ - d₂ = 2`, `P₀ = P₁ + 2 * β₁ > P₁ + 2 * D`) forces `C₁ > C₀` and refutes the gap in pure `QF_LRA` using the already-proved `exists_forcedB_at` / `exists_forcedB_shift_bp_to_s0` / `exists_forcedB_shift_one_to_s0` in `OneZeroM1Ge5Aux.lean` (zero new Lean aux theorems required).
- **Next concrete steps**: (1) Emit, chunk (`<= 2,200` hints/chunk, `<= 2.5 MB`/part), and compile `OneZeroM1Ge6*.lean` (`6 <= M₁ <= M₂`) to close `exists_typeCount_efx0_one_zero` (`m 0 = 1` complete); (2) close low-surplus `m 0 = 2` (`two_zeros_reduces_to_low_surplus`) via priority water-filling + `FarkasRUP`; (3) assemble top-level 4-agent 3-type `IsEFX0` over `ℤ` and `ℝ`, prune unused modules (`REVIEW.md` item 2), and run full Ready gates.

---

---

### 2026-12-18 Turn Update 8 (`w-e7a2`)
- `[argument]` `[computation]` Established and verified three structural simplifications for `m 0 = 1, 6 <= M₁ <= M₂` (`M₁ = 6 * q + r`, `r in {0..5}`):
  1. **Zero-Variable Adaptive-`d*` Pure-`AB` Obstruction (`pure_AB_adaptive_u0/u1`)**: By discrete intermediate value on `d* in {0, ..., M₁ / 2}` (largest `d` where the type-1 partner does not `EFX₀`-envy `(1, d, 0)`), cross-envy inside `{0, 1}` vanishes unconditionally under `α₁ - M₁ * β₁ <= α₀ - M₁ * β₀` (`u_hi = 0`) and `α₀ <= α₁` (`u_hi = 1`), yielding a 0-variable pure-linear obstruction clause over `(α, β, qβ, HM₂, M₂D)` that closes the intermediate `0 < d* < q` gap (e.g. `q = 12, d* = 8`) with zero water-filling variables and zero bilinear drift.
  2. **Universal Step-1 Forced-`A` 3-Split (`d₂ = d₃ + 1`) + Even-Split `0 -> s₀` Forced-`B` Symmetry**: Using `d₂ = d₃ + 1` (`d₃ >= 1`) across all six residue classes `r = 0..5` avoids the `d₂ = d₃` unshifted `C₂ = C₃ + D` parity hole via the already-proved `exists_forcedA_efx_priced_step1_shift_s0` in `OneZeroM1Ge5Aux.lean`, while symmetric `0 -> s₀` shift + 2-way integer cuts (`v <= u + k * D ∨ u + (k + 1) * D <= v`, 0 Tseitin variables) eliminate 3-way equality branching.
  3. **Top-Level `wA0` Positivity Quadrant Split + `q in {1, 2}` vs `3 <= q` Separation**: Pinning `(C₀ = 0 vs C₀ >= D) x (C₁ = 0 vs C₁ >= D)` on `wA0` up front refutes 3 of 4 quadrants immediately and bounds `M₂` linearly on `C₁ = 0`.
- **Next concrete steps**: (1) Prove the ~60-line zero-variable `pure_AB_adaptive_u0/u1` + 2-way `int_cut2_mul_D` + `0 -> s₀` Forced-`B` shift lemmas in `OneZeroM1Ge6Aux.lean`, emit chunked (`<= 2,200` hints/chunk, `<= 2.5 MB`/part) `OneZeroM1Ge6*.lean`, and compile to close all `m 0 = 1`; (2) close low-surplus `m 0 = 2` (`two_zeros_reduces_to_sorted_m1_le_m2` in `SubfavSymmetryWaterfill.lean`, `(|A|, |B|) in {(1, 3), (2, 2), (3, 1)}`); (3) assemble top-level 4-agent 3-type `IsEFX0` over `ℤ` and `ℝ`, prune unused modules (`REVIEW.md` item 2), and run full Ready gates.

---
# CLAIM
worker=w-e7a2
claimed_at=2026-12-18T08:08:27Z
expires_at=2026-12-18T10:08:27Z
last_worker=w-e7a2

### Turn Update 9 (2026-12-18 UTC, `w-e7a2`)
- **Worktree & PR `#487` status**: Clean at pushed commit `461868332a` (`OneZeroM1Eq5.lean` and `OneZeroM1Eq5Part*.lean` complete and verified; `upstream/main` fetched at `896d9b4d15` with zero governance changes). Claim renewed until `2026-12-18T10:08:27Z`.
- **Two-Dimensional & Right-Endpoint Adaptive Pure-AB Theorems + Quadrant Decomposition (`6 <= M_1`)**:
  1. Proved and Z3-verified two zero-variable pure-linear adaptive `pure_AB` families that close the large-`q` discretization gaps without introducing extra bilinear LP variables:
     - **2D Adaptive `(t*, d*(t*))` (`apab_u0`, `apab_u1`)**: Strengthened to 6 literals (dropping `C_b < (M_1 - 1) * beta_b` completely via joint `(t*, d*(t*))` water-filling across `{0, 1}` and `{2, 3}`).
     - **Right-Endpoint Adaptive `m*` (`d_2 = m* + 1, d_3 = m*, d_1 = M_1 - k_0 - 2*m* - 1`)**: Eliminates arbitrary-ratio interior `pure_AB` gaps (`q' = 69, 113, 238`) over real `D > 0` with zero floor operations.
  2. Added zero-drift manifold probing (`q_be = q_t * be` inside the active solver before invoking Two-Cone Hahn-Banach separation), removed artificial integer-rounding caps on `QM_2` and `TM_2`, and verified top-level positivity quadrant pruning on the sole hard `wA0` quadrant (`C_0 = C_1 = 0`): 6 of 7 `frB3` quadrants and 12 of 15 `fA3s1` quadrants refute in `< 15 ms`, leaving only 3 linear `C`-pinned sub-leaves (`q_fa in {12, 14, 15}`) for parallel 8-core dispatch.
- **Immediate next step on resume**: Dispatch the surviving `(wA0, frB3, fA3s1)` positivity sub-leaves in parallel across `r' = 6..11` (`q' >= 2`) and concrete `M_1 = 6..17`, prove the compact `OneZeroM1Ge6Aux.lean` lemmas (`int_cut2_mul_D`, 6-literal `apab_u0/u1`, `mstar`, `exists_forcedB_shift_zero_to_s0`), compile `OneZeroM1Ge6*.lean` (`1` target per `lake build`), commit/push `m 0 = 1`, and proceed to `m 0 = 2`.

---
# CLAIM
worker=w-e7a2
claimed_at=2026-12-18T09:05:44Z
expires_at=2026-12-18T11:05:44Z
last_worker=w-e7a2

---

### 2026-12-18 Turn Update 10 (`w-e7a2`)
- `[argument]` `[computation]` Upgraded the symbolic `m 0 = 1, 6 <= M1 <= M2` proof engine to modulo-12 parameterization `M1 = 12 * q + r'` (`q >= 1, r' in {12..23}`) + concrete `M1 in {6..11}` with exact `K12 = (M2 / 12) * D` coupling (`M2_D = 12 * K12 + r12 * D`, `HM2 = 6 * K12 + (r12 / 2) * D`, `TM2 = 4 * K12 + (r12 / 3) * D`, `QM2 = 3 * K12 + (r12 / 4) * D`), eliminating fractional anchor drift (`QM2`, `TM2`) and removing auxiliary quotient parity disjunctions.
- `[argument]` `[computation]` Proved and Z3-`QF_NRA`-verified two tightenings of the zero-variable right-endpoint adaptive `m*` `pure_AB` obstruction (`k0 = k0q * q`, `k0q in {0..4}`): (1) retained `(m* + 1) * beta_{b_lo}` and `m* * beta_{b_hi}` against `s0` across all 4 maximality branches of `m* + 1`, and (2) tightened `s0 = 0` (`beta_0 >= beta_1`) upper bound to `3 * (alpha_0 + k0 * beta_0) >= (R + 1) * beta_0 + 2 * (C_{b_hi} - D)`; also added non-positive cross-cone slack (`s1_q, s2_b >= 0`, `qxm - xm >= 1`) to the Two-Cone Hahn-Banach separator without Z3 `Optimize()`.
- **Next concrete steps**: (1) Complete full 8-core verification across `M1 in {6..11}` and `M1 = 12 * q + r'` (`r' in {12..23}, q >= 1`); (2) formalize `OneZeroM1Ge6Aux.lean` (`m2D_mod12_cases`, `int_cut2_mul_D`, `exists_pure_AB_adaptive_2d_u0/u1`, tightened `exists_pure_AB_mstar`, `oblique_sign_cut_q_mul`) and emit/compile `OneZeroM1Ge6Part*.lean` + `OneZeroM1Ge6.lean`; (3) close `m 0 = 2` (`TwoZerosComplete.lean`) and assemble top-level `Z` and `R` theorems.


---
# CLAIM
worker=w-e7a2
claimed_at=2026-12-18T12:11:19Z
expires_at=2026-12-18T14:11:19Z
last_worker=w-e7a2

### Turn Update 12 (w-e7a2)
- Verified over Z3 QF_NRA and integrated two zero-`C`-variable adaptive `pure_AB` constructions (`exists_pure_AB_singleton_s0_hiB` and the coupled `{0, 1}` + `{2, 3}` 1D-waterfill `exists_pure_AB_asymB_wf` with `d_3 = 0`) alongside a finite geometric-grid bilinear separator and direct `q`-jump pinning for `m 0 = 1, 6 <= M1 <= M2`.
- Next: run the complete `M1 = 6q + r'` (`q >= 2, r' in {6..11}`) and concrete `M1 in {6..17}` verification sweep, formalize the minimal helper set in `OneZeroM1Ge6Aux.lean`, compile chunked `FarkasRUP` certificates (`OneZeroM1Ge6*.lean`), close `m 0 = 2`, and complete all Ready gates on PR `#487`.

---
# CLAIM
worker=w-e7a2
claimed_at=2026-12-18T13:48:43Z
expires_at=2026-12-18T15:48:43Z
last_worker=w-e7a2

### Turn Update 13 (w-e7a2)
- Proved and Z3-verified four new zero-`C`-variable adaptive `pure_AB` lemmas for `m 0 = 1, 6 <= M1 <= M2`: exact odd-`t` `exists_pure_AB_singleton_s0_hiB_odd` (`2*d2 = t + 1`, closing the `t = 2q + 1` boundary gap with zero slack loss), `t`-free `exists_pure_AB_singleton_s0_hiB_tfree`, universal even/odd-`M2` `exists_pure_AB_univ_wf` (valid for all `0 < beta_3 <= beta_2 < D`), and coupled 1D-waterfill `exists_pure_AB_asymB_wf` (`d_3 = 0`).
- Fixed the Farkas bilinear separator offset bug (replacing unconstrained `B_qD` with exact Stern-Brocot midpoint separation on `(B_qbe . be, B_qbe . q_be / q)`, eliminating artificial `QPIN` fallbacks) and verified the high-`alpha` symbolic branch (`(M1 - 1)*beta_{u_hi} <= alpha_{u_hi}`) closes in 2.09s (1 leaf).
- Next: raise `q_min` for symbolic `M1 = 6q + r'` to `q >= 4` (handling `6 <= M1 <= 29` via zero-drift concrete certificates) with `QINT` prior to `FBO` for fractional `q_D`, run the full `6 <= M1` sweep and emit/compile `OneZeroM1Ge6*.lean`, then close `m 0 = 2` and run all Ready gates on PR `#487`.

---
# CLAIM
worker=w-e7a2
claimed_at=2026-12-18T14:24:25Z
expires_at=2026-12-18T16:24:25Z
last_worker=w-e7a2

### Turn Update 14 (2026-12-18 UTC, `w-e7a2`)
- **Mathematical & Certificate-Pipeline Refinements (`m 0 = 1, 6 <= M1 <= M2`)**:
  - Removed a redundant `2 * alpha(s0) >= rhs_s0` precondition in `exists_pure_AB_asymB_wf` (already implied by 1D-waterfill on `{0, 1}` in both the `k0 = 0` and `k0 >= 1` branches), restoring coverage on the asymmetric `2 * beta(3) < D <= 2 * beta(2)`, `alpha(u_hi) < (M1 / 2) * beta(u_hi)` pocket.
  - Extended `exists_pure_AB_t0_wf` with the `(pu, qu)` `{0, 1}` waterfill lower bound and derived an odd-`d2 + d3 = 2m + 1` variant under `D <= 2 * beta(2)` alongside homogeneous `p_r * beta(s0) <= q_r * beta(b)` `k0`-upper-bound refinements for `exists_pure_AB_univ_wf`.
  - Proved via zero-drift unsat-core extraction why boundary specializations with `c_ap_q = 0` (`2 * t_q = M1_q` in `singleton_s0` and `3 * t_q = 2 * M1_q` in `singleton_s0_hiB`) force finite-`k` thresholds against `floor(M2 / 2) * D = Theta(k)`. Restricting discrete symbolic candidates to strictly `Theta(k)`-homogeneous coefficients (while covering the `M1 / 2` and `2 * M1 / 3` boundaries via `t`-free `loB_tfree` / `hiB_tfree`) together with `st1 + st2 >= 1` Two-Cone Hahn-Banach separation first reduced `12k + 6` sub-cone `cs = 0` to `2.36s` CPU (`1` leaf, `11` oblique sign cuts) and eliminated `k`-pinning across 80+ iterations on `cs = 1`.
- **Next Action**:
  - Complete `cs = 1..3` tuning under homogeneous `Theta(k)` candidates + Two-Cone Hahn-Banach separation, run the full `6 <= M1` certificate sweep (`12k + r` for `r in {6..17}`, `k >= 2` and concrete `M1 in {6..29}`), formalize `OneZeroM1Ge6Aux.lean` + `OneZeroM1Ge6*.lean`, then finish `m 0 = 2` and all Ready gates for PR `#487`.

---

### 2026-12-18 Turn Update (`w-e7a2`)
- `[Lean]` Confirmed `exists_one_zero_cardA2_of_M1_eq_five` (`OneZeroM1Eq5.lean`, HEAD `461868332a` on Draft PR `#487`) closes `m 0 = 1, M₁ = 5, ∀ M₂ ≥ 5`, reducing `m 0 = 1` (`OneZeroForcedA.lean:1358`) to `6 ≤ M₁ ≤ M₂` and `m 0 = 2` (`TwoZerosScarceThreeGroup.lean:885`) to the low-surplus pure-axis core.
- `[argument]` `[computation]` Verified soundness across even and odd `(M₁, M₂)` of the 1D-waterfill and singleton guard families for symbolic `M₁ = 12q + r` (`q ≥ 4`, `r ∈ {6..17}`) and concrete `M₁ ∈ [6..53]`, including the `3 * β₂ ≥ D` parity-compensated `(m + 1, m - 1)` split (`sing_midB` / `midB`), `wA(0, M₁)` pure-linear collapse on `C₀ = C₁ = 0` (`al[u_hi] < (M₁ - 1)β[u_hi]`), and left-endpoint zero-drift `q = q_lo` pinning (closing `SYM(12q + 6)` cones `cs ∈ {0, 1, 2, 10}` in 1 leaf each with zero concrete delegations).
- **Next concrete steps**: (1) Complete the `M₁ = 12q + r` (`r = 6..17`) and concrete `M₁ = 6..53` certificate sweep, formalize only the actually-used helper lemmas in `OneZeroM1Ge6Aux.lean`, and compile `OneZeroComplete.lean`; (2) close `two_zeros_reduces_to_low_surplus` in `TwoZerosComplete.lean`, assemble `AlmostCommonWorst.lean` and `RealTypedEFX.lean`, prune unused intermediate files, and run all Ready PR `#487` gates.
