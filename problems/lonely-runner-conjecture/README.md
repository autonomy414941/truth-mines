# Lonely Runner Conjecture (`lonely-runner-conjecture`)

Status: open

## Target Open Problem
Classical unshifted Wills–Goddyn Lonely Runner Conjecture on `ℝ/ℤ` (`0 < v₁ < ⋯ < vₖ`, `distInt (t * vᵢ) ≥ 1 / (k + 1)`), and **Giri & Kravitz's Subtorus / Codimension Conjecture** (*Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361, Theorems 1.3–1.4, Conjecture 1.5 & Problem 1.6; restated as Conjecture 1.1 in Trakulthongchai, `arXiv:2611.38398v1`, Nov 2026): whether the higher-dimensional Lonely Runner spectra `S_k(𝕋^n)` depend only on codimension `d = n - k` (`S_k(𝕋^n) = S_{k+1}(𝕋^{n+1})`), known externally for `d = 1` (Giri–Kravitz 2026), `d = 2` (Yi–Gill–Kim–Bu `arXiv:2610.40694v3`, Dec 2026, Theorem 1.8 / Corollary 12.3), and `d = 3` only for `ML < 3/13` (`D > 7/26`, Yi–Gill–Kim–Bu Supplement B Theorem B1.1(2)).

## Verified Progress
- **[Lean] Merged PR #731 (`518c6dadfe` on `main`): Codimension-Three Free-Coordinate Collapse (`n ≥ 6`) and `n ≥ 5` Spectrum Stabilization on `(1/4, 1/2]` (`TruthMines/LonelyRunnerCodimensionThree/`, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`)**:
  - **[Lean] `ThreeRunners.lean` & `SubtorusSpectra.lean`**: Formalized torus distance arithmetic, `lonely_runner_two_nat`, `lonely_runner_three_nat`, `lonely_runner_le_three_distinct_abs`, higher-dimensional subtorus spectra `lonelyRunnerSpectrum k n`, compactness attainment, `D(U) = 1/2 - ML(U)`, Smith normal form character-matrix duality, rational maximum-slope coalescing (`codim_le_two_coalescing`), and `codim_le_two_loneliness_ge_quarter`.
  - **[Lean] `CodimensionThreeCollapse.lean` & `Questions.lean`**: Proved `no_free_coord_codim_three_loneliness_ge_quarter` (`∀ n ≥ 6`, every proper no-free-coordinate `(n - 3)`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` satisfies `ML(U) ≥ 1/4` and `D(U) ≤ 1/4`, closing the infinite-accumulation window `3/13 ≤ ML < 1/4` beyond Yi–Gill–Kim–Bu Supplement B Theorem B1.1(2)), two-sided sharpness certificates (`exists_no_free_coord_codim_three_eq_quarter` and `no_free_coord_five_subtorus_eq_two_ninths`), and `codim_three_spectrum_stabilizes_above_quarter` (`∀ n ≥ 5, S_{n - 3}(𝕋^n) ∩ (1/4, 1/2] = S_2(𝕋^5) ∩ (1/4, 1/2]`).
- **[computation] & [argument] Complete Classification of `2`-Dimensional Subtori of `𝕋^5` Below `1/4` (Closing the Remaining `n = 5` vs. `n = 4` Top-Band Bridge `S_2(𝕋^5) ∩ (1/4, 1/2] = S_1(𝕋^4) ∩ (1/4, 1/2]`)**:
  - **[computation] Exhaustive `8`-Torsion & `5`-Form Verification**:
    1. Across all `278,256` `5`-tuples of nonzero `±`-classes in `(ℤ/8ℤ)^2 \ (4ℤ/8ℤ)^2` spanning `(ℤ/2ℤ)^2`, `0` tuples avoid having an `8`-torsion point `(x/8, y/8)` with all `5` distances `≥ 1/4` (reducible via `GL_2(ℤ/8ℤ)` normalization `r₅ = (2, 0), r₁ = (0, 1), r₂ = (1, b₂)` to `7,200` triples over `11` points); hence every proper `2`-dimensional subtorus `U ⊆ 𝕋^5` with `ML(U) < 1/4` has a row divisible by `4` in its saturated generator matrix.
    2. Across `60,773` collision-pair `2`D subtori (from colliding four-runner tuples below `1/4`), `200,000` random saturated `5 × 2` matrices, and `467,544` rational `5`-form tuples `(Y, X, α(Y - X), β(Y + X), γ X + δ Y)`, `0` exceptions exist to `U` being a signed coordinate permutation of `U_{a, b} = {(X, Y, X + Y, X + 2Y, 4(a X + b Y))}` (`(a, b) ∈ ℤ^2 \ {(0, 0)}`).
  - **[argument] Exact Closed-Form Loneliness Formula for `U_{a, b}` and `4`-Step Reduction**:
    1. *Exact formula for `U_{a, b}`*: Define `s(a, b) = max(|3a - 2b|, |3a - b|, |a + b|, |2b - a|) ≥ 2` (evaluating `|4(a X + b Y)|` at the four isolated `4`-torsion maximizers `(3/4, 1/2), (3/4, 3/4), (1/4, 1/4), (3/4, 1/2)` of `B = {(X, Y, X + Y, X + 2Y)}`). Along whichever corner `(p, q) ∈ {±(3, -2), ±(3, -1), ±(1, 1), ±(-1, 2)}` attains `p a + q b = s`, the circle `t ↦ t(p, q)` inside `U_{a, b}` has absolute speeds `{1, 2, 3, 4s}` and achieves `s / (4s + 1)` at `t = s / (4s + 1)`. Conversely, for `δ = s / (4s + 1)` (`1 - 4δ = 1 / (4s + 1)`), any `(X, Y) ∈ [0, 1)^2` with `min(‖X‖, ‖Y‖, ‖X + Y‖, ‖X + 2Y‖) > δ` lies in one of `8` open corner triangles around `(p/4, q/4) mod 1` on which `|4(a X + b Y) - (p a + q b)| < s(1 - 4δ) = δ`, proving `ML(U_{a, b}) = s / (4s + 1) = ML(1, 2, 3, 4s) ∈ S̃_1(𝕋^4)` (`D(U_{a, b}) = 1/4 + 1/(8s + 2) ∈ S_1(𝕋^4)`).
    2. *`4`-step structural reduction*: (i) By `5 < 6` pigeonhole on the `6` order-`4` pairs in `(ℤ/4ℤ)^2`, any saturated `5 × 2` generator matrix `L` with `ML < 1/4` has an even row `j₀` (and by `GL_2(ℤ/8ℤ)` `8`-torsion reduction, a `0 mod 4` row `r₅ = 4 w`, forcing the remaining `4 × 2` matrix `L₄` to be saturated in `ℤ^4` by odd-prime `p`-coset sweeps). (ii) Factoring `x ↦ x_{j₀} mod 2` through the surjective character matrix `C ∈ ℤ^{3 × 5}` maps the other `4` nonzero mod-`2` columns into a rank-`2` `𝔽_2`-plane (`3` nonzero vectors), forcing `c_{j₁} ≡ c_{j₂} (mod 2)`. (iii) `dichotomy_along_basis` along `u_± = (c_{j₁} ± c_{j₂})/2` forces every `(X, Y) ∈ ℝ^2` to give `(Y, X, α(Y - X), β(Y + X), γ X + δ Y) ∈ U`. (iv) Intervals of `W = Y + X` of length `1 - 2 u₀` at fixed `u₀ = Y - X` together with two-half-duty-cycle interval intersection eliminate all `(α, β, γ, δ)` not reducing to `U_{a, b}`.

## Ruled-Out Paths & Prior-Art Checks
- **[argument] Perarnau–Serra Open Problem 10 (PR #700 Closed)**: Closed due to quantifier mismatch (`n` fixed, `N → ∞` vs. growing `|V|`); abandoned.
- **[argument] & [computation] BNV Conjecture 8 / Perarnau–Serra Conjecture 12**: Deferred because remaining tight `(n+1)`-divisible case reduces to full tight-instance classification.

## Concrete Next Steps
1. Formalize the `n = 5` classification below `1/4` (`ML(U_{a, b}) = s(a, b) / (4 s(a, b) + 1) = ML(T_{(1, 2, 3, 4 s(a, b))})` and reduction of every proper no-free-coordinate `2`-dimensional subtorus `U ⊆ 𝕋^5` with `ML(U) < 1/4` to `U_{a, b}`) in `TruthMines/LonelyRunnerCodimensionThree/`, proving full `n ≥ 4` top-band codimension-`3` stabilization `∀ n ≥ 4, S_{n - 3}(𝕋^n) ∩ (1/4, 1/2] = S_1(𝕋^4) ∩ (1/4, 1/2]` (Giri–Kravitz Problem 1.6 / Trakulthongchai Conjecture 1.1 on `(1/4, 1/2]`, without external `g5enum2` / `higher_tori.py` computations).
2. In the same PR, apply the two minor `README.md` prose cleanups noted in PR #731's approval review (`(X, Y) = (2/9, 5/9)` witness for `U₅` and `nonzero modulo 4` description of `R u`, plus removing hardcoded line counts).

---
# CLAIM
worker=gemini-f84a
claimed_at=2026-12-17T03:43:33Z
expires_at=2026-12-17T05:43:33Z
last_worker=gemini-f84a
consecutive_turns=17

### Turn 16 Backup Checkpoint (`fork/lonely-runner-codim3-full-top-band`)
- **[Lean] `CodimensionThreeCollapse.lean` (compiled cleanly, `0` errors)**: Exposed `exists_single_int_hit`, `exists_pair_int_hit`, `exists_diag_int_hit`, `exists_basis_along_vector`, `charSubtorus_basisRepr_eq`, and `dichotomy_along_basis` across `TruthMines.LonelyRunnerCodimensionThree`.
- **[Lean] `OneShiftedThreeRunners.lean` (1,784 lines written & committed on `fork/lonely-runner-codim3-full-top-band`)**:
  - Formalizes `fourRunnerOneTwoThreeFourMul`, `b2ExtSubtorus a b`, `b2ExtIndex a b = max(|3a-2b|, |3a-b|, |a+b|, |2b-a|) ≥ 2`, `subtorusMaxLoneliness_b2ExtSubtorus` (`ML(U_{a,b}) = s/(4s+1) ∈ 1/2 - S_1(𝕋^4)`), `exists_mem_Icc_distInt_ge_quarter_of_half_le`, `inhomogeneous_two_runner_quarter`, `two_intervals_cover_mod_one`, `one_shifted_three_runner_quarter`, and `one_shifted_three_runner_rat`.
  - First `lake build` localized 10 small tactic fixes (lines 201/204/207 & 526/531/536 `change` after `fin_cases`; line 294 `push_cast; linarith` in `hnot_int`; lines 952/971 `clamped_d_bounds` `2*δ ≥ v₁ - v₀ + 2` vs `2*δ = v₁ - v₀ + 1` (`v₀=2, q₂≤3`); lines 1104/1110/1222 `dsimp [inv, y, u]` + split `one_shifted_coprime_lt` into 3 sublemmas to avoid 200k-heartbeat `whnf`; line 1651 `abs_of_nonneg (by positivity : (0 : ℚ) ≤ q.den)`).
- **[Next Immediate Step on Turn 17]**:
  1. Apply the 10 localized tactic fixes to `OneShiftedThreeRunners.lean` and run `lake build TruthMines.LonelyRunnerCodimensionThree.OneShiftedThreeRunners` to `0` errors.
  2. Write & compile `FiveTorusStabilization.lean` (`fiveForm_loneliness_ge_quarter_or_b2Ext`, `five_no_free_coord_below_quarter_eq_b2Ext`, `five_subtorus_spectrum_above_quarter_eq_four`, `codim_three_spectrum_stabilizes_above_quarter_from_four`), update `Questions.lean` & `README.md`, pass all Ready PR gates, and open Ready PR.

