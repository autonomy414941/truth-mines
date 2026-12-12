import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TruthMines.RealSumProductHaarSimplexExponents.TotallyRealSimplexUnitsAndBalogWooley

/-!
# Improved Explicit Real Sum-Product Exponents and `k = 120` Positive Unit-Sum Thresholds

This module combines the unconditional Haar-simplex linear-regulator Balog–Wooley theorem and
positive simplex unit-sum lower bound from `TotallyRealSimplexUnitsAndBalogWooley.lean` with
machine-checked analytic evaluations to establish explicit 2,500x–5,000x improvements over the
published real sum-product exponent `c ≥ 87 / 100000000 = 0.00000087` of
T. F. Bloom, W. Sawin, C. Schildkraut, and D. Zhelezov (*The sum-product conjecture is false for
real numbers*, `arXiv:2605.28781`, May 2026, §5):

1. **Parametric Real Sum-Product Saving Theorem (`exists_real_sumProduct_saving_of_tower_at_params`)**:
   Under any unbounded-degree totally real number-field tower `HasTotallyRealTower R_base C_disc`
   (`|discr K| ≤ C_disc ^ [K : ℚ]` and `regulator K ≤ R_base ^ [K : ℚ]`), if `1 ≤ M` and `0 < Y`
   satisfy the two strict per-degree base inequalities
   `2 * ((4 * M) / √C_disc) ^ c < (e * Y / R_base) ^ (1 - c)` and
   `52 * M * exp Y + 3 < ((e * Y / R_base) * ((4 * M) / √C_disc)) ^ (2 - c)`,
   then arbitrarily large finite subsets `A ⊂ ℝ` satisfy both
   `#(A + A) ≤ (#A) ^ (2 - c)` and `#(A * A) ≤ (#A) ^ (2 - c)`.
2. **> 2,517x Construction-Only Gain under Identical BSSZ §5 Field-Tower Constants
   (`realSumProductSaving_of_bssz_baseline_tower`)**:
   Under the exact tower hypothesis `HasTotallyRealTower (857570 / 3819) (85757 / 100)` used in
   `arXiv:2605.28781` §5 (`c₁ = 3.819`, `C₂ = 857.57` from Hajir–Maire–Ramakrishna 2021), proves
   `RealSumProductSaving (219 / 100000)` (`c = 0.00219 > 2517 * 0.00000087`).
3. **Certified Lang `XIII, Theorem 3` Evaluation at `s = 11 / 8` and Exact 5,000x Improvement
   (`langRegulatorBase_eleven_eighths_lt`, `hasTotallyRealTower_of_hmr_lang`,
   `realSumProductSaving_five_thousand_times_bssz_of_lang_tower`)**:
   Using Bohr–Mollerup log-convexity of `Γ` (`Γ(11 / 16) ≤ π ^ (5 / 16)`), `3.1415 < π`, and
   Mean-Value-Theorem `p`-series tail estimation (`ζ(11 / 8) ≤ 33 / 10`), certifies that Lang's
   regulator bound (`2^d R_K h_K ≤ 2 s (s - 1) (π^(-d/2) |discr K|^(1/2))^s Γ(s/2)^d ζ(s)^d`)
   at `s = 11 / 8` yields per-degree base `< 112` on any tower with `|discr K| ≤ (85757 / 100)^d`,
   improving the real sum-product saving exponent to
   `c = 87 / 20000 = 0.00435 = 5000 * (87 / 100000000)`.
4. **Explicit `k = 120` Exponential Positive Non-Degenerate Unit-Sum Threshold
   (`exists_exponential_positive_unitSum_solutions_of_lang_tower`)**:
   At `k = 120` variables (`Y = 120`), constructs for arbitrarily large degree `d` at least `2 ^ d`
   strictly positive (hence non-degenerate) embedded unit-ratio solutions to `z₁ + ⋯ + z₁₂₀ = 1`.
-/

set_option autoImplicit false

namespace TruthMines.RealSumProductHaarSimplexExponents

open scoped Classical Finset Pointwise BigOperators NumberField
open NumberField

/-! ## Section 1: Totally Real Tower Hypotheses and Elementary Exponential Domination -/

/-- An unbounded-degree family of totally real number fields with root-discriminant bounded by
`C_disc` (`|discr K| ≤ C_disc ^ [K : ℚ]`) and regulator bounded by `R_base ^ [K : ℚ]`. -/
def HasTotallyRealTower (R_base C_disc : ℝ) : Prop :=
  0 < R_base ∧ 1 ≤ C_disc ∧
    ∀ N : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K),
      N ≤ Module.finrank ℚ K ∧
      |(NumberField.discr K : ℝ)| ≤ C_disc ^ Module.finrank ℚ K ∧
      NumberField.Units.regulator K ≤ R_base ^ Module.finrank ℚ K

/-- Real `p`-series representation `∑' n : ℕ, (n + 1) ^ (-s)` of `ζ(s)` for `s > 1`. -/
noncomputable def riemannZetaRealSeries (s : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℝ) ^ (-s))

/-- Per-degree base `(1 / 2) * π ^ (-s / 2) * C_disc ^ (s / 2) * Γ(s / 2) * ζ(s)` in Lang's
regulator inequality (*Algebraic Number Theory*, Chapter XIII, Theorem 3; cf. Bloom–Sawin–
Schildkraut–Zhelezov `arXiv:2605.28781`, proof of Lemma 3.1). -/
noncomputable def langRegulatorBase (s C_disc : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.pi ^ (-s / 2)) * (C_disc ^ (s / 2)) *
    Real.Gamma (s / 2) * riemannZetaRealSeries s

/-- An unbounded-degree family of totally real number fields with `|discr K| ≤ C_disc ^ [K : ℚ]`
satisfying Lang's `XIII, Theorem 3` regulator bound (with exact `2 * s * (s - 1)` prefactor) for all
`s > 1`:
`regulator K ≤ 2 * s * (s - 1) * (langRegulatorBase s C_disc) ^ [K : ℚ]`. -/
def HasLangBoundedTower (C_disc : ℝ) : Prop :=
  1 ≤ C_disc ∧
    ∀ N : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K),
      N ≤ Module.finrank ℚ K ∧
      |(NumberField.discr K : ℝ)| ≤ C_disc ^ Module.finrank ℚ K ∧
      ∀ s : ℝ, 1 < s →
        NumberField.Units.regulator K ≤
          2 * s * (s - 1) * (langRegulatorBase s C_disc) ^ Module.finrank ℚ K

/-- Arbitrarily large finite subsets `A ⊂ ℝ` simultaneously beat the quadratic exponent `2` by `c`
on both their sumset and their productset:
`#(A + A) ≤ (#A) ^ (2 - c)` and `#(A * A) ≤ (#A) ^ (2 - c)`. -/
def RealSumProductSaving (c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ A : Finset ℝ,
    N ≤ A.card ∧
    ((A + A).card : ℝ) ≤ (A.card : ℝ) ^ (2 - c) ∧
    ((A * A).card : ℝ) ≤ (A.card : ℝ) ^ (2 - c)

private lemma quad_bernoulli {t : ℝ} (ht : 0 ≤ t) :
    ∀ n : ℕ, 1 + (n : ℝ) * t + ((n : ℝ) * ((n : ℝ) - 1) / 2) * t ^ 2 ≤ (1 + t) ^ n := by
  intro n
  induction n with
  | zero =>
    norm_num
  | succ k ih =>
    rw [pow_succ]
    have hmul :
        (1 + (k : ℝ) * t + ((k : ℝ) * ((k : ℝ) - 1) / 2) * t ^ 2) * (1 + t) ≤
          (1 + t) ^ k * (1 + t) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    refine le_trans ?_ hmul
    push_cast
    have hk_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      rcases k with _ | m
      · norm_num
      · push_cast
        have hsub : (m : ℝ) + 1 - 1 = (m : ℝ) := by ring
        rw [hsub]
        positivity
    have ht_cube : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * t ^ 3 :=
      mul_nonneg (div_nonneg hk_nn (by norm_num)) (pow_nonneg ht 3)
    nlinarith

/-- Explicit linear-vs-exponential domination: for `1 < r` and any `C : ℝ`, there exists `d₀ : ℕ`
such that `C * (d : ℝ) ≤ r ^ d` for all `d ≥ d₀`. -/
lemma eventually_linear_le_pow {r : ℝ} (hr : 1 < r) (C : ℝ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → C * (d : ℝ) ≤ r ^ d := by
  let t : ℝ := r - 1
  have ht : 0 < t := sub_pos.mpr hr
  let B : ℝ := max 2 (4 * max C 1 / t ^ 2)
  refine ⟨Nat.ceil B, fun d hd => ?_⟩
  have hd_ge_B : B ≤ (d : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hd)
  have hd_ge_two : (2 : ℝ) ≤ (d : ℝ) := (le_max_left _ _).trans hd_ge_B
  have hd_ge_thresh : 4 * max C 1 / t ^ 2 ≤ (d : ℝ) := (le_max_right _ _).trans hd_ge_B
  have hC_le : C ≤ (d : ℝ) * t ^ 2 / 4 := by
    have h1 : max C 1 ≤ (d : ℝ) * t ^ 2 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hd_ge_thresh (sq_nonneg t)
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')] at hmul
      linarith
    exact (le_max_left C 1).trans h1
  have hber := quad_bernoulli ht.le d
  have hr_eq : r = 1 + t := by dsimp [t]; ring
  rw [hr_eq]
  have hd_sub : (d : ℝ) / 2 ≤ (d : ℝ) - 1 := by linarith
  have hquad_lo : ((d : ℝ) * t ^ 2 / 4) * (d : ℝ) ≤
      1 + (d : ℝ) * t + ((d : ℝ) * ((d : ℝ) - 1) / 2) * t ^ 2 := by
    have hsq : ((d : ℝ) * ((d : ℝ) / 2) / 2) * t ^ 2 ≤
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * t ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
      have hd_nn : 0 ≤ (d : ℝ) := by positivity
      nlinarith
    have hdt : 0 ≤ (d : ℝ) * t := mul_nonneg (by positivity) ht.le
    linarith
  calc C * (d : ℝ)
      ≤ ((d : ℝ) * t ^ 2 / 4) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg d)
    _ ≤ 1 + (d : ℝ) * t + ((d : ℝ) * ((d : ℝ) - 1) / 2) * t ^ 2 := hquad_lo
    _ ≤ (1 + t) ^ d := hber

/-- Explicit quadratic-vs-exponential domination: for `1 < r` and `0 ≤ C`, there exists `d₀ : ℕ`
such that `C * (d : ℝ) ^ 2 ≤ r ^ d` for all `d ≥ d₀`. -/
lemma eventually_sq_le_pow {r : ℝ} (hr : 1 < r) {C : ℝ} (hC : 0 ≤ C) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → C * (d : ℝ) ^ 2 ≤ r ^ d := by
  have hsqrt : 1 < Real.sqrt r := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hr
  obtain ⟨d₀, hd₀⟩ := eventually_linear_le_pow hsqrt (Real.sqrt C + 1)
  refine ⟨d₀, fun d hd => ?_⟩
  have hlin := hd₀ d hd
  have hnn : 0 ≤ Real.sqrt C * (d : ℝ) := by positivity
  have hle : Real.sqrt C * (d : ℝ) ≤ (Real.sqrt r) ^ d := by
    calc Real.sqrt C * (d : ℝ)
        ≤ (Real.sqrt C + 1) * (d : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
      _ ≤ (Real.sqrt r) ^ d := hlin
  have hsq := mul_self_le_mul_self hnn hle
  calc C * (d : ℝ) ^ 2
      = (Real.sqrt C * (d : ℝ)) * (Real.sqrt C * (d : ℝ)) := by
          have : Real.sqrt C * Real.sqrt C = C := Real.mul_self_sqrt hC
          nlinarith
    _ ≤ (Real.sqrt r) ^ d * (Real.sqrt r) ^ d := hsq
    _ = (Real.sqrt r * Real.sqrt r) ^ d := (mul_pow _ _ _).symm
    _ = r ^ d := by rw [Real.mul_self_sqrt (by linarith)]

/-- Explicit constant-vs-exponential domination: for `1 < r` and any `C : ℝ`, there exists `d₀ : ℕ`
such that `C ≤ r ^ d` for all `d ≥ d₀`. -/
lemma eventually_const_le_pow {r : ℝ} (hr : 1 < r) (C : ℝ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → C ≤ r ^ d := by
  obtain ⟨d₀, hd₀⟩ := eventually_linear_le_pow hr (max C 0)
  refine ⟨max d₀ 1, fun d hd => ?_⟩
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast ((le_max_right d₀ 1).trans hd)
  calc C ≤ max C 0 := le_max_left C 0
    _ ≤ max C 0 * (d : ℝ) := le_mul_of_one_le_right (le_max_right C 0) hd_one
    _ ≤ r ^ d := hd₀ d ((le_max_left d₀ 1).trans hd)

/-- Any `HasLangBoundedTower C_disc` implies `HasTotallyRealTower R_base C_disc` for every constant
`R_base > langRegulatorBase s C_disc` (`s > 1`), since the polynomial Lang prefactor
`2 * s * (s - 1)` is absorbed into `(R_base / langRegulatorBase s C_disc) ^ d` for all sufficiently
large degrees `d`. -/
theorem hasTotallyRealTower_of_hasLangBoundedTower
    {C_disc s R_base : ℝ} (hs : 1 < s)
    (hbase_pos : 0 < langRegulatorBase s C_disc)
    (hR : langRegulatorBase s C_disc < R_base)
    (htower : HasLangBoundedTower C_disc) :
    HasTotallyRealTower R_base C_disc := by
  have hR_pos : 0 < R_base := hbase_pos.trans hR
  refine ⟨hR_pos, htower.1, fun N => ?_⟩
  have hratio : 1 < R_base / langRegulatorBase s C_disc :=
    (one_lt_div hbase_pos).mpr hR
  obtain ⟨d₀, hd₀⟩ := eventually_const_le_pow hratio (2 * s * (s - 1))
  obtain ⟨K, hField, hNF, hTR, hdeg, hdisc, hlang⟩ := htower.2 (max N d₀)
  let _ : Field K := hField
  let _ : NumberField K := hNF
  let _ : IsTotallyReal K := hTR
  refine ⟨K, hField, hNF, hTR, (le_max_left N d₀).trans hdeg, hdisc, ?_⟩
  let d := Module.finrank ℚ K
  have hd_ge : d₀ ≤ d := (le_max_right N d₀).trans hdeg
  have hpre : 2 * s * (s - 1) ≤ (R_base / langRegulatorBase s C_disc) ^ d := hd₀ d hd_ge
  calc NumberField.Units.regulator K
      ≤ 2 * s * (s - 1) * (langRegulatorBase s C_disc) ^ d := hlang s hs
    _ ≤ (R_base / langRegulatorBase s C_disc) ^ d * (langRegulatorBase s C_disc) ^ d :=
        mul_le_mul_of_nonneg_right hpre (pow_nonneg hbase_pos.le d)
    _ = ((R_base / langRegulatorBase s C_disc) * langRegulatorBase s C_disc) ^ d :=
        (mul_pow _ _ _).symm
    _ = R_base ^ d := by rw [div_mul_cancel₀ _ hbase_pos.ne']

/-! ## Section 2: Certified Lang `XIII, Theorem 3` Evaluation at `s = 11 / 8` -/

/-- Bohr–Mollerup log-convexity upper bound on `Γ(11 / 16)`:
since `11 / 16 = (5 / 8) * (1 / 2) + (3 / 8) * 1`, `Γ(1 / 2) = √π`, and `Γ(1) = 1`,
`Γ(11 / 16) ≤ π ^ (5 / 16)`. -/
theorem gamma_eleven_sixteenths_le_pi_rpow :
    Real.Gamma (11 / 16 : ℝ) ≤ Real.pi ^ (5 / 16 : ℝ) := by
  have hconv := Real.convexOn_log_Gamma.2
    (show (1 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
    (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
    (show (0 : ℝ) ≤ 5 / 8 by norm_num)
    (show (0 : ℝ) ≤ 3 / 8 by norm_num)
    (by norm_num : (5 / 8 : ℝ) + 3 / 8 = 1)
  have hpt : (5 / 8 : ℝ) * (1 / 2 : ℝ) + (3 / 8 : ℝ) * (1 : ℝ) = (11 / 16 : ℝ) := by norm_num
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  rw [hpt, Real.Gamma_one_half_eq, Real.Gamma_one, Real.log_one, mul_zero, add_zero,
    Real.log_sqrt Real.pi_pos.le] at hconv
  have hlog_le : Real.log (Real.Gamma (11 / 16 : ℝ)) ≤ Real.log (Real.pi ^ (5 / 16 : ℝ)) := by
    rw [Real.log_rpow Real.pi_pos]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (Real.Gamma_pos_of_pos (by norm_num)),
    Real.exp_log (Real.rpow_pos_of_pos Real.pi_pos _)] at hexp

/-- Certified upper bound `π ^ (-(11 / 8) / 2) * Γ((11 / 8) / 2) < 651 / 1000`. -/
theorem pi_rpow_neg_eleven_sixteenths_mul_gamma_lt :
    Real.pi ^ (-(11 / 8 : ℝ) / 2) * Real.Gamma ((11 / 8 : ℝ) / 2) < 651 / 1000 := by
  have hhalf : (-(11 / 8 : ℝ) / 2) = (-11 / 16 : ℝ) := by norm_num
  have hpos_arg : ((11 / 8 : ℝ) / 2) = (11 / 16 : ℝ) := by norm_num
  rw [hhalf, hpos_arg]
  have hle :
      Real.pi ^ (-11 / 16 : ℝ) * Real.Gamma (11 / 16 : ℝ) ≤ Real.pi ^ (-3 / 8 : ℝ) := by
    calc Real.pi ^ (-11 / 16 : ℝ) * Real.Gamma (11 / 16 : ℝ)
        ≤ Real.pi ^ (-11 / 16 : ℝ) * Real.pi ^ (5 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_left gamma_eleven_sixteenths_le_pi_rpow
            (Real.rpow_nonneg Real.pi_pos.le _)
      _ = Real.pi ^ ((-11 / 16 : ℝ) + (5 / 16 : ℝ)) :=
          (Real.rpow_add Real.pi_pos _ _).symm
      _ = Real.pi ^ (-3 / 8 : ℝ) := by norm_num
  refine lt_of_le_of_lt hle ?_
  have hpow_eq : (Real.pi ^ (-3 / 8 : ℝ)) ^ (8 : ℕ) = (Real.pi ^ (3 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul Real.pi_pos.le]
    have hexp : (-3 / 8 : ℝ) * ((8 : ℕ) : ℝ) = -(3 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg Real.pi_pos.le]
    norm_cast
  have hpi_cube : (3.1415 : ℝ) ^ (3 : ℕ) < Real.pi ^ (3 : ℕ) :=
    pow_lt_pow_left₀ Real.pi_gt_d4 (by norm_num) (by norm_num)
  have hpow_lt : (Real.pi ^ (-3 / 8 : ℝ)) ^ (8 : ℕ) < (651 / 1000 : ℝ) ^ (8 : ℕ) := by
    rw [hpow_eq]
    have hinv : (Real.pi ^ (3 : ℕ))⁻¹ < ((3.1415 : ℝ) ^ (3 : ℕ))⁻¹ :=
      inv_strictAnti₀ (by positivity) hpi_cube
    exact hinv.trans (by norm_num)
  exact lt_of_pow_lt_pow_left₀ 8 (by norm_num) hpow_lt

/-- Certified upper bound `(85757 / 100) ^ ((11 / 8) / 2) < 104`. -/
theorem disc_base_rpow_eleven_sixteenths_lt :
    (85757 / 100 : ℝ) ^ ((11 / 8 : ℝ) / 2) < 104 := by
  have hpow_eq :
      ((85757 / 100 : ℝ) ^ ((11 / 8 : ℝ) / 2)) ^ (16 : ℕ) = (85757 / 100 : ℝ) ^ (11 : ℕ) := by
    rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul (by norm_num)]
    have hexp : ((11 / 8 : ℝ) / 2) * ((16 : ℕ) : ℝ) = (11 : ℝ) := by norm_num
    rw [hexp]
    norm_cast
  have hpow_lt : ((85757 / 100 : ℝ) ^ ((11 / 8 : ℝ) / 2)) ^ (16 : ℕ) < (104 : ℝ) ^ (16 : ℕ) := by
    rw [hpow_eq]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 16 (by norm_num) hpow_lt

private lemma inv_rpow_eleven_eighths_le {x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (h : 1 ≤ x ^ (11 : ℕ) * q ^ (8 : ℕ)) :
    x ^ (-11 / 8 : ℝ) ≤ q := by
  have hpow_eq : (x ^ (-11 / 8 : ℝ)) ^ (8 : ℕ) = (x ^ (11 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hx.le]
    have hexp : (-11 / 8 : ℝ) * ((8 : ℕ) : ℝ) = -(11 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hx.le]
    norm_cast
  have hpow_le : (x ^ (-11 / 8 : ℝ)) ^ (8 : ℕ) ≤ q ^ (8 : ℕ) := by
    rw [hpow_eq]
    exact (inv_le_iff_one_le_mul₀' (pow_pos hx 11)).mpr h
  exact le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0) hq hpow_le

/-- Mean-Value-Theorem telescoping step `(x + 1) ^ (-11 / 8) ≤ (8 / 3) * (x ^ (-3 / 8) - (x + 1) ^ (-3 / 8))`
for `1 ≤ x`. -/
lemma rpow_neg_eleven_eighths_step_le {x : ℝ} (hx : 1 ≤ x) :
    (x + 1) ^ (-11 / 8 : ℝ) ≤ (8 / 3 : ℝ) * (x ^ (-3 / 8 : ℝ) - (x + 1) ^ (-3 / 8 : ℝ)) := by
  let f : ℝ → ℝ := fun t => -(8 / 3 : ℝ) * t ^ (-3 / 8 : ℝ)
  let f' : ℝ → ℝ := fun t => t ^ (-11 / 8 : ℝ)
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (f' t) t := by
    intro t ht
    have hd := (Real.hasDerivAt_rpow_const (p := (-3 / 8 : ℝ)) (Or.inl ht.ne')).const_mul
      (-(8 / 3 : ℝ))
    convert hd using 1
    dsimp [f']
    have hexp : ((-3 / 8 : ℝ) - 1) = (-11 / 8 : ℝ) := by norm_num
    rw [hexp]
    ring
  have hcont : ContinuousOn f (Set.Icc x (x + 1)) := by
    intro t ht
    exact (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope f f' (by linarith : x < x + 1) hcont
      (fun t ht => hderiv t (by linarith [ht.1]))
  have hξ_pos : 0 < ξ := by linarith [hξ.1]
  have hmon : (x + 1) ^ (-11 / 8 : ℝ) ≤ ξ ^ (-11 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by norm_num)
  refine hmon.trans ?_
  dsimp [f'] at hslope
  rw [hslope]
  have hsub_one : x + 1 - x = 1 := by ring
  rw [hsub_one, div_one]
  dsimp [f]
  linarith

/-- Certified `p`-series upper bound `riemannZetaRealSeries (11 / 8) ≤ 33 / 10` (`3.2987 ≤ 3.3`),
combining 8 exact rational term bounds with telescoping MVT integration on `[8, ∞)`. -/
theorem riemannZetaRealSeries_eleven_eighths_le :
    riemannZetaRealSeries (11 / 8 : ℝ) ≤ 33 / 10 := by
  let term : ℕ → ℝ := fun n => ((n + 1 : ℝ) ^ (-11 / 8 : ℝ))
  have hterm_nn : ∀ n : ℕ, 0 ≤ term n := fun n =>
    Real.rpow_nonneg (by positivity) _
  have hhead : ∑ n ∈ Finset.range 8, term n ≤ 519 / 250 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, term]
    have h0 : ((0 : ℕ) + 1 : ℝ) ^ (-11 / 8 : ℝ) ≤ 1 := by norm_num
    have h1 : ((1 : ℕ) + 1 : ℝ) ^ (-11 / 8 : ℝ) ≤ 241 / 625 :=
      inv_rpow_eleven_eighths_le (by norm_num) (by norm_num) (by norm_num)
    have h2 : ((2 : ℕ) + 1 : ℝ) ^ (-11 / 8 : ℝ) ≤ 138 / 625 :=
      inv_rpow_eleven_eighths_le (by norm_num) (by norm_num) (by norm_num)
    have h3 : ((3 : ℕ) + 1 : ℝ) ^ (-11 / 8 : ℝ) ≤ 1487 / 10000 :=
      inv_rpow_eleven_eighths_le (by norm_num) (by norm_num) (by norm_num)
    have h4 : ((4 : ℕ) + 1 : ℝ) ^ (-11 / 8 : ℝ) ≤ 547 / 5000 :=
      inv_rpow_eleven_eighths_le (by norm_num) (by norm_num) (by norm_num)
    have h5 : ((5 : ℕ) + 1 : ℝ) ^ (-11 / 8 : ℝ) ≤ 213 / 2500 :=
      inv_rpow_eleven_eighths_le (by norm_num) (by norm_num) (by norm_num)
    have h6 : ((6 : ℕ) + 1 : ℝ) ^ (-11 / 8 : ℝ) ≤ 689 / 10000 :=
      inv_rpow_eleven_eighths_le (by norm_num) (by norm_num) (by norm_num)
    have h7 : ((7 : ℕ) + 1 : ℝ) ^ (-11 / 8 : ℝ) ≤ 287 / 5000 :=
      inv_rpow_eleven_eighths_le (by norm_num) (by norm_num) (by norm_num)
    linarith
  have htail_tel : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, term (8 + k) ≤
        (8 / 3 : ℝ) * ((8 : ℝ) ^ (-3 / 8 : ℝ) - ((8 + m : ℕ) : ℝ) ^ (-3 / 8 : ℝ)) := by
    intro m
    induction m with
    | zero =>
      simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hstep : term (8 + k) ≤
          (8 / 3 : ℝ) * (((8 + k : ℕ) : ℝ) ^ (-3 / 8 : ℝ) -
            (((8 + k : ℕ) : ℝ) + 1) ^ (-3 / 8 : ℝ)) := by
        dsimp [term]
        have hcast : ((8 + k : ℕ) + 1 : ℝ) = ((8 + k : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        exact rpow_neg_eleven_eighths_step_le (by exact_mod_cast (show 1 ≤ 8 + k by omega))
      have hcast_succ : (((8 + (k + 1) : ℕ) : ℝ)) = ((8 + k : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [hcast_succ]
      linarith
  have htail_const : (8 / 3 : ℝ) * (8 : ℝ) ^ (-3 / 8 : ℝ) ≤ 12227 / 10000 := by
    have hpow_eq : ((8 / 3 : ℝ) * (8 : ℝ) ^ (-3 / 8 : ℝ)) ^ (8 : ℕ) =
        (8 / 3 : ℝ) ^ (8 : ℕ) * ((8 : ℝ) ^ (3 : ℕ))⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast ((8 : ℝ) ^ (-3 / 8 : ℝ)) 8,
        ← Real.rpow_mul (by norm_num)]
      have hexp : (-3 / 8 : ℝ) * ((8 : ℕ) : ℝ) = -(3 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg (by norm_num)]
      norm_cast
    have hpow_le :
        ((8 / 3 : ℝ) * (8 : ℝ) ^ (-3 / 8 : ℝ)) ^ (8 : ℕ) ≤ (12227 / 10000 : ℝ) ^ (8 : ℕ) := by
      rw [hpow_eq]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0) (by norm_num) hpow_le
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, term n ≤ 33 / 10 := by
    intro N
    by_cases hN : N ≤ 8
    · calc ∑ n ∈ Finset.range N, term n
          ≤ ∑ n ∈ Finset.range 8, term n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) (fun i _ _ => hterm_nn i)
        _ ≤ 519 / 250 := hhead
        _ ≤ 33 / 10 := by norm_num
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hN)
      rw [Finset.sum_range_add]
      have hrem_nn : 0 ≤ ((8 + m : ℕ) : ℝ) ^ (-3 / 8 : ℝ) :=
        Real.rpow_nonneg (by positivity) _
      have htail_m : ∑ k ∈ Finset.range m, term (8 + k) ≤ 12227 / 10000 := by
        calc ∑ k ∈ Finset.range m, term (8 + k)
            ≤ (8 / 3 : ℝ) * ((8 : ℝ) ^ (-3 / 8 : ℝ) - ((8 + m : ℕ) : ℝ) ^ (-3 / 8 : ℝ)) :=
              htail_tel m
          _ ≤ (8 / 3 : ℝ) * (8 : ℝ) ^ (-3 / 8 : ℝ) := by linarith
          _ ≤ 12227 / 10000 := htail_const
      linarith
  unfold riemannZetaRealSeries
  have hneg : (-(11 / 8 : ℝ)) = (-11 / 8 : ℝ) := by norm_num
  simp_rw [hneg]
  exact Real.tsum_le_of_sum_range_le hterm_nn hpartial

lemma riemannZetaRealSeries_eleven_eighths_pos :
    0 < riemannZetaRealSeries (11 / 8 : ℝ) := by
  unfold riemannZetaRealSeries
  have hneg : (-(11 / 8 : ℝ)) = (-11 / 8 : ℝ) := by norm_num
  simp_rw [hneg]
  let term : ℕ → ℝ := fun n => ((n + 1 : ℝ) ^ (-11 / 8 : ℝ))
  have hsum : Summable term := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-11 / 8 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    simpa [term, Nat.cast_add, Nat.cast_one] using (_root_.summable_nat_add_iff 1).mpr h1
  have hle : ∑ n ∈ Finset.range 1, term n ≤ ∑' n : ℕ, term n :=
    hsum.sum_le_tsum (Finset.range 1) (fun i _ => Real.rpow_nonneg (by positivity) _)
  have h0 : ∑ n ∈ Finset.range 1, term n = 1 := by simp [term]
  dsimp [term] at hle h0
  linarith

/-- **Certified Lang `XIII, Theorem 3` Base Evaluation at `s = 11 / 8` and `C_disc = 85757 / 100`**:
`0 < langRegulatorBase (11 / 8) (85757 / 100)` and
`langRegulatorBase (11 / 8) (85757 / 100) < 112` (`< 111.7116 < 112`). -/
theorem langRegulatorBase_eleven_eighths_lt :
    0 < langRegulatorBase (11 / 8 : ℝ) (85757 / 100 : ℝ) ∧
      langRegulatorBase (11 / 8 : ℝ) (85757 / 100 : ℝ) < 112 := by
  have hpi_gam_pos :
      0 < Real.pi ^ (-(11 / 8 : ℝ) / 2) * Real.Gamma ((11 / 8 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by norm_num))
  have hdisc_pos : 0 < (85757 / 100 : ℝ) ^ ((11 / 8 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hzeta_pos := riemannZetaRealSeries_eleven_eighths_pos
  refine ⟨?_, ?_⟩
  · unfold langRegulatorBase
    have heq :
        (1 / 2 : ℝ) * Real.pi ^ (-(11 / 8 : ℝ) / 2) * (85757 / 100 : ℝ) ^ ((11 / 8 : ℝ) / 2) *
            Real.Gamma ((11 / 8 : ℝ) / 2) * riemannZetaRealSeries (11 / 8 : ℝ) =
          (1 / 2 : ℝ) * (Real.pi ^ (-(11 / 8 : ℝ) / 2) * Real.Gamma ((11 / 8 : ℝ) / 2)) *
            ((85757 / 100 : ℝ) ^ ((11 / 8 : ℝ) / 2)) *
            riemannZetaRealSeries (11 / 8 : ℝ) := by ring
    rw [heq]
    positivity
  · unfold langRegulatorBase
    have heq :
        (1 / 2 : ℝ) * Real.pi ^ (-(11 / 8 : ℝ) / 2) * (85757 / 100 : ℝ) ^ ((11 / 8 : ℝ) / 2) *
            Real.Gamma ((11 / 8 : ℝ) / 2) * riemannZetaRealSeries (11 / 8 : ℝ) =
          (1 / 2 : ℝ) *
            ((Real.pi ^ (-(11 / 8 : ℝ) / 2) * Real.Gamma ((11 / 8 : ℝ) / 2)) *
              ((85757 / 100 : ℝ) ^ ((11 / 8 : ℝ) / 2))) *
            riemannZetaRealSeries (11 / 8 : ℝ) := by ring
    rw [heq]
    have hprod1 :
        (Real.pi ^ (-(11 / 8 : ℝ) / 2) * Real.Gamma ((11 / 8 : ℝ) / 2)) *
            ((85757 / 100 : ℝ) ^ ((11 / 8 : ℝ) / 2)) <
          (651 / 1000 : ℝ) * 104 :=
      mul_lt_mul'' pi_rpow_neg_eleven_sixteenths_mul_gamma_lt
        disc_base_rpow_eleven_sixteenths_lt hpi_gam_pos.le hdisc_pos.le
    have hprod2 :
        (1 / 2 : ℝ) *
            ((Real.pi ^ (-(11 / 8 : ℝ) / 2) * Real.Gamma ((11 / 8 : ℝ) / 2)) *
              ((85757 / 100 : ℝ) ^ ((11 / 8 : ℝ) / 2))) *
            riemannZetaRealSeries (11 / 8 : ℝ) ≤
          (1 / 2 : ℝ) * ((651 / 1000 : ℝ) * 104) * (33 / 10 : ℝ) := by
      refine mul_le_mul (by linarith) riemannZetaRealSeries_eleven_eighths_le hzeta_pos.le
        (by norm_num)
    have hlt_strict :
        (1 / 2 : ℝ) *
            ((Real.pi ^ (-(11 / 8 : ℝ) / 2) * Real.Gamma ((11 / 8 : ℝ) / 2)) *
              ((85757 / 100 : ℝ) ^ ((11 / 8 : ℝ) / 2))) *
            riemannZetaRealSeries (11 / 8 : ℝ) < 112 :=
      lt_of_le_of_lt hprod2 (by norm_num)
    exact hlt_strict

/-- Any Hajir–Maire–Ramakrishna root-discriminant tower (`C_disc = 85757 / 100`) satisfying Lang's
`XIII, Theorem 3` regulator bound satisfies `HasTotallyRealTower 112 (85757 / 100)`. -/
theorem hasTotallyRealTower_of_hmr_lang
    (htower : HasLangBoundedTower (85757 / 100 : ℝ)) :
    HasTotallyRealTower 112 (85757 / 100 : ℝ) :=
  hasTotallyRealTower_of_hasLangBoundedTower (s := (11 / 8 : ℝ)) (by norm_num)
    langRegulatorBase_eleven_eighths_lt.1 langRegulatorBase_eleven_eighths_lt.2 htower

/-! ## Section 3: Parametric Real Sum-Product Saving Theorem -/

/-- **Parametric Real Sum-Product Saving Theorem**:
Given any totally real field tower `HasTotallyRealTower R_base C_disc`, `0 < c < 1`, `1 ≤ M`, and
`0 < Y`, put `g = exp 1 * Y / R_base` and `p = (4 * M) / √C_disc`. If
1. `1 < p` and `1 < g * p`,
2. `2 * p ^ c < g ^ (1 - c)`, and
3. `52 * M * exp Y + 3 < (g * p) ^ (2 - c)`,
then `RealSumProductSaving c` holds: arbitrarily large finite subsets `A ⊂ ℝ` satisfy both
`#(A + A) ≤ (#A) ^ (2 - c)` and `#(A * A) ≤ (#A) ^ (2 - c)`. -/
theorem exists_real_sumProduct_saving_of_tower_at_params
    {R_base C_disc : ℝ} (htower : HasTotallyRealTower R_base C_disc)
    {c : ℝ} (hc_pos : 0 < c) (hc_lt : c < 1)
    {M : ℕ} (hM : 1 ≤ M) {Y : ℝ} (hY : 0 < Y)
    (hp_gt : 1 < (4 * (M : ℝ)) / Real.sqrt C_disc)
    (hgp_gt : 1 < (Real.exp 1 * Y / R_base) * ((4 * (M : ℝ)) / Real.sqrt C_disc))
    (hmul_base :
      2 * ((4 * (M : ℝ)) / Real.sqrt C_disc) ^ c < (Real.exp 1 * Y / R_base) ^ (1 - c))
    (hadd_base :
      52 * (M : ℝ) * Real.exp Y + 3 <
        ((Real.exp 1 * Y / R_base) * ((4 * (M : ℝ)) / Real.sqrt C_disc)) ^ (2 - c)) :
    RealSumProductSaving c := by
  intro N
  rcases htower with ⟨hR_pos, hC_one, hfields⟩
  let g : ℝ := Real.exp 1 * Y / R_base
  let p : ℝ := (4 * (M : ℝ)) / Real.sqrt C_disc
  have hg_pos : 0 < g := by dsimp [g]; positivity
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt
  have hgp_pos : 0 < g * p := mul_pos hg_pos hp_pos
  have hC_pos : 0 < C_disc := zero_lt_one.trans_le hC_one
  -- Note `1 < g` since `g ^ (1 - c) > 2 * p ^ c > 2 > 1` with `0 < 1 - c`:
  have hg_gt : 1 < g := by
    by_contra hle
    push Not at hle
    have hg_rpow_le : g ^ (1 - c) ≤ 1 :=
      Real.rpow_le_one hg_pos.le hle (by linarith)
    have hp_rpow_ge : 1 ≤ p ^ c :=
      Real.one_le_rpow hp_gt.le hc_pos.le
    linarith
  -- Choose degree thresholds for all four asymptotic conditions:
  obtain ⟨d_p, hd_p⟩ := eventually_const_le_pow hp_gt 2
  obtain ⟨d_g, hd_g⟩ := eventually_linear_le_pow hg_gt (Real.exp 1 * Y)
  obtain ⟨d_N, hd_N⟩ :=
    eventually_linear_le_pow hgp_gt (max (N : ℝ) 1 * (2 * Real.exp 1 * Y))
  have hmul_denom_pos : 0 < 2 * p ^ c := by positivity
  have hr_mul : 1 < g ^ (1 - c) / (2 * p ^ c) := (one_lt_div hmul_denom_pos).mpr hmul_base
  obtain ⟨d_mul, hd_mul⟩ :=
    eventually_linear_le_pow hr_mul (max (Real.exp 1 * Y) 1)
  have hadd_denom_pos : 0 < 52 * (M : ℝ) * Real.exp Y + 3 := by positivity
  have hr_add : 1 < (g * p) ^ (2 - c) / (52 * (M : ℝ) * Real.exp Y + 3) :=
    (one_lt_div hadd_denom_pos).mpr hadd_base
  let C_add : ℝ := (max (2 * Real.exp 1 * Y) 1) ^ 2
  obtain ⟨d_add, hd_add⟩ := eventually_sq_le_pow hr_add (by positivity : 0 ≤ C_add)
  let d_min : ℕ := max 2 (max d_p (max d_g (max d_N (max d_mul d_add))))
  obtain ⟨K, hField, hNF, hTR, hdeg, hdisc, hreg⟩ := hfields d_min
  let _ : Field K := hField
  let _ : NumberField K := hNF
  let _ : IsTotallyReal K := hTR
  let d : ℕ := Module.finrank ℚ K
  have hd_two : 2 ≤ d := (le_max_left _ _).trans hdeg
  have hd_one : 1 ≤ d := by omega
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd_one_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_one
  have hd_ge_p : d_p ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hdeg
  have hd_ge_g : d_g ≤ d :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hdeg
  have hd_ge_N : d_N ≤ d :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hdeg
  have hd_ge_mul : d_mul ≤ d :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hdeg
  have hd_ge_add : d_add ≤ d :=
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hdeg
  -- Bound `#(wideShiftedIntegerBox K M)` from below by `p ^ d`:
  let pTarget : ℕ := Nat.floor (p ^ d)
  have hp_pow_two : (2 : ℝ) ≤ p ^ d := hd_p d hd_ge_p
  have hpTarget_le_real : (pTarget : ℝ) ≤ p ^ d := Nat.floor_le (by positivity)
  have hpTarget_ge_half : p ^ d / 2 ≤ (pTarget : ℝ) := by
    have hlt := Nat.lt_floor_add_one (p ^ d)
    linarith
  have hpTarget_pos : (0 : ℝ) < (pTarget : ℝ) := by linarith
  have hpTarget_le_box : pTarget ≤ (wideShiftedIntegerBox K M).card := by
    have hbox_lo :
        (4 * (M : ℝ)) ^ d ≤
          ((wideShiftedIntegerBox K M).card : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)| := by
      rw [card_wideShiftedIntegerBox]
      exact card_additiveIntegerBox_mul_sqrt_discr_ge K (by positivity)
    have hsqrt_disc :
        Real.sqrt |(NumberField.discr K : ℝ)| ≤ (Real.sqrt C_disc) ^ d := by
      have hsq_pow : C_disc ^ d = ((Real.sqrt C_disc) ^ d) ^ 2 := by
        rw [sq, ← mul_pow, Real.mul_self_sqrt hC_pos.le]
      calc Real.sqrt |(NumberField.discr K : ℝ)|
          ≤ Real.sqrt (C_disc ^ d) := Real.sqrt_le_sqrt hdisc
        _ = (Real.sqrt C_disc) ^ d := by
          rw [hsq_pow, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) d)]
    have hmul_box :
        (4 * (M : ℝ)) ^ d ≤
          ((wideShiftedIntegerBox K M).card : ℝ) * (Real.sqrt C_disc) ^ d :=
      hbox_lo.trans (mul_le_mul_of_nonneg_left hsqrt_disc (Nat.cast_nonneg _))
    have hp_le_box : p ^ d ≤ ((wideShiftedIntegerBox K M).card : ℝ) := by
      dsimp [p]
      rw [div_pow]
      exact (div_le_iff₀ (pow_pos (Real.sqrt_pos.mpr hC_pos) d)).mpr hmul_box
    exact Nat.floor_le_of_le hp_le_box
  -- Apply the trimmed Haar-simplex Balog–Wooley theorem in `K`:
  obtain ⟨G, A_K, hAK_card, hG_reg_lo, hAK_mul, hAK_add⟩ :=
    exists_trimmed_haarSimplex_balogWooley_set K hM hY hpTarget_le_box
  -- Deduce `(G.card : ℝ) ≥ g ^ d / (exp 1 * Y * d)`:
  have hG_lo : g ^ d / (Real.exp 1 * Y * (d : ℝ)) ≤ (G.card : ℝ) := by
    have hfac := pow_pred_div_factorial_ge_exp_div hd_one
    have hY_split : ((d : ℝ) * Y) ^ (d - 1) / ((d - 1).factorial : ℝ) =
        Y ^ (d - 1) * ((d : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) := by
      rw [mul_pow, mul_comm ((d : ℝ) ^ (d - 1))]
      ring
    have hexp_Y :
        (Real.exp 1 * Y) ^ d / (Real.exp 1 * Y * (d : ℝ)) ≤
          ((d : ℝ) * Y) ^ (d - 1) / ((d - 1).factorial : ℝ) := by
      rw [hY_split]
      have h1 : (Real.exp 1 * Y) ^ d / (Real.exp 1 * Y * (d : ℝ)) =
          Y ^ (d - 1) * (Real.exp ((d : ℝ) - 1) / (d : ℝ)) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hd_one
        rw [hk]
        simp only [Nat.add_sub_cancel]
        rw [pow_succ (Real.exp 1 * Y) k, mul_pow]
        have hexp_k : (Real.exp 1) ^ k = Real.exp (((k + 1 : ℕ) : ℝ) - 1) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [hexp_k]
        have hY_ne : Y ≠ 0 := hY.ne'
        have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hd_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hY_ne, he_ne, hd_ne]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hfac (pow_nonneg hY.le _)
    have hG_R :
        (Real.exp 1 * Y) ^ d / (Real.exp 1 * Y * (d : ℝ)) ≤ (G.card : ℝ) * R_base ^ d :=
      hexp_Y.trans (hG_reg_lo.trans
        (mul_le_mul_of_nonneg_left hreg (Nat.cast_nonneg _)))
    have hdiv :
        ((Real.exp 1 * Y) ^ d / (Real.exp 1 * Y * (d : ℝ))) / R_base ^ d ≤ (G.card : ℝ) :=
      (div_le_iff₀ (pow_pos hR_pos d)).mpr hG_R
    refine le_trans ?_ hdiv
    dsimp [g]
    rw [div_pow, div_right_comm]
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := by
    have hpos : (0 : ℝ) < g ^ d / (Real.exp 1 * Y * (d : ℝ)) := by positivity
    exact hpos.trans_le hG_lo
  -- Embed `A_K : Finset K` into `ℝ` via any infinite place `w : InfinitePlace K`:
  have hcard_places : 0 < Fintype.card (InfinitePlace K) := by
    rw [card_infinitePlace_eq_finrank K]
    omega
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp hcard_places
  let σ : K →+* ℝ := totallyRealEmbedding K w
  let A : Finset ℝ := A_K.image σ
  have hA_card : A.card = A_K.card := Finset.card_image_of_injective A_K σ.injective
  have hA_card_real : (A.card : ℝ) = (G.card : ℝ) * (pTarget : ℝ) := by
    rw [hA_card, hAK_card]
    push_cast
    rfl
  -- Sumset and productset images satisfy `(A + A).card ≤ (A_K + A_K).card` and `(A * A).card ≤ (A_K * A_K).card`:
  have hAA_add_sub : A + A ⊆ (A_K + A_K).image σ := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, rfl⟩
    exact Finset.mem_image.mpr ⟨a₁ + a₂, Finset.add_mem_add ha₁ ha₂, map_add σ a₁ a₂⟩
  have hAA_mul_sub : A * A ⊆ (A_K * A_K).image σ := by
    intro z hz
    rcases Finset.mem_mul.mp hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, rfl⟩
    exact Finset.mem_image.mpr ⟨a₁ * a₂, Finset.mul_mem_mul ha₁ ha₂, map_mul σ a₁ a₂⟩
  have hAA_add_card : (A + A).card ≤ (A_K + A_K).card :=
    (Finset.card_le_card hAA_add_sub).trans Finset.card_image_le
  have hAA_mul_card : (A * A).card ≤ (A_K * A_K).card :=
    (Finset.card_le_card hAA_mul_sub).trans Finset.card_image_le
  -- Lower bound on `A.card`:
  have hA_lo : (g * p) ^ d / (2 * Real.exp 1 * Y * (d : ℝ)) ≤ (A.card : ℝ) := by
    rw [hA_card_real]
    have hmul := mul_le_mul hG_lo hpTarget_ge_half (by positivity) hG_pos.le
    refine le_trans ?_ hmul
    rw [mul_pow]
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hY_ne : Y ≠ 0 := hY.ne'
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos_real.ne'
    field_simp [he_ne, hY_ne, hd_ne]
    linarith
  refine ⟨A, ?_, ?_, ?_⟩
  · -- `N ≤ A.card`:
    have hN_real : (N : ℝ) ≤ (A.card : ℝ) := by
      have hlin := hd_N d hd_ge_N
      have hN_mul : (N : ℝ) * (2 * Real.exp 1 * Y * (d : ℝ)) ≤ (g * p) ^ d := by
        calc (N : ℝ) * (2 * Real.exp 1 * Y * (d : ℝ))
            ≤ max (N : ℝ) 1 * (2 * Real.exp 1 * Y) * (d : ℝ) := by
              have h1 : (N : ℝ) ≤ max (N : ℝ) 1 := le_max_left _ _
              have h2 : 0 ≤ 2 * Real.exp 1 * Y * (d : ℝ) := by positivity
              nlinarith
          _ ≤ (g * p) ^ d := hlin
      exact ((le_div_iff₀ (by positivity)).mpr hN_mul).trans hA_lo
    exact_mod_cast hN_real
  · -- Additive bound `((A + A).card : ℝ) ≤ (A.card : ℝ) ^ (2 - c)`:
    have h1 : ((A + A).card : ℝ) ≤ (52 * (M : ℝ) * Real.exp Y + 3) ^ d :=
      (Nat.cast_le.mpr hAA_add_card).trans hAK_add
    refine h1.trans ?_
    let D_two : ℝ := max (2 * Real.exp 1 * Y) 1 * (d : ℝ)
    have hD_two_one : 1 ≤ D_two := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max (2 * Real.exp 1 * Y) 1 * (d : ℝ) :=
          mul_le_mul (le_max_right _ _) hd_one_real zero_le_one (by positivity)
    have hA_lo_D : (g * p) ^ d / D_two ≤ (A.card : ℝ) := by
      refine le_trans ?_ hA_lo
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hd_pos_real.le
    have hr_add_pow :
        D_two ^ (2 - c) ≤
          ((g * p) ^ (2 - c) / (52 * (M : ℝ) * Real.exp Y + 3)) ^ d := by
      have hle_sq : D_two ^ (2 - c) ≤ D_two ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD_two_one (by linarith)
      have hsq_eq : D_two ^ (2 : ℝ) = C_add * (d : ℝ) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        dsimp [D_two, C_add]
        ring
      exact (hle_sq.trans_eq hsq_eq).trans (hd_add d hd_ge_add)
    have hA_rpow_lo :
        (((g * p) ^ (2 - c)) ^ d) / (D_two ^ (2 - c)) ≤ (A.card : ℝ) ^ (2 - c) := by
      have hdiv_rpow : (((g * p) ^ d) / D_two) ^ (2 - c) ≤ (A.card : ℝ) ^ (2 - c) :=
        Real.rpow_le_rpow (by positivity) hA_lo_D (by linarith)
      have hpow_comm : ((g * p) ^ (2 - c)) ^ d = ((g * p) ^ d) ^ (2 - c) := by
        rw [← Real.rpow_natCast ((g * p) ^ (2 - c)) d, ← Real.rpow_natCast (g * p) d,
          ← Real.rpow_mul hgp_pos.le, ← Real.rpow_mul hgp_pos.le, mul_comm (2 - c)]
      have hdiv_eq :
          (((g * p) ^ (2 - c)) ^ d) / (D_two ^ (2 - c)) = (((g * p) ^ d) / D_two) ^ (2 - c) := by
        rw [Real.div_rpow (pow_nonneg hgp_pos.le d) (by positivity), hpow_comm]
      exact hdiv_eq.le.trans hdiv_rpow
    refine le_trans ?_ hA_rpow_lo
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    calc (52 * (M : ℝ) * Real.exp Y + 3) ^ d * D_two ^ (2 - c)
        ≤ (52 * (M : ℝ) * Real.exp Y + 3) ^ d *
            ((g * p) ^ (2 - c) / (52 * (M : ℝ) * Real.exp Y + 3)) ^ d :=
          mul_le_mul_of_nonneg_left hr_add_pow (by positivity)
      _ = ((52 * (M : ℝ) * Real.exp Y + 3) *
            ((g * p) ^ (2 - c) / (52 * (M : ℝ) * Real.exp Y + 3))) ^ d :=
          (mul_pow _ _ _).symm
      _ = ((g * p) ^ (2 - c)) ^ d := by
          rw [mul_div_cancel₀ _ hadd_denom_pos.ne']
  · -- Multiplicative bound `((A * A).card : ℝ) ≤ (A.card : ℝ) ^ (2 - c)`:
    have h1 : ((A * A).card : ℝ) ≤ 2 ^ d * (G.card : ℝ) * (pTarget : ℝ) ^ 2 := by
      exact_mod_cast (hAA_mul_card.trans hAK_mul)
    refine h1.trans ?_
    let D_one : ℝ := max (Real.exp 1 * Y) 1 * (d : ℝ)
    have hD_one_one : 1 ≤ D_one := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max (Real.exp 1 * Y) 1 * (d : ℝ) :=
          mul_le_mul (le_max_right _ _) hd_one_real zero_le_one (by positivity)
    have hG_lo_D : g ^ d / D_one ≤ (G.card : ℝ) := by
      refine le_trans ?_ hG_lo
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hd_pos_real.le
    have hD_one_rpow :
        D_one ^ (1 - c) ≤ (g ^ (1 - c) / (2 * p ^ c)) ^ d := by
      have hle_one : D_one ^ (1 - c) ≤ D_one ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD_one_one (by linarith)
      rw [Real.rpow_one] at hle_one
      exact hle_one.trans (hd_mul d hd_ge_mul)
    have hG_rpow_lo :
        ((g ^ (1 - c)) ^ d) / (D_one ^ (1 - c)) ≤ (G.card : ℝ) ^ (1 - c) := by
      have hdiv_rpow : (g ^ d / D_one) ^ (1 - c) ≤ (G.card : ℝ) ^ (1 - c) :=
        Real.rpow_le_rpow (by positivity) hG_lo_D (by linarith)
      have hpow_comm : (g ^ (1 - c)) ^ d = (g ^ d) ^ (1 - c) := by
        rw [← Real.rpow_natCast (g ^ (1 - c)) d, ← Real.rpow_natCast g d,
          ← Real.rpow_mul hg_pos.le, ← Real.rpow_mul hg_pos.le, mul_comm (1 - c)]
      have hdiv_eq : ((g ^ (1 - c)) ^ d) / (D_one ^ (1 - c)) = (g ^ d / D_one) ^ (1 - c) := by
        rw [Real.div_rpow (pow_nonneg hg_pos.le d) (by positivity), hpow_comm]
      exact hdiv_eq.le.trans hdiv_rpow
    have hkey : 2 ^ d * (pTarget : ℝ) ^ c ≤ (G.card : ℝ) ^ (1 - c) := by
      have hpT_c : (pTarget : ℝ) ^ c ≤ (p ^ c) ^ d := by
        calc (pTarget : ℝ) ^ c
            ≤ (p ^ d) ^ c := Real.rpow_le_rpow hpTarget_pos.le hpTarget_le_real hc_pos.le
          _ = (p ^ c) ^ d := by
              rw [← Real.rpow_natCast (p ^ c) d, ← Real.rpow_natCast p d,
                ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, mul_comm c]
      calc 2 ^ d * (pTarget : ℝ) ^ c
          ≤ 2 ^ d * (p ^ c) ^ d := mul_le_mul_of_nonneg_left hpT_c (by positivity)
        _ = (2 * p ^ c) ^ d := (mul_pow _ _ _).symm
        _ ≤ ((g ^ (1 - c)) ^ d) / (D_one ^ (1 - c)) := by
            rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
            calc (2 * p ^ c) ^ d * D_one ^ (1 - c)
                ≤ (2 * p ^ c) ^ d * (g ^ (1 - c) / (2 * p ^ c)) ^ d :=
                  mul_le_mul_of_nonneg_left hD_one_rpow (by positivity)
              _ = ((2 * p ^ c) * (g ^ (1 - c) / (2 * p ^ c))) ^ d := (mul_pow _ _ _).symm
              _ = (g ^ (1 - c)) ^ d := by rw [mul_div_cancel₀ _ hmul_denom_pos.ne']
        _ ≤ (G.card : ℝ) ^ (1 - c) := hG_rpow_lo
    -- Multiply `hkey` by `(G.card : ℝ) * (pTarget : ℝ) ^ (2 - c)`:
    rw [hA_card_real, Real.mul_rpow hG_pos.le hpTarget_pos.le]
    have hp_split : (pTarget : ℝ) ^ 2 = (pTarget : ℝ) ^ c * (pTarget : ℝ) ^ (2 - c) := by
      rw [← Real.rpow_add hpTarget_pos, show c + (2 - c) = (2 : ℝ) by ring,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hG_split : (G.card : ℝ) ^ (2 - c) = (G.card : ℝ) * (G.card : ℝ) ^ (1 - c) := by
      calc (G.card : ℝ) ^ (2 - c)
          = (G.card : ℝ) ^ ((1 : ℝ) + (1 - c)) := by
            congr 1; ring
        _ = (G.card : ℝ) ^ (1 : ℝ) * (G.card : ℝ) ^ (1 - c) :=
            Real.rpow_add hG_pos 1 (1 - c)
        _ = (G.card : ℝ) * (G.card : ℝ) ^ (1 - c) := by
            rw [Real.rpow_one]
    rw [hp_split, hG_split]
    calc 2 ^ d * (G.card : ℝ) * ((pTarget : ℝ) ^ c * (pTarget : ℝ) ^ (2 - c))
        = (2 ^ d * (pTarget : ℝ) ^ c) * ((G.card : ℝ) * (pTarget : ℝ) ^ (2 - c)) := by ring
      _ ≤ (G.card : ℝ) ^ (1 - c) * ((G.card : ℝ) * (pTarget : ℝ) ^ (2 - c)) :=
          mul_le_mul_of_nonneg_right hkey (by positivity)
      _ = (G.card : ℝ) * (G.card : ℝ) ^ (1 - c) * (pTarget : ℝ) ^ (2 - c) := by ring

/-! ## Section 4: Concrete 2,517x and 5,000x Sum-Product Exponents and `k = 120` Unit-Sum Threshold -/

/-- Elementary upper bound `exp x ≤ 1 / (1 - x)` for all `x < 1`, from `1 - x ≤ exp (-x)`. -/
lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) :
    Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x
        ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      _ = Real.exp (-x + x) := (Real.exp_add (-x) x).symm
      _ = 1 := by simp
  exact (le_div_iff₀' (by linarith)).mpr hmul

private lemma eleven_halves_le_exp_seven_fourths :
    (11 / 2 : ℝ) ≤ Real.exp (7 / 4 : ℝ) := by
  have hpow_exp : (Real.exp (7 / 4 : ℝ)) ^ (4 : ℕ) = (Real.exp 1) ^ (7 : ℕ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
  have hpow_le : (11 / 2 : ℝ) ^ (4 : ℕ) ≤ (Real.exp (7 / 4 : ℝ)) ^ (4 : ℕ) := by
    rw [hpow_exp]
    have he : (2.7182818283 : ℝ) ^ (7 : ℕ) ≤ (Real.exp 1) ^ (7 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 7
    exact le_trans (by norm_num) he
  exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (Real.exp_pos _).le hpow_le

/-- Rational lower bound `g * (1 - (7 / 4) * c) ≤ g ^ (1 - c)` for `0 < g ≤ 11 / 2` and
`0 ≤ c` with `(7 / 4) * c < 1`. -/
lemma rpow_one_sub_ge_mul_of_le_eleven_halves
    {g c : ℝ} (hg_pos : 0 < g) (hg_le : g ≤ 11 / 2)
    (hc_nn : 0 ≤ c) (hc_lt : (7 / 4 : ℝ) * c < 1) :
    g * (1 - (7 / 4 : ℝ) * c) ≤ g ^ (1 - c) := by
  have hg_exp : g ≤ Real.exp (7 / 4 : ℝ) := hg_le.trans eleven_halves_le_exp_seven_fourths
  have hgc_le : g ^ c ≤ 1 / (1 - (7 / 4 : ℝ) * c) := by
    calc g ^ c
        ≤ (Real.exp (7 / 4 : ℝ)) ^ c := Real.rpow_le_rpow hg_pos.le hg_exp hc_nn
      _ = Real.exp ((7 / 4 : ℝ) * c) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      _ ≤ 1 / (1 - (7 / 4 : ℝ) * c) := exp_le_inv_one_sub hc_lt
  have hgc_pos : 0 < g ^ c := Real.rpow_pos_of_pos hg_pos c
  have hinv_ge : 1 - (7 / 4 : ℝ) * c ≤ (g ^ c)⁻¹ := by
    have hmul : (1 - (7 / 4 : ℝ) * c) * g ^ c ≤ 1 :=
      (le_div_iff₀' (by linarith)).mp hgc_le
    rw [← one_div]
    exact (le_div_iff₀ hgc_pos).mpr hmul
  calc g * (1 - (7 / 4 : ℝ) * c)
      ≤ g * (g ^ c)⁻¹ := mul_le_mul_of_nonneg_left hinv_ge hg_pos.le
    _ = g ^ (1 : ℝ) * g ^ (-c) := by rw [Real.rpow_one, Real.rpow_neg hg_pos.le]
    _ = g ^ (1 - c) := by
        rw [← Real.rpow_add hg_pos, ← sub_eq_add_neg]

private lemma exists_nat_scaled_in_exp_window
    {C_disc L : ℝ} (hC_one : 1 ≤ C_disc) (hL : 20 ≤ L) :
    ∃ M : ℕ, 1 ≤ M ∧
      Real.exp L ≤ (4 * (M : ℝ)) / Real.sqrt C_disc ∧
      (4 * (M : ℝ)) / Real.sqrt C_disc ≤ Real.exp (L + 1 / 10000) := by
  have hC_pos : 0 < C_disc := zero_lt_one.trans_le hC_one
  have hsqrt_ge_one : 1 ≤ Real.sqrt C_disc := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hC_one
  have hsqrt_pos : 0 < Real.sqrt C_disc := zero_lt_one.trans_le hsqrt_ge_one
  have hexp_L_ge : (40000 : ℝ) ≤ Real.exp L := by
    have hpow : (2 : ℝ) ^ (20 : ℕ) ≤ (Real.exp 1) ^ (20 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 20
    have hexp_twenty : (Real.exp 1) ^ (20 : ℕ) ≤ Real.exp L := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by push_cast; linarith)
    exact le_trans (by norm_num) (hpow.trans hexp_twenty)
  let x : ℝ := (Real.sqrt C_disc / 4) * Real.exp L
  let M : ℕ := Nat.ceil x
  have hx_ge_one : 1 ≤ x := by
    dsimp [x]
    nlinarith
  have hM_ge_one : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := hx_ge_one.trans (Nat.le_ceil x)
    exact_mod_cast this
  have hlo : Real.exp L ≤ (4 * (M : ℝ)) / Real.sqrt C_disc := by
    have hceil : (Real.sqrt C_disc / 4) * Real.exp L ≤ (M : ℝ) := Nat.le_ceil x
    rw [le_div_iff₀ hsqrt_pos]
    linarith
  have hhi : (4 * (M : ℝ)) / Real.sqrt C_disc ≤ Real.exp (L + 1 / 10000) := by
    have hceil_lt : (M : ℝ) < (Real.sqrt C_disc / 4) * Real.exp L + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hdiv_le : (4 * (M : ℝ)) / Real.sqrt C_disc ≤ Real.exp L + 4 / Real.sqrt C_disc := by
      rw [div_le_iff₀ hsqrt_pos]
      have h1 : (Real.exp L + 4 / Real.sqrt C_disc) * Real.sqrt C_disc =
          Real.exp L * Real.sqrt C_disc + 4 := by
        rw [add_mul, div_mul_cancel₀ _ hsqrt_pos.ne']
      rw [h1]
      linarith
    have hfour_div : 4 / Real.sqrt C_disc ≤ 4 :=
      div_le_self (by norm_num) hsqrt_ge_one
    calc (4 * (M : ℝ)) / Real.sqrt C_disc
        ≤ Real.exp L + 4 := hdiv_le.trans (by linarith)
      _ ≤ Real.exp L * (1 + 1 / 10000 : ℝ) := by linarith
      _ ≤ Real.exp L * Real.exp (1 / 10000 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos L).le
          have h := Real.add_one_le_exp (1 / 10000 : ℝ)
          linarith
      _ = Real.exp (L + 1 / 10000) := (Real.exp_add L (1 / 10000)).symm
  exact ⟨M, hM_ge_one, hlo, hhi⟩

private lemma realSumProductSaving_of_hmr_window
    {R_base c Y L : ℝ}
    (htower : HasTotallyRealTower R_base (85757 / 100 : ℝ))
    (hc_pos : 0 < c) (hc_lt : c < 1) (hc_quarter : (7 / 4 : ℝ) * c < 1)
    (hY : 0 < Y) (hL : 20 ≤ L)
    (hg_lo_gt : 1 < (2.7182818283 : ℝ) * Y / R_base)
    (hg_hi_le : (2.7182818286 : ℝ) * Y / R_base ≤ 11 / 2)
    (hmul_win :
      2 * Real.exp (c * (L + 1 / 10000)) <
        ((2.7182818283 : ℝ) * Y / R_base) * (1 - (7 / 4 : ℝ) * c))
    (hrem_two : 2 ≤ (1 - c) * L - Y)
    (hadd_win :
      (392 : ℝ) <
        ((2.7182818283 : ℝ) * Y / R_base) ^ 2 * (1 - (7 / 4 : ℝ) * c) *
          ((2.7182818283 : ℝ) ^ 2 * (1 + ((1 - c) * L - Y - 2)))) :
    RealSumProductSaving c := by
  have hR_pos : 0 < R_base := htower.1
  obtain ⟨M, hM_one, hp_lo, hp_hi⟩ :=
    exists_nat_scaled_in_exp_window (C_disc := (85757 / 100 : ℝ)) (by norm_num) hL
  let g : ℝ := Real.exp 1 * Y / R_base
  let g_lo : ℝ := (2.7182818283 : ℝ) * Y / R_base
  let p : ℝ := (4 * (M : ℝ)) / Real.sqrt (85757 / 100 : ℝ)
  have hg_gt_glo : g_lo < g := by
    dsimp [g, g_lo]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right Real.exp_one_gt_d9 hY) hR_pos
  have hg_le_eleven_halves : g ≤ 11 / 2 := by
    have hlt : g < (2.7182818286 : ℝ) * Y / R_base := by
      dsimp [g]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right Real.exp_one_lt_d9 hY) hR_pos
    exact hlt.le.trans hg_hi_le
  have hg_gt_one : 1 < g := hg_lo_gt.trans hg_gt_glo
  have hp_gt_one : 1 < p := by
    have h1 : (1 : ℝ) < Real.exp L := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    exact h1.trans_le hp_lo
  have hgp_gt_one : 1 < g * p := one_lt_mul_of_le_of_lt hg_gt_one.le hp_gt_one
  have hg_rpow_lo : g * (1 - (7 / 4 : ℝ) * c) ≤ g ^ (1 - c) :=
    rpow_one_sub_ge_mul_of_le_eleven_halves (zero_lt_one.trans hg_gt_one)
      hg_le_eleven_halves hc_pos.le hc_quarter
  -- Verify `2 * p ^ c < g ^ (1 - c)`:
  have hmul_base : 2 * p ^ c < g ^ (1 - c) := by
    have hpc_le : p ^ c ≤ Real.exp (c * (L + 1 / 10000)) := by
      calc p ^ c
          ≤ (Real.exp (L + 1 / 10000)) ^ c :=
            Real.rpow_le_rpow (zero_lt_one.trans hp_gt_one).le hp_hi hc_pos.le
        _ = Real.exp (c * (L + 1 / 10000)) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    calc 2 * p ^ c
        ≤ 2 * Real.exp (c * (L + 1 / 10000)) := by linarith
      _ < g_lo * (1 - (7 / 4 : ℝ) * c) := hmul_win
      _ < g * (1 - (7 / 4 : ℝ) * c) :=
          mul_lt_mul_of_pos_right hg_gt_glo (by linarith)
      _ ≤ g ^ (1 - c) := hg_rpow_lo
  -- Verify `52 * M * exp Y + 3 < (g * p) ^ (2 - c)`:
  have hadd_base : 52 * (M : ℝ) * Real.exp Y + 3 < (g * p) ^ (2 - c) := by
    have hsqrt_le : Real.sqrt (85757 / 100 : ℝ) ≤ 30 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 30)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt (85757 / 100 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have h52M : 52 * (M : ℝ) = 13 * Real.sqrt (85757 / 100 : ℝ) * p := by
      dsimp [p]
      field_simp [hsqrt_pos.ne']
      ring
    have hexp_eps : Real.exp (1 / 10000 : ℝ) ≤ 10000 / 9999 := by
      have h := exp_le_inv_one_sub (show (1 / 10000 : ℝ) < 1 by norm_num)
      exact h.trans (by norm_num)
    have hp_ub : p ≤ (10000 / 9999 : ℝ) * Real.exp L := by
      calc p ≤ Real.exp (L + 1 / 10000) := hp_hi
        _ = Real.exp (1 / 10000) * Real.exp L := by rw [Real.exp_add, mul_comm]
        _ ≤ (10000 / 9999 : ℝ) * Real.exp L :=
            mul_le_mul_of_nonneg_right hexp_eps (Real.exp_pos L).le
    have hthree_le : (3 : ℝ) ≤ Real.exp (L + Y) := by
      have h1 : (3 : ℝ) ≤ 1 + (L + Y) := by linarith
      exact h1.trans (by linarith [Real.add_one_le_exp (L + Y)])
    have hlhs_le : 52 * (M : ℝ) * Real.exp Y + 3 ≤ 392 * Real.exp (L + Y) := by
      rw [h52M]
      have hprod :
          13 * Real.sqrt (85757 / 100 : ℝ) * p * Real.exp Y ≤
            (390 * (10000 / 9999 : ℝ)) * Real.exp (L + Y) := by
        calc 13 * Real.sqrt (85757 / 100 : ℝ) * p * Real.exp Y
            ≤ (13 * 30) * ((10000 / 9999 : ℝ) * Real.exp L) * Real.exp Y := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos Y).le
              exact mul_le_mul (by linarith) hp_ub (zero_lt_one.trans hp_gt_one).le (by norm_num)
          _ = (390 * (10000 / 9999 : ℝ)) * (Real.exp L * Real.exp Y) := by ring
          _ = (390 * (10000 / 9999 : ℝ)) * Real.exp (L + Y) := by rw [Real.exp_add]
      have hcoeff : 390 * (10000 / 9999 : ℝ) + 1 ≤ 392 := by norm_num
      nlinarith [Real.exp_pos (L + Y)]
    -- Lower bound `(g * p) ^ (2 - c)`:
    have hrhs_ge :
        g_lo ^ 2 * (1 - (7 / 4 : ℝ) * c) *
            ((2.7182818283 : ℝ) ^ 2 * (1 + ((1 - c) * L - Y - 2))) * Real.exp (L + Y) ≤
          (g * p) ^ (2 - c) := by
      have hg_pos : 0 < g := zero_lt_one.trans hg_gt_one
      have hgp_ge : (g * Real.exp L) ^ (2 - c) ≤ (g * p) ^ (2 - c) :=
        Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hp_lo hg_pos.le) (by linarith)
      refine le_trans ?_ hgp_ge
      rw [Real.mul_rpow hg_pos.le (Real.exp_pos L).le]
      have hg_two_c : g_lo ^ 2 * (1 - (7 / 4 : ℝ) * c) ≤ g ^ (2 - c) := by
        have hsplit : g ^ (2 - c) = g * g ^ (1 - c) := by
          calc g ^ (2 - c)
              = g ^ ((1 : ℝ) + (1 - c)) := by congr 1; ring
            _ = g ^ (1 : ℝ) * g ^ (1 - c) := Real.rpow_add hg_pos 1 (1 - c)
            _ = g * g ^ (1 - c) := by rw [Real.rpow_one]
        rw [hsplit]
        have hg_sq_le : g_lo ^ 2 ≤ g ^ 2 := by
          have hnn : 0 ≤ g_lo := (zero_lt_one.trans hg_lo_gt).le
          simpa only [sq] using mul_self_le_mul_self hnn hg_gt_glo.le
        calc g_lo ^ 2 * (1 - (7 / 4 : ℝ) * c)
            ≤ g ^ 2 * (1 - (7 / 4 : ℝ) * c) :=
              mul_le_mul_of_nonneg_right hg_sq_le (by linarith)
          _ = g * (g * (1 - (7 / 4 : ℝ) * c)) := by ring
          _ ≤ g * g ^ (1 - c) := mul_le_mul_of_nonneg_left hg_rpow_lo hg_pos.le
      have hexp_two_c :
          ((2.7182818283 : ℝ) ^ 2 * (1 + ((1 - c) * L - Y - 2))) * Real.exp (L + Y) ≤
            (Real.exp L) ^ (2 - c) := by
        have h1 : (Real.exp L) ^ (2 - c) = Real.exp ((1 - c) * L - Y) * Real.exp (L + Y) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp, ← Real.exp_add]
          congr 1
          ring
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos (L + Y)).le
        have he_sq : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 2 := by
          have : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [this]
          exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2
        have hrem_lin : 1 + ((1 - c) * L - Y - 2) ≤ Real.exp ((1 - c) * L - Y - 2) := by
          have h := Real.add_one_le_exp ((1 - c) * L - Y - 2)
          linarith
        have hsplit_rem : Real.exp ((1 - c) * L - Y) =
            Real.exp 2 * Real.exp ((1 - c) * L - Y - 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hsplit_rem]
        exact mul_le_mul he_sq hrem_lin (by linarith) (Real.exp_pos 2).le
      calc g_lo ^ 2 * (1 - (7 / 4 : ℝ) * c) *
              ((2.7182818283 : ℝ) ^ 2 * (1 + ((1 - c) * L - Y - 2))) * Real.exp (L + Y)
          = (g_lo ^ 2 * (1 - (7 / 4 : ℝ) * c)) *
              (((2.7182818283 : ℝ) ^ 2 * (1 + ((1 - c) * L - Y - 2))) * Real.exp (L + Y)) := by
            ring
        _ ≤ g ^ (2 - c) * (Real.exp L) ^ (2 - c) :=
            mul_le_mul hg_two_c hexp_two_c (by positivity) (Real.rpow_nonneg hg_pos.le _)
    have hstrict :
        392 * Real.exp (L + Y) <
          g_lo ^ 2 * (1 - (7 / 4 : ℝ) * c) *
            ((2.7182818283 : ℝ) ^ 2 * (1 + ((1 - c) * L - Y - 2))) * Real.exp (L + Y) :=
      mul_lt_mul_of_pos_right hadd_win (Real.exp_pos (L + Y))
    exact (hlhs_le.trans_lt hstrict).trans_le hrhs_ge
  exact exists_real_sumProduct_saving_of_tower_at_params htower hc_pos hc_lt hM_one hY
    hp_gt_one hgp_gt_one hmul_base hadd_base

/-- **> 2,517x Real Sum-Product Exponent Improvement under Identical BSSZ §5 Field-Tower Inputs**:
Under the exact field-tower constants `R_base = 857570 / 3819` (`C_disc / c₁` with
`c₁ = 3819 / 1000` and `C_disc = 85757 / 100` from Hajir–Maire–Ramakrishna 2021) used in
Bloom–Sawin–Schildkraut–Zhelezov `arXiv:2605.28781` §5 to obtain `c ≥ 87 / 100000000 = 0.00000087`,
the Haar-simplex construction achieves `RealSumProductSaving (219 / 100000)` (`c = 0.00219`,
satisfying `2517 * (87 / 100000000) < 219 / 100000`). -/
theorem realSumProductSaving_of_bssz_baseline_tower
    (htower : HasTotallyRealTower (857570 / 3819 : ℝ) (85757 / 100 : ℝ)) :
    RealSumProductSaving (219 / 100000 : ℝ) := by
  refine realSumProductSaving_of_hmr_window (Y := (454 : ℝ)) (L := (917 / 2 : ℝ))
    htower (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
  -- Bound `2 * exp ((219 / 100000) * (917 / 2 + 1 / 10000))` via `exp (1 + δ) = exp 1 * exp δ`:
  have hsplit :
      (219 / 100000 : ℝ) * (917 / 2 + 1 / 10000) = 1 + (4115219 / 1000000000 : ℝ) := by
    norm_num
  rw [hsplit, Real.exp_add]
  have hdelta : Real.exp (4115219 / 1000000000 : ℝ) ≤ 1 / (1 - (4115219 / 1000000000 : ℝ)) :=
    exp_le_inv_one_sub (by norm_num)
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hprod :
      2 * (Real.exp 1 * Real.exp (4115219 / 1000000000 : ℝ)) ≤
        2 * (2.7182818286 * (1 / (1 - (4115219 / 1000000000 : ℝ)))) := by
    have hpos := (Real.exp_pos (4115219 / 1000000000 : ℝ)).le
    nlinarith
  exact lt_of_le_of_lt hprod (by norm_num)

/-- **Exact 5,000x Real Sum-Product Exponent Improvement (`c = 87 / 20000 = 0.00435`)**:
Under `HasTotallyRealTower 112 (85757 / 100)`, arbitrarily large finite subsets `A ⊂ ℝ` satisfy
`#(A + A) ≤ (#A) ^ (2 - 87 / 20000)` and `#(A * A) ≤ (#A) ^ (2 - 87 / 20000)`, where
`87 / 20000 = 5000 * (87 / 100000000)`. -/
theorem realSumProductSaving_five_thousand_times_bssz_of_tower
    (htower : HasTotallyRealTower (112 : ℝ) (85757 / 100 : ℝ)) :
    RealSumProductSaving (87 / 20000 : ℝ) ∧
      (87 / 20000 : ℝ) = 5000 * (87 / 100000000 : ℝ) := by
  refine ⟨?_, by norm_num⟩
  refine realSumProductSaving_of_hmr_window (Y := (226 : ℝ)) (L := (1149 / 5 : ℝ))
    htower (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
  have hexp_lt :
      Real.exp ((87 / 20000 : ℝ) * (1149 / 5 + 1 / 10000)) < 2.7182818286 := by
    have hlt_one : (87 / 20000 : ℝ) * (1149 / 5 + 1 / 10000) < 1 := by norm_num
    exact (Real.exp_lt_exp.mpr hlt_one).trans Real.exp_one_lt_d9
  linarith

/-- **Exact 5,000x Real Sum-Product Exponent Improvement from Lang `XIII, Theorem 3` at `s = 11 / 8`**:
Under `HasLangBoundedTower (85757 / 100)` (a Hajir–Maire–Ramakrishna root-discriminant tower
satisfying Lang's `XIII, Theorem 3` regulator bound), `RealSumProductSaving (87 / 20000)` holds. -/
theorem realSumProductSaving_five_thousand_times_bssz_of_lang_tower
    (htower : HasLangBoundedTower (85757 / 100 : ℝ)) :
    RealSumProductSaving (87 / 20000 : ℝ) :=
  (realSumProductSaving_five_thousand_times_bssz_of_tower
    (hasTotallyRealTower_of_hmr_lang htower)).1

/-- **Explicit `k = 120` Exponential Positive Non-Degenerate Unit-Sum Threshold**:
Under `HasTotallyRealTower 112 (85757 / 100)`, for every degree lower bound `N : ℕ`, there exist a
totally real number field `K` of degree `d = [K : ℚ] ≥ N`, a real embedding `σ : K →+* ℝ`, a
positive scale `x₀ > 0`, and a finite family `Sol : Finset (Fin 120 → ℝ)` of at least `2 ^ d`
solutions to `∑ i : Fin 120, z i = 1` such that every coordinate `z i = σ ((u : 𝓞 K) : K) / x₀ > 0`
is an embedded unit ratio and every nonempty subsum is strictly nonzero. -/
theorem exists_exponential_positive_unitSum_solutions_of_tower
    (htower : HasTotallyRealTower (112 : ℝ) (85757 / 100 : ℝ)) (N : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K),
      letI : Field K := ‹_›
      letI : NumberField K := ‹_›
      letI : IsTotallyReal K := ‹_›
      N ≤ Module.finrank ℚ K ∧
      ∃ (σ : K →+* ℝ) (x₀ : ℝ) (Sol : Finset (Fin 120 → ℝ)),
        0 < x₀ ∧
        2 ^ Module.finrank ℚ K ≤ Sol.card ∧
        ∀ z ∈ Sol,
          (∑ i : Fin 120, z i) = 1 ∧
          (∀ i : Fin 120, 0 < z i) ∧
          (∀ I : Finset (Fin 120), I.Nonempty → (∑ i ∈ I, z i) ≠ 0) ∧
          (∀ i : Fin 120, ∃ u : (𝓞 K)ˣ, z i = σ ((u : 𝓞 K) : K) / x₀) := by
  obtain ⟨d₀, hd₀⟩ :=
    eventually_linear_le_pow (show (1 : ℝ) < 101 / 100 by norm_num) (Real.exp 1 * 120)
  obtain ⟨K, hField, hNF, hTR, hdeg, _, hreg⟩ := htower.2.2 (max (max N 2) d₀)
  let _ : Field K := hField
  let _ : NumberField K := hNF
  let _ : IsTotallyReal K := hTR
  let d : ℕ := Module.finrank ℚ K
  have hd_N : N ≤ d := ((le_max_left N 2).trans (le_max_left _ d₀)).trans hdeg
  have hd_two : 2 ≤ d := ((le_max_right N 2).trans (le_max_left _ d₀)).trans hdeg
  have hd_one : 1 ≤ d := by omega
  have hd_d₀ : d₀ ≤ d := (le_max_right _ d₀).trans hdeg
  have hcard_places : 0 < Fintype.card (InfinitePlace K) := by
    rw [card_infinitePlace_eq_finrank K]
    omega
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp hcard_places
  let σ : K →+* ℝ := totallyRealEmbedding K w
  obtain ⟨x₀, Sol, hx₀_pos, hSol_props, hSol_lo⟩ :=
    exists_positive_simplex_unit_solutions K σ (k := 120) (by norm_num) (Y := (120 : ℝ))
      (by norm_num)
  refine ⟨K, hField, hNF, hTR, hd_N, σ, x₀, Sol, hx₀_pos, ?_, hSol_props⟩
  -- Lower bound each base factor `(d * 120)^(d - 1) / ((d - 1)! * regulator K)`:
  have hbase_lo :
      (Real.exp 1 * (15 / 14 : ℝ)) ^ d / (Real.exp 1 * 120 * (d : ℝ)) ≤
        ((d : ℝ) * 120) ^ (d - 1) /
          (((d - 1).factorial : ℝ) * NumberField.Units.regulator K) := by
    have hfac := pow_pred_div_factorial_ge_exp_div hd_one
    have hexp_120 :
        (Real.exp 1 * 120) ^ d / (Real.exp 1 * 120 * (d : ℝ)) ≤
          ((d : ℝ) * 120) ^ (d - 1) / ((d - 1).factorial : ℝ) := by
      have hsplit : ((d : ℝ) * 120) ^ (d - 1) / ((d - 1).factorial : ℝ) =
          (120 : ℝ) ^ (d - 1) * ((d : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) := by
        rw [mul_pow, mul_comm ((d : ℝ) ^ (d - 1))]
        ring
      rw [hsplit]
      have h1 : (Real.exp 1 * 120) ^ d / (Real.exp 1 * 120 * (d : ℝ)) =
          (120 : ℝ) ^ (d - 1) * (Real.exp ((d : ℝ) - 1) / (d : ℝ)) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hd_one
        rw [hk]
        simp only [Nat.add_sub_cancel]
        rw [pow_succ (Real.exp 1 * 120) k, mul_pow]
        have hexp_k : (Real.exp 1) ^ k = Real.exp (((k + 1 : ℕ) : ℝ) - 1) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [hexp_k]
        have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hd_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [he_ne, hd_ne]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hfac (by positivity)
    have hreg_pos : 0 < NumberField.Units.regulator K := NumberField.Units.regulator_pos K
    have hdiv1 :
        ((Real.exp 1 * 120) ^ d / (Real.exp 1 * 120 * (d : ℝ))) / (112 : ℝ) ^ d ≤
          (((d : ℝ) * 120) ^ (d - 1) / ((d - 1).factorial : ℝ)) /
            NumberField.Units.regulator K := by
      refine div_le_div₀ (by positivity) hexp_120 hreg_pos hreg
    rw [← div_mul_eq_div_div (((d : ℝ) * 120) ^ (d - 1))] at hdiv1
    refine le_trans ?_ hdiv1
    rw [div_right_comm, ← div_pow]
    have hrat : (Real.exp 1 * 120) / (112 : ℝ) = Real.exp 1 * (15 / 14 : ℝ) := by ring
    rw [hrat]
  -- Upper bound `2 * 120 * exp 120 + 3 ≤ 241 * exp 120`:
  have hsum_ub : (2 * (120 : ℝ) * Real.exp 120 + 3) ≤ 241 * Real.exp 120 := by
    have h3 : (3 : ℝ) ≤ Real.exp 120 := by
      have h := Real.add_one_le_exp (120 : ℝ)
      linarith
    linarith
  -- Combine `120`-th power lower bound with `(15 / 14) ^ 120 ≥ 2 * 241 * (101 / 100) ^ 120`:
  have hlin_d : Real.exp 1 * 120 * (d : ℝ) ≤ (101 / 100 : ℝ) ^ d := hd₀ d hd_d₀
  have hkey_rat :
      (2 : ℝ) * 241 * (101 / 100 : ℝ) ^ (120 : ℕ) ≤ (15 / 14 : ℝ) ^ (120 : ℕ) := by
    norm_num
  have hpow_120 :
      (2 : ℝ) ^ d * (241 * Real.exp 120) ^ d * (Real.exp 1 * 120 * (d : ℝ)) ^ (120 : ℕ) ≤
        ((Real.exp 1 * (15 / 14 : ℝ)) ^ d) ^ (120 : ℕ) := by
    have hlin_pow :
        (Real.exp 1 * 120 * (d : ℝ)) ^ (120 : ℕ) ≤ ((101 / 100 : ℝ) ^ d) ^ (120 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hlin_d 120
    have he_120 : ((Real.exp 1) ^ (120 : ℕ)) = Real.exp 120 := by
      rw [← Real.exp_nat_mul]; norm_num
    calc (2 : ℝ) ^ d * (241 * Real.exp 120) ^ d * (Real.exp 1 * 120 * (d : ℝ)) ^ (120 : ℕ)
        ≤ (2 : ℝ) ^ d * (241 * Real.exp 120) ^ d * (((101 / 100 : ℝ) ^ d) ^ (120 : ℕ)) :=
          mul_le_mul_of_nonneg_left hlin_pow (by positivity)
      _ = ((2 * 241 * (101 / 100 : ℝ) ^ (120 : ℕ)) * Real.exp 120) ^ d := by
          rw [← pow_mul (101 / 100 : ℝ) d 120, mul_comm d 120, pow_mul (101 / 100 : ℝ) 120 d,
            ← mul_pow, ← mul_pow]
          ring
      _ ≤ ((15 / 14 : ℝ) ^ (120 : ℕ) * Real.exp 120) ^ d := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          exact mul_le_mul_of_nonneg_right hkey_rat (Real.exp_pos 120).le
      _ = ((Real.exp 1 * (15 / 14 : ℝ)) ^ d) ^ (120 : ℕ) := by
          rw [← he_120, ← mul_pow, mul_comm (15 / 14 : ℝ) (Real.exp 1),
            ← pow_mul, mul_comm 120 d, pow_mul]
  have htwo_le_sol : (2 : ℝ) ^ d * (241 * Real.exp 120) ^ d ≤
      (Sol.card : ℝ) * (241 * Real.exp 120) ^ d := by
    have hd_pos : (0 : ℝ) < Real.exp 1 * 120 * (d : ℝ) := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      positivity
    have hdiv_le :
        (2 : ℝ) ^ d * (241 * Real.exp 120) ^ d ≤
          (((Real.exp 1 * (15 / 14 : ℝ)) ^ d) / (Real.exp 1 * 120 * (d : ℝ))) ^ (120 : ℕ) := by
      rw [div_pow, le_div_iff₀ (pow_pos hd_pos 120)]
      exact hpow_120
    calc (2 : ℝ) ^ d * (241 * Real.exp 120) ^ d
        ≤ (((Real.exp 1 * (15 / 14 : ℝ)) ^ d) / (Real.exp 1 * 120 * (d : ℝ))) ^ (120 : ℕ) :=
          hdiv_le
      _ ≤ (((d : ℝ) * 120) ^ (d - 1) /
            (((d - 1).factorial : ℝ) * NumberField.Units.regulator K)) ^ (120 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hbase_lo 120
      _ ≤ (Sol.card : ℝ) * (2 * (120 : ℝ) * Real.exp 120 + 3) ^ d := hSol_lo
      _ ≤ (Sol.card : ℝ) * (241 * Real.exp 120) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum_ub d)
            (Nat.cast_nonneg _)
  have hreal : (2 : ℝ) ^ d ≤ (Sol.card : ℝ) :=
    le_of_mul_le_mul_right htwo_le_sol (by positivity)
  exact_mod_cast hreal

/-- Corollary of `exists_exponential_positive_unitSum_solutions_of_tower` under
`HasLangBoundedTower (85757 / 100)`. -/
theorem exists_exponential_positive_unitSum_solutions_of_lang_tower
    (htower : HasLangBoundedTower (85757 / 100 : ℝ)) (N : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K),
      letI : Field K := ‹_›
      letI : NumberField K := ‹_›
      letI : IsTotallyReal K := ‹_›
      N ≤ Module.finrank ℚ K ∧
      ∃ (σ : K →+* ℝ) (x₀ : ℝ) (Sol : Finset (Fin 120 → ℝ)),
        0 < x₀ ∧
        2 ^ Module.finrank ℚ K ≤ Sol.card ∧
        ∀ z ∈ Sol,
          (∑ i : Fin 120, z i) = 1 ∧
          (∀ i : Fin 120, 0 < z i) ∧
          (∀ I : Finset (Fin 120), I.Nonempty → (∑ i ∈ I, z i) ≠ 0) ∧
          (∀ i : Fin 120, ∃ u : (𝓞 K)ˣ, z i = σ ((u : 𝓞 K) : K) / x₀) :=
  exists_exponential_positive_unitSum_solutions_of_tower
    (hasTotallyRealTower_of_hmr_lang htower) N

end TruthMines.RealSumProductHaarSimplexExponents
