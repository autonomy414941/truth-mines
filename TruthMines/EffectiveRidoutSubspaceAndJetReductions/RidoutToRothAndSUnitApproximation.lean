import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Degree-`d ≥ 2` Reductions, `S`-Unit Growth, and All-Degree Sharpness for `EffectiveRidout`

In Levent Alpöge's December 7, 2026 release of 41 Lean 4 statement files, `EffectiveRidout.lean`
(`EffectiveRidout.Statement`) asserts `RidoutWith ridoutExplicit` across all degrees `2 ≤ d` and
approximation indices `t : ℕ` (`ε = 1 / (t + 1)`), while `EffectiveRoth.lean` (`EffectiveRoth.Statement`)
asserts an effective Roth bound over all integer pairs `(x, y)` (`0 < y`) without coprimality or
`x ≠ 0` hypotheses.

This module develops the degree-`d ≥ 2` theory of `EffectiveRidout` in four directions:

1. **Cauchy Root Bound & Quantitative Algebraic Liouville Separation
   (`norm_complex_root_le_coefficientNorm`, `abs_root_le_coefficientNorm`,
   `liouville_lower_bound_of_irreducible_int`)**:
   For every `f ∈ ℤ[X]` with `2 ≤ f.natDegree` and `Irreducible (f.map (Int.castRingHom ℚ))`,
   `2 ≤ coefficientNorm f`, every complex root `z ∈ ℂ` satisfies `‖z‖ ≤ coefficientNorm f`, and
   every real root `α ∈ ℝ` satisfies
   `((f.natDegree : ℝ) * (2 * coefficientNorm f) ^ f.natDegree)⁻¹ * (y₀ : ℝ) ^ (-(f.natDegree : ℝ)) ≤ |α - x₀ / y₀|`
   for **all** `(x₀, y₀ : ℤ)` (`0 < y₀`).
2. **Unconditional Non-Coprime & `x = 0` Deduction `RidoutWith C → EffectiveRothWith`
   (`ridoutWith_implies_effectiveRothWith`, `effectiveRidout_implies_effectiveRothWith`)**:
   Although `RidoutBound` restricts to nonzero coprime `(x, y)`, combining `RidoutWith C` at `S = ∅`
   on reduced pairs `(x / gcd(x, y), y / gcd(x, y))` with the quantitative Liouville separation bound
   whenever `x = 0` or `y / gcd(x, y)` drops below the `RidoutBound` threshold yields an unconditional
   all-`(x, y)` effective Roth bound `EffectiveRothWith (rothFromRidoutSchedule C)` for **every**
   schedule `C : ℕ → ℕ → ℕ`.
3. **Effective Mahler–Ridout `S`-Unit Linear Form Growth & Gap Height Bound
   (`prod_padicNorm_eq_inv_of_primeFactors_subset`, `ridoutBound_s_unit_linear_form_growth`,
   `effectiveRidout_implies_s_unit_gap_bound`)**:
   For coprime `S`-supported integers `x ≠ 0`, `y > 0` (`x.natAbs.primeFactors ⊆ S`,
   `y.natAbs.primeFactors ⊆ S`), `∏ l ∈ S, |x|_l |y|_l = (|x| * y)⁻¹`, so `RidoutBound d ε C` forces
   `|(x : ℝ)| * (y : ℝ) ^ (-ε) < |(x : ℝ) - α * (y : ℝ)|` above threshold, yielding an explicit
   linear-in-`log M` upper bound on `Real.log y` for all coprime `S`-unit solutions to
   `|(x : ℝ) - α * (y : ℝ)| ≤ M`.
4. **Unconditional All-Degree (`2 ≤ d`) Refutation of `RidoutBound d ε C` for `ε ≤ 0`
   (`not_ridoutBound_of_real_root_and_nonpos`, `not_ridoutBound_of_nonpos_all_degrees`)**:
   Using `S = {2, 3}` with `y = 3 ^ b` and dyadic bracket selection `x ∈ {± 2 ^ a, ± 2 ^ (a + 1)}`
   around `|α| * 3 ^ b` (together with Eisenstein irreducibility of `X ^ d - 2` at prime `2`),
   proves `¬ RidoutBound d ε C` unconditionally for **every** `2 ≤ d`, **every** `ε ≤ 0` (including
   `ε = 0`), and **every** `C : ℝ`.
-/

set_option autoImplicit false

namespace TruthMines.EffectiveRidoutSubspaceAndJetReductions

open scoped BigOperators Classical Polynomial

/-! ## Section 1: Verbatim `EffectiveRidout` and `EffectiveRoth` Definitions -/

/-- `ℓ¹` coefficient norm `∑ i ∈ f.support, |f.coeff i|` (`EffectiveRidout.lean`). -/
noncomputable def coefficientNorm (f : Polynomial ℤ) : ℝ :=
  ∑ i ∈ f.support, |(f.coeff i : ℝ)|

/-- Sum of logarithms `∑ l ∈ S, log l` (`EffectiveRidout.lean`). -/
noncomputable def logSum (S : Finset ℕ) : ℝ :=
  ∑ l ∈ S, Real.log l

/-- Verbatim `Arithmetic.Roth.RidoutBound` from Alpöge's `EffectiveRidout.lean` (2026-12-07). -/
def RidoutBound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y →
        C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y →
        (y : ℝ) ^ (-2 - ε) <
          |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

/-- Verbatim `Arithmetic.Roth.RidoutWith` from Alpöge's `EffectiveRidout.lean` (2026-12-07). -/
def RidoutWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 2 ≤ d → RidoutBound d (1 / ((t : ℝ) + 1)) (C d t)

/-- Verbatim height-3 tower threshold `ridoutExplicit` from `EffectiveRidout.lean` (2026-12-07). -/
def ridoutExplicit (d t : ℕ) : ℕ :=
  2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000

/-- Verbatim `EffectiveRidout.Statement` (`EffectiveRidout.lean`, 2026-12-07). -/
def EffectiveRidoutStatement : Prop :=
  RidoutWith ridoutExplicit

/-- Verbatim single-exponential threshold `rothExplicitThreshold` (`EffectiveRoth.lean`). -/
def rothExplicitThreshold (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

/-- Parametric effective Roth predicate matching `EffectiveRoth.Statement` at
`C = rothExplicitThreshold`. -/
def EffectiveRothWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (f : ℤ[X]), 2 ≤ f.natDegree →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ (α : ℝ), Polynomial.aeval α f = 0 →
      ∀ (x y : ℤ), 0 < y →
        (C f.natDegree n : ℝ) * (1 + Real.log (coefficientNorm f)) ≤ Real.log (y : ℝ) →
        (y : ℝ) ^ (-(2 : ℝ) - 1 / ((n : ℝ) + 1)) < |α - (x : ℝ) / (y : ℝ)|

/-- Verbatim `EffectiveRoth.Statement` (`EffectiveRoth.lean`, 2026-12-07). -/
def EffectiveRothStatement : Prop :=
  EffectiveRothWith rothExplicitThreshold

/-! ## Section 2: Cauchy Root Bounds and Quantitative Algebraic Liouville Separation -/

theorem irr_int_coeff_zero_ne_zero {f : ℤ[X]} (hd : 2 ≤ f.natDegree)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    f.coeff 0 ≠ 0 := by
  intro hc0
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hfQ_deg : fQ.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have hXdvd : (Polynomial.X : ℚ[X]) ∣ fQ := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_map, hc0, map_zero]
  rcases hXdvd with ⟨Q, hQ⟩
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ; exact hf.ne_zero hQ
  have hQ_deg : Q.natDegree + 1 = f.natDegree := by
    have h1 := congrArg Polynomial.natDegree hQ
    rw [hfQ_deg, Polynomial.natDegree_mul Polynomial.X_ne_zero hQ_ne,
      Polynomial.natDegree_X, add_comm] at h1
    exact h1.symm
  rcases hf.isUnit_or_isUnit hQ with huX | huQ
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit huX
    rw [Polynomial.natDegree_X] at h0
    omega
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit huQ
    omega

theorem two_le_coefficientNorm {f : ℤ[X]} (hd : 2 ≤ f.natDegree)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    2 ≤ coefficientNorm f := by
  have hf_ne : f ≠ 0 := fun h0 => by simp [h0] at hd
  have hc0 : f.coeff 0 ≠ 0 := irr_int_coeff_zero_ne_zero hd hf
  have hcd : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have h0_mem : 0 ∈ f.support := Polynomial.mem_support_iff.mpr hc0
  have hd_mem : f.natDegree ∈ f.support := Polynomial.mem_support_iff.mpr hcd
  have hne : (0 : ℕ) ≠ f.natDegree := by omega
  have hsub : ({0, f.natDegree} : Finset ℕ) ⊆ f.support := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact h0_mem
    · exact hd_mem
  have h1_0 : (1 : ℝ) ≤ |(f.coeff 0 : ℝ)| := by
    have h : (1 : ℤ) ≤ |f.coeff 0| := Int.one_le_abs hc0
    have h' : (1 : ℝ) ≤ ((|f.coeff 0| : ℤ) : ℝ) := by exact_mod_cast h
    rwa [Int.cast_abs] at h'
  have h1_d : (1 : ℝ) ≤ |(f.coeff f.natDegree : ℝ)| := by
    have h : (1 : ℤ) ≤ |f.coeff f.natDegree| := Int.one_le_abs hcd
    have h' : (1 : ℝ) ≤ ((|f.coeff f.natDegree| : ℤ) : ℝ) := by exact_mod_cast h
    rwa [Int.cast_abs] at h'
  calc
    (2 : ℝ) = 1 + 1 := by norm_num
    _ ≤ |(f.coeff 0 : ℝ)| + |(f.coeff f.natDegree : ℝ)| := add_le_add h1_0 h1_d
    _ = ∑ i ∈ ({0, f.natDegree} : Finset ℕ), |(f.coeff i : ℝ)| := by
        rw [Finset.sum_pair hne]
    _ ≤ coefficientNorm f :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

/-- Cauchy upper bound `‖z‖ ≤ coefficientNorm f` for every complex root `z ∈ ℂ` of an irreducible
integer polynomial `f` of degree `≥ 2`. -/
theorem norm_complex_root_le_coefficientNorm {f : ℤ[X]} (hd : 2 ≤ f.natDegree)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) {z : ℂ}
    (hz : Polynomial.aeval z f = 0) :
    ‖z‖ ≤ coefficientNorm f := by
  have h2 : 2 ≤ coefficientNorm f := two_le_coefficientNorm hd hf
  by_cases hz1 : ‖z‖ ≤ 1
  · linarith
  · have hz_gt1 : 1 < ‖z‖ := lt_of_not_ge hz1
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz_gt1
    have hf_ne : f ≠ 0 := fun h0 => by simp [h0] at hd
    set d := f.natDegree
    have hcd : f.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    have hd_mem : d ∈ f.support := Polynomial.mem_support_iff.mpr hcd
    have hEval : ∑ i ∈ f.support, (f.coeff i : ℂ) * z ^ i = 0 := by
      have h := hz
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h
      simpa only [eq_intCast] using h
    rw [← Finset.add_sum_erase f.support _ hd_mem] at hEval
    have hLeadEq : (f.coeff d : ℂ) * z ^ d =
        -(∑ i ∈ f.support.erase d, (f.coeff i : ℂ) * z ^ i) :=
      eq_neg_of_add_eq_zero_left hEval
    have hNormEq := congrArg norm hLeadEq
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_intCast] at hNormEq
    have hcd_ge1 : (1 : ℝ) ≤ |(f.coeff d : ℝ)| := by
      have h : (1 : ℤ) ≤ |f.coeff d| := Int.one_le_abs hcd
      have h' : (1 : ℝ) ≤ ((|f.coeff d| : ℤ) : ℝ) := by exact_mod_cast h
      rwa [Int.cast_abs] at h'
    have hSumLe :
        ‖∑ i ∈ f.support.erase d, (f.coeff i : ℂ) * z ^ i‖ ≤
          (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * ‖z‖ ^ (d - 1) := by
      calc
        ‖∑ i ∈ f.support.erase d, (f.coeff i : ℂ) * z ^ i‖
          ≤ ∑ i ∈ f.support.erase d, ‖(f.coeff i : ℂ) * z ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| * ‖z‖ ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, norm_pow, Complex.norm_intCast]
        _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| * ‖z‖ ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_ne : i ≠ d := (Finset.mem_erase.mp hi).1
            have hi_le : i ≤ d := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_erase.mp hi).2
            have hi_le1 : i ≤ d - 1 := by omega
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hz_gt1.le hi_le1) (abs_nonneg _)
        _ = (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * ‖z‖ ^ (d - 1) := by
            rw [Finset.sum_mul]
    have hPowSplit : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
      rw [← pow_succ', show d - 1 + 1 = d by omega]
    have hPowPos : 0 < ‖z‖ ^ (d - 1) := pow_pos hz_pos _
    have hMulLe : ‖z‖ * ‖z‖ ^ (d - 1) ≤
        (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * ‖z‖ ^ (d - 1) := by
      calc
        ‖z‖ * ‖z‖ ^ (d - 1)
          = 1 * ‖z‖ ^ d := by rw [one_mul, hPowSplit]
        _ ≤ |(f.coeff d : ℝ)| * ‖z‖ ^ d :=
            mul_le_mul_of_nonneg_right hcd_ge1 (pow_pos hz_pos d).le
        _ = ‖∑ i ∈ f.support.erase d, (f.coeff i : ℂ) * z ^ i‖ := hNormEq
        _ ≤ (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * ‖z‖ ^ (d - 1) := hSumLe
    have hz_le_erase : ‖z‖ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| :=
      le_of_mul_le_mul_right hMulLe hPowPos
    refine hz_le_erase.trans ?_
    unfold coefficientNorm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset d f.support)
      fun _ _ _ => abs_nonneg _

/-- Real Cauchy root bound `|α| ≤ coefficientNorm f`. -/
theorem abs_root_le_coefficientNorm {f : ℤ[X]} (hd : 2 ≤ f.natDegree)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ}
    (hα : Polynomial.aeval α f = 0) :
    |α| ≤ coefficientNorm f := by
  have hzC : Polynomial.aeval (α : ℂ) f = 0 := by
    have h := congrArg (algebraMap ℝ ℂ) hα
    rw [map_zero] at h
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h ⊢
    rw [← h, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [eq_intCast]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    norm_complex_root_le_coefficientNorm hd hf hzC

lemma rat_eval_ne_zero_of_irreducible_int {f : ℤ[X]} (hd : 2 ≤ f.natDegree)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (x₀ y₀ : ℤ) (_hy₀ : 0 < y₀) :
    Polynomial.aeval ((x₀ : ℝ) / (y₀ : ℝ)) f ≠ 0 := by
  intro h0
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  let rQ : ℚ := (x₀ : ℚ) / (y₀ : ℚ)
  have hRootQ : fQ.IsRoot rQ := by
    rw [Polynomial.IsRoot.def]
    have hReal : ((fQ.eval rQ : ℚ) : ℝ) = Polynomial.aeval ((x₀ : ℝ) / (y₀ : ℝ)) f := by
      dsimp only [fQ, rQ]
      rw [Polynomial.eval_map, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
        Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [eq_intCast]
    exact Rat.cast_injective (α := ℝ) (by rw [hReal, h0, Rat.cast_zero])
  have hdvd : Polynomial.X - Polynomial.C rQ ∣ fQ := Polynomial.dvd_iff_isRoot.mpr hRootQ
  rcases hdvd with ⟨Q, hQ⟩
  have hQ_ne : Q ≠ 0 := by
    intro hQ0; rw [hQ0, mul_zero] at hQ; exact hf.ne_zero hQ
  have hfQ_deg : fQ.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  rcases hf.isUnit_or_isUnit hQ with hu1 | hu2
  · have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu1
    rw [Polynomial.natDegree_X_sub_C] at h1
    omega
  · have h2 := Polynomial.natDegree_eq_zero_of_isUnit hu2
    have hdeg := congrArg Polynomial.natDegree hQ
    rw [hfQ_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero rQ) hQ_ne,
      Polynomial.natDegree_X_sub_C, h2] at hdeg
    omega

private lemma abs_pow_sub_pow_le {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) (hB : 1 ≤ B)
    (i d : ℕ) (hid : i ≤ d) (hd : 1 ≤ d) :
    |a ^ i - b ^ i| ≤ |a - b| * (i : ℝ) * B ^ (d - 1) := by
  have hB_nn : 0 ≤ B := zero_le_one.trans hB
  induction i with
  | zero =>
    simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.zero_add, pow_one, Nat.cast_one, mul_one]
      have h1 : (1 : ℝ) ≤ B ^ (d - 1) := one_le_pow₀ hB
      calc
        |a - b| = |a - b| * 1 := (mul_one _).symm
        _ ≤ |a - b| * B ^ (d - 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    · have hk_le : k ≤ d - 1 := by omega
      have hId : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
      have hak : |a ^ k| ≤ B ^ (d - 1) := by
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg a) ha k).trans (pow_le_pow_right₀ hB hk_le)
      have hStep2 :
          |b * (a ^ k - b ^ k)| ≤ |a - b| * (k : ℝ) * B ^ (d - 1) := by
        -- Use induction on k directly with B^(k-1) * B = B^k ≤ B^(d-1)
        have hSub : ∀ m : ℕ, |a ^ m - b ^ m| ≤ |a - b| * (m : ℝ) * B ^ (m - 1) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            by_cases hm0 : m = 0
            · subst hm0; simp
            · have hm_eq : a ^ (m + 1) - b ^ (m + 1) =
                  (a - b) * a ^ m + b * (a ^ m - b ^ m) := by ring
              have ham : |a ^ m| ≤ B ^ m := by
                rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg a) ha m
              have hbm_step : |b * (a ^ m - b ^ m)| ≤ |a - b| * (m : ℝ) * B ^ m := by
                rw [abs_mul]
                calc
                  |b| * |a ^ m - b ^ m|
                    ≤ B * (|a - b| * (m : ℝ) * B ^ (m - 1)) :=
                      mul_le_mul hb ihm (abs_nonneg _) hB_nn
                  _ = |a - b| * (m : ℝ) * (B * B ^ (m - 1)) := by ring
                  _ = |a - b| * (m : ℝ) * B ^ m := by
                      rw [← pow_succ', show m - 1 + 1 = m by omega]
              rw [hm_eq]
              calc
                |(a - b) * a ^ m + b * (a ^ m - b ^ m)|
                  ≤ |(a - b) * a ^ m| + |b * (a ^ m - b ^ m)| := abs_add_le _ _
                _ ≤ |a - b| * B ^ m + |a - b| * (m : ℝ) * B ^ m := by
                    rw [abs_mul]
                    exact add_le_add (mul_le_mul_of_nonneg_left ham (abs_nonneg _)) hbm_step
                _ = |a - b| * ((m + 1 : ℕ) : ℝ) * B ^ ((m + 1) - 1) := by
                    push_cast; ring
        rw [abs_mul]
        calc
          |b| * |a ^ k - b ^ k|
            ≤ B * (|a - b| * (k : ℝ) * B ^ (k - 1)) :=
              mul_le_mul hb (hSub k) (abs_nonneg _) hB_nn
          _ = |a - b| * (k : ℝ) * (B * B ^ (k - 1)) := by ring
          _ = |a - b| * (k : ℝ) * B ^ k := by
              rw [← pow_succ', show k - 1 + 1 = k by omega]
          _ ≤ |a - b| * (k : ℝ) * B ^ (d - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hk_le) (by positivity)
      rw [hId]
      calc
        |(a - b) * a ^ k + b * (a ^ k - b ^ k)|
          ≤ |(a - b) * a ^ k| + |b * (a ^ k - b ^ k)| := abs_add_le _ _
        _ ≤ |a - b| * B ^ (d - 1) + |a - b| * (k : ℝ) * B ^ (d - 1) := by
            rw [abs_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left hak (abs_nonneg _)) hStep2
        _ = |a - b| * ((k + 1 : ℕ) : ℝ) * B ^ (d - 1) := by
            push_cast; ring

/-- **Quantitative Pure-Kernel Algebraic Liouville Separation Bound**:
For every `f ∈ ℤ[X]` with `2 ≤ f.natDegree`, `Irreducible (f.map (Int.castRingHom ℚ))`, real root
`α ∈ ℝ`, and **every** `(x₀, y₀ : ℤ)` with `0 < y₀`,
`((f.natDegree : ℝ) * (2 * coefficientNorm f) ^ f.natDegree)⁻¹ * (y₀ : ℝ) ^ (-(f.natDegree : ℝ)) ≤ |α - x₀ / y₀|`. -/
theorem liouville_lower_bound_of_irreducible_int {f : ℤ[X]} (hd : 2 ≤ f.natDegree)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0)
    (x₀ y₀ : ℤ) (hy₀ : 0 < y₀) :
    ((f.natDegree : ℝ) * (2 * coefficientNorm f) ^ f.natDegree)⁻¹ *
        (y₀ : ℝ) ^ (-(f.natDegree : ℝ)) ≤
      |α - (x₀ : ℝ) / (y₀ : ℝ)| := by
  set d := f.natDegree
  set H := coefficientNorm f
  have hH_ge2 : 2 ≤ H := two_le_coefficientNorm hd hf
  have h2H_ge4 : 4 ≤ 2 * H := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hy₀_pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast hy₀
  have hy₀_ge1 : (1 : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast hy₀
  have hDenPos : 0 < (d : ℝ) * (2 * H) ^ d := mul_pos hd_pos (pow_pos (by linarith) d)
  have hDenGe1 : 1 ≤ (d : ℝ) * (2 * H) ^ d := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have h2 : (1 : ℝ) ≤ (2 * H) ^ d := one_le_pow₀ (by linarith)
    nlinarith
  have hyPowGe1 : 1 ≤ (y₀ : ℝ) ^ d := one_le_pow₀ hy₀_ge1
  by_cases hfar : 1 ≤ |α - (x₀ : ℝ) / (y₀ : ℝ)|
  · have hLhsLe1 :
        ((d : ℝ) * (2 * H) ^ d)⁻¹ * (y₀ : ℝ) ^ (-(d : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hy₀_pos.le, Real.rpow_natCast]
      have h1 : ((d : ℝ) * (2 * H) ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hDenGe1
      have h2 : ((y₀ : ℝ) ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hyPowGe1
      nlinarith [inv_nonneg.mpr hDenPos.le, inv_nonneg.mpr (pow_pos hy₀_pos d).le]
    exact hLhsLe1.trans hfar
  · have hclose : |α - (x₀ : ℝ) / (y₀ : ℝ)| < 1 := lt_of_not_ge hfar
    set r : ℝ := (x₀ : ℝ) / (y₀ : ℝ)
    have hα_le : |α| ≤ 2 * H := (abs_root_le_coefficientNorm hd hf hα).trans (by linarith)
    have hr_le : |r| ≤ 2 * H := by
      have hsub : |r| - |α| ≤ |α - r| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub r α
      linarith [abs_root_le_coefficientNorm hd hf hα]
    have hNe : Polynomial.aeval r f ≠ 0 := rat_eval_ne_zero_of_irreducible_int hd hf x₀ y₀ hy₀
    -- 1. Integrality lower bound: 1 ≤ y₀^d * |aeval r f|
    let N : ℤ := ∑ i ∈ f.support, f.coeff i * x₀ ^ i * y₀ ^ (d - i)
    have hN_eq : (y₀ : ℝ) ^ d * Polynomial.aeval r f = (N : ℝ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      dsimp only [N, r]
      push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ d := Polynomial.le_natDegree_of_mem_supp i hi
      have hpow : (y₀ : ℝ) ^ d = (y₀ : ℝ) ^ i * (y₀ : ℝ) ^ (d - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      rw [div_pow, hpow]
      have hyi_ne : (y₀ : ℝ) ^ i ≠ 0 := (pow_pos hy₀_pos i).ne'
      simp only [eq_intCast]
      field_simp [hyi_ne]
    have hN_ne : N ≠ 0 := by
      intro hN0
      have hmul : (y₀ : ℝ) ^ d * Polynomial.aeval r f ≠ 0 :=
        mul_ne_zero (pow_pos hy₀_pos d).ne' hNe
      rw [hN_eq, hN0, Int.cast_zero] at hmul
      exact hmul rfl
    have hIntGe1 : (1 : ℝ) ≤ (y₀ : ℝ) ^ d * |Polynomial.aeval r f| := by
      have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
      have h2 : (1 : ℝ) ≤ ((|N| : ℤ) : ℝ) := by exact_mod_cast h1
      rw [Int.cast_abs, ← hN_eq, abs_mul, abs_of_pos (pow_pos hy₀_pos d)] at h2
      exact h2
    -- 2. Polynomial Lipschitz upper bound: |aeval r f| ≤ |α - r| * d * (2 * H)^d
    have hLip : |Polynomial.aeval r f| ≤ |α - r| * ((d : ℝ) * (2 * H) ^ d) := by
      have hDiff :
          Polynomial.aeval r f =
            ∑ i ∈ f.support, (f.coeff i : ℝ) * (r ^ i - α ^ i) := by
        have hSub : Polynomial.aeval r f = Polynomial.aeval r f - Polynomial.aeval α f := by
          rw [hα, sub_zero]
        rw [hSub, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
          Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [eq_intCast]
        ring
      rw [hDiff]
      calc
        |∑ i ∈ f.support, (f.coeff i : ℝ) * (r ^ i - α ^ i)|
          ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ) * (r ^ i - α ^ i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ f.support, |(f.coeff i : ℝ)| * |r ^ i - α ^ i| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * (|α - r| * (d : ℝ) * (2 * H) ^ (d - 1)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ d := Polynomial.le_natDegree_of_mem_supp i hi
            have hi_cast : (i : ℝ) ≤ (d : ℝ) := by exact_mod_cast hi_le
            have hpow_le :=
              abs_pow_sub_pow_le hr_le hα_le (by linarith : 1 ≤ 2 * H) i d hi_le (by omega)
            rw [abs_sub_comm r α] at hpow_le
            refine mul_le_mul_of_nonneg_left (hpow_le.trans ?_) (abs_nonneg _)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hi_cast (abs_nonneg _))
              (pow_nonneg (by linarith) _)
        _ = H * (|α - r| * (d : ℝ) * (2 * H) ^ (d - 1)) := by
            rw [← Finset.sum_mul]; rfl
        _ ≤ (2 * H) * (|α - r| * (d : ℝ) * (2 * H) ^ (d - 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = |α - r| * ((d : ℝ) * ((2 * H) * (2 * H) ^ (d - 1))) := by ring
        _ = |α - r| * ((d : ℝ) * (2 * H) ^ d) := by
            rw [← pow_succ', show d - 1 + 1 = d by omega]
    -- 3. Combine (1) and (2)
    rw [Real.rpow_neg hy₀_pos.le, Real.rpow_natCast]
    have hComb :
        1 ≤ |α - r| * (((d : ℝ) * (2 * H) ^ d) * (y₀ : ℝ) ^ d) := by
      calc
        (1 : ℝ) ≤ (y₀ : ℝ) ^ d * |Polynomial.aeval r f| := hIntGe1
        _ ≤ (y₀ : ℝ) ^ d * (|α - r| * ((d : ℝ) * (2 * H) ^ d)) :=
            mul_le_mul_of_nonneg_left hLip (pow_pos hy₀_pos d).le
        _ = |α - r| * (((d : ℝ) * (2 * H) ^ d) * (y₀ : ℝ) ^ d) := by ring
    have hProdPos : 0 < ((d : ℝ) * (2 * H) ^ d) * (y₀ : ℝ) ^ d :=
      mul_pos hDenPos (pow_pos hy₀_pos d)
    rw [← mul_inv, inv_eq_one_div, div_le_iff₀' hProdPos]
    simpa only [mul_comm] using hComb

/-! ## Section 3: Unconditional Non-Coprime & `x = 0` Deduction `RidoutWith C → EffectiveRothWith` -/

/-- Explicit schedule converting any `RidoutWith C` schedule into a full (non-coprime, `x = 0`-inclusive)
`EffectiveRothWith` schedule. -/
def rothFromRidoutSchedule (C : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  (d + 2) * (C d n + 2 * d + 4)

/-- **Unconditional Cross-File Reduction `RidoutWith C → EffectiveRothWith (rothFromRidoutSchedule C)`**:
For **every** schedule `C : ℕ → ℕ → ℕ`, `RidoutWith C` unconditionally implies
`EffectiveRothWith (rothFromRidoutSchedule C)` across all integer pairs `(x, y)` (`0 < y`),
eliminating both `x ≠ 0` and `IsCoprime x y`. -/
theorem ridoutWith_implies_effectiveRothWith {C : ℕ → ℕ → ℕ} (hRid : RidoutWith C) :
    EffectiveRothWith (rothFromRidoutSchedule C) := by
  intro n f hd hf α hα x y hy hLogY
  set d := f.natDegree
  set H := coefficientNorm f
  have hH_ge2 : 2 ≤ H := two_le_coefficientNorm hd hf
  have hLogH_nn : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  have hBasePos : 0 < 1 + Real.log H := by linarith
  let g : ℕ := Int.gcd x y
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right x hy.ne'
  have hg_dvd_x : (g : ℤ) ∣ x := Int.gcd_dvd_left x y
  have hg_dvd_y : (g : ℤ) ∣ y := Int.gcd_dvd_right x y
  let x₀ : ℤ := x / (g : ℤ)
  let y₀ : ℤ := y / (g : ℤ)
  have hx_eq : x = (g : ℤ) * x₀ := (Int.mul_ediv_cancel' hg_dvd_x).symm
  have hy_eq : y = (g : ℤ) * y₀ := (Int.mul_ediv_cancel' hg_dvd_y).symm
  have hy₀_pos : 0 < y₀ := by
    have hgZ_pos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
    exact pos_of_mul_pos_right (hy_eq ▸ hy) hgZ_pos.le
  have hy₀_le_y : y₀ ≤ y := by
    have hg_ge1 : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg_pos
    calc
      y₀ = 1 * y₀ := (one_mul y₀).symm
      _ ≤ (g : ℤ) * y₀ := mul_le_mul_of_nonneg_right hg_ge1 hy₀_pos.le
      _ = y := hy_eq.symm
  have hRatEq : (x : ℝ) / (y : ℝ) = (x₀ : ℝ) / (y₀ : ℝ) := by
    have hgR_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hxR : (x : ℝ) = (g : ℝ) * (x₀ : ℝ) := by exact_mod_cast hx_eq
    have hyR : (y : ℝ) = (g : ℝ) * (y₀ : ℝ) := by exact_mod_cast hy_eq
    rw [hxR, hyR, mul_div_mul_left _ _ hgR_ne]
  have hCop₀ : IsCoprime x₀ y₀ := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hmul_gcd : g * Int.gcd x₀ y₀ = Int.gcd x y := by
      calc
        g * Int.gcd x₀ y₀ = ((g : ℤ).natAbs) * Int.gcd x₀ y₀ := by simp
        _ = Int.gcd ((g : ℤ) * x₀) ((g : ℤ) * y₀) := (Int.gcd_mul_left (g : ℤ) x₀ y₀).symm
        _ = Int.gcd x y := by rw [← hx_eq, ← hy_eq]
    have hmul1 : g * Int.gcd x₀ y₀ = g * 1 := by simpa [g] using hmul_gcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul1
  rw [hRatEq]
  by_cases hAbove :
      x₀ ≠ 0 ∧ (C d n : ℝ) * (1 + Real.log H) ≤ Real.log (y₀ : ℝ)
  · -- Above threshold with x₀ ≠ 0: apply RidoutWith C at S = ∅
    have hRid0 := hRid d n hd f rfl hf α hα ∅ (by simp) x₀ y₀ hAbove.1 hy₀_pos hCop₀
      (by simpa [logSum] using hAbove.2)
    simp only [Finset.prod_empty, mul_one] at hRid0
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
    have hy₀R_pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast hy₀_pos
    have hy₀R_le : (y₀ : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy₀_le_y
    have hExpNeg : -(2 : ℝ) - 1 / ((n : ℝ) + 1) ≤ 0 := by
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hRpowLe :
        (y : ℝ) ^ (-(2 : ℝ) - 1 / ((n : ℝ) + 1)) ≤
          (y₀ : ℝ) ^ (-(2 : ℝ) - 1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_nonpos hy₀R_pos hy₀R_le hExpNeg
    have hRatCast : ((x₀ : ℚ) / (y₀ : ℚ) : ℝ) = (x₀ : ℝ) / (y₀ : ℝ) := by push_cast; rfl
    exact hRpowLe.trans_lt hRid0
  · -- Sub-threshold y₀ or x₀ = 0: apply quantitative Liouville lower bound
    have hLogY₀_le : Real.log (y₀ : ℝ) ≤ (C d n : ℝ) * (1 + Real.log H) := by
      by_cases hx₀ : x₀ = 0
      · have hx0 : x = 0 := by rw [hx_eq, hx₀, mul_zero]
        have hg_eq : g = y.natAbs := by simp [g, hx0]
        have hy_nat : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy.le
        have hy₀_one : y₀ = 1 := by
          dsimp only [y₀]
          rw [hg_eq, hy_nat, Int.ediv_self hy.ne']
        rw [hy₀_one, Int.cast_one, Real.log_one]
        exact mul_nonneg (Nat.cast_nonneg _) hBasePos.le
      · have hNotLe : ¬ (C d n : ℝ) * (1 + Real.log H) ≤ Real.log (y₀ : ℝ) :=
          fun h => hAbove ⟨hx₀, h⟩
        exact le_of_not_ge hNotLe
    have hLiouv := liouville_lower_bound_of_irreducible_int hd hf hα x₀ y₀ hy₀_pos
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
    have hy₀R_pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast hy₀_pos
    have hLog2_le1 : Real.log 2 ≤ 1 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa using Real.log_le_log (by norm_num) h1
    have hLogDenLe :
        Real.log ((d : ℝ) * (2 * H) ^ d) ≤ (2 * (d : ℝ) + 1) * (1 + Real.log H) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have h2H_pos : 0 < 2 * H := by linarith
      rw [Real.log_mul hd_pos.ne' (pow_pos h2H_pos d).ne', Real.log_pow,
        Real.log_mul (by norm_num) (by linarith)]
      have hLogD : Real.log (d : ℝ) ≤ (d : ℝ) :=
        (Real.log_le_sub_one_of_pos hd_pos).trans (by linarith)
      nlinarith
    have hExpBound :
        Real.log ((d : ℝ) * (2 * H) ^ d) + (d : ℝ) * Real.log (y₀ : ℝ) <
          2 * Real.log (y : ℝ) := by
      have hSchedule :
          ((d : ℝ) + 2) * ((C d n : ℝ) + 2 * (d : ℝ) + 4) * (1 + Real.log H) ≤
            Real.log (y : ℝ) := by
        simpa only [rothFromRidoutSchedule, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hLogY
      have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hC_nn : (0 : ℝ) ≤ (C d n : ℝ) := Nat.cast_nonneg _
      have hMulY₀ :
          (d : ℝ) * Real.log (y₀ : ℝ) ≤ ((d : ℝ) * (C d n : ℝ)) * (1 + Real.log H) := by
        calc
          (d : ℝ) * Real.log (y₀ : ℝ) ≤ (d : ℝ) * ((C d n : ℝ) * (1 + Real.log H)) :=
            mul_le_mul_of_nonneg_left hLogY₀_le (by linarith)
          _ = ((d : ℝ) * (C d n : ℝ)) * (1 + Real.log H) := by ring
      have hQuad :
          (2 * (d : ℝ) + 1) + (d : ℝ) * (C d n : ℝ) <
            2 * (((d : ℝ) + 2) * ((C d n : ℝ) + 2 * (d : ℝ) + 4)) := by
        nlinarith
      have hMulBase := mul_lt_mul_of_pos_right hQuad hBasePos
      linarith
    have hStrictInv :
        (y : ℝ) ^ (-(2 : ℝ)) <
          ((d : ℝ) * (2 * H) ^ d)⁻¹ * (y₀ : ℝ) ^ (-(d : ℝ)) := by
      rw [Real.rpow_def_of_pos hy_pos, Real.rpow_def_of_pos hy₀R_pos]
      have hDenPos : 0 < (d : ℝ) * (2 * H) ^ d := by
        exact mul_pos (by exact_mod_cast (by omega : 0 < d)) (pow_pos (by linarith) d)
      have hInvExp :
          ((d : ℝ) * (2 * H) ^ d)⁻¹ = Real.exp (-Real.log ((d : ℝ) * (2 * H) ^ d)) := by
        rw [Real.exp_neg, Real.exp_log hDenPos]
      rw [hInvExp, ← Real.exp_add]
      refine Real.exp_lt_exp.mpr ?_
      linarith
    have hy_ge1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    have hRpowStep :
        (y : ℝ) ^ (-(2 : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (y : ℝ) ^ (-(2 : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hy_ge1 ?_
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact (hRpowStep.trans_lt hStrictInv).trans_le hLiouv

/-- Direct specialization of `ridoutWith_implies_effectiveRothWith` to `EffectiveRidoutStatement`. -/
theorem effectiveRidout_implies_effectiveRothWith (h : EffectiveRidoutStatement) :
    EffectiveRothWith (rothFromRidoutSchedule ridoutExplicit) :=
  ridoutWith_implies_effectiveRothWith h

/-! ## Section 4: Effective Mahler–Ridout `S`-Unit Linear Form Growth and Gap Height Bound -/

/-- Exact `p`-adic norm product collapse for `S`-supported nonzero integers: if all prime factors
of `m.natAbs` belong to `S` (`∀ l ∈ S, l.Prime`), then
`∏ l ∈ S, (padicNorm l (m : ℚ) : ℝ) = |(m : ℝ)|⁻¹`. -/
theorem prod_padicNorm_eq_inv_of_primeFactors_subset {m : ℤ} (hm : m ≠ 0)
    {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    (hSub : m.natAbs.primeFactors ⊆ S) :
    (∏ l ∈ S, ((padicNorm l (m : ℚ) : ℚ) : ℝ)) = |(m : ℝ)|⁻¹ := by
  set n := m.natAbs
  have hn_ne : n ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have hEach : ∀ l ∈ S, ((padicNorm l (m : ℚ) : ℚ) : ℝ) = ((l : ℝ) ^ (n.factorization l))⁻¹ := by
    intro l hl
    have : Fact l.Prime := ⟨hS l hl⟩
    have hmQ_ne : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
    rw [padicNorm.eq_zpow_of_nonzero hmQ_ne, padicValRat.of_int]
    push_cast
    rw [zpow_neg, zpow_natCast]
    change ((l : ℝ) ^ padicValNat l n)⁻¹ = ((l : ℝ) ^ (n.factorization l))⁻¹
    rw [Nat.factorization_def n (hS l hl)]
  rw [Finset.prod_congr rfl hEach, Finset.prod_inv_distrib]
  have hOutside :
      (∏ l ∈ S, (l : ℝ) ^ (n.factorization l)) =
        ∏ l ∈ n.primeFactors, (l : ℝ) ^ (n.factorization l) := by
    symm
    refine Finset.prod_subset hSub fun l _ hlNot => ?_
    have h0 : n.factorization l = 0 := Finsupp.notMem_support_iff.mp (by
      rwa [Nat.support_factorization])
    rw [h0, pow_zero]
  rw [hOutside]
  have hNatProd : (∏ l ∈ n.primeFactors, l ^ (n.factorization l)) = n :=
    (Nat.prod_factorization_eq_prod_primeFactors (fun p k => p ^ k)).symm.trans
      (Nat.prod_factorization_pow_eq_self hn_ne)
  have hCastProd : (∏ l ∈ n.primeFactors, (l : ℝ) ^ (n.factorization l)) = (n : ℝ) := by
    exact_mod_cast hNatProd
  have hn_abs : (n : ℝ) = |(m : ℝ)| := by
    dsimp only [n]
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hCastProd, hn_abs]

/-- **Mahler–Ridout `S`-Unit Linear Form Growth**:
Under `RidoutBound d ε C`, every coprime `S`-unit pair `(x, y)` (`x ≠ 0`, `0 < y`,
`x.natAbs.primeFactors ⊆ S`, `y.natAbs.primeFactors ⊆ S`) satisfying
`C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y` obeys
`|(x : ℝ)| * (y : ℝ) ^ (-ε) < |(x : ℝ) - α * (y : ℝ)|`. -/
theorem ridoutBound_s_unit_linear_form_growth {d : ℕ} {ε C : ℝ} (hRid : RidoutBound d ε C)
    {f : ℤ[X]} (hdf : f.natDegree = d) (hf : Irreducible (f.map (Int.castRingHom ℚ)))
    {α : ℝ} (hα : Polynomial.aeval α f = 0)
    {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    {x y : ℤ} (hx : x ≠ 0) (hy : 0 < y) (hcop : IsCoprime x y)
    (hxS : x.natAbs.primeFactors ⊆ S) (hyS : y.natAbs.primeFactors ⊆ S)
    (hLogY : C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y) :
    |(x : ℝ)| * (y : ℝ) ^ (-ε) < |(x : ℝ) - α * (y : ℝ)| := by
  have hApp := hRid f hdf hf α hα S hS x y hx hy hcop hLogY
  have hProdSplit :
      (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) =
        (|(x : ℝ)| * (y : ℝ))⁻¹ := by
    have hCast :
        (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) =
          (∏ l ∈ S, ((padicNorm l (x : ℚ) : ℚ) : ℝ)) *
            (∏ l ∈ S, ((padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => by push_cast; rfl
    rw [hCast, prod_padicNorm_eq_inv_of_primeFactors_subset hx hS hxS,
      prod_padicNorm_eq_inv_of_primeFactors_subset hy.ne' hS hyS]
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
    rw [abs_of_pos hy_pos, mul_inv]
  rw [hProdSplit] at hApp
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hx_abs_pos : (0 : ℝ) < |(x : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx)
  have hRpowSplit : (y : ℝ) ^ (-2 - ε) = (y : ℝ) ^ (-(2 : ℝ)) * (y : ℝ) ^ (-ε) := by
    rw [show (-2 - ε : ℝ) = -(2 : ℝ) + (-ε) by ring, Real.rpow_add hy_pos]
  have hy_neg2 : (y : ℝ) ^ (-(2 : ℝ)) = ((y : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hy_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hRpowSplit, hy_neg2] at hApp
  have hAbsLinear : |α - (x : ℝ) / (y : ℝ)| * (y : ℝ) = |(x : ℝ) - α * (y : ℝ)| := by
    have hEq : (α - (x : ℝ) / (y : ℝ)) * (y : ℝ) = -((x : ℝ) - α * (y : ℝ)) := by
      field_simp [hy_pos.ne']; ring
    calc
      |α - (x : ℝ) / (y : ℝ)| * (y : ℝ)
        = |α - (x : ℝ) / (y : ℝ)| * |(y : ℝ)| := by rw [abs_of_pos hy_pos]
      _ = |(α - (x : ℝ) / (y : ℝ)) * (y : ℝ)| := (abs_mul _ _).symm
      _ = |-((x : ℝ) - α * (y : ℝ))| := by rw [hEq]
      _ = |(x : ℝ) - α * (y : ℝ)| := abs_neg _
  have hMulBoth := mul_lt_mul_of_pos_right hApp (mul_pos hx_abs_pos (pow_pos hy_pos 2))
  have hLhsEq :
      ((y : ℝ) ^ 2)⁻¹ * (y : ℝ) ^ (-ε) * (|(x : ℝ)| * (y : ℝ) ^ 2) =
        |(x : ℝ)| * (y : ℝ) ^ (-ε) := by
    field_simp [hy_pos.ne']
  have hRhsEq :
      |α - (x : ℝ) / (y : ℝ)| * (|(x : ℝ)| * (y : ℝ))⁻¹ * (|(x : ℝ)| * (y : ℝ) ^ 2) =
        |(x : ℝ) - α * (y : ℝ)| := by
    have hSimp :
        |α - (x : ℝ) / (y : ℝ)| * (|(x : ℝ)| * (y : ℝ))⁻¹ * (|(x : ℝ)| * (y : ℝ) ^ 2) =
          |α - (x : ℝ) / (y : ℝ)| * (y : ℝ) := by
      field_simp [hx_abs_pos.ne', hy_pos.ne']
    rw [hSimp, hAbsLinear]
  rwa [hLhsEq, hRhsEq] at hMulBoth

/-- **Effective Height Bound for Algebraic `S`-Unit Linear Gap Inequalities from `EffectiveRidout`**:
Assuming `EffectiveRidoutStatement`, for every irreducible `f ∈ ℤ[X]` of degree `d ≥ 2` with real
root `α ≠ 0`, every prime set `S`, every gap bound `1 ≤ M`, and every coprime `S`-unit pair
`(x, y)` (`x ≠ 0`, `0 < y`, `x.natAbs.primeFactors ⊆ S`, `y.natAbs.primeFactors ⊆ S`) satisfying
`|(x : ℝ) - α * (y : ℝ)| ≤ M`,
`Real.log (y : ℝ) ≤ max ((ridoutExplicit f.natDegree 1 : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S)) (2 * Real.log (2 * M / min |α| 1))`. -/
theorem effectiveRidout_implies_s_unit_gap_bound (hRid : EffectiveRidoutStatement)
    {f : ℤ[X]} (hd : 2 ≤ f.natDegree) (hf : Irreducible (f.map (Int.castRingHom ℚ)))
    {α : ℝ} (hα : Polynomial.aeval α f = 0)
    {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    {M : ℝ} (hM : 1 ≤ M)
    {x y : ℤ} (hx : x ≠ 0) (hy : 0 < y) (hcop : IsCoprime x y)
    (hxS : x.natAbs.primeFactors ⊆ S) (hyS : y.natAbs.primeFactors ⊆ S)
    (hGap : |(x : ℝ) - α * (y : ℝ)| ≤ M) :
    Real.log (y : ℝ) ≤
      max ((ridoutExplicit f.natDegree 1 : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S))
        (2 * Real.log (2 * M / min |α| 1)) := by
  have hα_ne : α ≠ 0 := fun h0 => irr_int_coeff_zero_ne_zero hd hf (by
    have h := hα
    rw [h0, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at h
    exact Int.cast_injective (α := ℝ) (by simpa only [eq_intCast, Int.cast_zero] using h))
  set μ : ℝ := min |α| 1
  have hμ_pos : 0 < μ := lt_min (abs_pos.mpr hα_ne) zero_lt_one
  have hμ_le1 : μ ≤ 1 := min_le_right _ _
  have hμ_le_α : μ ≤ |α| := min_le_left _ _
  by_contra hGt
  have hGt1 : (ridoutExplicit f.natDegree 1 : ℝ) *
      (1 + Real.log (coefficientNorm f) + logSum S) < Real.log (y : ℝ) :=
    (le_max_left _ _).trans_lt (lt_of_not_ge hGt)
  have hGt2 : 2 * Real.log (2 * M / μ) < Real.log (y : ℝ) :=
    (le_max_right _ _).trans_lt (lt_of_not_ge hGt)
  have hGrowth :=
    ridoutBound_s_unit_linear_form_growth (hRid f.natDegree 1 hd) rfl hf hα hS hx hy hcop
      hxS hyS hGt1.le
  -- Note t = 1 gives ε = 1 / 2
  have hEps : (-(1 / (((1 : ℕ) : ℝ) + 1)) : ℝ) = -(1 / 2 : ℝ) := by push_cast; norm_num
  rw [hEps] at hGrowth
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hLogRatioPos : 0 < 2 * M / μ := div_pos (by linarith) hμ_pos
  have hy_half_gt : 2 * M / μ < (y : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hy_pos, ← Real.exp_log hLogRatioPos]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hy_gt : 2 * M / μ < (y : ℝ) := by
    have hy_ge1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    exact hy_half_gt.trans_le (Real.rpow_le_self_of_one_le hy_ge1 (by norm_num))
  -- Lower bound |(x : ℝ)| ≥ |α| * y - M ≥ μ * y - M > (μ / 2) * y
  have hx_lower : (μ / 2) * (y : ℝ) < |(x : ℝ)| := by
    have hTri : |α| * (y : ℝ) - |(x : ℝ)| ≤ |(x : ℝ) - α * (y : ℝ)| := by
      have h1 : |α * (y : ℝ)| - |(x : ℝ)| ≤ |α * (y : ℝ) - (x : ℝ)| :=
        abs_sub_abs_le_abs_sub _ _
      rwa [abs_mul, abs_of_pos hy_pos, abs_sub_comm] at h1
    have hMy : 2 * M < (y : ℝ) * μ := (div_lt_iff₀ hμ_pos).mp hy_gt
    have hαy : μ * (y : ℝ) ≤ |α| * (y : ℝ) := mul_le_mul_of_nonneg_right hμ_le_α hy_pos.le
    linarith
  have hPowId : (y : ℝ) * (y : ℝ) ^ (-(1 / 2 : ℝ)) = (y : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      (y : ℝ) * (y : ℝ) ^ (-(1 / 2 : ℝ)) = (y : ℝ) ^ (1 : ℝ) * (y : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_one]
      _ = (y : ℝ) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hy_pos _ _).symm
      _ = (y : ℝ) ^ (1 / 2 : ℝ) := by norm_num
  have hLhsGtM : M < |(x : ℝ)| * (y : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc
      M = (μ / 2) * (2 * M / μ) := by field_simp [hμ_pos.ne']
      _ < (μ / 2) * (y : ℝ) ^ (1 / 2 : ℝ) :=
          mul_lt_mul_of_pos_left hy_half_gt (by positivity)
      _ = ((μ / 2) * (y : ℝ)) * (y : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [mul_assoc, hPowId]
      _ < |(x : ℝ)| * (y : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_lt_mul_of_pos_right hx_lower (Real.rpow_pos_of_pos hy_pos _)
  linarith

/-! ## Section 5: Unconditional All-Degree (`2 ≤ d`) Refutation of `RidoutBound d ε C` for `ε ≤ 0` -/

private lemma exists_pow_two_bracket {R : ℝ} (hR : 1 ≤ R) :
    ∃ a : ℕ, (2 : ℝ) ^ a ≤ R ∧ R < (2 : ℝ) ^ (a + 1) := by
  obtain ⟨N, hRN⟩ := exists_nat_gt R
  have hExists : ∃ k : ℕ, R < (2 : ℝ) ^ k := by
    refine ⟨N, hRN.trans_le ?_⟩
    exact_mod_cast Nat.lt_two_pow_self.le
  classical
  let m := Nat.find hExists
  have hm_spec : R < (2 : ℝ) ^ m := Nat.find_spec hExists
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0, pow_zero] at hm_spec
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have hnot : ¬ R < (2 : ℝ) ^ (m - 1) := Nat.find_min hExists (by omega)
    exact le_of_not_gt hnot
  · rwa [show m - 1 + 1 = m by omega]

/-- For **every** irreducible polynomial `f ∈ ℤ[X]` of degree `d ≥ 2` admitting a real root `α ∈ ℝ`,
**every** `ε ≤ 0`, and **every** `C : ℝ`, `RidoutBound d ε C` fails on `S = {2, 3}` with
`y = 3 ^ b` and dyadic numerator `x ∈ {± 2 ^ a, ± 2 ^ (a + 1)}`. -/
theorem not_ridoutBound_of_real_root_and_nonpos {d : ℕ} (hd : 2 ≤ d)
    {f : ℤ[X]} (hdf : f.natDegree = d) (hf : Irreducible (f.map (Int.castRingHom ℚ)))
    {α : ℝ} (hα : Polynomial.aeval α f = 0)
    {ε : ℝ} (hε : ε ≤ 0) (C : ℝ) :
    ¬ RidoutBound d ε C := by
  intro hRid
  have hd' : 2 ≤ f.natDegree := hdf ▸ hd
  have hα_ne : α ≠ 0 := fun h0 => irr_int_coeff_zero_ne_zero hd' hf (by
    have h := hα
    rw [h0, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at h
    exact Int.cast_injective (α := ℝ) (by simpa only [eq_intCast, Int.cast_zero] using h))
  have hα_abs_pos : 0 < |α| := abs_pos.mpr hα_ne
  let S : Finset ℕ := {2, 3}
  have hS_prime : ∀ l ∈ S, l.Prime := by
    intro l hl
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  have hLog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  -- Pick b ≥ 1 large enough that b * log 3 ≥ C * (1 + log ‖f‖₁ + logSum S) and |α| * 3^b ≥ 1
  let T_thresh : ℝ :=
    max (C * (1 + Real.log (coefficientNorm f) + logSum S)) (Real.log (1 / |α|) + 1)
  obtain ⟨b, hb_gt⟩ := exists_nat_gt (max 1 (T_thresh / Real.log 3))
  have hb_pos : 1 ≤ b := by
    have h1 : (1 : ℝ) < (b : ℝ) := (le_max_left _ _).trans_lt hb_gt
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (b : ℝ))
  have hb_log : T_thresh < (b : ℝ) * Real.log 3 :=
    (div_lt_iff₀ hLog3_pos).mp ((le_max_right _ _).trans_lt hb_gt)
  let y : ℤ := (3 : ℤ) ^ b
  have hy_pos : 0 < y := pow_pos (by norm_num) b
  have hyR : (y : ℝ) = (3 : ℝ) ^ b := by dsimp only [y]; push_cast; rfl
  have hLogY_eq : Real.log (y : ℝ) = (b : ℝ) * Real.log 3 := by
    rw [hyR, Real.log_pow]
  have hThresh : C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log (y : ℝ) := by
    rw [hLogY_eq]
    exact ((le_max_left _ _).trans hb_log.le)
  have hR_ge1 : 1 ≤ |α| * (3 : ℝ) ^ b := by
    have hMax2 : Real.log (1 / |α|) + 1 ≤ T_thresh := le_max_right _ _
    have hLogInv : Real.log (1 / |α|) < (b : ℝ) * Real.log 3 := by linarith
    have hExp := Real.exp_lt_exp.mpr hLogInv
    rw [Real.exp_log (div_pos zero_lt_one hα_abs_pos), ← hLogY_eq,
      Real.exp_log (by rw [hyR]; positivity), hyR] at hExp
    have hMul := (div_lt_iff₀ hα_abs_pos).mp hExp
    linarith
  obtain ⟨a, ha_lo, ha_hi⟩ := exists_pow_two_bracket hR_ge1
  set R : ℝ := |α| * (3 : ℝ) ^ b
  -- Choose k = a if R ≤ (3/2) * 2^a, else a + 1, so |R - 2^k| ≤ (1/2) * 2^k
  let k : ℕ := if R ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ a then a else a + 1
  have hk_close : |R - (2 : ℝ) ^ k| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ k := by
    dsimp only [k]
    split_ifs with hle
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · have hgt : (3 / 2 : ℝ) * (2 : ℝ) ^ a < R := lt_of_not_ge hle
      have hpow1 : (2 : ℝ) ^ (a + 1) = 2 * (2 : ℝ) ^ a := by ring
      rw [abs_of_neg (by linarith)]
      linarith
  let x : ℤ := if 0 ≤ α then (2 : ℤ) ^ k else -((2 : ℤ) ^ k)
  have hx_ne : x ≠ 0 := by
    dsimp only [x]
    split_ifs
    · exact (pow_pos (by norm_num : (0 : ℤ) < 2) k).ne'
    · exact neg_ne_zero.mpr (pow_pos (by norm_num : (0 : ℤ) < 2) k).ne'
  have hcop : IsCoprime x y := by
    have hcop_pos : IsCoprime ((2 : ℤ) ^ k) ((3 : ℤ) ^ b) :=
      (show IsCoprime (2 : ℤ) (3 : ℤ) from ⟨-1, 1, by norm_num⟩).pow
    dsimp only [x, y]
    split_ifs
    · exact hcop_pos
    · exact hcop_pos.neg_left
  -- Compute p-adic product on S = {2, 3}: |x|_2 |y|_2 * |x|_3 |y|_3 = 2^(-k) * 3^(-b)
  have hPadic :
      (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) =
        ((2 : ℝ) ^ k)⁻¹ * ((3 : ℝ) ^ b)⁻¹ := by
    have hx_sub : x.natAbs.primeFactors ⊆ S := by
      have hx_nat : x.natAbs = 2 ^ k := by
        dsimp only [x]
        split_ifs <;> simp
      rw [hx_nat]
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p = 2 := (Nat.Prime.dvd_of_dvd_pow hp_prime hp_dvd |>
        (Nat.dvd_prime Nat.prime_two).mp).resolve_left hp_prime.ne_one
      subst hp2; simp [S]
    have hy_sub : y.natAbs.primeFactors ⊆ S := by
      have hy_nat : y.natAbs = 3 ^ b := by dsimp only [y]; simp
      rw [hy_nat]
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hp3 : p = 3 := (Nat.Prime.dvd_of_dvd_pow hp_prime hp_dvd |>
        (Nat.dvd_prime Nat.prime_three).mp).resolve_left hp_prime.ne_one
      subst hp3; simp [S]
    have hSplit :
        (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) =
          (∏ l ∈ S, ((padicNorm l (x : ℚ) : ℚ) : ℝ)) *
            (∏ l ∈ S, ((padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun _ _ => by push_cast; rfl
    rw [hSplit, prod_padicNorm_eq_inv_of_primeFactors_subset hx_ne hS_prime hx_sub,
      prod_padicNorm_eq_inv_of_primeFactors_subset hy_pos.ne' hS_prime hy_sub]
    have hx_abs : |(x : ℝ)| = (2 : ℝ) ^ k := by
      dsimp only [x]
      split_ifs <;> push_cast <;> simp [abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k)]
    rw [hx_abs, hyR, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 3) b)]
  -- Archimedean distance |α - x / y| = |R - 2^k| / 3^b
  have hArch : |α - (x : ℝ) / (y : ℝ)| = |R - (2 : ℝ) ^ k| / (3 : ℝ) ^ b := by
    have hy3_pos : (0 : ℝ) < (3 : ℝ) ^ b := pow_pos (by norm_num) b
    rw [hyR]
    dsimp only [x, R]
    split_ifs with hα_nn
    · push_cast
      rw [abs_of_nonneg hα_nn]
      have hEq : α - (2 : ℝ) ^ k / (3 : ℝ) ^ b = (α * (3 : ℝ) ^ b - (2 : ℝ) ^ k) / (3 : ℝ) ^ b := by
        field_simp [hy3_pos.ne']
      rw [hEq, abs_div, abs_of_pos hy3_pos]
    · push_cast
      have hα_neg : α < 0 := lt_of_not_ge hα_nn
      rw [abs_of_neg hα_neg]
      have hEq :
          α - -(2 : ℝ) ^ k / (3 : ℝ) ^ b = -((-α * (3 : ℝ) ^ b - (2 : ℝ) ^ k) / (3 : ℝ) ^ b) := by
        field_simp [hy3_pos.ne']; ring
      rw [hEq, abs_neg, abs_div, abs_of_pos hy3_pos]
  have hStrict := hRid f hdf hf α hα S hS_prime x y hx_ne hy_pos hcop hThresh
  have hUpper :
      |α - (x : ℝ) / (y : ℝ)| *
          ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) ≤
        (1 / 2 : ℝ) * (y : ℝ) ^ (-(2 : ℝ)) := by
    have hy3_pos : (0 : ℝ) < (3 : ℝ) ^ b := pow_pos (by norm_num) b
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
    rw [hArch, hPadic, hyR, Real.rpow_neg hy3_pos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      (|R - (2 : ℝ) ^ k| / (3 : ℝ) ^ b) * (((2 : ℝ) ^ k)⁻¹ * ((3 : ℝ) ^ b)⁻¹)
        ≤ (((1 / 2 : ℝ) * (2 : ℝ) ^ k) / (3 : ℝ) ^ b) * (((2 : ℝ) ^ k)⁻¹ * ((3 : ℝ) ^ b)⁻¹) := by
          gcongr
      _ = (1 / 2 : ℝ) * (((3 : ℝ) ^ b) ^ 2)⁻¹ := by
          field_simp [hy3_pos.ne', h2k_pos.ne']
  have hy_ge1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_pos
  have hLower :
      (y : ℝ) ^ (-(2 : ℝ)) ≤ (y : ℝ) ^ (-2 - ε) := by
    refine Real.rpow_le_rpow_of_exponent_le hy_ge1 ?_
    linarith
  have hy_neg2_pos : 0 < (y : ℝ) ^ (-(2 : ℝ)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hy_pos) _
  linarith

/-- Eisenstein witness `X ^ d - 2 ∈ ℤ[X]` (`2 ≤ d`): degree `d`, irreducible over `ℚ`, and admits
the real root `(2 : ℝ) ^ (1 / (d : ℝ))`. -/
theorem eisenstein_X_pow_sub_two_witness (d : ℕ) (hd : 2 ≤ d) :
    let f : ℤ[X] := Polynomial.X ^ d - Polynomial.C 2
    let α : ℝ := (2 : ℝ) ^ (1 / (d : ℝ))
    f.natDegree = d ∧
      Irreducible (f.map (Int.castRingHom ℚ)) ∧
      Polynomial.aeval α f = 0 := by
  intro f α
  have hd_ne : d ≠ 0 := by omega
  have hMonic : f.Monic := Polynomial.monic_X_pow_sub_C (2 : ℤ) hd_ne
  have hDeg : f.natDegree = d := Polynomial.natDegree_X_pow_sub_C
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hPrime : P.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  have hEis : f.IsEisensteinAt P := by
    refine hMonic.isEisensteinAt_of_mem_of_notMem hPrime.ne_top ?_ ?_
    · intro n hn
      rw [hDeg] at hn
      dsimp only [f]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
      simp only [hn.ne, ↓reduceIte, zero_sub]
      by_cases hn0 : n = 0
      · subst hn0
        rw [Polynomial.coeff_C_zero, Ideal.mem_span_singleton]
        exact ⟨-1, by norm_num⟩
      · rw [Polynomial.coeff_C_of_ne_zero hn0, neg_zero]
        exact Ideal.zero_mem P
    · intro hMemSq
      have hSq : P ^ 2 = Ideal.span {(4 : ℤ)} := by
        dsimp only [P]
        rw [Ideal.span_singleton_pow]
        norm_num
      rw [hSq, Ideal.mem_span_singleton] at hMemSq
      have hc0 : f.coeff 0 = -2 := by
        dsimp only [f]
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]
        simp only [hd_ne.symm, ↓reduceIte, zero_sub]
      rw [hc0] at hMemSq
      rcases hMemSq with ⟨k, hk⟩
      omega
  have hIrrZ : Irreducible f :=
    hEis.irreducible hPrime hMonic.isPrimitive (by rw [hDeg]; omega)
  have hIrrQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hMonic.isPrimitive).mp hIrrZ
  have hRoot : Polynomial.aeval α f = 0 := by
    dsimp only [f, α]
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast, Int.cast_ofNat]
    have hdR_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_ne
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      one_div_mul_cancel hdR_ne, Real.rpow_one, sub_self]
  exact ⟨hDeg, hIrrQ, hRoot⟩

/-- **Unconditional All-Degree (`2 ≤ d`) Refutation of `RidoutBound d ε C` for Every `ε ≤ 0`**:
For **every** degree `d ≥ 2`, **every** `ε ≤ 0` (including `ε = 0`), and **every** `C : ℝ`,
`¬ RidoutBound d ε C`. -/
theorem not_ridoutBound_of_nonpos_all_degrees {d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε : ε ≤ 0) (C : ℝ) :
    ¬ RidoutBound d ε C := by
  obtain ⟨hDeg, hIrrQ, hRoot⟩ := eisenstein_X_pow_sub_two_witness d hd
  exact not_ridoutBound_of_real_root_and_nonpos hd hDeg hIrrQ hRoot hε C

end TruthMines.EffectiveRidoutSubspaceAndJetReductions
