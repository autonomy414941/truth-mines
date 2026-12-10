import TruthMines.RealGrothendieckConstant.PolynomialHeadPropagation

/-!
# Algebraic Enclosures and Turán Lyapunov Stability for Conditional Hermite Profiles

This module provides the pure real-analytic soundness lemmas for certifying uniform `8π`-periodic
Fourier approximations of `condHermiteProfile j (outerPeriodicShift s)` across all degrees
`0 ≤ j ≤ 2943` on all of `ℝ` without spatial interval partitioning:

1. **`8π`-Periodic Cosine/Sine Polynomial Evaluators & Product-to-Sum Identities**
   (`evalCos8Pi`, `evalSin8Pi`, `outerPeriodicShift_eq_evalSin8Pi`, `abs_outerPeriodicShift_le`):
   Expresses `outerPeriodicShift` as an exact degree-`32` sine polynomial in `s / 4` with uniform
   bound `|outerPeriodicShift s| ≤ 543 / 100 ≤ 6`.
2. **Taylor + Iterated-Squaring Uniform Enclosure for `gaussianPDFReal 0 1`**
   (`abs_exp_sub_taylor_eleven_le`, `abs_sq_sub_approx_le`):
   Bounds `|exp w - ∑_{m < 11} w^m / m!| ≤ 10⁻²⁴` on `|w| ≤ 3 / 100` and propagates uniform
   error across squaring steps.
3. **Kummer's Positive Telescoping Series for `condHermiteProfile 0`**
   (`hasDerivAt_kummerErfApprox`, `abs_condHermiteProfile_zero_sub_kummerErfApprox_le`):
   Proves `(d/du)[2 φ(u) ∑_{k ≤ K} u^{2k+1} / (2k+1)!!] = 2 φ(u) (1 - u^{2K+2} / (2K+1)!!)` and
   deduces `|condHermiteProfile 0 u - kummerErfApprox K u| ≤ |u|^{2K+2} / (2K+1)!!` for all `u ∈ ℝ`.
4. **Three-Term Hermite Wave Recurrence & Rational Turán Quadratic Lyapunov Bound**
   (`hermiteWave_rec`, `turanHermiteEnergy_coercive`, `turanHermiteEnergy_rational_step`):
   Establishes `√(k + 2) Φ_{k+2}(u) = u Φ_{k+1}(u) - √(k + 1) Φ_k(u)` and proves that for `k ≥ 36`
   and `|u| ≤ 6`, the quadratic invariant
   `W_k(u) = (k + 1) d_k² - u √k d_k d_{k-1} + k d_{k-1}²` satisfies the square-root-free linear
   amplitude update `B_{k+1} = ((k + 2) / (k + 1)) (B_k + 3 ρ_k)` (`O(k)` polynomial growth instead
   of `2^410` triangle-inequality growth).
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

noncomputable section

open scoped Real BigOperators
open MeasureTheory ProbabilityTheory

/-! ## 1. `8π`-Periodic Cosine/Sine Polynomials and `outerPeriodicShift` Bounds -/

/-- `8π`-periodic cosine polynomial `c 0 + ∑_{1 ≤ n ≤ M} c n * cos(n * (s / 4))`. -/
def evalCos8Pi (c : ℕ → ℝ) (M : ℕ) (s : ℝ) : ℝ :=
  c 0 + ∑ n ∈ Finset.Icc 1 M, c n * Real.cos ((n : ℝ) * (s / 4))

/-- `8π`-periodic sine polynomial `∑_{1 ≤ n ≤ M} b n * sin(n * (s / 4))`. -/
def evalSin8Pi (b : ℕ → ℝ) (M : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 M, b n * Real.sin ((n : ℝ) * (s / 4))

lemma measurable_evalCos8Pi (c : ℕ → ℝ) (M : ℕ) : Measurable (evalCos8Pi c M) := by
  unfold evalCos8Pi
  refine measurable_const.add (Finset.measurable_sum _ fun n _ => ?_)
  exact measurable_const.mul (Real.continuous_cos.measurable.comp
    (measurable_const.mul (measurable_id.div_const 4)))

lemma measurable_evalSin8Pi (b : ℕ → ℝ) (M : ℕ) : Measurable (evalSin8Pi b M) := by
  unfold evalSin8Pi
  refine Finset.measurable_sum _ fun n _ => ?_
  exact measurable_const.mul (Real.continuous_sin.measurable.comp
    (measurable_const.mul (measurable_id.div_const 4)))

lemma abs_evalCos8Pi_le (c : ℕ → ℝ) (M : ℕ) (s : ℝ) :
    |evalCos8Pi c M s| ≤ |c 0| + ∑ n ∈ Finset.Icc 1 M, |c n| := by
  unfold evalCos8Pi
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma abs_evalSin8Pi_le (b : ℕ → ℝ) (M : ℕ) (s : ℝ) :
    |evalSin8Pi b M s| ≤ ∑ n ∈ Finset.Icc 1 M, |b n| := by
  unfold evalSin8Pi
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

lemma sin_mul_cos_nat (m n : ℕ) (θ : ℝ) :
    Real.sin ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.sin (((m + n : ℕ) : ℝ) * θ) +
        if n ≤ m then Real.sin (((m - n : ℕ) : ℝ) * θ)
        else -Real.sin (((n - m : ℕ) : ℝ) * θ)) := by
  push_cast
  rw [add_mul, Real.sin_add]
  split_ifs with hle
  · rw [Nat.cast_sub hle, sub_mul, Real.sin_sub]; ring
  · have hle' : m ≤ n := Nat.le_of_not_le hle
    rw [Nat.cast_sub hle', sub_mul, Real.sin_sub]; ring

lemma sin_mul_sin_nat (m n : ℕ) (θ : ℝ) :
    Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.cos (((if n ≤ m then m - n else n - m : ℕ) : ℝ) * θ) -
        Real.cos (((m + n : ℕ) : ℝ) * θ)) := by
  push_cast
  rw [add_mul, Real.cos_add]
  split_ifs with hle
  · rw [Nat.cast_sub hle, sub_mul, Real.cos_sub]; ring
  · have hle' : m ≤ n := Nat.le_of_not_le hle
    rw [Nat.cast_sub hle', sub_mul, Real.cos_sub]; ring

lemma cos_mul_cos_nat (m n : ℕ) (θ : ℝ) :
    Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.cos (((if n ≤ m then m - n else n - m : ℕ) : ℝ) * θ) +
        Real.cos (((m + n : ℕ) : ℝ) * θ)) := by
  push_cast
  rw [add_mul, Real.cos_add]
  split_ifs with hle
  · rw [Nat.cast_sub hle, sub_mul, Real.cos_sub]; ring
  · have hle' : m ≤ n := Nat.le_of_not_le hle
    rw [Nat.cast_sub hle', sub_mul, Real.cos_sub]; ring

/-- Uniform bound `|outerPeriodicShift s| ≤ 543 / 100` for all `s ∈ ℝ`. -/
lemma abs_outerPeriodicShift_le (s : ℝ) : |outerPeriodicShift s| ≤ 543 / 100 := by
  unfold outerPeriodicShift
  refine (abs_sinePolyDeriv_le 8 outerHarmonicAmp outerHarmonicFreq 0 s).trans ?_
  simp only [pow_zero, mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  dsimp [outerHarmonicAmp, ramp8PiCoeff, pengOuterAmp]
  norm_num

lemma abs_outerPeriodicShift_le_six (s : ℝ) : |outerPeriodicShift s| ≤ 6 :=
  (abs_outerPeriodicShift_le s).trans (by norm_num)

/-! ## 2. Degree-10 Exponential Taylor Bound and Iterated-Squaring Error Step -/

lemma abs_exp_sub_taylor_eleven_le {w : ℝ} (hw : |w| ≤ 3 / 100) :
    |Real.exp w - ∑ m ∈ Finset.range 11, w ^ m / (m.factorial : ℝ)| ≤ 1 / 10 ^ 24 := by
  have hw1 : |w| ≤ 1 := hw.trans (by norm_num)
  have hb := Real.exp_bound hw1 (n := 11) (by decide)
  refine hb.trans ?_
  have hpow : |w| ^ 11 ≤ (3 / 100 : ℝ) ^ 11 := pow_le_pow_left₀ (abs_nonneg w) hw 11
  calc |w| ^ 11 * ((Nat.succ 11 : ℝ) / ((Nat.factorial 11 : ℝ) * (11 : ℝ)))
      ≤ (3 / 100 : ℝ) ^ 11 * ((Nat.succ 11 : ℝ) / ((Nat.factorial 11 : ℝ) * (11 : ℝ))) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ 1 / 10 ^ 24 := by norm_num [Nat.factorial]

lemma abs_sq_sub_approx_le {F E E2 ε τ : ℝ}
    (hFE : |F - E| ≤ ε) (h2 : |E ^ 2 - E2| ≤ τ) :
    |F ^ 2 - E2| ≤ ε * (2 * |E| + ε) + τ := by
  have hF_le : |F| ≤ |E| + ε := by
    have h1 : |F| - |E| ≤ |F - E| := abs_sub_abs_le_abs_sub F E
    linarith
  have hdiff : F ^ 2 - E2 = (F - E) * (F + E) + (E ^ 2 - E2) := by ring
  rw [hdiff]
  refine (abs_add_le _ _).trans (add_le_add ?_ h2)
  rw [abs_mul]
  have hsum : |F + E| ≤ 2 * |E| + ε := by
    linarith [abs_add_le F E, hF_le]
  have hε_nn : 0 ≤ ε := (abs_nonneg _).trans hFE
  exact mul_le_mul hFE hsum (abs_nonneg _) hε_nn

/-! ## 3. Kummer's Positive Series Enclosure for `condHermiteProfile 0` -/

/-- Odd double factorial `(2k + 1)!! = 1 · 3 · 5 · … · (2k + 1)`. -/
def oddDoubleFac : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 3) * oddDoubleFac k

lemma oddDoubleFac_pos (k : ℕ) : 0 < oddDoubleFac k := by
  induction k with
  | zero => decide
  | succ k ih => unfold oddDoubleFac; positivity

/-- Kummer odd polynomial `∑_{k = 0}^K u^{2k + 1} / (2k + 1)!!`. -/
def kummerErfPoly (K : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), u ^ (2 * k + 1) / (oddDoubleFac k : ℝ)

/-- Kummer positive-series approximation `2 φ(u) ∑_{k = 0}^K u^{2k + 1} / (2k + 1)!!`. -/
def kummerErfApprox (K : ℕ) (u : ℝ) : ℝ :=
  2 * gaussianPDFReal 0 1 u * kummerErfPoly K u

lemma hasDerivAt_kummerErfApprox (K : ℕ) (u : ℝ) :
    HasDerivAt (kummerErfApprox K)
      (2 * gaussianPDFReal 0 1 u * (1 - u ^ (2 * K + 2) / (oddDoubleFac K : ℝ))) u := by
  have hpdf : HasDerivAt (gaussianPDFReal 0 1) (gaussianPDFReal 0 1 u * (-u)) u := by
    have hquad : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-u) u := by
      convert ((hasDerivAt_pow 2 u).neg.div_const (2 : ℝ)) using 1; ring
    have heq : gaussianPDFReal 0 1 = fun y : ℝ => (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) := by
      ext y; simp [gaussianPDFReal]
    rw [heq]
    convert (hquad.exp.const_mul (√(2 * π))⁻¹) using 1
    dsimp [gaussianPDFReal]; ring
  have hpoly : HasDerivAt (kummerErfPoly K)
      (∑ k ∈ Finset.range (K + 1),
        (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k)) / (oddDoubleFac k : ℝ)) u := by
    unfold kummerErfPoly
    refine HasDerivAt.fun_sum fun k _ => ?_
    exact (hasDerivAt_pow (2 * k + 1) u).div_const (oddDoubleFac k : ℝ)
  have htel : ∀ M : ℕ,
      (∑ k ∈ Finset.range (M + 1),
          (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k)) / (oddDoubleFac k : ℝ)) -
        u * (∑ k ∈ Finset.range (M + 1), u ^ (2 * k + 1) / (oddDoubleFac k : ℝ)) =
      1 - u ^ (2 * M + 2) / (oddDoubleFac M : ℝ) := by
    intro M
    induction M with
    | zero =>
        simp only [Finset.range_one, Finset.sum_singleton, Nat.mul_zero, zero_add,
          Nat.cast_one, pow_zero, pow_one, oddDoubleFac]
        norm_num; ring
    | succ M ih =>
        have hs1 := Finset.sum_range_succ
          (fun k => (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k)) / (oddDoubleFac k : ℝ)) (M + 1)
        have hs2 := Finset.sum_range_succ
          (fun k => u ^ (2 * k + 1) / (oddDoubleFac k : ℝ)) (M + 1)
        rw [hs1, hs2]
        have hdef : oddDoubleFac (M + 1) = (2 * M + 3) * oddDoubleFac M := rfl
        have hcancel :
            (((2 * (M + 1) + 1 : ℕ) : ℝ) * u ^ (2 * (M + 1))) /
              (oddDoubleFac (M + 1) : ℝ) =
            u ^ (2 * M + 2) / (oddDoubleFac M : ℝ) := by
          have hne : ((2 * M + 3 : ℕ) : ℝ) ≠ 0 := by positivity
          have h1 : ((2 * (M + 1) + 1 : ℕ) : ℝ) = ((2 * M + 3 : ℕ) : ℝ) := by push_cast; ring
          have h2 : 2 * (M + 1) = 2 * M + 2 := by ring
          rw [hdef, h1, h2, Nat.cast_mul, mul_div_mul_left _ _ hne]
        have hnext : u * (u ^ (2 * (M + 1) + 1) / (oddDoubleFac (M + 1) : ℝ)) =
            u ^ (2 * (M + 1) + 2) / (oddDoubleFac (M + 1) : ℝ) := by
          rw [← mul_div_assoc, ← pow_succ']
        linear_combination ih + hcancel - hnext
  have hprod : HasDerivAt (fun y : ℝ => (2 * gaussianPDFReal 0 1 y) * kummerErfPoly K y)
      ((2 * (gaussianPDFReal 0 1 u * (-u))) * kummerErfPoly K u +
        (2 * gaussianPDFReal 0 1 u) *
          (∑ k ∈ Finset.range (K + 1),
            (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k)) / (oddDoubleFac k : ℝ))) u :=
    (hpdf.const_mul 2).mul hpoly
  have heq_fn : kummerErfApprox K = fun y : ℝ => (2 * gaussianPDFReal 0 1 y) * kummerErfPoly K y :=
    rfl
  rw [heq_fn]
  convert hprod using 1
  have ht := htel K
  unfold kummerErfPoly at *
  linear_combination -2 * gaussianPDFReal 0 1 u * ht

lemma abs_condHermiteProfile_zero_le_one (u : ℝ) : |condHermiteProfile 0 u| ≤ 1 := by
  rw [← integral_realSign_add_mul_normHermite 0 u]
  have hnorm0 : ∀ w : ℝ, normHermite 0 w = 1 := by simp [normHermite]
  simp_rw [hnorm0, mul_one, ← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  calc (∫ w : ℝ, ‖realSign (w + u)‖ ∂(gaussianReal 0 1))
      ≤ ∫ _w : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) := by
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (MeasureTheory.integrable_const 1) (Filter.Eventually.of_forall fun w => ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        exact abs_realSign_le_one (w + u)
    _ = 1 := by simp

/-- Uniform Kummer remainder bound on all of `ℝ`:
`|condHermiteProfile 0 u - kummerErfApprox K u| ≤ |u|^{2K + 2} / (2K + 1)!!`. -/
theorem abs_condHermiteProfile_zero_sub_kummerErfApprox_le (K : ℕ) (u : ℝ) :
    |condHermiteProfile 0 u - kummerErfApprox K u| ≤
      |u| ^ (2 * K + 2) / (oddDoubleFac K : ℝ) := by
  have hcont_pdf : Continuous (gaussianPDFReal 0 1) := by
    have heq : gaussianPDFReal 0 1 = fun y : ℝ => (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) := by
      ext y; simp [gaussianPDFReal]
    rw [heq]; fun_prop
  have hcont_d : Continuous (fun w : ℝ =>
      2 * gaussianPDFReal 0 1 w * (1 - w ^ (2 * K + 2) / (oddDoubleFac K : ℝ))) := by
    refine (continuous_const.mul hcont_pdf).mul ?_
    exact continuous_const.sub ((continuous_pow (2 * K + 2)).div_const _)
  have hftc : (∫ w in (0 : ℝ)..u,
      2 * gaussianPDFReal 0 1 w * (1 - w ^ (2 * K + 2) / (oddDoubleFac K : ℝ))) =
      kummerErfApprox K u - kummerErfApprox K 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun w _ => hasDerivAt_kummerErfApprox K w)
      (hcont_d.intervalIntegrable 0 u)
  have hk0 : kummerErfApprox K 0 = 0 := by
    unfold kummerErfApprox kummerErfPoly
    have hsum0 : (∑ k ∈ Finset.range (K + 1), (0 : ℝ) ^ (2 * k + 1) / (oddDoubleFac k : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [zero_pow (by omega), zero_div]
    rw [hsum0, mul_zero]
  rw [hk0, sub_zero] at hftc
  have hi1 : IntervalIntegrable (fun w : ℝ => 2 * gaussianPDFReal 0 1 w) volume 0 u :=
    (continuous_const.mul hcont_pdf).intervalIntegrable 0 u
  have hi2 : IntervalIntegrable
      (fun w : ℝ => 2 * gaussianPDFReal 0 1 w * (w ^ (2 * K + 2) / (oddDoubleFac K : ℝ)))
      volume 0 u :=
    ((continuous_const.mul hcont_pdf).mul
      ((continuous_pow (2 * K + 2)).div_const _)).intervalIntegrable 0 u
  have hsplit : (∫ w in (0 : ℝ)..u,
      2 * gaussianPDFReal 0 1 w * (1 - w ^ (2 * K + 2) / (oddDoubleFac K : ℝ))) =
      (∫ w in (0 : ℝ)..u, 2 * gaussianPDFReal 0 1 w) -
        ∫ w in (0 : ℝ)..u,
          2 * gaussianPDFReal 0 1 w * (w ^ (2 * K + 2) / (oddDoubleFac K : ℝ)) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun w _ => by ring
  have hcond_eq : condHermiteProfile 0 u = ∫ w in (0 : ℝ)..u, 2 * gaussianPDFReal 0 1 w := by
    unfold condHermiteProfile
    rw [intervalIntegral.integral_const_mul]
  have hdiff_eq : condHermiteProfile 0 u - kummerErfApprox K u =
      ∫ w in (0 : ℝ)..u,
        2 * gaussianPDFReal 0 1 w * (w ^ (2 * K + 2) / (oddDoubleFac K : ℝ)) := by
    linarith [hftc, hsplit, hcond_eq]
  rw [hdiff_eq]
  have hfac_pos : (0 : ℝ) < (oddDoubleFac K : ℝ) := Nat.cast_pos.mpr (oddDoubleFac_pos K)
  rcases le_total 0 u with hu_nn | hu_neg
  · rw [intervalIntegral.integral_of_le hu_nn]
    have hnn : ∀ w : ℝ, 0 ≤ 2 * gaussianPDFReal 0 1 w *
        (w ^ (2 * K + 2) / (oddDoubleFac K : ℝ)) := fun w => by
      have hpe : Even (2 * K + 2) := ⟨K + 1, by ring⟩
      exact mul_nonneg (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 w))
        (div_nonneg (hpe.pow_nonneg w) hfac_pos.le)
    rw [abs_of_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun w _ => hnn w)]
    have hmono : (∫ w in Set.Ioc (0 : ℝ) u,
        2 * gaussianPDFReal 0 1 w * (w ^ (2 * K + 2) / (oddDoubleFac K : ℝ))) ≤
        ∫ w in Set.Ioc (0 : ℝ) u,
          (|u| ^ (2 * K + 2) / (oddDoubleFac K : ℝ)) * (2 * gaussianPDFReal 0 1 w) := by
      refine MeasureTheory.setIntegral_mono_on hi2.1 (hi1.const_mul _).1 measurableSet_Ioc ?_
      intro w hw
      have hw_abs : |w| ≤ |u| := by
        rw [abs_of_pos hw.1, abs_of_nonneg hu_nn]; exact hw.2
      have hw_pow : w ^ (2 * K + 2) ≤ |u| ^ (2 * K + 2) := by
        have habs_pow : |w| ^ (2 * K + 2) = w ^ (2 * K + 2) := by
          have hpe : Even (2 * K + 2) := ⟨K + 1, by ring⟩
          exact hpe.pow_abs w
        rw [← habs_pow]
        exact pow_le_pow_left₀ (abs_nonneg w) hw_abs (2 * K + 2)
      calc 2 * gaussianPDFReal 0 1 w * (w ^ (2 * K + 2) / (oddDoubleFac K : ℝ))
          ≤ 2 * gaussianPDFReal 0 1 w * (|u| ^ (2 * K + 2) / (oddDoubleFac K : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw_pow hfac_pos.le)
              (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 w))
        _ = (|u| ^ (2 * K + 2) / (oddDoubleFac K : ℝ)) * (2 * gaussianPDFReal 0 1 w) := by ring
    refine hmono.trans ?_
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hu_nn, ← hcond_eq]
    exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (abs_nonneg u) _) hfac_pos.le)
      ((le_abs_self _).trans (abs_condHermiteProfile_zero_le_one u))
  · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hu_neg]
    have hnn : ∀ w : ℝ, 0 ≤ 2 * gaussianPDFReal 0 1 w *
        (w ^ (2 * K + 2) / (oddDoubleFac K : ℝ)) := fun w => by
      have hpe : Even (2 * K + 2) := ⟨K + 1, by ring⟩
      exact mul_nonneg (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 w))
        (div_nonneg (hpe.pow_nonneg w) hfac_pos.le)
    rw [abs_of_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun w _ => hnn w)]
    have hmono : (∫ w in Set.Ioc u (0 : ℝ),
        2 * gaussianPDFReal 0 1 w * (w ^ (2 * K + 2) / (oddDoubleFac K : ℝ))) ≤
        ∫ w in Set.Ioc u (0 : ℝ),
          (|u| ^ (2 * K + 2) / (oddDoubleFac K : ℝ)) * (2 * gaussianPDFReal 0 1 w) := by
      refine MeasureTheory.setIntegral_mono_on hi2.symm.1 (hi1.symm.const_mul _).1
        measurableSet_Ioc ?_
      intro w hw
      have hw_abs : |w| ≤ |u| := by
        rw [abs_of_nonpos hw.2, abs_of_nonpos hu_neg]; linarith [hw.1]
      have hw_pow : w ^ (2 * K + 2) ≤ |u| ^ (2 * K + 2) := by
        have habs_pow : |w| ^ (2 * K + 2) = w ^ (2 * K + 2) := by
          have hpe : Even (2 * K + 2) := ⟨K + 1, by ring⟩
          exact hpe.pow_abs w
        rw [← habs_pow]
        exact pow_le_pow_left₀ (abs_nonneg w) hw_abs (2 * K + 2)
      calc 2 * gaussianPDFReal 0 1 w * (w ^ (2 * K + 2) / (oddDoubleFac K : ℝ))
          ≤ 2 * gaussianPDFReal 0 1 w * (|u| ^ (2 * K + 2) / (oddDoubleFac K : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw_pow hfac_pos.le)
              (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 w))
        _ = (|u| ^ (2 * K + 2) / (oddDoubleFac K : ℝ)) * (2 * gaussianPDFReal 0 1 w) := by ring
    refine hmono.trans ?_
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hu_neg]
    have hint_le : (∫ w in u..(0 : ℝ), 2 * gaussianPDFReal 0 1 w) ≤ 1 := by
      have hsym : (∫ w in u..(0 : ℝ), 2 * gaussianPDFReal 0 1 w) = -condHermiteProfile 0 u := by
        rw [hcond_eq, intervalIntegral.integral_symm]
      rw [hsym]
      exact (neg_le_abs _).trans (abs_condHermiteProfile_zero_le_one u)
    exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (abs_nonneg u) _) hfac_pos.le) hint_le

/-! ## 4. Three-Term Hermite Wave Recurrence and Rational Turán Lyapunov Bound -/

/-- Weighted Hermite wave `Φ_k(u) = gaussianPDFReal 0 1 u * normHermite k u`. -/
def hermiteWave (k : ℕ) (u : ℝ) : ℝ :=
  gaussianPDFReal 0 1 u * normHermite k u

lemma condHermiteProfile_succ_eq_hermiteWave (k : ℕ) (u : ℝ) :
    condHermiteProfile (k + 1) u =
      (2 * (-1 : ℝ) ^ k / √((k + 1 : ℕ) : ℝ)) * hermiteWave k u := by
  unfold condHermiteProfile hermiteWave
  ring

lemma hermiteWave_zero (u : ℝ) : hermiteWave 0 u = gaussianPDFReal 0 1 u := by
  unfold hermiteWave normHermite
  simp

lemma hermiteWave_one (u : ℝ) : hermiteWave 1 u = u * hermiteWave 0 u := by
  unfold hermiteWave normHermite
  simp [realHermite_one]
  ring

lemma normHermite_rec (k : ℕ) (u : ℝ) :
    √((k + 2 : ℝ)) * normHermite (k + 2) u =
      u * normHermite (k + 1) u - √((k + 1 : ℝ)) * normHermite k u := by
  unfold normHermite
  have hrec : (realHermite (k + 2)).eval u =
      u * (realHermite (k + 1)).eval u - ((k + 1 : ℝ)) * (realHermite k).eval u := by
    rw [realHermite_succ (k + 1), derivative_realHermite_succ k]
    simp
  rw [hrec]
  have hfac2 : ((k + 2).factorial : ℝ) = ((k + 2 : ℝ)) * ((k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ (k + 1)]; push_cast; ring
  have hfac1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℝ)) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ k]; push_cast; ring
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hk2_pos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
  have hk1f_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  rw [hfac2, Real.sqrt_mul hk2_pos.le]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hk_pos), ne_of_gt (Real.sqrt_pos.mpr hk1_pos),
    ne_of_gt (Real.sqrt_pos.mpr hk2_pos), ne_of_gt (Real.sqrt_pos.mpr hk1f_pos)]
  rw [hfac1, Real.sqrt_mul hk1_pos.le]
  have hsq1 : √((k + 1 : ℝ)) ^ 2 = ((k + 1 : ℝ)) := Real.sq_sqrt hk1_pos.le
  linear_combination (realHermite k).eval u * √(k.factorial : ℝ) * hsq1

lemma hermiteWave_rec (k : ℕ) (u : ℝ) :
    √((k + 2 : ℝ)) * hermiteWave (k + 2) u =
      u * hermiteWave (k + 1) u - √((k + 1 : ℝ)) * hermiteWave k u := by
  unfold hermiteWave
  have h := congrArg (gaussianPDFReal 0 1 u * ·) (normHermite_rec k u)
  linarith

/-- Turán quadratic Lyapunov form `(k + 1) d_k² - u √k d_k d_{k-1} + k d_{k-1}²`. -/
def turanHermiteEnergy (k : ℕ) (u dCurr dPrev : ℝ) : ℝ :=
  ((k + 1 : ℝ)) * dCurr ^ 2 - u * √(k : ℝ) * dCurr * dPrev + (k : ℝ) * dPrev ^ 2

lemma turanHermiteCross_le {k : ℕ} (hk : 36 ≤ k) {u : ℝ} (hu : |u| ≤ 6)
    (dCurr dPrev : ℝ) :
    |u * √(k : ℝ) * dCurr * dPrev| ≤ ((k : ℝ) / 2) * (dCurr ^ 2 + dPrev ^ 2) := by
  have hk_real : (36 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hsqrt_k : (6 : ℝ) ≤ √(k : ℝ) := by
    calc (6 : ℝ) = √((6 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = √(36 : ℝ) := by norm_num
      _ ≤ √(k : ℝ) := Real.sqrt_le_sqrt hk_real
  have huk : |u * √(k : ℝ)| ≤ (k : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |u| * √(k : ℝ) ≤ 6 * √(k : ℝ) := mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)
      _ ≤ √(k : ℝ) * √(k : ℝ) := mul_le_mul_of_nonneg_right hsqrt_k (Real.sqrt_nonneg _)
      _ = (k : ℝ) := Real.mul_self_sqrt (by positivity)
  have hab : |dCurr * dPrev| ≤ (dCurr ^ 2 + dPrev ^ 2) / 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|dCurr| - |dPrev|), sq_abs dCurr, sq_abs dPrev]
  have hmul : |u * √(k : ℝ) * dCurr * dPrev| = |u * √(k : ℝ)| * |dCurr * dPrev| := by
    rw [mul_assoc (u * √(k : ℝ)) dCurr dPrev, abs_mul]
  rw [hmul]
  calc |u * √(k : ℝ)| * |dCurr * dPrev|
      ≤ (k : ℝ) * ((dCurr ^ 2 + dPrev ^ 2) / 2) :=
        mul_le_mul huk hab (abs_nonneg _) (by positivity)
    _ = ((k : ℝ) / 2) * (dCurr ^ 2 + dPrev ^ 2) := by ring

lemma turanHermiteEnergy_coercive {k : ℕ} (hk : 36 ≤ k) {u : ℝ} (hu : |u| ≤ 6)
    (dCurr dPrev : ℝ) :
    ((k : ℝ) / 2) * (dCurr ^ 2 + dPrev ^ 2) ≤ turanHermiteEnergy k u dCurr dPrev := by
  unfold turanHermiteEnergy
  have hcross := (abs_le.mp (turanHermiteCross_le hk hu dCurr dPrev)).2
  nlinarith [sq_nonneg dCurr]

/-- **Square-Root-Free Rational Turán Lyapunov Step**:
For `k ≥ 36` and `|u| ≤ 6`, if `turanHermiteEnergy k u dCurr dPrev ≤ B^2` (`B ≥ 0`) and
`√(k + 1) dNext = u dCurr - √k dPrev + r` with `|r| ≤ ρ` (`ρ ≥ 0`), then:
1. `dNext ^ 2 ≤ (2 / (k + 1)) * (B + 3 * ρ) ^ 2`, and
2. `turanHermiteEnergy (k + 1) u dNext dCurr ≤ (((k + 2 : ℝ) / (k + 1 : ℝ)) * (B + 3 * ρ)) ^ 2`. -/
theorem turanHermiteEnergy_rational_step {k : ℕ} (hk : 36 ≤ k) {u : ℝ} (hu : |u| ≤ 6)
    {dNext dCurr dPrev r B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hrec : √((k + 1 : ℝ)) * dNext = u * dCurr - √(k : ℝ) * dPrev + r)
    (hr : |r| ≤ ρ)
    (hW : turanHermiteEnergy k u dCurr dPrev ≤ B ^ 2) :
    dNext ^ 2 ≤ (2 / ((k + 1 : ℝ))) * (B + 3 * ρ) ^ 2 ∧
      turanHermiteEnergy (k + 1) u dNext dCurr ≤
        (((k + 2 : ℝ) / ((k + 1 : ℝ))) * (B + 3 * ρ)) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : (36 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hcoer := (turanHermiteEnergy_coercive hk hu dCurr dPrev).trans hW
  have hdCurr_sq : (k : ℝ) * dCurr ^ 2 ≤ 2 * B ^ 2 := by nlinarith [sq_nonneg dPrev]
  have hdPrev_sq : (k : ℝ) * dPrev ^ 2 ≤ 2 * B ^ 2 := by nlinarith [sq_nonneg dCurr]
  have huk_curr : (u * dCurr) ^ 2 ≤ 2 * B ^ 2 := by
    have hu2 : u ^ 2 ≤ 36 := by
      rw [← sq_abs u]
      exact (pow_le_pow_left₀ (abs_nonneg u) hu 2).trans (by norm_num)
    have h36 : (36 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    calc (u * dCurr) ^ 2 = u ^ 2 * dCurr ^ 2 := by ring
      _ ≤ 36 * dCurr ^ 2 := mul_le_mul_of_nonneg_right hu2 (sq_nonneg dCurr)
      _ ≤ (k : ℝ) * dCurr ^ 2 := mul_le_mul_of_nonneg_right h36 (sq_nonneg dCurr)
      _ ≤ 2 * B ^ 2 := hdCurr_sq
  have h2_le_9 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
  have hud_abs : |u * dCurr| ≤ (3 / 2 : ℝ) * B := by
    rw [← Real.sqrt_sq (abs_nonneg (u * dCurr)),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * B)]
    refine Real.sqrt_le_sqrt ?_
    rw [sq_abs]
    calc (u * dCurr) ^ 2 ≤ 2 * B ^ 2 := huk_curr
      _ ≤ (3 / 2 : ℝ) ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right h2_le_9 (sq_nonneg B)
      _ = ((3 / 2 : ℝ) * B) ^ 2 := by ring
  have hkd_abs : |2 * √(k : ℝ) * dPrev| ≤ 3 * B := by
    rw [← Real.sqrt_sq (abs_nonneg (2 * √(k : ℝ) * dPrev)),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * B)]
    refine Real.sqrt_le_sqrt ?_
    rw [sq_abs]
    calc (2 * √(k : ℝ) * dPrev) ^ 2
        = 4 * ((√(k : ℝ) ^ 2) * dPrev ^ 2) := by ring
      _ = 4 * ((k : ℝ) * dPrev ^ 2) := by rw [Real.sq_sqrt hk_pos.le]
      _ ≤ 4 * (2 * B ^ 2) := mul_le_mul_of_nonneg_left hdPrev_sq (by norm_num)
      _ ≤ (3 * B) ^ 2 := by nlinarith [sq_nonneg B]
  let Wmid : ℝ := ((k + 1 : ℝ)) * dNext ^ 2 - u * √((k + 1 : ℝ)) * dNext * dCurr +
      ((k + 1 : ℝ)) * dCurr ^ 2
  have hWmid_eq : Wmid = turanHermiteEnergy k u dCurr dPrev +
      r * (u * dCurr - 2 * √(k : ℝ) * dPrev + r) := by
    dsimp [Wmid, turanHermiteEnergy]
    have hsq_next : ((k + 1 : ℝ)) * dNext ^ 2 = (√((k + 1 : ℝ)) * dNext) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hk1_pos.le]
    have hlin_next : u * √((k + 1 : ℝ)) * dNext * dCurr =
        u * (√((k + 1 : ℝ)) * dNext) * dCurr := by ring
    have hsq_prev : √(k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    rw [hsq_next, hlin_next, hrec]
    ring_nf
    rw [hsq_prev]
    ring
  have hWmid_le : Wmid ≤ (B + 3 * ρ) ^ 2 := by
    have hlin_abs : |u * dCurr - 2 * √(k : ℝ) * dPrev + r| ≤ (9 / 2 : ℝ) * B + ρ := by
      have h1 := abs_sub (u * dCurr) (2 * √(k : ℝ) * dPrev)
      have h2 := abs_add_le (u * dCurr - 2 * √(k : ℝ) * dPrev) r
      linarith [hud_abs, hkd_abs, hr]
    have hr_prod : r * (u * dCurr - 2 * √(k : ℝ) * dPrev + r) ≤
        ρ * ((9 / 2 : ℝ) * B + ρ) := by
      calc r * (u * dCurr - 2 * √(k : ℝ) * dPrev + r)
          ≤ |r * (u * dCurr - 2 * √(k : ℝ) * dPrev + r)| := le_abs_self _
        _ = |r| * |u * dCurr - 2 * √(k : ℝ) * dPrev + r| := abs_mul _ _
        _ ≤ ρ * ((9 / 2 : ℝ) * B + ρ) := mul_le_mul hr hlin_abs (abs_nonneg _) hρ
    rw [hWmid_eq]
    nlinarith [hW, hr_prod, mul_nonneg hB hρ, sq_nonneg ρ]
  have hk1_36 : 36 ≤ k + 1 := Nat.le_succ_of_le hk
  have hWmid_coer : (((k + 1 : ℝ)) / 2) * (dNext ^ 2 + dCurr ^ 2) ≤ Wmid := by
    have hc := (abs_le.mp (turanHermiteCross_le hk1_36 hu dNext dCurr)).2
    push_cast at hc
    dsimp [Wmid]
    linarith
  have hdNext_le : dNext ^ 2 ≤ (2 / ((k + 1 : ℝ))) * Wmid := by
    have h1 : (((k + 1 : ℝ)) / 2) * dNext ^ 2 ≤ Wmid := by
      nlinarith [hWmid_coer, sq_nonneg dCurr]
    rw [div_mul_eq_mul_div, le_div_iff₀ hk1_pos]
    linarith
  constructor
  · exact hdNext_le.trans (mul_le_mul_of_nonneg_left hWmid_le (by positivity))
  · have hWnext : turanHermiteEnergy (k + 1) u dNext dCurr = Wmid + dNext ^ 2 := by
      unfold turanHermiteEnergy; dsimp [Wmid]; push_cast; ring
    rw [hWnext]
    calc Wmid + dNext ^ 2
        ≤ Wmid + (2 / ((k + 1 : ℝ))) * Wmid := add_le_add_right hdNext_le Wmid
      _ = (((k + 3 : ℝ)) / ((k + 1 : ℝ))) * Wmid := by
          field_simp [ne_of_gt hk1_pos]; ring
      _ ≤ (((k + 3 : ℝ)) / ((k + 1 : ℝ))) * (B + 3 * ρ) ^ 2 :=
          mul_le_mul_of_nonneg_left hWmid_le (by positivity)
      _ ≤ (((k + 2 : ℝ) / ((k + 1 : ℝ))) * (B + 3 * ρ)) ^ 2 := by
          have hrat : ((k + 3 : ℝ)) / ((k + 1 : ℝ)) ≤
              (((k + 2 : ℝ)) / ((k + 1 : ℝ))) ^ 2 := by
            rw [div_pow, div_le_div_iff₀ hk1_pos (sq_pos_of_pos hk1_pos)]
            nlinarith
          calc (((k + 3 : ℝ)) / ((k + 1 : ℝ))) * (B + 3 * ρ) ^ 2
              ≤ (((k + 2 : ℝ)) / ((k + 1 : ℝ))) ^ 2 * (B + 3 * ρ) ^ 2 :=
                mul_le_mul_of_nonneg_right hrat (sq_nonneg _)
            _ = (((k + 2 : ℝ) / ((k + 1 : ℝ))) * (B + 3 * ρ)) ^ 2 := by ring

end

end TruthMines.RealGrothendieckConstant
