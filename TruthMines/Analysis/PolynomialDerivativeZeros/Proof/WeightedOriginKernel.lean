module

public import TruthMines.Analysis.PolynomialDerivativeZeros.Statement

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.Analysis.PolynomialDerivativeZeros.Proof.HigherDerivativeRadius

/-!
# Weighted Origin Moment Identity and Quadratic-Decay Kernel for `p^{(s)}`

This module builds the certificate-free analytic engine behind the asymptotic resolution of
Sendov's Conjecture 5 (*Serdica Math. J.* **28** (2002), p. 288):

1. **Weighted Origin Moment Bound**: For any degree-`n` unit-disk polynomial `p` with real root
   `a ∈ (0, 1]`, writing `p = (X - C a) P₀`, `g = P₀^{(s - 1)}`, and `G = p^{(s)}` (`r = n - s`),
   differentiation of `Φ(t) = t^s g(a - a t)` on `[0, 1]` yields
   `g(0) = G(a) ∫_0^1 t^{s - 1} F(t) dt` where `F(t) = ∏_{j=1}^r (1 - a t q_j)` and
   `q_j = (a - ζ_j)⁻¹`. When `‖a - ζ_j‖ ≥ 1 / k` (`0 < k < 1`), Gauss–Lucas confinement of `g`'s
   zeros inside `D(0, 1)` forces `‖∫_0^1 t^{s - 1} F(t) dt‖ ≤ k^r`.
2. **Single-Antiderivative Telescoping Identity**: Differentiating
   `Ψ(t) = (∑_{m=0}^{s-1} A₀^m t^m / m!) F(t)` (`A₀ = a ∑ q_j`) collapses `s` steps of integration
   by parts into a single Fundamental Theorem of Calculus identity:
   `1 = (∑_{m=0}^{s-1} A₀^m / m!) F(1) + (A₀^s / (s - 1)!) ∫_0^1 t^{s-1} F(t) dt + ∫_0^1 P_s(t) R(t) dt`.
3. **Pointwise Quadratic-Decay Envelope & Split-Interval Master Inequality**: Using `‖ζ_j‖ ≤ 1`
   (by iterated Gauss–Lucas on `G = p^{(s)}`) and `‖q_j‖ ≤ k`, every linear factor satisfies
   `‖1 - a t q_j‖ ≤ exp(- ((1 - k^2) t + a^2 k^2 t (1 - t)) / 2)` on `[0, 1]`. Splitting `[0, 1]`
   at `t₀ = 3 / 4` and integrating polynomial-exponential moments on `[0, 3 / 4]` eliminates `a`
   completely via AM–GM and produces a clean degree-reduction criterion for
   `higherDerivSendovRadius n s ≤ 1 / k`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TruthMines.Analysis.PolynomialDerivativeZeros

open scoped Polynomial
open Polynomial MeasureTheory

/-! ## Calculus helpers for `ℝ → ℂ` and `ℝ → ℝ` -/

private lemma hasDerivAt_ofReal (t : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
  change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
  exact Complex.ofRealCLM.hasDerivAt

private lemma hasDerivAt_ofReal_pow (m : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ m) ((m : ℂ) * (t : ℂ) ^ (m - 1)) t := by
  have h := (hasDerivAt_pow m (t : ℂ)).scomp t (hasDerivAt_ofReal t)
  rw [one_smul] at h
  exact h

private lemma hasDerivAt_fun_finset_prod {ι : Type*} [DecidableEq ι]
    (u : Finset ι) (f : ι → ℝ → ℂ) (f' : ι → ℂ) (t : ℝ)
    (hf : ∀ i ∈ u, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x : ℝ => ∏ i ∈ u, f i x)
      (∑ i ∈ u, f' i * ∏ j ∈ u.erase i, f j t) t := by
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact hasDerivAt_const t (1 : ℂ)
  | @insert i₀ s hi₀ ih =>
    have h₀ : HasDerivAt (f i₀) (f' i₀) t := hf i₀ (Finset.mem_insert_self i₀ s)
    have hs : HasDerivAt (fun x : ℝ => ∏ i ∈ s, f i x)
        (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j t) t :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul : HasDerivAt (fun x : ℝ => f i₀ x * ∏ i ∈ s, f i x)
        (f' i₀ * (∏ i ∈ s, f i t) + f i₀ t * ∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j t) t :=
      h₀.mul hs
    have hfn : (fun x : ℝ => ∏ i ∈ insert i₀ s, f i x) =
        (fun x : ℝ => f i₀ x * ∏ i ∈ s, f i x) := by
      ext x
      exact Finset.prod_insert hi₀
    have hval :
        (∑ i ∈ insert i₀ s, f' i * ∏ j ∈ (insert i₀ s).erase i, f j t) =
          f' i₀ * (∏ i ∈ s, f i t) + f i₀ t * ∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j t := by
      rw [Finset.sum_insert hi₀, Finset.erase_insert hi₀, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hii₀ : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      have hi₀_not : i₀ ∉ s.erase i := fun h => hi₀ (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hii₀.symm, Finset.prod_insert hi₀_not]
      ring
    rw [hfn, hval]
    exact hmul

private lemma hasDerivAt_fun_finset_sum {ι : Type*}
    (u : Finset ι) (f : ι → ℝ → ℂ) (f' : ι → ℂ) (t : ℝ)
    (hf : ∀ i ∈ u, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x : ℝ => ∑ i ∈ u, f i x) (∑ i ∈ u, f' i) t := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasDerivAt_const t (0 : ℂ)
  | @insert i₀ s hi₀ ih =>
    have h₀ := hf i₀ (Finset.mem_insert_self i₀ s)
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd : HasDerivAt (fun x : ℝ => f i₀ x + ∑ i ∈ s, f i x)
        (f' i₀ + ∑ i ∈ s, f' i) t := h₀.add hs
    have hfn : (fun x : ℝ => ∑ i ∈ insert i₀ s, f i x) =
        (fun x : ℝ => f i₀ x + ∑ i ∈ s, f i x) := by
      ext x
      exact Finset.sum_insert hi₀
    rw [hfn, Finset.sum_insert hi₀]
    exact hadd

/-- For all `n : ℕ`, `Λ > 0`, and `b ≥ 0`, `∫_0^b t^n exp(-Λ t) dt ≤ n! / Λ^(n + 1)`. -/
theorem integral_pow_mul_exp_neg_le :
    ∀ (n : ℕ) {Λ b : ℝ}, 0 < Λ → 0 ≤ b →
      ∫ t in (0 : ℝ)..b, t ^ n * Real.exp (-Λ * t) ≤
        (n.factorial : ℝ) / Λ ^ (n + 1)
  | 0, Λ, b, hΛ, _ => by
      let g : ℝ → ℝ := fun t => -(1 / Λ) * Real.exp (-Λ * t)
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b,
          HasDerivAt g (t ^ 0 * Real.exp (-Λ * t)) t := by
        intro t _
        have hlin : HasDerivAt (fun x : ℝ => -Λ * x) (-Λ) t := by
          have h := (hasDerivAt_id t).const_mul (-Λ)
          rw [mul_one] at h
          exact h
        have hexp : HasDerivAt (fun x : ℝ => Real.exp (-Λ * x))
            (Real.exp (-Λ * t) * (-Λ)) t := (Real.hasDerivAt_exp (-Λ * t)).comp t hlin
        have hmul : HasDerivAt g (-(1 / Λ) * (Real.exp (-Λ * t) * (-Λ))) t :=
          hexp.const_mul (-(1 / Λ))
        have hval : -(1 / Λ) * (Real.exp (-Λ * t) * (-Λ)) = t ^ 0 * Real.exp (-Λ * t) := by
          simp only [pow_zero, one_mul]
          field_simp [hΛ.ne']
        rwa [hval] at hmul
      have hint : IntervalIntegrable (fun t : ℝ => t ^ 0 * Real.exp (-Λ * t)) volume 0 b := by
        apply Continuous.intervalIntegrable
        exact (continuous_pow 0).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      dsimp [g]
      simp only [Nat.cast_one, pow_one, mul_zero, Real.exp_zero, mul_one]
      have hexp_pos : 0 < Real.exp (-Λ * b) := Real.exp_pos _
      have hprod_pos : 0 < (1 / Λ) * Real.exp (-Λ * b) := mul_pos (one_div_pos.mpr hΛ) hexp_pos
      linarith
  | n + 1, Λ, b, hΛ, hb => by
      let g : ℝ → ℝ := fun t => -(t ^ (n + 1) / Λ) * Real.exp (-Λ * t)
      let g' : ℝ → ℝ := fun t =>
        t ^ (n + 1) * Real.exp (-Λ * t) - (((n : ℝ) + 1) / Λ) * (t ^ n * Real.exp (-Λ * t))
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b, HasDerivAt g (g' t) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => -(x ^ (n + 1) / Λ))
            (-((((n + 1 : ℕ) : ℝ) * t ^ n) / Λ)) t :=
          ((hasDerivAt_pow (n + 1) t).div_const Λ).neg
        have hlin : HasDerivAt (fun x : ℝ => -Λ * x) (-Λ) t := by
          have h := (hasDerivAt_id t).const_mul (-Λ)
          rw [mul_one] at h
          exact h
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-Λ * x))
            (Real.exp (-Λ * t) * (-Λ)) t := (Real.hasDerivAt_exp (-Λ * t)).comp t hlin
        have hmul : HasDerivAt g
            ((-((((n + 1 : ℕ) : ℝ) * t ^ n) / Λ)) * Real.exp (-Λ * t) +
              (-(t ^ (n + 1) / Λ)) * (Real.exp (-Λ * t) * (-Λ))) t := h1.mul h2
        have hval :
            (-((((n + 1 : ℕ) : ℝ) * t ^ n) / Λ)) * Real.exp (-Λ * t) +
              (-(t ^ (n + 1) / Λ)) * (Real.exp (-Λ * t) * (-Λ)) = g' t := by
          dsimp [g']
          push_cast
          field_simp [hΛ.ne']
          ring
        rwa [hval] at hmul
      have hcont1 : Continuous (fun t : ℝ => t ^ (n + 1) * Real.exp (-Λ * t)) :=
        (continuous_pow (n + 1)).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hcont0 : Continuous (fun t : ℝ => t ^ n * Real.exp (-Λ * t)) :=
        (continuous_pow n).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hint1 : IntervalIntegrable (fun t : ℝ => t ^ (n + 1) * Real.exp (-Λ * t)) volume 0 b :=
        hcont1.intervalIntegrable 0 b
      have hint0 : IntervalIntegrable
          (fun t : ℝ => (((n : ℝ) + 1) / Λ) * (t ^ n * Real.exp (-Λ * t))) volume 0 b :=
        (continuous_const.mul hcont0).intervalIntegrable 0 b
      have hint_g' : IntervalIntegrable g' volume 0 b := hint1.sub hint0
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g'
      have hdecomp :
          (fun t : ℝ => t ^ (n + 1) * Real.exp (-Λ * t)) =
            (fun t : ℝ => g' t + (((n : ℝ) + 1) / Λ) * (t ^ n * Real.exp (-Λ * t))) := by
        ext t
        dsimp [g']
        ring
      rw [hdecomp, intervalIntegral.integral_add hint_g' hint0, hftc,
        intervalIntegral.integral_const_mul]
      have hg0 : g 0 = 0 := by
        dsimp [g]
        rw [zero_pow (by omega : n + 1 ≠ 0)]
        ring
      have hgb_le : g b ≤ 0 := by
        dsimp [g]
        have hnn : 0 ≤ (b ^ (n + 1) / Λ) * Real.exp (-Λ * b) :=
          mul_nonneg (div_nonneg (pow_nonneg hb _) hΛ.le) (Real.exp_pos _).le
        linarith
      have hih := integral_pow_mul_exp_neg_le n hΛ hb
      have hcoeff_nn : 0 ≤ ((n : ℝ) + 1) / Λ := by positivity
      have hstep :
          (g b - g 0) + (((n : ℝ) + 1) / Λ) * ∫ t in (0 : ℝ)..b, t ^ n * Real.exp (-Λ * t) ≤
            (((n : ℝ) + 1) / Λ) * ((n.factorial : ℝ) / Λ ^ (n + 1)) := by
        have hmul := mul_le_mul_of_nonneg_left hih hcoeff_nn
        linarith
      refine le_trans hstep (le_of_eq ?_)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hΛ.ne']
      ring

/-! ## Pointwise quadratic-decay factor bound -/

/-- If `‖ζ‖ ≤ 1`, `a ∈ (0, 1]`, `q = ((a : ℂ) - ζ)⁻¹` satisfies `‖q‖ ≤ k` with `0 < k < 1`,
and `t ∈ [0, 1]`, then
`‖1 - (a : ℂ) * (t : ℂ) * q‖ ≤ Real.exp (- (((1 - k^2) * t + a^2 * k^2 * t * (1 - t)) / 2))`. -/
theorem norm_one_sub_at_inv_le_exp {a k t : ℝ} {ζ : ℂ}
    (ha_pos : 0 < a) (ha_le : a ≤ 1)
    (hk_pos : 0 < k) (hk_lt : k < 1)
    (ht0 : 0 ≤ t) (_ht1 : t ≤ 1)
    (hζ : ‖ζ‖ ≤ 1) (haζ : (a : ℂ) - ζ ≠ 0)
    (hq : ‖((a : ℂ) - ζ)⁻¹‖ ≤ k) :
    ‖(1 : ℂ) - (a : ℂ) * (t : ℂ) * ((a : ℂ) - ζ)⁻¹‖ ≤
      Real.exp (-(((1 - k ^ 2) * t + a ^ 2 * k ^ 2 * t * (1 - t)) / 2)) := by
  let q : ℂ := ((a : ℂ) - ζ)⁻¹
  have hq_norm : ‖q‖ ≤ k := hq
  have hq_sq_le : ‖q‖ ^ 2 ≤ k ^ 2 := by nlinarith [norm_nonneg q]
  have haq_sub : (a : ℂ) * q - 1 = ζ * q := by
    dsimp [q]
    have hmul : ((a : ℂ) - ζ) * ((a : ℂ) - ζ)⁻¹ = 1 := mul_inv_cancel₀ haζ
    linear_combination hmul
  have haq_norm_sq : ‖(a : ℂ) * q - 1‖ ^ 2 ≤ ‖q‖ ^ 2 := by
    rw [haq_sub, norm_mul, mul_pow]
    have hζ2 : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
    nlinarith [sq_nonneg ‖q‖]
  have hq_re_sq : q.re * q.re + q.im * q.im = ‖q‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have haq_expand : ‖(a : ℂ) * q - 1‖ ^ 2 = a ^ 2 * ‖q‖ ^ 2 - 2 * a * q.re + 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.one_re, Complex.sub_im, Complex.mul_im, add_zero,
      Complex.one_im]
    rw [← hq_re_sq]
    ring
  have h2aq_re : 1 - (1 - a ^ 2) * ‖q‖ ^ 2 ≤ 2 * a * q.re := by linarith
  have hfac_expand :
      ‖(1 : ℂ) - (a : ℂ) * (t : ℂ) * q‖ ^ 2 =
        1 - t * (2 * a * q.re) + a ^ 2 * t ^ 2 * ‖q‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.sub_im, Complex.one_im,
      Complex.mul_im]
    rw [← hq_re_sq]
    ring
  have hcoeff_nn : 0 ≤ t * (1 - a ^ 2 * (1 - t)) := by
    have ha2 : a ^ 2 ≤ 1 := by nlinarith
    have h1t : 1 - t ≤ 1 := by linarith
    have hprod : a ^ 2 * (1 - t) ≤ 1 := by nlinarith
    exact mul_nonneg ht0 (by linarith)
  have hfac_sq_le :
      ‖(1 : ℂ) - (a : ℂ) * (t : ℂ) * q‖ ^ 2 ≤
        1 - (1 - k ^ 2) * t - a ^ 2 * k ^ 2 * t * (1 - t) := by
    have h1 :
        1 - t * (2 * a * q.re) + a ^ 2 * t ^ 2 * ‖q‖ ^ 2 ≤
          1 - t * (1 - (1 - a ^ 2) * ‖q‖ ^ 2) + a ^ 2 * t ^ 2 * ‖q‖ ^ 2 := by
      nlinarith
    have h2 :
        1 - t * (1 - (1 - a ^ 2) * ‖q‖ ^ 2) + a ^ 2 * t ^ 2 * ‖q‖ ^ 2 =
          1 - t + t * (1 - a ^ 2 * (1 - t)) * ‖q‖ ^ 2 := by ring
    have h3 :
        1 - t + t * (1 - a ^ 2 * (1 - t)) * ‖q‖ ^ 2 ≤
          1 - t + t * (1 - a ^ 2 * (1 - t)) * k ^ 2 := by
      nlinarith
    linarith [hfac_expand, h1, h2, h3]
  let E : ℝ := -(((1 - k ^ 2) * t + a ^ 2 * k ^ 2 * t * (1 - t)) / 2)
  have hexp_sq :
      1 - (1 - k ^ 2) * t - a ^ 2 * k ^ 2 * t * (1 - t) ≤ (Real.exp E) ^ 2 := by
    rw [sq (Real.exp E), ← Real.exp_add]
    have harg : E + E = -((1 - k ^ 2) * t + a ^ 2 * k ^ 2 * t * (1 - t)) := by
      dsimp [E]; ring
    rw [harg]
    have hle := Real.add_one_le_exp (-((1 - k ^ 2) * t + a ^ 2 * k ^ 2 * t * (1 - t)))
    linarith
  have htot_sq : ‖(1 : ℂ) - (a : ℂ) * (t : ℂ) * q‖ ^ 2 ≤ (Real.exp E) ^ 2 :=
    le_trans hfac_sq_le hexp_sq
  have hexp_pos : 0 ≤ Real.exp E := (Real.exp_pos _).le
  nlinarith [norm_nonneg ((1 : ℂ) - (a : ℂ) * (t : ℂ) * q), htot_sq]

/-! ## Leading coefficient relation and single-antiderivative telescoping identity -/

private lemma leadingCoeff_operator_decomposition {g : ℂ[X]} {r s : ℕ} {a : ℂ}
    (hr : 1 ≤ r) (hg_deg : g.natDegree = r)
    {G : ℂ[X]} (hG_eq : G = (X - C a) * derivative g + C (s : ℂ) * g)
    (hG_deg : G.natDegree = r) :
    G.leadingCoeff = ((r : ℂ) + (s : ℂ)) * g.leadingCoeff := by
  have hg_pos : 1 ≤ g.natDegree := by omega
  have hdg_deg : (derivative g).natDegree = r - 1 := by
    rw [natDegree_derivative_complex hg_pos, hg_deg]
  have hdg_lc : (derivative g).leadingCoeff = g.leadingCoeff * (r : ℂ) := by
    rw [leadingCoeff_derivative_complex hg_pos, hg_deg]
  have hdg_coeff_r : (derivative g).coeff r = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hdg_coeff_rm1 : (derivative g).coeff (r - 1) = g.leadingCoeff * (r : ℂ) := by
    rw [← hdg_lc, leadingCoeff, hdg_deg]
  have hXdg : (X * derivative g).coeff r = g.leadingCoeff * (r : ℂ) := by
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr_eq]
    rw [coeff_X_mul, hdg_coeff_rm1]
  rw [leadingCoeff, hG_deg, hG_eq, coeff_add, coeff_C_mul]
  have hsub_mul : (X - C a) * derivative g = X * derivative g - C a * derivative g := by ring
  rw [hsub_mul, coeff_sub, coeff_C_mul, hdg_coeff_r, mul_zero, sub_zero, hXdg]
  have hg_lc : g.coeff r = g.leadingCoeff := by rw [leadingCoeff, hg_deg]
  rw [hg_lc]
  ring

/-- Single-antiderivative telescoping identity for `F(t) = ∏ j : Fin r, (1 - (a : ℂ) * (t : ℂ) * q j)`:
integrating `d/dt [ (∑_{m=0}^{s-1} A₀^m t^m / m!) F(t) ]` on `[0, 1]` yields
`1 = (∑_{m=0}^{s-1} A₀^m / m!) F(1) + (A₀^s / (s-1)!) ∫_0^1 t^{s-1} F(t) dt + ∫_0^1 P_s(t) R(t) dt`. -/
theorem single_antiderivative_telescoping {r s : ℕ} (hs1 : 1 ≤ s) (a : ℝ) (q : Fin r → ℂ) :
    let F : ℝ → ℂ := fun t => ∏ j : Fin r, ((1 : ℂ) - (a : ℂ) * (t : ℂ) * q j)
    let Fj : Fin r → ℝ → ℂ := fun j t =>
      ∏ l ∈ Finset.univ.erase j, ((1 : ℂ) - (a : ℂ) * (t : ℂ) * q l)
    let A₀ : ℂ := (a : ℂ) * ∑ j : Fin r, q j
    let Ps : ℝ → ℂ := fun t => ∑ m ∈ Finset.range s, A₀ ^ m * (t : ℂ) ^ m / (m.factorial : ℂ)
    let R : ℝ → ℂ := fun t => (a : ℂ) ^ 2 * (t : ℂ) * ∑ j : Fin r, q j ^ 2 * Fj j t
    (1 : ℂ) =
      (∑ m ∈ Finset.range s, A₀ ^ m / (m.factorial : ℂ)) * F 1 +
        (A₀ ^ s / ((s - 1).factorial : ℂ)) * (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * F t) +
        ∫ t in (0 : ℝ)..1, Ps t * R t := by
  intro F Fj A₀ Ps R
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs1
  have hsub : s' + 1 - 1 = s' := Nat.add_sub_cancel s' 1
  have hcont_lin : ∀ l : Fin r, Continuous (fun t : ℝ => (1 : ℂ) - (a : ℂ) * (t : ℂ) * q l) :=
    fun _ => continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hcont_F : Continuous F := continuous_finsetProd _ (fun j _ => hcont_lin j)
  have hcont_Fj : ∀ j : Fin r, Continuous (Fj j) :=
    fun _ => continuous_finsetProd _ (fun l _ => hcont_lin l)
  have hcont_Ps : Continuous Ps :=
    continuous_finsetSum _ (fun m _ => (continuous_const.mul (Complex.continuous_ofReal.pow m)).div_const _)
  have hcont_R : Continuous R :=
    (continuous_const.mul Complex.continuous_ofReal).mul
      (continuous_finsetSum _ (fun j _ => continuous_const.mul (hcont_Fj j)))
  have hderiv_F : ∀ t : ℝ, HasDerivAt F (-A₀ * F t - R t) t := by
    intro t
    have hprod := hasDerivAt_fun_finset_prod Finset.univ
      (fun j x => (1 : ℂ) - (a : ℂ) * (x : ℂ) * q j)
      (fun j => -((a : ℂ) * q j)) t
      (fun j _ => by
        have h1 : HasDerivAt (fun x : ℝ => (a : ℂ) * (x : ℂ) * q j) ((a : ℂ) * 1 * q j) t :=
          ((hasDerivAt_ofReal t).const_mul (a : ℂ)).mul_const (q j)
        have h2 : HasDerivAt (fun x : ℝ => (1 : ℂ) - (a : ℂ) * (x : ℂ) * q j)
            (0 - (a : ℂ) * 1 * q j) t := (hasDerivAt_const t (1 : ℂ)).sub h1
        have hval : (0 : ℂ) - (a : ℂ) * 1 * q j = -((a : ℂ) * q j) := by ring
        rwa [hval] at h2)
    have hFj_split : ∀ j : Fin r, F t = ((1 : ℂ) - (a : ℂ) * (t : ℂ) * q j) * Fj j t := by
      intro j
      dsimp [F, Fj]
      exact (Finset.mul_prod_erase Finset.univ
        (fun l => (1 : ℂ) - (a : ℂ) * (t : ℂ) * q l) (Finset.mem_univ j)).symm
    have hterm : ∀ j : Fin r,
        -((a : ℂ) * q j) * Fj j t =
          -((a : ℂ) * q j * F t) - (a : ℂ) ^ 2 * (t : ℂ) * (q j ^ 2 * Fj j t) := by
      intro j
      rw [hFj_split j]
      ring
    have heq_rhs :
        (∑ j : Fin r, -((a : ℂ) * q j) * Fj j t) = -A₀ * F t - R t := by
      calc
        ∑ j : Fin r, -((a : ℂ) * q j) * Fj j t
            = ∑ j : Fin r, (-((a : ℂ) * q j * F t) - (a : ℂ) ^ 2 * (t : ℂ) * (q j ^ 2 * Fj j t)) :=
              Finset.sum_congr rfl (fun j _ => hterm j)
        _ = -(∑ j : Fin r, (a : ℂ) * q j * F t) -
              ∑ j : Fin r, (a : ℂ) ^ 2 * (t : ℂ) * (q j ^ 2 * Fj j t) := by
              simp [Finset.sum_sub_distrib]
        _ = -A₀ * F t - R t := by
              dsimp [A₀, R]
              rw [neg_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    rwa [heq_rhs] at hprod
  have hderiv_Ps : ∀ t : ℝ,
      HasDerivAt Ps (A₀ * Ps t - A₀ ^ (s' + 1) * (t : ℂ) ^ s' / (s'.factorial : ℂ)) t := by
    intro t
    have hsum := hasDerivAt_fun_finset_sum (Finset.range (s' + 1))
      (fun m x => A₀ ^ m * (x : ℂ) ^ m / (m.factorial : ℂ))
      (fun m => A₀ ^ m * ((m : ℂ) * (t : ℂ) ^ (m - 1)) / (m.factorial : ℂ)) t
      (fun m _ => ((hasDerivAt_ofReal_pow m t).const_mul (A₀ ^ m)).div_const (m.factorial : ℂ))
    have heq_ps :
        (∑ m ∈ Finset.range (s' + 1), A₀ ^ m * ((m : ℂ) * (t : ℂ) ^ (m - 1)) / (m.factorial : ℂ)) =
          A₀ * Ps t - A₀ ^ (s' + 1) * (t : ℂ) ^ s' / (s'.factorial : ℂ) := by
      rw [Finset.sum_range_succ' (fun m => A₀ ^ m * ((m : ℂ) * (t : ℂ) ^ (m - 1)) / (m.factorial : ℂ)) s']
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
      have hshift :
          ∑ k ∈ Finset.range s',
              A₀ ^ (k + 1) * (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ (k + 1 - 1)) / ((k + 1).factorial : ℂ) =
            A₀ * ∑ k ∈ Finset.range s', A₀ ^ k * (t : ℂ) ^ k / (k.factorial : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hkp1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        field_simp [hfac_ne, hkp1_ne]
      rw [hshift]
      dsimp [Ps]
      rw [Finset.sum_range_succ]
      ring
    rwa [heq_ps] at hsum
  let Ψ : ℝ → ℂ := fun t => Ps t * F t
  let Ψ' : ℝ → ℂ := fun t =>
    -((A₀ ^ (s' + 1) / (s'.factorial : ℂ)) * ((t : ℂ) ^ s' * F t) + Ps t * R t)
  have hderiv_Ψ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Ψ (Ψ' t) t := by
    intro t _
    have hmul : HasDerivAt Ψ
        ((A₀ * Ps t - A₀ ^ (s' + 1) * (t : ℂ) ^ s' / (s'.factorial : ℂ)) * F t +
          Ps t * (-A₀ * F t - R t)) t := (hderiv_Ps t).mul (hderiv_F t)
    have hval :
        (A₀ * Ps t - A₀ ^ (s' + 1) * (t : ℂ) ^ s' / (s'.factorial : ℂ)) * F t +
          Ps t * (-A₀ * F t - R t) = Ψ' t := by
      dsimp [Ψ']
      ring
    rwa [hval] at hmul
  have hcont_term1 : Continuous (fun t : ℝ => (t : ℂ) ^ s' * F t) :=
    (Complex.continuous_ofReal.pow s').mul hcont_F
  have hint1 : IntervalIntegrable
      (fun t : ℝ => (A₀ ^ (s' + 1) / (s'.factorial : ℂ)) * ((t : ℂ) ^ s' * F t)) volume 0 1 :=
    (continuous_const.mul hcont_term1).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t : ℝ => Ps t * R t) volume 0 1 :=
    (hcont_Ps.mul hcont_R).intervalIntegrable 0 1
  have hint_Ψ' : IntervalIntegrable Ψ' volume 0 1 := (hint1.add hint2).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_Ψ hint_Ψ'
  have hint_split :
      ∫ t in (0 : ℝ)..1, Ψ' t =
        -((A₀ ^ (s' + 1) / (s'.factorial : ℂ)) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ s' * F t) -
          ∫ t in (0 : ℝ)..1, Ps t * R t := by
    dsimp [Ψ']
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul]
    ring
  have hΨ0 : Ψ 0 = 1 := by
    dsimp [Ψ, Ps, F]
    rw [Finset.sum_range_succ']
    simp [zero_pow]
  have hΨ1 : Ψ 1 = (∑ m ∈ Finset.range (s' + 1), A₀ ^ m / (m.factorial : ℂ)) * F 1 := by
    dsimp [Ψ, Ps]
    simp
  rw [hsub]
  rw [hint_split, hΨ0, hΨ1] at hftc
  linear_combination hftc

/-! ## Split-interval analytic bound and master inequality -/

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hfs hga

/-- Standalone head-interval estimate on `[0, 3 / 4]`, separated from polynomial definitions so
that `intervalIntegral.integral_finset_sum` elaborates with minimal context. -/
private lemma head_integral_bound {r s : ℕ} {ε u : ℝ} {A₀ : ℂ} {R : ℝ → ℂ}
    (hr2 : 2 ≤ r) (hε_pos : 0 < ε) (hu_pos : 0 < u)
    (hA₀_le : ‖A₀‖ ≤ (r : ℝ) * u)
    (hR_head : ∀ {t : ℝ}, 0 ≤ t → t ≤ (3 : ℝ) / 4 →
      ‖R t‖ ≤ (r : ℝ) * u ^ 2 * t *
        Real.exp (-((((r : ℝ) - 1) * (ε + u ^ 2 / 4) / 2) * t))) :
    let Ps : ℝ → ℂ := fun t => ∑ m ∈ Finset.range s, A₀ ^ m * (t : ℂ) ^ m / (m.factorial : ℂ)
    ‖∫ t in (0 : ℝ)..((3 : ℝ) / 4), Ps t * R t‖ ≤
      (1 / (r : ℝ)) *
        ∑ m ∈ Finset.range s,
          ((m : ℝ) + 1) * ((2 * (r : ℝ)) / (((r : ℝ) - 1) * Real.sqrt ε)) ^ (m + 2) := by
  intro Ps
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  have hsqrtε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  let Λ : ℝ := ((r : ℝ) - 1) * (ε + u ^ 2 / 4) / 2
  have hΛ_pos : 0 < Λ := by positivity
  let term : ℕ → ℝ → ℝ := fun m t =>
    (((r : ℝ) ^ (m + 1) * u ^ (m + 2)) / (m.factorial : ℝ)) *
      (t ^ (m + 1) * Real.exp (-Λ * t))
  have hcont_term : ∀ m : ℕ, Continuous (term m) := fun m =>
    continuous_const.mul
      ((continuous_pow (m + 1)).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hcont_gdom : Continuous (fun t : ℝ => ∑ m ∈ Finset.range s, term m t) :=
    continuous_finsetSum _ (fun m _ => hcont_term m)
  have hpt_dom : ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) ((3 : ℝ) / 4) →
      ‖Ps t * R t‖ ≤ ∑ m ∈ Finset.range s, term m t := by
    intro t ht
    rcases Set.mem_Ioc.mp ht with ⟨ht0_lt, ht34⟩
    have ht0 : 0 ≤ t := ht0_lt.le
    rw [norm_mul]
    have hPs_t :
        ‖Ps t‖ ≤ ∑ m ∈ Finset.range s, ((r : ℝ) * u) ^ m * t ^ m / (m.factorial : ℝ) := by
      dsimp [Ps]
      refine le_trans (norm_sum_le _ _) ?_
      apply Finset.sum_le_sum
      intro m _
      rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht0, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA₀_le m) (pow_nonneg ht0 m)
    have hR_t : ‖R t‖ ≤ (r : ℝ) * u ^ 2 * t * Real.exp (-Λ * t) := by
      simpa [Λ, neg_mul] using hR_head ht0 ht34
    calc
      ‖Ps t‖ * ‖R t‖
          ≤ (∑ m ∈ Finset.range s, ((r : ℝ) * u) ^ m * t ^ m / (m.factorial : ℝ)) *
              ((r : ℝ) * u ^ 2 * t * Real.exp (-Λ * t)) :=
            mul_le_mul hPs_t hR_t (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => by positivity))
      _ = ∑ m ∈ Finset.range s, term m t := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro m _
            dsimp [term]
            rw [mul_pow, pow_succ, pow_succ u (m + 1), pow_succ u m]
            ring
  have hnorm_le_int := intervalIntegral.norm_integral_le_of_norm_le
    (μ := volume)
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (Filter.Eventually.of_forall hpt_dom)
    (hcont_gdom.intervalIntegrable (μ := volume) 0 ((3 : ℝ) / 4))
  refine le_trans hnorm_le_int ?_
  have hsum_int :
      ∫ t in (0 : ℝ)..((3 : ℝ) / 4), ∑ m ∈ Finset.range s, term m t =
        ∑ m ∈ Finset.range s, ∫ t in (0 : ℝ)..((3 : ℝ) / 4), term m t :=
    intervalIntegral.integral_finsetSum
      (fun m _ => (hcont_term m).intervalIntegrable 0 ((3 : ℝ) / 4))
  rw [hsum_int, Finset.mul_sum]
  have hamgm : Real.sqrt ε * u ≤ ε + u ^ 2 / 4 := by
    have hsq : 0 ≤ (Real.sqrt ε - u / 2) ^ 2 := sq_nonneg _
    have hε_sq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε_pos.le
    nlinarith
  have hΛ_lb : ((r : ℝ) - 1) * Real.sqrt ε * u / 2 ≤ Λ := by
    dsimp [Λ]
    nlinarith
  have hru_Λ : (r : ℝ) * u / Λ ≤ (2 * (r : ℝ)) / (((r : ℝ) - 1) * Real.sqrt ε) := by
    have hdenom_pos : 0 < ((r : ℝ) - 1) * Real.sqrt ε := mul_pos hr1_pos hsqrtε_pos
    rw [div_le_div_iff₀ hΛ_pos hdenom_pos]
    nlinarith
  apply Finset.sum_le_sum
  intro m _
  dsimp [term]
  rw [intervalIntegral.integral_const_mul]
  have hexp_int := integral_pow_mul_exp_neg_le (m + 1) hΛ_pos (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hstep1 :
      (((r : ℝ) ^ (m + 1) * u ^ (m + 2)) / (m.factorial : ℝ)) *
          (∫ t in (0 : ℝ)..((3 : ℝ) / 4), t ^ (m + 1) * Real.exp (-Λ * t)) ≤
        (1 / (r : ℝ)) * (((m : ℝ) + 1) * ((r : ℝ) * u / Λ) ^ (m + 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_int
      (by positivity : 0 ≤ ((r : ℝ) ^ (m + 1) * u ^ (m + 2)) / (m.factorial : ℝ))
    refine le_trans hmul (le_of_eq ?_)
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hΛ_ne : Λ ≠ 0 := hΛ_pos.ne'
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [div_pow ((r : ℝ) * u) Λ (m + 2), mul_pow (r : ℝ) u (m + 2)]
    have hr_pow : (r : ℝ) ^ (m + 2) = (r : ℝ) * (r : ℝ) ^ (m + 1) := by
      rw [pow_succ]; ring
    have hΛ_pow : Λ ^ (m + 1 + 1) = Λ ^ (m + 2) := rfl
    rw [hr_pow, hΛ_pow]
    field_simp [hfac_ne, hr_ne, hΛ_ne]
  refine le_trans hstep1 ?_
  have hpow_le :
      ((r : ℝ) * u / Λ) ^ (m + 2) ≤
        ((2 * (r : ℝ)) / (((r : ℝ) - 1) * Real.sqrt ε)) ^ (m + 2) :=
    pow_le_pow_left₀ (by positivity) hru_Λ (m + 2)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)

private lemma split_interval_kr_le_exp {r : ℕ} {k : ℝ}
    (hr2 : 2 ≤ r) (hk_pos : 0 < k) (hk_lt : k < 1) :
    k ^ r ≤ Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * (1 - k ^ 2) / 8)) := by
  let ε : ℝ := 1 - k ^ 2
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hε_pos : 0 < ε := by dsimp [ε]; nlinarith
  have hk2_exp : k ^ 2 ≤ Real.exp (-ε) := by
    have h := Real.add_one_le_exp (-ε)
    dsimp [ε] at h ⊢
    linarith
  have hkr2 : (k ^ r) ^ 2 ≤ (Real.exp (-((r : ℝ) * ε / 2))) ^ 2 := by
    have h1 : (k ^ r) ^ 2 = (k ^ 2) ^ r := by ring
    have h2 : (k ^ 2) ^ r ≤ (Real.exp (-ε)) ^ r :=
      pow_le_pow_left₀ (sq_nonneg k) hk2_exp r
    have h3 : (Real.exp (-ε)) ^ r = (Real.exp (-((r : ℝ) * ε / 2))) ^ 2 := by
      rw [sq (Real.exp _), ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    linarith
  have hkr_half : k ^ r ≤ Real.exp (-((r : ℝ) * ε / 2)) := by
    have hexp_nn : 0 ≤ Real.exp (-((r : ℝ) * ε / 2)) := (Real.exp_pos _).le
    nlinarith [pow_nonneg hk_pos.le r, hkr2]
  refine le_trans hkr_half (Real.exp_le_exp.mpr ?_)
  have : (3 : ℝ) * ((r : ℝ) - 1) / 8 ≤ (r : ℝ) / 2 := by linarith
  nlinarith

private lemma split_interval_Ps_le {r s : ℕ} {A₀ : ℂ} {t : ℝ}
    (hr2 : 2 ≤ r) (hA₀_le_r : ‖A₀‖ ≤ (r : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖∑ m ∈ Finset.range s, A₀ ^ m * (t : ℂ) ^ m / (m.factorial : ℂ)‖ ≤
      (s : ℝ) * (r : ℝ) ^ (s - 1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  calc
    ‖∑ m ∈ Finset.range s, A₀ ^ m * (t : ℂ) ^ m / (m.factorial : ℂ)‖
        ≤ ∑ m ∈ Finset.range s, ‖A₀ ^ m * (t : ℂ) ^ m / (m.factorial : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.range s, (r : ℝ) ^ (s - 1) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [Finset.mem_range] at hm
        rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ht0, Complex.norm_natCast]
        have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos m)
        have hfac1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
        have htm : t ^ m ≤ 1 := pow_le_one₀ ht0 ht1
        have hAm : ‖A₀‖ ^ m ≤ (r : ℝ) ^ m := pow_le_pow_left₀ (norm_nonneg _) hA₀_le_r m
        have hrm : (r : ℝ) ^ m ≤ (r : ℝ) ^ (s - 1) := pow_le_pow_right₀ hr_ge1 (by omega)
        have hnum : ‖A₀‖ ^ m * t ^ m ≤ (r : ℝ) ^ (s - 1) := by
          calc
            ‖A₀‖ ^ m * t ^ m ≤ (r : ℝ) ^ m * 1 :=
              mul_le_mul hAm htm (pow_nonneg ht0 m) (pow_nonneg hr_pos.le m)
            _ ≤ (r : ℝ) ^ (s - 1) := by linarith
        rw [div_le_iff₀ hfac_pos]
        have hrs_nn : 0 ≤ (r : ℝ) ^ (s - 1) := pow_nonneg hr_pos.le _
        nlinarith
    _ = (s : ℝ) * (r : ℝ) ^ (s - 1) := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma split_interval_R_bound {r : ℕ} {a k t : ℝ} {ζ : Fin r → ℂ}
    (hr2 : 2 ≤ r) (ha_pos : 0 < a) (ha_le : a ≤ 1)
    (hk_pos : 0 < k) (hk_lt : k < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hζ_le1 : ∀ j : Fin r, ‖ζ j‖ ≤ 1)
    (haζ_ne : ∀ j : Fin r, (a : ℂ) - ζ j ≠ 0)
    (hq_le : ∀ j : Fin r, ‖((a : ℂ) - ζ j)⁻¹‖ ≤ k) :
    ‖(a : ℂ) ^ 2 * (t : ℂ) *
        ∑ j : Fin r, ((a : ℂ) - ζ j)⁻¹ ^ 2 *
          ∏ l ∈ Finset.univ.erase j, ((1 : ℂ) - (a : ℂ) * (t : ℂ) * ((a : ℂ) - ζ l)⁻¹)‖ ≤
      (r : ℝ) * (a * k) ^ 2 * t *
        Real.exp (-(((r : ℝ) - 1) * ((1 - k ^ 2) * t + (a * k) ^ 2 * t * (1 - t)) / 2)) := by
  have hr_pos_nat : 1 ≤ r := by omega
  let q : Fin r → ℂ := fun j => ((a : ℂ) - ζ j)⁻¹
  let ε : ℝ := 1 - k ^ 2
  let u : ℝ := a * k
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg ht0]
  have hFj_le : ∀ j : Fin r,
      ‖∏ l ∈ Finset.univ.erase j, ((1 : ℂ) - (a : ℂ) * (t : ℂ) * q l)‖ ≤
        Real.exp (-(((r : ℝ) - 1) * (ε * t + u ^ 2 * t * (1 - t)) / 2)) := by
    intro j
    rw [norm_prod]
    let E : ℝ := -((ε * t + u ^ 2 * t * (1 - t)) / 2)
    have hprod :
        (∏ l ∈ Finset.univ.erase j, ‖(1 : ℂ) - (a : ℂ) * (t : ℂ) * q l‖) ≤
          ∏ _l ∈ Finset.univ.erase j, Real.exp E := by
      apply finset_prod_le_prod_real _ _ _ (fun _ _ => norm_nonneg _)
      intro l _
      have hexp := norm_one_sub_at_inv_le_exp ha_pos ha_le hk_pos hk_lt ht0 ht1
        (hζ_le1 l) (haζ_ne l) (hq_le l)
      have harg : -(((1 - k ^ 2) * t + a ^ 2 * k ^ 2 * t * (1 - t)) / 2) = E := by
        dsimp [E, ε, u]; ring
      rwa [← harg]
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin,
      ← Real.exp_nat_mul] at hprod
    have hrcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr_pos_nat, Nat.cast_one]
    rw [hrcast] at hprod
    have harg2 : ((r : ℝ) - 1) * E = -(((r : ℝ) - 1) * (ε * t + u ^ 2 * t * (1 - t)) / 2) := by
      dsimp [E]; ring
    rwa [harg2] at hprod
  have hsum_R :
      ‖∑ j : Fin r, q j ^ 2 * ∏ l ∈ Finset.univ.erase j, ((1 : ℂ) - (a : ℂ) * (t : ℂ) * q l)‖ ≤
        (r : ℝ) * k ^ 2 * Real.exp (-(((r : ℝ) - 1) * (ε * t + u ^ 2 * t * (1 - t)) / 2)) := by
    calc
      ‖∑ j : Fin r, q j ^ 2 * ∏ l ∈ Finset.univ.erase j, ((1 : ℂ) - (a : ℂ) * (t : ℂ) * q l)‖
          ≤ ∑ j : Fin r, ‖q j ^ 2 * ∏ l ∈ Finset.univ.erase j, ((1 : ℂ) - (a : ℂ) * (t : ℂ) * q l)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _j : Fin r,
            k ^ 2 * Real.exp (-(((r : ℝ) - 1) * (ε * t + u ^ 2 * t * (1 - t)) / 2)) := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul, norm_pow]
          have hq2 : ‖q j‖ ^ 2 ≤ k ^ 2 := by nlinarith [hq_le j, norm_nonneg (q j)]
          exact mul_le_mul hq2 (hFj_le j) (norm_nonneg _) (sq_nonneg k)
      _ = (r : ℝ) * k ^ 2 * Real.exp (-(((r : ℝ) - 1) * (ε * t + u ^ 2 * t * (1 - t)) / 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc
    a ^ 2 * t *
        ‖∑ j : Fin r, q j ^ 2 * ∏ l ∈ Finset.univ.erase j, ((1 : ℂ) - (a : ℂ) * (t : ℂ) * q l)‖
        ≤ a ^ 2 * t *
            ((r : ℝ) * k ^ 2 *
              Real.exp (-(((r : ℝ) - 1) * (ε * t + u ^ 2 * t * (1 - t)) / 2))) :=
          mul_le_mul_of_nonneg_left hsum_R (by positivity)
    _ = (r : ℝ) * u ^ 2 * t *
          Real.exp (-(((r : ℝ) - 1) * (ε * t + u ^ 2 * t * (1 - t)) / 2)) := by
          dsimp [u]; ring

private lemma split_interval_tail_le {r s : ℕ} {ε u : ℝ} {Ps R : ℝ → ℂ}
    (hs1 : 1 ≤ s) (hr2 : 2 ≤ r) (hε_pos : 0 < ε) (hu_pos : 0 < u) (hu_le1 : u ≤ 1)
    (hPs_sharp : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ‖Ps t‖ ≤ (s : ℝ) * (r : ℝ) ^ (s - 1))
    (hR_bound : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      ‖R t‖ ≤ (r : ℝ) * u ^ 2 * t *
        Real.exp (-(((r : ℝ) - 1) * (ε * t + u ^ 2 * t * (1 - t)) / 2))) :
    ‖∫ t in ((3 : ℝ) / 4)..1, Ps t * R t‖ ≤
      (s : ℝ) * (r : ℝ) ^ s * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hconst_sharp :
      ∀ t ∈ Set.uIoc ((3 : ℝ) / 4) 1,
        ‖Ps t * R t‖ ≤
          (s : ℝ) * (r : ℝ) ^ s * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : ((3 : ℝ) / 4) ≤ 1), Set.mem_Ioc] at ht
    rcases ht with ⟨ht34, ht1⟩
    have ht0 : 0 ≤ t := by linarith
    rw [norm_mul]
    have h1 := hPs_sharp ht0 ht1
    have h2 := hR_bound ht0 ht1
    have hexp_tail :
        Real.exp (-(((r : ℝ) - 1) * (ε * t + u ^ 2 * t * (1 - t)) / 2)) ≤
          Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) := by
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ u ^ 2 * t * (1 - t) :=
        mul_nonneg (mul_nonneg (sq_nonneg u) ht0) (by linarith)
      have hεt : (3 : ℝ) / 4 * ε ≤ ε * t := by nlinarith
      have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith
      nlinarith
    have hru2t : (r : ℝ) * u ^ 2 * t ≤ (r : ℝ) := by
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      have hu2t : u ^ 2 * t ≤ 1 := by nlinarith
      nlinarith
    have hR_tail : ‖R t‖ ≤ (r : ℝ) * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) := by
      calc
        ‖R t‖ ≤ (r : ℝ) * u ^ 2 * t *
            Real.exp (-(((r : ℝ) - 1) * (ε * t + u ^ 2 * t * (1 - t)) / 2)) := h2
        _ ≤ (r : ℝ) * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) :=
            mul_le_mul hru2t hexp_tail (Real.exp_pos _).le hr_pos.le
    have hrs_pow : (r : ℝ) ^ (s - 1) * (r : ℝ) = (r : ℝ) ^ s := by
      rw [← pow_succ, Nat.sub_add_cancel hs1]
    calc
      ‖Ps t‖ * ‖R t‖
          ≤ ((s : ℝ) * (r : ℝ) ^ (s - 1)) *
              ((r : ℝ) * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8))) :=
            mul_le_mul h1 hR_tail (norm_nonneg _) (by positivity)
      _ = (s : ℝ) * ((r : ℝ) ^ (s - 1) * (r : ℝ)) *
            Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) := by ring
      _ = (s : ℝ) * (r : ℝ) ^ s * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) := by
            rw [hrs_pow]
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hconst_sharp
  have habs : |(1 : ℝ) - (3 : ℝ) / 4| ≤ 1 := by norm_num
  calc
    ‖∫ t in ((3 : ℝ) / 4)..1, Ps t * R t‖
        ≤ ((s : ℝ) * (r : ℝ) ^ s * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8))) *
            |(1 : ℝ) - (3 : ℝ) / 4| := hnorm_int
    _ ≤ ((s : ℝ) * (r : ℝ) ^ s * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8))) * 1 :=
          mul_le_mul_of_nonneg_left habs (by positivity)
    _ = (s : ℝ) * (r : ℝ) ^ s * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) := mul_one _

/-- Pure analytic split-interval estimate on `[0, 3/4] ∪ [3/4, 1]` given `ζ : Fin r → ℂ` in the
closed unit disk at distance `≥ 1 / k` from `a ∈ (0, 1]` and `‖∫_0^1 t^{s-1} F(t) dt‖ ≤ k^r`. -/
private lemma split_interval_analytic_estimate {r s : ℕ} {a k : ℝ}
    (hs1 : 1 ≤ s) (hr2 : 2 ≤ r)
    (ha_pos : 0 < a) (ha_le : a ≤ 1)
    (hk_pos : 0 < k) (hk_lt : k < 1)
    (ζ : Fin r → ℂ)
    (hζ_le1 : ∀ j : Fin r, ‖ζ j‖ ≤ 1)
    (haζ_ne : ∀ j : Fin r, (a : ℂ) - ζ j ≠ 0)
    (hq_le : ∀ j : Fin r, ‖((a : ℂ) - ζ j)⁻¹‖ ≤ k)
    (hmom_le :
      ‖∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (s - 1) * ∏ j : Fin r, ((1 : ℂ) - (a : ℂ) * (t : ℂ) * ((a : ℂ) - ζ j)⁻¹)‖ ≤
          k ^ r) :
    let ε : ℝ := 1 - k ^ 2
    (1 : ℝ) ≤
      (2 * (s : ℝ) + 1) * (r : ℝ) ^ s * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) +
        (1 / (r : ℝ)) *
          ∑ m ∈ Finset.range s,
            ((m : ℝ) + 1) * ((2 * (r : ℝ)) / (((r : ℝ) - 1) * Real.sqrt ε)) ^ (m + 2) := by
  intro ε
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  have hε_pos : 0 < ε := by dsimp [ε]; nlinarith
  let q : Fin r → ℂ := fun j => ((a : ℂ) - ζ j)⁻¹
  let F : ℝ → ℂ := fun t => ∏ j : Fin r, ((1 : ℂ) - (a : ℂ) * (t : ℂ) * q j)
  let Fj : Fin r → ℝ → ℂ := fun j t =>
    ∏ l ∈ Finset.univ.erase j, ((1 : ℂ) - (a : ℂ) * (t : ℂ) * q l)
  let A₀ : ℂ := (a : ℂ) * ∑ j : Fin r, q j
  let Ps : ℝ → ℂ := fun t => ∑ m ∈ Finset.range s, A₀ ^ m * (t : ℂ) ^ m / (m.factorial : ℂ)
  let R : ℝ → ℂ := fun t => (a : ℂ) ^ 2 * (t : ℂ) * ∑ j : Fin r, q j ^ 2 * Fj j t
  have htele := single_antiderivative_telescoping hs1 a q
  dsimp only at htele
  change (1 : ℂ) =
    (∑ m ∈ Finset.range s, A₀ ^ m / (m.factorial : ℂ)) * F 1 +
      (A₀ ^ s / ((s - 1).factorial : ℂ)) * (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * F t) +
      ∫ t in (0 : ℝ)..1, Ps t * R t at htele
  let u : ℝ := a * k
  have hu_pos : 0 < u := mul_pos ha_pos hk_pos
  have hu_le1 : u ≤ 1 := by nlinarith
  have hA₀_le : ‖A₀‖ ≤ (r : ℝ) * u := by
    dsimp [A₀, u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    have hsum_q : ‖∑ j : Fin r, q j‖ ≤ (r : ℝ) * k := by
      calc
        ‖∑ j : Fin r, q j‖ ≤ ∑ j : Fin r, ‖q j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin r, k := Finset.sum_le_sum (fun j _ => hq_le j)
        _ = (r : ℝ) * k := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      a * ‖∑ j : Fin r, q j‖ ≤ a * ((r : ℝ) * k) := mul_le_mul_of_nonneg_left hsum_q ha_pos.le
      _ = (r : ℝ) * (a * k) := by ring
  have hA₀_le_r : ‖A₀‖ ≤ (r : ℝ) := by
    calc
      ‖A₀‖ ≤ (r : ℝ) * u := hA₀_le
      _ ≤ (r : ℝ) * 1 := mul_le_mul_of_nonneg_left hu_le1 hr_pos.le
      _ = (r : ℝ) := mul_one _
  have hF1_le : ‖F 1‖ ≤ k ^ r := by
    dsimp [F]
    rw [norm_prod]
    have h1 : (∏ j : Fin r, ‖(1 : ℂ) - (a : ℂ) * (1 : ℂ) * q j‖) ≤ ∏ _j : Fin r, k := by
      apply finset_prod_le_prod_real _ _ _ (fun _ _ => norm_nonneg _)
      intro j _
      have hid : (1 : ℂ) - (a : ℂ) * (1 : ℂ) * q j = -(ζ j * q j) := by
        dsimp [q]
        have hmul : ((a : ℂ) - ζ j) * ((a : ℂ) - ζ j)⁻¹ = 1 := mul_inv_cancel₀ (haζ_ne j)
        linear_combination -hmul
      rw [hid, norm_neg, norm_mul]
      nlinarith [hζ_le1 j, hq_le j, norm_nonneg (ζ j), norm_nonneg (q j)]
    simpa [Finset.prod_const, Finset.card_fin] using h1
  have hkr_le_exp : k ^ r ≤ Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) :=
    split_interval_kr_le_exp hr2 hk_pos hk_lt
  have hPs_sharp : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ‖Ps t‖ ≤ (s : ℝ) * (r : ℝ) ^ (s - 1) :=
    fun ht0 ht1 => split_interval_Ps_le hr2 hA₀_le_r ht0 ht1
  have hbm_le :
      ‖(∑ m ∈ Finset.range s, A₀ ^ m / (m.factorial : ℂ)) * F 1 +
          (A₀ ^ s / ((s - 1).factorial : ℂ)) * (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * F t)‖ ≤
        ((s : ℝ) + 1) * (r : ℝ) ^ s * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) := by
    have hPs1 : ‖∑ m ∈ Finset.range s, A₀ ^ m / (m.factorial : ℂ)‖ ≤ (s : ℝ) * (r : ℝ) ^ s := by
      have h1 : ‖Ps 1‖ ≤ (s : ℝ) * (r : ℝ) ^ (s - 1) := hPs_sharp zero_le_one le_rfl
      have h2 : (r : ℝ) ^ (s - 1) ≤ (r : ℝ) ^ s := pow_le_pow_right₀ hr_ge1 (by omega)
      have h3 : (s : ℝ) * (r : ℝ) ^ (s - 1) ≤ (s : ℝ) * (r : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg s)
      have hPs1_eq : Ps 1 = ∑ m ∈ Finset.range s, A₀ ^ m / (m.factorial : ℂ) := by simp [Ps]
      linarith [hPs1_eq ▸ h1]
    have hAs_fac : ‖A₀ ^ s / ((s - 1).factorial : ℂ)‖ ≤ (r : ℝ) ^ s := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      have hfac_pos : (0 : ℝ) < ((s - 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (s - 1))
      have hfac1 : (1 : ℝ) ≤ ((s - 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (s - 1)
      have hAs : ‖A₀‖ ^ s ≤ (r : ℝ) ^ s := pow_le_pow_left₀ (norm_nonneg _) hA₀_le_r s
      rw [div_le_iff₀ hfac_pos]
      have hrs_nn : 0 ≤ (r : ℝ) ^ s := pow_nonneg hr_pos.le s
      nlinarith
    calc
      ‖(∑ m ∈ Finset.range s, A₀ ^ m / (m.factorial : ℂ)) * F 1 +
          (A₀ ^ s / ((s - 1).factorial : ℂ)) * (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * F t)‖
          ≤ ‖∑ m ∈ Finset.range s, A₀ ^ m / (m.factorial : ℂ)‖ * ‖F 1‖ +
              ‖A₀ ^ s / ((s - 1).factorial : ℂ)‖ *
                ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * F t‖ := by
            refine le_trans (norm_add_le _ _) ?_
            rw [norm_mul, norm_mul]
      _ ≤ ((s : ℝ) * (r : ℝ) ^ s) * k ^ r + (r : ℝ) ^ s * k ^ r := by
            refine add_le_add (mul_le_mul hPs1 hF1_le (norm_nonneg _) (by positivity))
              (mul_le_mul hAs_fac hmom_le (norm_nonneg _) (by positivity))
      _ = ((s : ℝ) + 1) * (r : ℝ) ^ s * k ^ r := by ring
      _ ≤ ((s : ℝ) + 1) * (r : ℝ) ^ s * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) :=
            mul_le_mul_of_nonneg_left hkr_le_exp (by positivity)
  have hR_bound : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      ‖R t‖ ≤ (r : ℝ) * u ^ 2 * t *
        Real.exp (-(((r : ℝ) - 1) * (ε * t + u ^ 2 * t * (1 - t)) / 2)) :=
    fun ht0 ht1 => split_interval_R_bound hr2 ha_pos ha_le hk_pos hk_lt ht0 ht1 hζ_le1 haζ_ne hq_le
  have hcont_Ps : Continuous Ps :=
    continuous_finsetSum _ (fun m _ => (continuous_const.mul (Complex.continuous_ofReal.pow m)).div_const _)
  have hcont_R : Continuous R := by
    refine (continuous_const.mul Complex.continuous_ofReal).mul ?_
    refine continuous_finsetSum _ (fun _ _ => continuous_const.mul ?_)
    exact continuous_finsetProd _ (fun _ _ =>
      continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hint_0_34 : IntervalIntegrable (fun t : ℝ => Ps t * R t) volume 0 ((3 : ℝ) / 4) :=
    (hcont_Ps.mul hcont_R).intervalIntegrable 0 ((3 : ℝ) / 4)
  have hint_34_1 : IntervalIntegrable (fun t : ℝ => Ps t * R t) volume ((3 : ℝ) / 4) 1 :=
    (hcont_Ps.mul hcont_R).intervalIntegrable ((3 : ℝ) / 4) 1
  have hsplit_int :
      ∫ t in (0 : ℝ)..1, Ps t * R t =
        (∫ t in (0 : ℝ)..((3 : ℝ) / 4), Ps t * R t) +
          ∫ t in ((3 : ℝ) / 4)..1, Ps t * R t :=
    (intervalIntegral.integral_add_adjacent_intervals hint_0_34 hint_34_1).symm
  have htail_le :
      ‖∫ t in ((3 : ℝ) / 4)..1, Ps t * R t‖ ≤
        (s : ℝ) * (r : ℝ) ^ s * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) :=
    split_interval_tail_le hs1 hr2 hε_pos hu_pos hu_le1 hPs_sharp hR_bound
  have hhead_le :
      ‖∫ t in (0 : ℝ)..((3 : ℝ) / 4), Ps t * R t‖ ≤
        (1 / (r : ℝ)) *
          ∑ m ∈ Finset.range s,
            ((m : ℝ) + 1) * ((2 * (r : ℝ)) / (((r : ℝ) - 1) * Real.sqrt ε)) ^ (m + 2) := by
    apply head_integral_bound hr2 hε_pos hu_pos hA₀_le
    intro t ht0 ht34
    refine le_trans (hR_bound ht0 (by linarith)) ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hu2t : u ^ 2 * t / 4 ≤ u ^ 2 * t * (1 - t) := by
      have : (1 : ℝ) / 4 ≤ 1 - t := by linarith
      have hu2t_nn : 0 ≤ u ^ 2 * t := mul_nonneg (sq_nonneg u) ht0
      nlinarith
    have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith
    nlinarith
  calc
    (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
    _ ≤ ‖(∑ m ∈ Finset.range s, A₀ ^ m / (m.factorial : ℂ)) * F 1 +
            (A₀ ^ s / ((s - 1).factorial : ℂ)) * (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * F t)‖ +
          ‖∫ t in (0 : ℝ)..1, Ps t * R t‖ := by
        conv_lhs => rw [htele]
        exact norm_add_le _ _
    _ ≤ ‖(∑ m ∈ Finset.range s, A₀ ^ m / (m.factorial : ℂ)) * F 1 +
            (A₀ ^ s / ((s - 1).factorial : ℂ)) * (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * F t)‖ +
          (‖∫ t in (0 : ℝ)..((3 : ℝ) / 4), Ps t * R t‖ +
            ‖∫ t in ((3 : ℝ) / 4)..1, Ps t * R t‖) := by
        rw [hsplit_int]
        exact add_le_add le_rfl (norm_add_le _ _)
    _ ≤ (2 * (s : ℝ) + 1) * (r : ℝ) ^ s * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) +
          (1 / (r : ℝ)) *
            ∑ m ∈ Finset.range s,
              ((m : ℝ) + 1) * ((2 * (r : ℝ)) / (((r : ℝ) - 1) * Real.sqrt ε)) ^ (m + 2) := by
        linarith [hbm_le, htail_le, hhead_le]

/-- **Weighted Origin Master Inequality**:
Let `p` be a degree-`n` unit-disk polynomial (`IsUnitDiskPoly n p`) with `1 ≤ s < n` and
`r := n - s ≥ 2`. Suppose `p` has a real root `a ∈ (0, 1]` and every root `ζ` of `higherDeriv s p`
has `1 / k ≤ ‖(a : ℂ) - ζ‖` where `0 < k < 1` and `ε := 1 - k^2`. Then:
`1 ≤ (2s + 1) r^s exp(- 3 (r - 1) ε / 8) + (1 / r) ∑_{m=0}^{s-1} (m + 1) (2 r / ((r - 1) √ε))^{m + 2}`. -/
theorem weighted_origin_master_inequality {n s : ℕ} {p : ℂ[X]} {a k : ℝ}
    (hp : IsUnitDiskPoly n p) (hs1 : 1 ≤ s) (hr2 : 2 ≤ n - s)
    (ha_pos : 0 < a) (ha_le : a ≤ 1) (ha_root : p.IsRoot (a : ℂ))
    (hk_pos : 0 < k) (hk_lt : k < 1)
    (hdist : ∀ ζ : ℂ, (higherDeriv s p).IsRoot ζ → 1 / k ≤ ‖(a : ℂ) - ζ‖) :
    let r : ℕ := n - s
    let ε : ℝ := 1 - k ^ 2
    (1 : ℝ) ≤
      (2 * (s : ℝ) + 1) * (r : ℝ) ^ s * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) +
        (1 / (r : ℝ)) *
          ∑ m ∈ Finset.range s,
            ((m : ℝ) + 1) * ((2 * (r : ℝ)) / (((r : ℝ) - 1) * Real.sqrt ε)) ^ (m + 2) := by
  intro r
  have hsn : s < n := by omega
  have hr_pos_nat : 1 ≤ r := by omega
  obtain ⟨P₀, hP₀_eq⟩ := dvd_iff_isRoot.mpr ha_root
  have hxa_ne : (X - C (a : ℂ) : ℂ[X]) ≠ 0 := X_sub_C_ne_zero (a : ℂ)
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hP₀_eq; exact hp.1 hP₀_eq
  have hP₀_deg : P₀.natDegree = n - 1 := by
    have := natDegree_mul hxa_ne hP₀_ne
    rw [← hP₀_eq, hp.2.1, natDegree_X_sub_C] at this
    omega
  have hP₀_roots : ∀ z : ℂ, P₀.IsRoot z → ‖z‖ ≤ 1 := by
    intro z hz
    apply hp.2.2 z
    rw [IsRoot.def, hP₀_eq, eval_mul, hz.eq_zero, mul_zero]
  let g : ℂ[X] := higherDeriv (s - 1) P₀
  let G : ℂ[X] := higherDeriv s p
  have hsm1_lt : s - 1 < P₀.natDegree := by omega
  have hg_ne : g ≠ 0 := higherDeriv_ne_zero hP₀_ne (Nat.le_of_lt hsm1_lt)
  have hg_deg : g.natDegree = r := by
    dsimp [g, r]
    rw [natDegree_higherDeriv hP₀_ne (Nat.le_of_lt hsm1_lt), hP₀_deg]
    omega
  have hg_roots : ∀ η : ℂ, g.IsRoot η → ‖η‖ ≤ 1 :=
    fun _ hη => roots_higherDeriv_norm_le_one hsm1_lt hP₀_roots hη
  have hG_ne : G ≠ 0 := higherDeriv_ne_zero hp.1 (by rw [hp.2.1]; omega)
  have hG_deg : G.natDegree = r := by
    dsimp [G, r]
    rw [natDegree_higherDeriv hp.1 (by rw [hp.2.1]; omega), hp.2.1]
  have hG_roots : ∀ ζ : ℂ, G.IsRoot ζ → ‖ζ‖ ≤ 1 :=
    fun _ hζ => roots_higherDeriv_norm_le_one (by rw [hp.2.1]; omega) hp.2.2 hζ
  have hG_eq : G = (X - C (a : ℂ)) * derivative g + C (s : ℂ) * g := by
    dsimp [G]
    conv_lhs => rw [hP₀_eq]
    rw [higherDeriv_X_sub_C_mul hs1]
    have hsub : higherDeriv s P₀ = derivative g := by
      dsimp [g]
      conv_lhs => rw [← Nat.sub_add_cancel hs1, higherDeriv_succ]
    rw [hsub]
  have hG_lc_rel : G.leadingCoeff = ((r : ℂ) + (s : ℂ)) * g.leadingCoeff :=
    leadingCoeff_operator_decomposition hr_pos_nat hg_deg hG_eq hG_deg
  obtain ⟨η, hg_fac⟩ := exists_fin_roots_of_natDegree r hg_ne hg_deg
  obtain ⟨ζ, hG_fac⟩ := exists_fin_roots_of_natDegree r hG_ne hG_deg
  have hg_lc_ne : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg_ne
  have hG_lc_ne : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG_ne
  have hη_root : ∀ j : Fin r, g.IsRoot (η j) := by
    intro j
    rw [IsRoot.def]
    conv_lhs => rw [hg_fac]
    exact (isRoot_C_mul_prod_X_sub_C_iff hg_lc_ne η (η j)).mpr ⟨j, rfl⟩
  have hζ_root : ∀ j : Fin r, G.IsRoot (ζ j) := by
    intro j
    rw [IsRoot.def]
    conv_lhs => rw [hG_fac]
    exact (isRoot_C_mul_prod_X_sub_C_iff hG_lc_ne ζ (ζ j)).mpr ⟨j, rfl⟩
  have hη_le1 : ∀ j : Fin r, ‖η j‖ ≤ 1 := fun j => hg_roots (η j) (hη_root j)
  have hζ_le1 : ∀ j : Fin r, ‖ζ j‖ ≤ 1 := fun j => hG_roots (ζ j) (hζ_root j)
  have hζ_dist : ∀ j : Fin r, 1 / k ≤ ‖(a : ℂ) - ζ j‖ := fun j => hdist (ζ j) (hζ_root j)
  have haζ_ne : ∀ j : Fin r, (a : ℂ) - ζ j ≠ 0 := by
    intro j h0
    have hd := hζ_dist j
    rw [h0, norm_zero] at hd
    linarith [one_div_pos.mpr hk_pos]
  have hq_le : ∀ j : Fin r, ‖((a : ℂ) - ζ j)⁻¹‖ ≤ k := by
    intro j
    rw [norm_inv]
    have hd := hζ_dist j
    rw [one_div] at hd
    exact inv_le_of_inv_le₀ hk_pos hd
  have hg0_norm : ‖eval 0 g‖ ≤ ‖g.leadingCoeff‖ := by
    conv_lhs => rw [hg_fac]
    rw [eval_mul, eval_C, eval_prod, norm_mul, norm_prod]
    have hprod_le : (∏ j : Fin r, ‖eval (0 : ℂ) (X - C (η j))‖) ≤ ∏ _j : Fin r, (1 : ℝ) := by
      apply finset_prod_le_prod_real _ _ _ (fun _ _ => norm_nonneg _)
      intro j _; simpa using hη_le1 j
    rw [Finset.prod_const_one] at hprod_le
    nlinarith [norm_nonneg g.leadingCoeff]
  have hGa_eq : eval (a : ℂ) G = G.leadingCoeff * ∏ j : Fin r, ((a : ℂ) - ζ j) := by
    conv_lhs => rw [hG_fac]
    simp [eval_prod]
  have hGa_ne : eval (a : ℂ) G ≠ 0 := by
    rw [hGa_eq]
    exact mul_ne_zero hG_lc_ne (Finset.prod_ne_zero_iff.mpr (fun j _ => haζ_ne j))
  have hratio_le : ‖eval 0 g / eval (a : ℂ) G‖ ≤ k ^ r := by
    rw [norm_div, hGa_eq, hG_lc_rel, norm_mul, norm_mul, norm_prod]
    have hrs_cast : ‖((r : ℂ) + (s : ℂ))‖ = (r : ℝ) + (s : ℝ) := by
      have hc : ((r : ℂ) + (s : ℂ)) = ((((r : ℝ) + (s : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hrs_cast]
    have hrs_ge1 : (1 : ℝ) ≤ (r : ℝ) + (s : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos_nat
      have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      linarith
    have hglc_pos : 0 < ‖g.leadingCoeff‖ := norm_pos_iff.mpr hg_lc_ne
    have hprod_pos : 0 < ∏ j : Fin r, ‖(a : ℂ) - ζ j‖ :=
      Finset.prod_pos (fun j _ => norm_pos_iff.mpr (haζ_ne j))
    rw [div_le_iff₀ (mul_pos (mul_pos (by positivity) hglc_pos) hprod_pos)]
    have hinv_prod : (1 : ℝ) ≤ k ^ r * ∏ j : Fin r, ‖(a : ℂ) - ζ j‖ := by
      have h1 : (∏ _j : Fin r, (1 : ℝ)) ≤ ∏ j : Fin r, (k * ‖(a : ℂ) - ζ j‖) := by
        apply finset_prod_le_prod_real _ _ _ (fun _ _ => zero_le_one)
        intro j _
        rw [mul_comm]
        exact (div_le_iff₀ hk_pos).mp (hζ_dist j)
      rw [Finset.prod_const_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at h1
      exact h1
    calc
      ‖eval 0 g‖ ≤ ‖g.leadingCoeff‖ * 1 := by linarith
      _ ≤ ‖g.leadingCoeff‖ * (k ^ r * ∏ j : Fin r, ‖(a : ℂ) - ζ j‖) :=
          mul_le_mul_of_nonneg_left hinv_prod hglc_pos.le
      _ ≤ ((r : ℝ) + (s : ℝ)) * ‖g.leadingCoeff‖ * (k ^ r * ∏ j : Fin r, ‖(a : ℂ) - ζ j‖) := by
          have hnn : 0 ≤ ‖g.leadingCoeff‖ * (k ^ r * ∏ j : Fin r, ‖(a : ℂ) - ζ j‖) := by positivity
          nlinarith
      _ = k ^ r * (((r : ℝ) + (s : ℝ)) * ‖g.leadingCoeff‖ * ∏ j : Fin r, ‖(a : ℂ) - ζ j‖) := by
          ring
  let F : ℝ → ℂ := fun t => ∏ j : Fin r, ((1 : ℂ) - (a : ℂ) * (t : ℂ) * ((a : ℂ) - ζ j)⁻¹)
  have hG_seg : ∀ t : ℝ, eval ((a : ℂ) - (a : ℂ) * (t : ℂ)) G = eval (a : ℂ) G * F t := by
    intro t
    rw [hGa_eq]
    conv_lhs => rw [hG_fac]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, F]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    have hqj : ((a : ℂ) - ζ j) * ((a : ℂ) - ζ j)⁻¹ = 1 := mul_inv_cancel₀ (haζ_ne j)
    calc
      (a : ℂ) - (a : ℂ) * (t : ℂ) - ζ j
          = ((a : ℂ) - ζ j) - (a : ℂ) * (t : ℂ) * (((a : ℂ) - ζ j) * ((a : ℂ) - ζ j)⁻¹) := by
            rw [hqj, mul_one]; ring
      _ = ((a : ℂ) - ζ j) * (1 - (a : ℂ) * (t : ℂ) * ((a : ℂ) - ζ j)⁻¹) := by ring
  let Φ : ℝ → ℂ := fun t => (t : ℂ) ^ s * eval ((a : ℂ) - (a : ℂ) * (t : ℂ)) g
  have hderiv_Φ : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt Φ (eval (a : ℂ) G * ((t : ℂ) ^ (s - 1) * F t)) t := by
    intro t _
    have hpow_d := hasDerivAt_ofReal_pow s t
    have hseg : HasDerivAt (fun x : ℝ => (a : ℂ) - (a : ℂ) * (x : ℂ)) (-(a : ℂ)) t := by
      have h1 : HasDerivAt (fun x : ℝ => (a : ℂ) * (x : ℂ)) ((a : ℂ) * 1) t :=
        (hasDerivAt_ofReal t).const_mul (a : ℂ)
      have h2 : HasDerivAt (fun x : ℝ => (a : ℂ) - (a : ℂ) * (x : ℂ)) (0 - (a : ℂ) * 1) t :=
        (hasDerivAt_const t (a : ℂ)).sub h1
      have hv : (0 : ℂ) - (a : ℂ) * 1 = -(a : ℂ) := by ring
      rwa [hv] at h2
    have hg_d : HasDerivAt (fun x : ℝ => eval ((a : ℂ) - (a : ℂ) * (x : ℂ)) g)
        (-(a : ℂ) * eval ((a : ℂ) - (a : ℂ) * (t : ℂ)) (derivative g)) t := by
      have hcomp := (g.hasDerivAt ((a : ℂ) - (a : ℂ) * (t : ℂ))).scomp t hseg
      rw [smul_eq_mul] at hcomp
      exact hcomp
    have hmul : HasDerivAt Φ
        (((s : ℂ) * (t : ℂ) ^ (s - 1)) * eval ((a : ℂ) - (a : ℂ) * (t : ℂ)) g +
          (t : ℂ) ^ s * (-(a : ℂ) * eval ((a : ℂ) - (a : ℂ) * (t : ℂ)) (derivative g))) t :=
      hpow_d.mul hg_d
    have hval :
        ((s : ℂ) * (t : ℂ) ^ (s - 1)) * eval ((a : ℂ) - (a : ℂ) * (t : ℂ)) g +
          (t : ℂ) ^ s * (-(a : ℂ) * eval ((a : ℂ) - (a : ℂ) * (t : ℂ)) (derivative g)) =
            eval (a : ℂ) G * ((t : ℂ) ^ (s - 1) * F t) := by
      have hrhs :
          eval (a : ℂ) G * ((t : ℂ) ^ (s - 1) * F t) =
            (t : ℂ) ^ (s - 1) * (eval (a : ℂ) G * F t) := by ring
      rw [hrhs, ← hG_seg t, hG_eq]
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
      have hts : (t : ℂ) ^ s = (t : ℂ) ^ (s - 1) * (t : ℂ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hs1, pow_succ]
      rw [hts]
      ring
    rwa [hval] at hmul
  have hcont_F : Continuous F :=
    continuous_finsetProd _ (fun _ _ =>
      continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hint_Φ' : IntervalIntegrable
      (fun t : ℝ => eval (a : ℂ) G * ((t : ℂ) ^ (s - 1) * F t)) volume 0 1 :=
    (continuous_const.mul ((Complex.continuous_ofReal.pow (s - 1)).mul hcont_F)).intervalIntegrable 0 1
  have hftc_Φ := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_Φ hint_Φ'
  rw [intervalIntegral.integral_const_mul] at hftc_Φ
  have hΦ0 : Φ 0 = 0 := by simp [Φ, zero_pow (by omega : s ≠ 0)]
  have hΦ1 : Φ 1 = eval 0 g := by simp [Φ]
  rw [hΦ0, hΦ1, sub_zero] at hftc_Φ
  have hmom_eq : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * F t = eval 0 g / eval (a : ℂ) G := by
    rw [eq_div_iff hGa_ne, mul_comm]
    exact hftc_Φ
  have hmom_le : ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * F t‖ ≤ k ^ r := by
    rw [hmom_eq]
    exact hratio_le
  exact split_interval_analytic_estimate hs1 hr2 ha_pos ha_le hk_pos hk_lt ζ hζ_le1 haζ_ne hq_le
    hmom_le

/-- **Universal Degree-Reduction Criterion**:
For any `1 ≤ s < n` with `r := n - s ≥ 2` and any `0 < k < 1` (`ε := 1 - k^2`), if the master
expression in `weighted_origin_master_inequality` is strictly less than `1`, then
`higherDerivSendovRadius n s ≤ 1 / k`. -/
theorem higherDerivSendovRadius_le_of_master_lt_one {n s : ℕ} {k : ℝ}
    (hs1 : 1 ≤ s) (hr2 : 2 ≤ n - s)
    (hk_pos : 0 < k) (hk_lt : k < 1)
    (hmaster :
      let r : ℕ := n - s
      let ε : ℝ := 1 - k ^ 2
      (2 * (s : ℝ) + 1) * (r : ℝ) ^ s * Real.exp (-((3 : ℝ) * ((r : ℝ) - 1) * ε / 8)) +
        (1 / (r : ℝ)) *
          ∑ m ∈ Finset.range s,
            ((m : ℝ) + 1) * ((2 * (r : ℝ)) / (((r : ℝ) - 1) * Real.sqrt ε)) ^ (m + 2) < 1) :
    higherDerivSendovRadius n s ≤ 1 / k := by
  have hsn : s < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hne : ({d : ℝ | ∃ (p : ℂ[X]) (a : ℂ),
      IsUnitDiskPoly n p ∧ p.IsRoot a ∧ d = minHigherDerivDist s p a}).Nonempty := by
    refine ⟨1, X ^ n - 1, 1, (isSendovMinimalDiskPoly_X_pow_sub_one hn2).1,
      by simp [IsRoot.def], (minHigherDerivDist_X_pow_sub_one hs1 hsn).symm⟩
  apply csSup_le hne
  rintro _ ⟨p, a, hp, ha, rfl⟩
  have h1_lt_invk : (1 : ℝ) < 1 / k := one_lt_one_div hk_pos hk_lt
  by_cases ha0 : a = 0
  · subst ha0
    have hs_deg : s < p.natDegree := by simpa [hp.2.1] using hsn
    obtain ⟨ζ, hζ⟩ := exists_root_higherDeriv hs_deg
    have hζ1 : ‖ζ‖ ≤ 1 := roots_higherDeriv_norm_le_one hs_deg hp.2.2 hζ
    have hd : minHigherDerivDist s p 0 ≤ 1 := by
      refine le_trans (minHigherDerivDist_le_of_isRoot hζ) ?_
      simpa using hζ1
    linarith
  · let a_real : ℝ := ‖a‖
    have ha_pos : 0 < a_real := norm_pos_iff.mpr ha0
    have ha_le : a_real ≤ 1 := hp.2.2 a ha
    let u : ℂ := a / (a_real : ℂ)
    have ha_real_ne : (a_real : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hu_ne : u ≠ 0 := div_ne_zero ha0 ha_real_ne
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      exact div_self ha_pos.ne'
    let pRot : ℂ[X] := p.comp (C u * X + C 0)
    have hpRot_deg : pRot.natDegree = n := by
      dsimp [pRot]
      rw [natDegree_comp, natDegree_add_C, natDegree_C_mul hu_ne, natDegree_X, mul_one, hp.2.1]
    have hpRot_ne : pRot ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hpRot_deg; omega
    have hpRot_unit : IsUnitDiskPoly n pRot := by
      refine ⟨hpRot_ne, hpRot_deg, ?_⟩
      intro w hw
      have hpw : p.IsRoot (u * w) := by
        simpa [pRot, IsRoot.def, eval_comp, eval_add, eval_mul, eval_C, eval_X] using hw
      have hnorm := hp.2.2 (u * w) hpw
      rwa [norm_mul, hu_norm, one_mul] at hnorm
    have hpRot_root : pRot.IsRoot (a_real : ℂ) := by
      rw [IsRoot.def]
      dsimp [pRot]
      simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, add_zero]
      rw [div_mul_cancel₀ a ha_real_ne]
      exact ha
    have hdist_rot : minHigherDerivDist s pRot (a_real : ℂ) = minHigherDerivDist s p a := by
      have harg : (a - 0) / u = (a_real : ℂ) := by
        dsimp [u]
        rw [sub_zero, div_div_eq_mul_div, mul_div_cancel_left₀ _ ha0]
      have hdeg_p : s < p.natDegree := by simpa [hp.2.1] using hsn
      have hscale := minHigherDerivDist_comp_C_mul_X_add_C (s := s) (p := p) (c := 0) (a := a)
        hu_ne hdeg_p
      rw [harg, hu_norm, div_one] at hscale
      exact hscale
    rw [← hdist_rot]
    by_contra hgt
    push Not at hgt
    have hdist_all : ∀ ζ : ℂ, (higherDeriv s pRot).IsRoot ζ → 1 / k ≤ ‖(a_real : ℂ) - ζ‖ :=
      fun _ hζ => le_trans hgt.le (minHigherDerivDist_le_of_isRoot hζ)
    have hineq := weighted_origin_master_inequality hpRot_unit hs1 hr2 ha_pos ha_le
      hpRot_root hk_pos hk_lt hdist_all
    linarith [hineq, hmaster]

end TruthMines.Analysis.PolynomialDerivativeZeros
