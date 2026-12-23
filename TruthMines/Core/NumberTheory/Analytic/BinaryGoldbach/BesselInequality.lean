module

public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.MinorArcs

/-!
# Bessel's inequality for Fourier coefficients on a period

`sum_norm_integral_mul_fourierChar_sq_le` bounds the mean square of the Fourier coefficients of a
bounded measurable function on `(0, 1]`. The circle method applies it to a power of an exponential
sum restricted to the minor arcs, which is not continuous.
-/

@[expose] public section

open Finset MeasureTheory
open scoped FourierTransform ComplexConjugate

namespace TruthMines.Core.NumberTheory.Analytic

/-- **Bessel's inequality on a period**: for a bounded measurable function `g`, the squares of the
Fourier coefficients `∫₀¹ g(α) e(-n α) dα` over any finite set of integers add up to at most
`∫₀¹ |g|²`. -/
theorem sum_norm_integral_mul_fourierChar_sq_le {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 1))) {B : ℝ}
    (hB : ∀ α, ‖g α‖ ≤ B) (F : Finset ℤ) :
    ∑ n ∈ F, ‖∫ α in Set.Ioc 0 1, g α * (𝐞 (-(α * n)) : ℂ)‖ ^ 2 ≤
      ∫ α in Set.Ioc 0 1, ‖g α‖ ^ 2 := by
  set ν : Measure ℝ := volume.restrict (Set.Ioc 0 1) with hν
  set c : ℤ → ℂ := fun n ↦ ∫ α, g α * (𝐞 (-(α * n)) : ℂ) ∂ν with hc
  set h : ℝ → ℂ := fun α ↦ ∑ n ∈ F, c n * (𝐞 (α * n) : ℂ) with hh
  have hhc : Continuous h := by fun_prop
  have hconj : ∀ x : ℝ, conj (𝐞 x : ℂ) = 𝐞 (-x) := fun x ↦ by
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  have hgi : ∀ u : ℝ → ℂ, Continuous u → Integrable (fun α ↦ g α * u α) ν := fun u hu ↦ by
    have h1 : Integrable u ν := (hu.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact h1.bdd_mul hg (Filter.Eventually.of_forall hB)
  have hci : ∀ u : ℝ → ℂ, Continuous u → Integrable u ν := fun u hu ↦
    (hu.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  -- the cross term
  have h1 : ∫ α, g α * conj (h α) ∂ν = ((∑ n ∈ F, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have h2 : ∀ α, g α * conj (h α) = ∑ n ∈ F, conj (c n) * (g α * (𝐞 (-(α * n)) : ℂ)) := by
      intro α
      simp only [hh, map_sum, map_mul, hconj, mul_sum]
      exact sum_congr rfl fun n _ ↦ by ring
    simp only [h2]
    rw [integral_finsetSum _ fun n _ ↦ (hgi _ (by fun_prop)).const_mul _]
    push_cast
    refine sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul, ← Complex.conj_mul']
  -- the norm of the partial sum
  have h3 : ∫ α, h α * conj (h α) ∂ν = ((∑ n ∈ F, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have h4 : ∀ α, h α * conj (h α) =
        ∑ n ∈ F, ∑ m ∈ F, c n * conj (c m) * (𝐞 (α * ((n - m : ℤ) : ℝ)) : ℂ) := by
      intro α
      simp only [hh, map_sum, map_mul, hconj, sum_mul_sum]
      refine sum_congr rfl fun n _ ↦ sum_congr rfl fun m _ ↦ ?_
      have h5 : (𝐞 (α * ((n - m : ℤ) : ℝ)) : ℂ) = 𝐞 (α * n) * 𝐞 (-(α * m)) := by
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        congr 2
        push_cast
        ring
      rw [h5]
      ring
    simp only [h4]
    rw [integral_finsetSum _ fun n _ ↦ hci _ (by fun_prop), Complex.ofReal_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [integral_finsetSum _ fun m _ ↦ hci _ (by fun_prop), sum_eq_single_of_mem n hn]
    · rw [integral_const_mul, hν, ← intervalIntegral.integral_of_le zero_le_one,
        integral_fourierChar_mul_int, ite_eq_left (sub_self n), mul_one, Complex.mul_conj',
        Complex.ofReal_pow]
    · intro m _ hmn
      rw [integral_const_mul, hν, ← intervalIntegral.integral_of_le zero_le_one,
        integral_fourierChar_mul_int, ite_eq_right (by omega), mul_zero]
  have hn1 : ∫ α, ‖h α‖ ^ 2 ∂ν = ∑ n ∈ F, ‖c n‖ ^ 2 := by
    have h4 : ((∫ α, ‖h α‖ ^ 2 ∂ν : ℝ) : ℂ) = ((∑ n ∈ F, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
      rw [← h3, ← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
      simp [Complex.mul_conj']
    exact_mod_cast h4
  have hn2 : ∫ α, (g α * conj (h α)).re ∂ν = ∑ n ∈ F, ‖c n‖ ^ 2 := by
    have h4 := Complex.reCLM.integral_comp_comm (hgi (fun α ↦ conj (h α)) (by fun_prop))
    simp only [Complex.reCLM_apply] at h4
    rw [h4, h1, Complex.ofReal_re]
  have hg2 : Integrable (fun α ↦ ‖g α‖ ^ 2) ν := by
    refine Integrable.of_bound (hg.norm.pow 2) (B ^ 2) (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact hB α
  have hh2 : Integrable (fun α ↦ ‖h α‖ ^ 2) ν :=
    ((hhc.norm.pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hre : Integrable (fun α ↦ (g α * conj (h α)).re) ν :=
    (hgi (fun α ↦ conj (h α)) (by fun_prop)).re
  have h5 : ∫ α, 2 * (g α * conj (h α)).re ∂ν ≤ ∫ α, (‖g α‖ ^ 2 + ‖h α‖ ^ 2) ∂ν := by
    refine integral_mono (hre.const_mul 2) (hg2.add hh2) fun α ↦ ?_
    have h6 : (g α * conj (h α)).re ≤ ‖g α‖ * ‖h α‖ := by
      refine (Complex.re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_conj]
    dsimp only
    nlinarith [sq_nonneg (‖g α‖ - ‖h α‖)]
  rw [integral_const_mul, integral_add hg2 hh2, hn1, hn2] at h5
  linarith

end TruthMines.Core.NumberTheory.Analytic
