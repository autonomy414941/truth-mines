module

public import TruthMines.Results.PositiveTwists.Correction
public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.LogDerivBound
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Continuation of the regular part of the genuine prime series -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic
open scoped ComplexConjugate

namespace Prime

open scoped Classical

variable {m : ℕ} {z : ℂ}

def regular (S : Finset Nat.Primes) (χ : DirichletCharacter ℂ m) [NeZero m] (z : ℂ) :=
  -logDeriv (poleFreeLFunction χ) (1+z) - ∑' p, correction S χ p z

variable (S : Finset Nat.Primes) (χ : DirichletCharacter ℂ m)

theorem main_bound (p : Nat.Primes) (z : ℂ) :
    ‖mainTerm S χ p z‖ ≤ lp p * pweight p (1+z.re) := by
  unfold mainTerm
  split
  · rw [norm_zero]; exact mul_nonneg (lp_pos p).le (pw_pos p _).le
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    rw [kernelFactor, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (lp_pos _),
      inversePower_norm, add_re, one_re]

theorem main_sum (hz : 0 < z.re) : Summable (fun p => mainTerm S χ p z) :=
  .of_norm_bounded (lp_pw_sum (show 1 < 1+z.re by linarith)) (fun p => main_bound S χ p z)

theorem correction_sum (hz : -(11/40:ℝ) < z.re) : Summable (fun p => correction S χ p z) :=
  .of_norm_bounded (cost_sum S) (fun p => correction_bound S χ p z hz)

variable [NeZero m]

theorem regular_expansion (hz : 0 < z.re) :
    HasSum (fun p => mainTerm S χ p z)
      (regular S χ z + if χ = 1 then z⁻¹ else 0) := by
  have hs := derivative χ (s := 1+z) (by rw [add_re,one_re]; linarith)
  simp_rw [← recombine S χ hz] at hs
  rw [(main_sum S χ hz).tsum_add (correction_sum S χ (by linarith)),
    add_sub_cancel_left, one_div] at hs
  have he : (∑' p, mainTerm S χ p z) = regular S χ z + if χ = 1 then z⁻¹ else 0 := by
    unfold regular
    split_ifs at hs ⊢ <;> linear_combination hs
  exact he ▸ (main_sum S χ hz).hasSum

theorem regular_diff (hz : -(11/40:ℝ) < z.re) : DifferentiableAt ℂ (regular S χ) z := by
  have hd := differentiable_poleFreeLFunction χ
  have hn := poleFreeLFunction_ne_zero χ (s := 1+z) (by rw [add_re, one_re]; linarith)
  have hh : DifferentiableAt ℂ (logDeriv (poleFreeLFunction χ)) (1+z) :=
    (hd.deriv (1+z)).div (hd _) hn
  exact (hh.comp z (differentiableAt_const _ |>.add differentiableAt_id)).neg.sub
    (series_diff (cost_sum S) (correction_diff S χ) (correction_bound S χ) hz)

omit [NeZero m] in
theorem main_conj (p : Nat.Primes) (z : ℂ) :
    mainTerm S χ⁻¹ p (conj z) = conj (mainTerm S χ p z) := by
  unfold mainTerm
  split
  · exact (map_zero _).symm
  · simp only [kernelFactor, map_mul, inverse_value, ← inversePower_conj, map_add, map_one, conj_ofReal]

private theorem regular_symm_right (hz : 0 < z.re) :
    regular S χ⁻¹ (conj z) = conj (regular S χ z) := by
  have h1 := (regular_expansion S χ⁻¹ (z := conj z) (by simpa using hz)).tsum_eq
  have h2 := congrArg conj (regular_expansion S χ hz).tsum_eq
  simp only [main_conj, ← conj_tsum] at h1
  rw [h2, map_add] at h1
  simp only [inv_eq_one, apply_ite (conj : ℂ → ℂ), map_inv₀, map_zero] at h1
  exact (add_right_cancel h1).symm

theorem regular_conj (hz : -(11/40:ℝ) < z.re) :
    regular S χ⁻¹ (conj z) = conj (regular S χ z) := by
  let U := {w : ℂ | -(11/40:ℝ) < w.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have h1 : DifferentiableOn ℂ (regular S χ) U :=
    fun w hw => (regular_diff S χ hw).differentiableWithinAt
  have h2 : DifferentiableOn ℂ (conj ∘ regular S χ⁻¹ ∘ conj) U := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    rw [differentiableAt_conj_conj_iff]
    exact regular_diff _ _ (by rwa [conj_re])
  have he : (conj ∘ regular S χ⁻¹ ∘ conj) =ᶠ[𝓝 (1:ℂ)] regular S χ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with w hw
    simp only [Function.comp_apply, regular_symm_right S χ hw, conj_conj]
  have hr := (h2.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (h1.analyticOnNhd ho) (convex_halfSpace_re_gt _).isPreconnected
    (by change -(11/40:ℝ) < (1:ℂ).re; norm_num) he (show z ∈ U from hz)
  simpa only [Function.comp_apply, conj_conj] using congrArg conj hr

end Prime

end TruthMines.Results.PositiveTwists
