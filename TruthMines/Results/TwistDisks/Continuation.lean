module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open Complex Finset MeasureTheory
open scoped Classical

/-! # A bound at the right edge from partial sums

A Dirichlet series with cancellation of exponent θ is bounded by its
partial-sum constant times |s|/(Re s - θ). Use the Mellin integral
directly for analytic continuation, without requiring absolute
convergence at the new edge.
-/

open Filter Topology Asymptotics

theorem right_continuation {f : ℕ → ℂ} {L : ℂ → ℂ} {θ B : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (hB : 0 ≤ B)
    (hf : ∀ N : ℕ, ‖∑ k ∈ Icc 1 N, f k‖ ≤ B * (N:ℝ)^θ)
    (hd : Differentiable ℂ L) (hL : ∀ s : ℂ, 1 < s.re → LSeriesHasSum f s (L s))
    (s : ℂ) (hs : θ < s.re) :
    ‖L s‖ ≤ ‖s‖ * (B / (s.re-θ)) := by
  let g : ℝ → ℂ := (Set.Ioi (1:ℝ)).indicator fun t => ∑ k ∈ Icc 1 ⌊t⌋₊, f k
  have hg (t : ℝ) : ‖g t‖ ≤ B * |t|^θ := by
    by_cases ht : t ∈ Set.Ioi (1:ℝ)
    · rw [show g t = _ from Set.indicator_of_mem ht _]
      have ht' : 0 ≤ t := zero_le_one.trans (Set.mem_Ioi.mp ht).le
      rw [abs_of_nonneg ht']
      exact (hf _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (Nat.floor_le ht') hθ.le) hB)
    simp only [g,Set.indicator_of_notMem ht,norm_zero]
    positivity
  have hm : Measurable g := Measurable.indicator
    ((measurable_from_nat (f := fun n => ∑ k ∈ Icc 1 n, f k)).comp Nat.measurable_floor)
    measurableSet_Ioi
  have hc : Continuous (fun t : ℝ => B * |t|^θ) :=
    continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hθ.le))
  have hl : LocallyIntegrableOn g (Set.Ioi 0) :=
    (hc.locallyIntegrable.mono hm.aestronglyMeasurable
      (Eventually.of_forall fun t => (hg t).trans (le_abs_self _))).locallyIntegrableOn _
  have ht : g =O[atTop] fun t : ℝ => t ^ (-(-θ)) := by
    refine IsBigO.of_bound B ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa [Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg (Real.rpow_nonneg ht θ)] using hg t
  have hb (b : ℝ) : g =O[𝓝[>] 0] fun t : ℝ => t ^ (-b) := by
    refine EventuallyEq.trans_isBigO (f₂ := 0) ?_ (isBigO_zero _ _)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with t h
    simp [g,not_lt.mpr (Set.mem_Iio.mp h).le]
  let H (z : ℂ) := mellin g (-z)
  have hh (z : ℂ) : H z = ∫ t : ℝ in Set.Ioi 1,
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(z+1)) := by
    have hi : (fun t : ℝ => (t:ℂ)^(-z-1) • g t) =
        (Set.Ioi (1:ℝ)).indicator fun t => (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(z+1)) := by
      funext t
      by_cases h : t ∈ Set.Ioi (1:ℝ)
      · simp [g,h,smul_eq_mul,show -(z+1) = -z-1 by ring,mul_comm]
      simp [g,h]
    unfold H
    rw [mellin,hi,setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]
  let U := {z : ℂ | θ < z.re}
  have hopen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hH : DifferentiableOn ℂ H U := by
    intro z hz
    have he := mellin_differentiableAt_of_isBigO_rpow (s := -z) (b := -z.re-1)
      hl ht (by simpa using (show θ < z.re from hz)) (hb _) (by simp)
    exact (he.comp z differentiableAt_id.neg).differentiableWithinAt
  have he : Set.EqOn L (fun z => z * H z) U := by
    have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n : ℕ => (n:ℝ)^θ :=
      IsBigO.of_bound B (Eventually.of_forall fun n => by
        simpa [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) θ)] using hf n)
    refine (hd.differentiableOn.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_id.mul (hH.analyticOnNhd hopen)) (convex_halfSpace_re_gt _).isPreconnected
      (show (2:ℂ) ∈ U by simp [U];linarith) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (1:ℝ) < (2:ℂ).re)] with z hz
    rw [← (hL z hz).LSeries_eq,hh]
    exact LSeries_eq_mul_integral f hθ.le (hθ'.trans hz) (hL z hz).summable hO
  rw [he hs,norm_mul,hh]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hi : IntegrableOn (fun t : ℝ => B * t^(-(s.re-θ)-1)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have hv : (∫ t : ℝ in Set.Ioi 1, B * t^(-(s.re-θ)-1)) = B / (s.re-θ) := by
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) one_pos]
    simp [div_eq_mul_inv]
    rw [← neg_sub s.re θ,inv_neg,mul_neg,neg_neg]
  rw [← hv]
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : 0 < t := one_pos.trans ht
  have h₁ := hg t
  simp only [g,Set.indicator_of_mem ht,abs_of_pos hp] at h₁
  rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hp,neg_re,add_re,one_re,
    show -(s.re-θ)-1 = θ + -(s.re+1) by ring, Real.rpow_add hp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

end TruthMines.Results.TwistDisks
