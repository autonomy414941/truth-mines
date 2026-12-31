module

public import TruthMines.Results.WeakSlicing.Response

/-!
# Recovering the difference of the two smoothed integrals
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

open Finset
open scoped InnerProductSpace

def dilate {d : ℕ} (K : ℝ) (f : Test d) : Test d :=
  ⟨fun x => f (K • x),by fun_prop⟩

namespace Slab

variable {d n : ℕ} (A : Slab d n)

variable [NeZero d] {K R : ℝ}

theorem formula (i : ℕ) (hK : 0 < K) (hR : 0 < R) {f : Test d} (hf : vanishes f (5*R)) (x : Disk d) :
    radialFactor A.Wide (n+1) (scale i) * A.smooth (scale i) f (K • x.val) =
      ∑ k ∈ range (n+1+1), signBin (n+1) k *
        ∫ a : ℝ, A.shifted K R f (k * step (n+1) (scale i) + a^2) x := by
  rw [A.smooth_sum i (by positivity) hf, radialSum]
  have hB (s : ℝ) (hs : (5*R+K)^2 < s) : orbit (offset (K • x.val) f) s = 0 := by
    apply offset_zero (by positivity) hf
    exact lt_of_le_of_lt (by gcongr; exact scaled_norm hK x) hs
  refine sum_congr rfl fun k _ => ?_
  rw [A.wide_integral (orbit_cont (offset (K • x.val) f).continuous) hB]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun a => ?_))
  exact (A.shifted_orbit hf K (add_nonneg
    (mul_nonneg (Nat.cast_nonneg k) (step_nn _ _)) (sq_nonneg _)) x).symm

variable (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma integrate (i : ℕ) (hK : 0 < K) (hR : 0 < R) {f : Test d} (hf : vanishes f (5*R)) :
    radialFactor A.Wide (n+1) (scale i) * (∫ x, A.smooth (scale i) f (K • x.val) ∂μ) =
      ∑ k ∈ range (n+1+1), signBin (n+1) k *
        ∫ a : ℝ, ∫ x, A.shifted K R f (k * step (n+1) (scale i) + a^2) x ∂μ := by
  let G (k : ℕ) (x : Disk d) (a : ℝ) :=
    A.shifted K R f (k * step (n+1) (scale i) + a^2) x
  have hi (k : ℕ) : Integrable (Function.uncurry (G k)) (μ.prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport (by unfold G Function.uncurry; fun_prop)
    refine HasCompactSupport.intro (isCompact_univ.prod
      (isCompact_closedBall (0:ℝ) (5*R+K))) fun a ha => ?_
    simp only [Set.mem_prod,mem_univ,true_and,mem_closedBall,dist_zero_right,not_le,
      Real.norm_eq_abs] at ha
    apply A.shifted_high hK hf
    have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (step_nn (n+1) (scale i))
    nlinarith [sq_abs a.2]
  rw [← integral_const_mul]
  simp_rw [A.formula i hK hR hf]
  refine (integral_finsetSum (range (n+1+1))
    (fun k _ => (hi k).integral_prod_left.const_mul (signBin (n+1) k))).trans ?_
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  refine congrArg _ (integral_integral_swap (f := G k) (hi k))

theorem recover (i : ℕ) (hK : 0 < K) (hR : 0 < R) {f : Test d} (hf : vanishes f (5*R)) :
    radialFactor A.Wide (n+1) (scale i) * delta μ ν (dilate K (A.smooth (scale i) f)) =
      ∑ k ∈ range (n+1+1), signBin (n+1) k *
        ∫ a : ℝ, A.response μ ν K R f (k * step (n+1) (scale i) + a^2) := by
  simp only [delta_apply, dilate, ContinuousMap.coe_mk]
  rw [mul_sub,A.integrate μ i hK hR hf,A.integrate ν i hK hR hf,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hi (ρ : Measure (Disk d)) [IsProbabilityMeasure ρ] :
      Integrable (fun a : ℝ => ∫ x,
        A.shifted K R f (k * step (n+1) (scale i) + a^2) x ∂ρ) volume := by
    apply Continuous.integrable_of_hasCompactSupport
      (average_cont (by unfold Function.uncurry; fun_prop))
    refine HasCompactSupport.intro (isCompact_closedBall (0:ℝ) (5*R+K)) fun a ha => ?_
    simp only [mem_closedBall,dist_zero_right,not_le,Real.norm_eq_abs] at ha
    have h : (5*R+K)^2 < k * step (n+1) (scale i) + a^2 := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (step_nn (n+1) (scale i))
      nlinarith [sq_abs a]
    simp [A.shifted_high hK hf h]
  rw [← mul_sub,← integral_sub (hi μ) (hi ν)]
  rfl

theorem basic (i : ℕ) (hK : 0 < K) (hR : 0 < R) {f : Test d} (hf : vanishes f (5*R)) {L : ℝ} (hL : 0 < L)
    (h : ∀ x y, |f x - f y| ≤ L * dist x y) :
    |radialFactor A.Wide (n+1) (scale i) * delta μ ν (dilate K (A.smooth (scale i) f))| ≤
      2^n * (4 * √(step (n+1) (scale i)) *
        ((5*R)^(2*n+1) * unitVolume A.V * (L*K) * sliced μ ν A.V)) := by
  rw [A.recover μ ν i hK hR hf]
  have := scale_pos i
  have := unitVolume_pos A.V
  have := sliced_nn μ ν A.V
  exact abel_sum n (by unfold step; positivity) (by positivity)
    (A.response_cont μ ν K R f) (fun s _ => A.response_bound μ ν hK hR hL h s) (A.response_high μ ν hK hf)

end Slab

end TruthMines.WeakSlicing
