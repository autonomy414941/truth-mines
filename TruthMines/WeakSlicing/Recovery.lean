module

public import TruthMines.WeakSlicing.Response

/-!
# Recovering the difference of the two smoothed integrals
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar

open Finset
open scoped InnerProductSpace

namespace Slab

variable {d n : ℕ} (A : Slab d n)

variable [NeZero d]

theorem formula (i : ℕ) {f : Test d} (hf : vanishes f 4) (x : Disk d) :
    radialFactor A.Wide (n+1) (scale i) * A.smooth (scale i) f x.val =
      ∑ k ∈ range (n+1+1), signBin (n+1) k *
        ∫ a : ℝ, A.shifted f (k * step (n+1) (scale i) + a^2) x := by
  rw [A.smooth_sum i (by norm_num) hf, radialSum]
  have hB : ∀ s, 25 < s → orbit (offset x.val f) s = 0 := by
    intro s hs
    have hray : 5 < √s := (lt_sqrt (by norm_num)).mpr (by linarith)
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun g => hf _ ?_
    have h := norm_sub_le (x.val+ray s g) x.val
    rw [add_sub_cancel_left,ray_norm] at h
    change 4 < ‖x.val+ray s g‖
    linarith [disk_bound x]
  refine sum_congr rfl fun k _ => ?_
  rw [A.wide_integral (orbit_cont (offset x.val f).continuous) hB]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun a => ?_))
  exact (A.shifted_orbit hf (add_nonneg
    (mul_nonneg (Nat.cast_nonneg k) (step_nn _ _)) (sq_nonneg _)) x).symm

variable (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma integrate (i : ℕ) {f : Test d} (hf : vanishes f 4) :
    radialFactor A.Wide (n+1) (scale i) * (∫ x, A.smooth (scale i) f x.val ∂μ) =
      ∑ k ∈ range (n+1+1), signBin (n+1) k *
        ∫ a : ℝ, ∫ x, A.shifted f (k * step (n+1) (scale i) + a^2) x ∂μ := by
  let G (k : ℕ) (x : Disk d) (a : ℝ) :=
    A.shifted f (k * step (n+1) (scale i) + a^2) x
  have hi (k : ℕ) : Integrable (Function.uncurry (G k)) (μ.prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport (by unfold G Function.uncurry; fun_prop)
    refine HasCompactSupport.intro (isCompact_univ.prod
      (isCompact_closedBall (0:ℝ) 5)) fun a ha => ?_
    simp only [Set.mem_prod,mem_univ,true_and,mem_closedBall,dist_zero_right,not_le,
      Real.norm_eq_abs] at ha
    apply A.shifted_high hf
    have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (step_nn (n+1) (scale i))
    nlinarith [sq_abs a.2]
  rw [← integral_const_mul]
  simp_rw [A.formula i hf]
  refine (integral_finsetSum (range (n+1+1))
    (fun k _ => (hi k).integral_prod_left.const_mul (signBin (n+1) k))).trans ?_
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  refine congrArg _ (integral_integral_swap (f := G k) (hi k))

theorem recover (i : ℕ) {f : Test d} (hf : vanishes f 4) :
    radialFactor A.Wide (n+1) (scale i) * delta μ ν (A.smooth (scale i) f) =
      ∑ k ∈ range (n+1+1), signBin (n+1) k *
        ∫ a : ℝ, A.response μ ν f (k * step (n+1) (scale i) + a^2) := by
  rw [delta_apply, mul_sub,A.integrate μ i hf,A.integrate ν i hf,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hi (ρ : Measure (Disk d)) [IsProbabilityMeasure ρ] :
      Integrable (fun a : ℝ => ∫ x,
        A.shifted f (k * step (n+1) (scale i) + a^2) x ∂ρ) volume := by
    apply Continuous.integrable_of_hasCompactSupport
      (average_cont (by unfold Function.uncurry; fun_prop))
    refine HasCompactSupport.intro (isCompact_closedBall (0:ℝ) 5) fun a ha => ?_
    simp only [mem_closedBall,dist_zero_right,not_le,Real.norm_eq_abs] at ha
    have h : 25 < k * step (n+1) (scale i) + a^2 := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (step_nn (n+1) (scale i))
      nlinarith [sq_abs a]
    simp [A.shifted_high hf h]
  rw [← mul_sub,← integral_sub (hi μ) (hi ν)]
  rfl

theorem basic (i : ℕ) {f : Test d} (hf : vanishes f 4) {L : ℝ} (hL : 0 < L)
    (h : ∀ x y, |f x - f y| ≤ L * dist x y) :
    |radialFactor A.Wide (n+1) (scale i) * delta μ ν (A.smooth (scale i) f)| ≤
      2^n * (4 * √(step (n+1) (scale i)) *
        (5^(2*n+1) * unitVolume A.V * L * sliced μ ν A.V)) := by
  rw [A.recover μ ν i hf]
  have := scale_pos i
  have := unitVolume_pos A.V
  have := sliced_nn μ ν A.V
  exact abel_sum n (by unfold step; positivity) (by positivity)
    (A.response_cont μ ν f) (fun s _ => A.response_bound μ ν hL h s) (A.response_high μ ν hf)

end Slab

end TruthMines.WeakSlicing
