module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedCenteredGram
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-!
# A common mean and the cost of changing the middle law

If only an upper bound on the middle density is available, its
effect on the trial can be charged to a part of the same diagonal
budget. The comparison includes the case of hard zero densities.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

omit [T2Space X] [SecondCountableTopology X] in
theorem shift_norm (m : C(X, ℝ)) (t : ℝ) :
    dot μ (m + t • (1 : C(X, ℝ))) (m + t • (1 : C(X, ℝ))) =
      dot μ m m + 2*t*dot μ 1 m + t^2 := by
  rw [dot_add, dot_smul, dot_right, dot_right, one_one, dot_comm μ m 1]
  ring

omit [T2Space X] [SecondCountableTopology X] in
theorem shift_mean (m : C(X, ℝ)) (t : ℝ) :
    (dot μ 1 m + t)^2 ≤ dot μ m m + 2*t*dot μ 1 m + t^2 := by
  have cs := dot_cs μ 1 m
  rw [one_one, one_mul] at cs
  linarith only [cs]

variable {μ} {π ν : Measure X} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    {u : ℝ}

omit [T2Space X] [SecondCountableTopology X] in
theorem deficit (hub : ∀ f, dot π f f ≤ u * dot ν f f)
    (m : C(X, ℝ)) (hm : dot ν 1 m = 1) :
    (1-dot π 1 m)^2 ≤ (u-1)*(dot ν m m-1) := by
  have hu : 0 < u := by
    have hu' := hub 1
    rw [one_one, one_one, mul_one] at hu'
    exact zero_lt_one.trans_le hu'
  have h (t : ℝ) : 0 ≤ (u-1)*(t*t) + (2*(u-dot π 1 m))*t +
      (u*dot ν m m - (dot π 1 m)^2) := by
    have hf := hub (m + t • (1 : C(X, ℝ)))
    rw [shift_norm, shift_norm, hm] at hf
    linarith only [shift_mean π m t,hf]
  have hd := discrim_le_zero h
  unfold discrim at hd
  apply le_of_mul_le_mul_left _ hu
  linarith only [hd]

theorem reallocate {d A b M : ℝ} (hM : 1 ≤ M) (hd : 0 ≤ d)
    (h : (1-b)^2 ≤ (M-1)*d) (hp : 0 < 1-(M-1)*A) :
    (1-(M-1)*A)*(A-d) ≤ A*b^2 := by
  rcases hM.eq_or_lt with h₀|h₀
  · subst M
    have hb : b = 1 := by nlinarith only [h,sq_nonneg (1-b)]
    rw [hb]
    linarith only [hd]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr h₀)
    linarith only [mul_le_mul_of_nonneg_left h hp.le, sq_nonneg (b-(1-(M-1)*A))]

theorem one_sided {A b d g M v : ℝ} (hM : 1 ≤ M) (hd : 0 ≤ d)
    (hg : 0 ≤ g) (h : (1-b)^2 ≤ (M-1)*d) (hp : 0 < 1-(M-1)*A)
    (ht : M*A ≤ g*(1-(M-1)*A)) (hm : b^2 ≤ v) :
    M*(A-d) ≤ g*v := by
  apply le_of_mul_le_mul_left _ hp
  have hu := mul_le_mul_of_nonneg_left (reallocate hM hd h hp)
    (zero_le_one.trans hM)
  have he := mul_le_mul_of_nonneg_right ht (sq_nonneg b)
  have hl := mul_le_mul_of_nonneg_left hm (mul_nonneg hp.le hg)
  linarith only [hu,he,hl]

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
