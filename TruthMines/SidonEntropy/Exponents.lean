module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.LinearCombination

/-!
# An inequality in the Rényi order

At an odds ratio x≥1, compare x^a−x^(1−a) with the secant
through orders 1/2 and 1. This gives the condition 2^a ≤ 4a−2
for orders above one.
-/

@[expose] public section

noncomputable section

namespace TruthMines.SidonEntropy

open Finset Function Real
open scoped Classical

/-- The order range up to the second root of 2^a = 4a−2. -/
def Allowed (a : ℝ) : Prop := 0 < a ∧ (a ≤ 1 ∨ (2 : ℝ)^a ≤ 4*a - 2)

def gap (x a : ℝ) := x^a - x^(1-a)

private theorem tangent {x : ℝ} (hx : 1 ≤ x) (a : ℝ) :
    HasDerivAt (gap x) (log x * (x^a + x^(1-a))) a := by
  have hp : 0 < x := by linarith
  convert ((hasDerivAt_id' a).const_rpow hp).sub
    (((hasDerivAt_id' a).const_sub 1).const_rpow hp) using 1
  · rfl
  · ring

private theorem convex_gap {x : ℝ} (hx : 1 ≤ x) :
    ConvexOn ℝ (Set.Ici (1/2 : ℝ)) (gap x) := by
  have hp : 0 < x := by linarith
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := fun a ↦ log x * (x^a + x^(1-a)))
    (f'' := fun a ↦ (log x)^2 * gap x a)
    (fun a _ ↦ (tangent hx a).continuousAt.continuousWithinAt)
    (fun a _ ↦ (tangent hx a).hasDerivWithinAt)
  · intro a _
    apply HasDerivAt.hasDerivWithinAt
    convert (((hasDerivAt_id' a).const_rpow hp).add
      (((hasDerivAt_id' a).const_sub 1).const_rpow hp)).const_mul (log x) using 1
    unfold gap
    ring
  · intro a ha
    have hh : 1/2 ≤ a := Set.mem_Ici.mp (interior_subset ha)
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (rpow_le_rpow_of_exponent_le hx (by linarith)))

private theorem small_order {a : ℝ} (ha : a ≤ 1) : 4*a - 2 ≤ (2 : ℝ)^a := by
  have h := add_one_le_exp (log 2 * (a-1))
  rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)] at h
  nlinarith [log_two_lt_d9]

theorem odds {a x : ℝ} (ha : Allowed a) (hx : 1 ≤ x) :
    0 ≤ (a-1) * (gap x a - (2 : ℝ)^a / 2 * (x-1)) := by
  have h1 : gap x 1 = x-1 := by simp [gap]
  have h2 : gap x (1/2) = 0 := by
    unfold gap
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num,sub_self]
  have hc := convex_gap hx
  rcases lt_trichotomy a 1 with h|h|h
  · refine mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr ?_)
    rcases le_or_gt a (1/2) with hl|hl
    · exact le_trans (sub_nonpos.mpr (rpow_le_rpow_of_exponent_le hx (show a ≤ 1-a by linarith)))
        (mul_nonneg (by positivity) (sub_nonneg.mpr hx))
    have hh := hc.secant_mono_aux1 Set.self_mem_Ici (Set.mem_Ici.mpr (show (1:ℝ)/2 ≤ 1 by norm_num)) hl h
    rw [h1,h2] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right (small_order h.le) (sub_nonneg.mpr hx)]
  · simp [h]
  · have hh := hc.secant_mono_aux1 Set.self_mem_Ici (Set.mem_Ici.mpr (show 1/2 ≤ a by linarith))
      (show (1:ℝ)/2 < 1 by norm_num) h
    rw [h1,h2] at hh
    refine mul_nonneg (by linarith) (sub_nonneg.mpr ?_)
    linarith only [hh,mul_le_mul_of_nonneg_right (ha.2.resolve_left h.not_ge) (sub_nonneg.mpr hx)]

end TruthMines.SidonEntropy
