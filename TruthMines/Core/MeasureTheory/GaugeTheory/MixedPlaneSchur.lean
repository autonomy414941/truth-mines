module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Plane sign blocks and positive row weights

Separate the entry estimate for a Hilbert--Schmidt block from the
row comparison used on the matrix of block norms. No hypothesis on
the sign of the density component is needed in the first step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlane

open Finset

variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]

/-- A finite feature version of the block estimate. The columns of
the two square roots are written as real functions of the row index. -/
theorem block_sq (a : I → Ω → ℝ) (b : J → Ω → ℝ) (w : Ω → ℝ)
    {C D : ℝ} (hD : 0 ≤ D) (ha : ∀ t, ∑ i, (a i t)^2 ≤ C)
    (hb : ∀ u : Ω → ℝ, (∑ j, (∑ t, u t * b j t)^2) ≤ D * ∑ t, (u t)^2) :
    (∑ i, ∑ j, (∑ t, (w t * a i t) * b j t)^2) ≤ D*C*(∑ t, (w t)^2) := by
  calc
    _ ≤ ∑ i, D * ∑ t, (w t * a i t)^2 :=
        sum_le_sum fun i _ => hb (fun t => w t * a i t)
    _ = D * ∑ t, (w t)^2 * ∑ i, (a i t)^2 := by
      rw [← mul_sum, sum_comm]
      simp_rw [mul_pow, mul_sum]
    _ ≤ D * ∑ t, (w t)^2 * C := by
      apply mul_le_mul_of_nonneg_left _ hD
      exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ha t) (sq_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

private theorem cross_weight (x y a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2*(x*y) ≤ x^2/a*b + y^2/b*a := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  field_simp
  nlinarith only [sq_nonneg (b*x-a*y)]

/-- Positive weights may be chosen constant on prescribed orbits.
Only the displayed row inequalities are used. -/
theorem weighted_rows (A : I → I → ℝ) (w z : I → ℝ) (L : ℝ)
    (hw : ∀ i, 0 < w i) (ha : ∀ i j, 0 ≤ A i j)
    (hs : ∀ i j, A i j = A j i)
    (hr : ∀ i, ∑ j, A i j * w j ≤ L * w i) :
    (∑ i, ∑ j, A i j * (z i * z j)) ≤ L * ∑ i, (z i)^2 := by
  let p := fun (i j : I) => A i j * ((z i)^2/w i*w j)
  have hp : (∑ i, ∑ j, p i j) ≤ L * ∑ i, (z i)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    calc
      _ = ((z i)^2/w i) * ∑ j, A i j * w j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        unfold p
        ring
      _ ≤ (z i)^2/w i * (L*w i) :=
        mul_le_mul_of_nonneg_left (hr i) (div_nonneg (sq_nonneg _) (hw i).le)
      _ = _ := by have h := hw i; field_simp
  have hp' : (∑ i, ∑ j, p j i) ≤ L * ∑ i, (z i)^2 := by
    rw [sum_comm]
    exact hp
  have h : 2 * (∑ i, ∑ j, A i j * (z i * z j)) ≤
      (∑ i, ∑ j, p i j) + ∑ i, ∑ j, p j i := by
    simp_rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold p
    rw [hs j i, ← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (cross_weight (z i) (z j) (w i) (w j) (hw i) (hw j)) (ha i j)
  linarith only [hp, hp', h]

end TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlane
