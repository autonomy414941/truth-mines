module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Covariance estimates from two opposite intervals

For a positive Gram form H and the direct sum D of the open second
moments, the diagonal blocks have a better constant than the full
quadratic form. Use both constants, in eigenbases of H and D.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.OppositePairs

open Finset

/-- One pair of opposite marks with an absolute covariance estimate. -/
theorem pair {a b x y z R δ : ℝ} (hδ : 0 ≤ δ)
    (hx : x ≤ R * a^2) (hy : y ≤ R * b^2) (hz : z ≤ δ * a * b) :
    x + y + 2*z ≤ (R+δ) * (a^2+b^2) := by
  nlinarith only [hx, hy, hz, mul_nonneg hδ (sq_nonneg (a-b))]

/-- Sum the two pairs, using positive semidefiniteness on their difference. -/
theorem four {s t c u v r : ℝ} (hs : s ≤ r*u) (ht : t ≤ r*v)
    (hc : 0 ≤ s + t - 2*c) : s + t + 2*c ≤ 2*r*(u+v) := by
  linarith

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem variance (w d : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    (∑ j, w j * d j)^2 ≤ ∑ j, w j * (d j)^2 := by
  let a := ∑ j, w j * d j
  have h : 0 ≤ ∑ j, w j * (d j - a)^2 :=
    sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have e : (∑ j, w j * (d j - a)^2) =
      (∑ j, w j * (d j)^2) - 2 * a * a + (∑ j, w j) * a^2 := by
    conv => rhs; arg 1; arg 2; arg 2; unfold a
    rw [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [e, hs] at h
  change a^2 ≤ _
  linarith only [h]

/-- Here w records squared overlaps of the two eigenbases. The row
bound follows from H ≤ βD. Only the diagonal of H in the D eigenbasis
is needed for the column bound. This allows γ strictly smaller than β. -/
theorem cubic (a : I → ℝ) (d : J → ℝ) (w : I → J → ℝ)
    (β γ : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ i j, 0 ≤ w i j) (hn : ∀ i, ∑ j, w i j = 1)
    (hr : ∀ i, a i ≤ β * ∑ j, w i j * d j)
    (hc : ∀ j, ∑ i, a i * w i j ≤ γ * d j) :
    (∑ i, (a i)^3) ≤ β^2 * γ * ∑ j, (d j)^3 := by
  calc
    _ ≤ ∑ i, ∑ j, β^2 * (d j)^2 * (a i * w i j) := by
      apply sum_le_sum
      intro i _
      calc
        (a i)^3 = a i * (a i)^2 := by ring
        _ ≤ a i * (β * ∑ j, w i j * d j)^2 := by
          have h := ha i
          gcongr
          exact hr i
        _ ≤ a i * (β^2 * ∑ j, w i j * (d j)^2) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (variance (w i) d (hw i) (hn i))
              (sq_nonneg β)) (ha i)
        _ = _ := by
          simp_rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          ring
    _ ≤ ∑ j, β^2 * (d j)^2 * (γ * d j) := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hc j) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring

/-- The cube of the reduction in the old comparison factor. -/
theorem discount {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) :
    (2*(R+δ))^2*R = (2*(R+δ))^3*(R/(2*(R+δ))) ∧
    R/(2*(R+δ)) ≤ 1/2 := by
  have h : 0 < 2*(R+δ) := by positivity
  constructor
  · field_simp
  · rw [div_le_iff₀ h]
    linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.OppositePairs
