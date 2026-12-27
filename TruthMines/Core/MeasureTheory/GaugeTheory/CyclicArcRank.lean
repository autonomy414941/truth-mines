module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CyclicArcFourth
public import TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlanePrices
import Mathlib.Tactic

/-!
# Rank charges for a second norm on the same centered comparison

The product remainders are already charged by Hilbert--Schmidt
estimates on seven sectors. For their second norm it suffices to
pay the rank of the list of prices. No sector preservation after
the spatial change of law is required for this step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CyclicArc

open Finset

variable {I : Type*} [Fintype I]

private theorem second (u : I → ℝ) (h : ∀ i, 0 ≤ u i) :
    (∑ i, (u i)^2)^2 ≤ (∑ i, (u i)^3) * ∑ i, u i := by
  have ht : (∑ i, ∑ j, 2*((u i)^2*(u j)^2)) ≤
      ∑ i, ∑ j, ((u i)^3*u j + u i*(u j)^3) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith only [mul_nonneg (mul_nonneg (h i) (h j)) (sq_nonneg (u i - u j))]
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at ht
  linarith only [ht]

theorem rank_charge (u : I → ℝ) (h : ∀ i, 0 ≤ u i) :
    (∑ i, (u i)^2)^3 ≤ Fintype.card I * (∑ i, (u i)^3)^2 := by
  have h₁ : (∑ i, u i)^2 ≤ (Fintype.card I : ℝ) * ∑ i, (u i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun _ => (1:ℝ)) u
  have h₂ := second u h
  have h₃ : 0 ≤ ∑ i, (u i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases h₃.eq_or_lt with e|p
  · rw [← e, zero_pow (by decide : 3 ≠ 0)]
    positivity
  apply le_of_mul_le_mul_left _ p
  have ht := pow_le_pow_left₀ (sq_nonneg _) h₂ 2
  linarith only [ht, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (∑ i, (u i)^3))]

theorem second_of_third (u : I → ℝ) (h : ∀ i, 0 ≤ u i) {a r : ℝ}
    (ht : ∑ i, (u i)^3 ≤ a^3)
    (hc : (Fintype.card I : ℝ) ≤ r^6) : (∑ i, (u i)^2) ≤ (r*a)^2 := by
  have hz : 0 ≤ ∑ i, (u i)^3 := sum_nonneg fun i _ => pow_nonneg (h i) 3
  apply MixedPlane.of_power (sq_nonneg _) (by decide : 3 ≠ 0)
  calc
    _ ≤ _ := rank_charge u h
    _ ≤ r^6*(a^3)^2 := by gcongr
    _ = _ := by ring

/-- The three ranks used for the raised list, the other remainders
and the two products. The actual rank bounds are geometric inputs. -/
theorem ranks :
    (2800:ℝ) ≤ 3.755^6 ∧ (1740833:ℝ) ≤ 10.969^6 ∧ (7:ℝ) ≤ 1.384^6 := by
  norm_num

theorem regroup {r x p y : ℝ} (hr : x + p ≤ r) (h : y ≤ 10.969*x + 1.384*p) :
    y ≤ 10.969*(r-p) + 1.384*p := by
  linarith only [hr,h]

end TruthMines.Core.MeasureTheory.GaugeTheory.CyclicArc
