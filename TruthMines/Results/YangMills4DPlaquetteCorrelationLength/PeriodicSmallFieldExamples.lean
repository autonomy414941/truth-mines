/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.PeriodicSmallFieldReference

/-!
# Regression checks for the periodic small-field Gaussian reference

The verified orientation is checked on both fully flat and non-flat
periodic examples. These do not stand in for the general comparison.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open MeasureTheory Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped ENNReal BigOperators

private abbrev OneSite : Fin 4 → ℕ := fun _ => 1

private instance : ∀ μ, NeZero (OneSite μ) := fun _ => ⟨(by decide : (1 : ℕ) ≠ 0)⟩

private theorem zero_action_oneSite (β : ℝ) (x : PeriodicChartField 2 OneSite) :
    periodicQuadraticAction (N := 2) (L := OneSite) β x = 0 := by
  let v (μ : Fin 4) := x (0, μ)
  have hx : x = fun e : Link4D OneSite => v e.2 := by
    funext e
    obtain ⟨z, μ⟩ := e
    have hz : z = 0 := Subsingleton.elim _ _
    subst z
    rfl
  rw [hx]
  exact periodic_quadratic_action_direction_constant (N := 2) (L := OneSite) β v

example (β : ℝ) (D : Set (PeriodicChartField 2 OneSite)) :
    (∫⁻ y in D, periodicGaussianWeight (L := OneSite) β y ∂volume) = volume D := by
  simp only [periodicGaussianWeight, zero_action_oneSite, neg_zero, Real.exp_zero,
    ENNReal.ofReal_one, lintegral_const, one_mul, Measure.restrict_apply_univ]

private def TwoSites : Fin 4 → ℕ := fun i => if i = 0 then 2 else 1

private instance : ∀ μ, NeZero (TwoSites μ) :=
  fun μ => ⟨by unfold TwoSites; split <;> decide⟩

private def p₀ : Plaquette4D TwoSites := ⟨(0, 0, 1), by decide⟩

private def firstColor : Fin (2 ^ 2 - 1) := ⟨0, by decide⟩

private def impulse (e : Link4D TwoSites) (j : Fin (2 ^ 2 - 1)) : ℝ :=
  if e.2 = 1 ∧ e.1 0 = 1 ∧ j = firstColor then 1 else 0

example : 0 < periodicQuadraticAction 1 impulse := by
  have h0 : (0 : ZMod (TwoSites 0)) ≠ 1 := by decide
  have hplus : (shiftSite (0 : Site4D TwoSites) 0) 0 = 1 := by simp [shiftSite]
  have hstay : (shiftSite (0 : Site4D TwoSites) 1) 0 = 0 := by
    simp [shiftSite, show (0 : Fin 4) ≠ 1 by decide]
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have hval : periodicCoordinateCoboundary impulse p₀ firstColor = 1 := by
    norm_num [periodicCoordinateCoboundary, p₀, impulse, hplus, hstay, h0, h01]
  have hn (p : Plaquette4D TwoSites) : 0 ≤ chartSq (periodicCoordinateCoboundary impulse p) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 < chartSq (periodicCoordinateCoboundary impulse p₀) := by
    calc
      0 < (periodicCoordinateCoboundary impulse p₀ firstColor) ^ 2 := by rw [hval]; norm_num
      _ ≤ _ := Finset.single_le_sum (fun i _ => sq_nonneg
        (periodicCoordinateCoboundary impulse p₀ i)) (mem_univ firstColor)
  unfold periodicQuadraticAction
  exact mul_pos (by norm_num) (Finset.sum_pos' (fun (p : Plaquette4D TwoSites) _ => hn p) ⟨p₀, mem_univ p₀, hp⟩)

end TruthMines.YangMills4DPlaquetteCorrelationLength
