/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FermionLinkRepresentation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Removing antiperiodic boundary conditions by a true harmonic shift

The site diagonal phase is evaluated at the actual ZMod representative.
Its wrap sign is exactly the prescribed antiperiodic temporal sign.
The same computation at a full period establishes large-gauge
periodicity, including on inhomogeneous external fields.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open scoped BigOperators Matrix ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- A constant shift of the link field producing the specified axis
holonomy angle. -/
def harmonicAngleShift (α : Fin 4) (e₀ θ : ℝ) : NoncompactGaugeConfig L :=
  fun p ↦ if p.2 = α then θ / (e₀ * (L α : ℝ)) else 0

/-- The actual site phase using the canonical cyclic coordinate. -/
def axisSitePhase (α : Fin 4) (θ : ℝ) (x : Site4D L) : ℂ :=
  Complex.exp (((θ * (x α).val / (L α : ℝ) : ℝ) : ℂ) * Complex.I)

theorem axisSitePhase_unit (α : Fin 4) (θ : ℝ) (x : Site4D L) :
    star (axisSitePhase α θ x) * axisSitePhase α θ x = 1 := by
  simpa [axisSitePhase, siteGaugePhase] using
    siteGaugePhase_star_mul 1 (fun y : Site4D L ↦ θ * (y α).val / (L α : ℝ)) x

theorem axisSitePhase_shift_other (α μ : Fin 4) (h : μ ≠ α) (θ : ℝ) (x : Site4D L) :
    axisSitePhase α θ (shiftSite x μ) = axisSitePhase α θ x := by
  simp [axisSitePhase, shiftSite, Ne.symm h]

/-- Forward phase step with its wrap-around factor, for any holonomy
angle. -/
theorem axisSitePhase_shift_same (α : Fin 4) (hL : 1 < L α) (θ : ℝ) (x : Site4D L) :
    axisSitePhase α θ (shiftSite x α) =
      axisSitePhase α θ x * Complex.exp (((θ / (L α : ℝ) : ℝ) : ℂ) * Complex.I) *
        (if (x α).val + 1 = L α then Complex.exp (-(θ : ℂ) * Complex.I) else 1) := by
  let _ : Fact (1 < L α) := ⟨hL⟩
  have hv : (shiftSite x α α).val = ((x α).val + 1) % L α := by
    simp [shiftSite, ZMod.val_add, ZMod.val_one]
  have hpos : (L α : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (L α))
  unfold axisSitePhase
  rw [hv]
  by_cases h : (x α).val + 1 = L α
  · rw [ite_eq_left h, h, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, ← Complex.exp_add, ← Complex.exp_add]
    have hcast : ((x α).val : ℝ) + 1 = (L α : ℝ) := by exact_mod_cast h
    symm
    rw [← Complex.exp_zero]
    congr 1
    have hreal : θ * ((x α).val : ℝ) / (L α : ℝ) + θ / (L α : ℝ) = θ := by
      calc
        _ = θ * (((x α).val : ℝ) + 1) / (L α : ℝ) := by ring
        _ = _ := by rw [hcast, mul_div_cancel_right₀ _ hpos]
    have hcoe : ((θ * ((x α).val : ℝ) / (L α : ℝ) : ℝ) : ℂ) +
        ((θ / (L α : ℝ) : ℝ) : ℂ) = θ := by exact_mod_cast hreal
    calc
      _ = (((θ * ((x α).val : ℝ) / (L α : ℝ) : ℝ) : ℂ) +
        ((θ / (L α : ℝ) : ℝ) : ℂ) - (θ : ℂ)) * Complex.I := by ring
      _ = _ := by rw [hcoe, sub_self, zero_mul]
  · have hlt : (x α).val + 1 < L α := by have := ZMod.val_lt (x α); omega
    rw [ite_eq_right h, mul_one, Nat.mod_eq_of_lt hlt, ← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem linkU1_harmonicAngleShift (α : Fin 4) (e₀ θ : ℝ) (he : e₀ ≠ 0)
    (A : NoncompactGaugeConfig L) (x : Site4D L) (μ : Fin 4) :
    linkU1 e₀ (A + harmonicAngleShift α e₀ θ) x μ =
      linkU1 e₀ A x μ * (if μ = α then
        Complex.exp (((θ / (L α : ℝ) : ℝ) : ℂ) * Complex.I) else 1) := by
  rw [linkU1_add]
  unfold harmonicAngleShift
  by_cases h : μ = α
  · subst μ
    simp only [ite_true, linkU1]
    have heq : e₀ * (θ / (e₀ * (L α : ℝ))) = θ / (L α : ℝ) := by
      have hn : (L α : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (L α)
      field_simp
    rw [heq]
  · simp [linkU1, h]

/-- The AP temporal link signs are exactly removed by site-phase
conjugation and a half-period harmonic shift. -/
theorem antiperiodicLinks_halfPeriod (hL : 1 < L 0) (e₀ : ℝ) (he : e₀ ≠ 0)
    (A : NoncompactGaugeConfig L) :
    sitePhaseLinks (axisSitePhase 0 Real.pi) (antiperiodicLinks e₀ A) =
      periodicLinks e₀ (A + harmonicAngleShift 0 e₀ Real.pi) := by
  funext p
  rcases p with ⟨x, μ⟩
  unfold sitePhaseLinks antiperiodicLinks periodicLinks
  rw [linkU1_harmonicAngleShift _ _ _ he]
  by_cases hμ : μ = 0
  · subst μ
    rw [axisSitePhase_shift_same 0 hL]
    have hpi : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [hpi]
    unfold antiperiodicSign
    by_cases h : (x 0).val + 1 = L 0
    · simp only [h, and_self, ite_true]
      calc
        _ = (star (axisSitePhase 0 Real.pi x) * axisSitePhase 0 Real.pi x) *
          (linkU1 e₀ A x 0 * Complex.exp (((Real.pi / (L 0 : ℝ) : ℝ) : ℂ) * Complex.I)) := by ring
        _ = _ := by rw [axisSitePhase_unit, one_mul]
    · simp only [h, and_false, ite_false, ite_true]
      calc
        _ = (star (axisSitePhase 0 Real.pi x) * axisSitePhase 0 Real.pi x) *
          (linkU1 e₀ A x 0 * Complex.exp (((Real.pi / (L 0 : ℝ) : ℝ) : ℂ) * Complex.I)) := by ring
        _ = _ := by rw [axisSitePhase_unit, one_mul]
  · rw [axisSitePhase_shift_other 0 μ hμ]
    simp only [hμ, ite_false, antiperiodicSign, false_and]
    calc
      _ = (star (axisSitePhase 0 Real.pi x) * axisSitePhase 0 Real.pi x) * linkU1 e₀ A x μ := by ring
      _ = _ := by rw [axisSitePhase_unit, one_mul, mul_one]

/-- The full-period shift along any of the four axes is a periodic
unitary gauge transformation of the actual link phases. -/
theorem periodicLinks_fullPeriod (α : Fin 4) (hL : 1 < L α) (e₀ : ℝ) (he : e₀ ≠ 0)
    (A : NoncompactGaugeConfig L) :
    sitePhaseLinks (axisSitePhase α (2 * Real.pi)) (periodicLinks e₀ A) =
      periodicLinks e₀ (A + harmonicAngleShift α e₀ (2 * Real.pi)) := by
  funext p
  rcases p with ⟨x, μ⟩
  unfold sitePhaseLinks periodicLinks
  rw [linkU1_harmonicAngleShift _ _ _ he]
  by_cases hμ : μ = α
  · subst μ
    rw [axisSitePhase_shift_same α hL]
    have h2pi : Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [neg_mul, Complex.exp_neg]
      have h : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        push_cast
        exact Complex.exp_two_pi_mul_I
      rw [h, inv_one]
    rw [h2pi]
    simp only [ite_self, mul_one, ite_true]
    calc
      _ = (star (axisSitePhase α (2 * Real.pi) x) * axisSitePhase α (2 * Real.pi) x) *
        (linkU1 e₀ A x α * Complex.exp (((2 * Real.pi / (L α : ℝ) : ℝ) : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [axisSitePhase_unit, one_mul]
  · rw [axisSitePhase_shift_other α μ hμ]
    simp only [hμ, ite_false, mul_one]
    calc
      _ = (star (axisSitePhase α (2 * Real.pi) x) * axisSitePhase α (2 * Real.pi) x) * linkU1 e₀ A x μ := by ring
      _ = _ := by rw [axisSitePhase_unit, one_mul]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
