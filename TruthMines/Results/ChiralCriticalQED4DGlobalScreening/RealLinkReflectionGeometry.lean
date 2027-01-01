/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ZeroModeShiftCoulombAndLowerBound
import Mathlib.Tactic.Ring

/-!
# Real-link reflection across both link midplanes

The reflection is on actual cyclic site coordinates, reversing only
the axis links. In particular a plaquette involving that axis acquires
a minus sign and its base is shifted back by one lattice spacing.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ}

/-- Reflection about the axis midplane between the zero and one
coordinates, on the actual cyclic site group. -/
def axisReflectSite (α : Fin 4) (x : Site4D L) : Site4D L :=
  Function.update x α (1 - x α)

theorem axisReflectSite_involutive (α : Fin 4) (x : Site4D L) :
    axisReflectSite α (axisReflectSite α x) = x := by
  ext μ
  by_cases h : μ = α
  · subst μ; simp [axisReflectSite]
  · simp [axisReflectSite, h]

theorem axisReflectSite_shift_other (α μ : Fin 4) (h : μ ≠ α) (x : Site4D L) :
    axisReflectSite α (shiftSite x μ) = shiftSite (axisReflectSite α x) μ := by
  ext ν
  by_cases hn : ν = α
  · subst ν; simp [axisReflectSite, shiftSite, Ne.symm h]
  · by_cases hm : ν = μ
    · subst ν; simp [axisReflectSite, shiftSite, h]
    · simp [axisReflectSite, shiftSite, hn, hm]

theorem axisReflectSite_shift_axis (α : Fin 4) (x : Site4D L) :
    axisReflectSite α (shiftSite x α) = unshiftSite (axisReflectSite α x) α := by
  ext ν
  by_cases h : ν = α
  · subst ν
    simp only [axisReflectSite, shiftSite, unshiftSite, Function.update_self]
    ring
  · simp [axisReflectSite, shiftSite, unshiftSite, h]

theorem axisReflectSite_unshift_axis (α : Fin 4) (x : Site4D L) :
    axisReflectSite α (unshiftSite x α) = shiftSite (axisReflectSite α x) α := by
  ext ν
  by_cases h : ν = α
  · subst ν
    simp only [axisReflectSite, shiftSite, unshiftSite, Function.update_self]
    ring
  · simp [axisReflectSite, shiftSite, unshiftSite, h]

/-- Base site of the paired positively oriented link. -/
def axisReflectPartner (α : Fin 4) (p : Link4D L) : Link4D L :=
  if p.2 = α then (unshiftSite (axisReflectSite α p.1) α, α)
  else (axisReflectSite α p.1, p.2)

theorem axisReflectPartner_snd (α : Fin 4) (p : Link4D L) :
    (axisReflectPartner α p).2 = p.2 := by
  rcases p with ⟨x, μ⟩
  by_cases h : μ = α <;> simp [axisReflectPartner, h]

theorem axisReflectPartner_involutive (α : Fin 4) (p : Link4D L) :
    axisReflectPartner α (axisReflectPartner α p) = p := by
  rcases p with ⟨x, μ⟩
  by_cases h : μ = α
  · subst μ
    simp [axisReflectPartner, axisReflectSite_unshift_axis, axisReflectSite_involutive,
      unshift_shiftSite]
  · simp [axisReflectPartner, h, axisReflectSite_involutive]

/-- Link reflection on the real non-compact gauge potential. -/
def axisReflectReal (α : Fin 4) (A : NoncompactGaugeConfig L) : NoncompactGaugeConfig L :=
  fun p ↦ if p.2 = α then -A (axisReflectPartner α p) else A (axisReflectPartner α p)

theorem axisReflectReal_involutive (α : Fin 4) (A : NoncompactGaugeConfig L) :
    axisReflectReal α (axisReflectReal α A) = A := by
  funext p
  unfold axisReflectReal
  rw [axisReflectPartner_snd, axisReflectPartner_involutive]
  by_cases h : p.2 = α <;> simp [h]

theorem fieldStrength_antisymm (A : NoncompactGaugeConfig L) (μ ν : Fin 4) (x : Site4D L) :
    fieldStrength A ν μ x = -fieldStrength A μ ν x := by
  unfold fieldStrength
  ring

/-- The curvature of the reflected field uses precisely the same
plaquette and orientation rule as the frozen infinite-volume reflection. -/
theorem fieldStrength_axisReflectReal (α : Fin 4) (A : NoncompactGaugeConfig L)
    (μ ν : Fin 4) (x : Site4D L) :
    fieldStrength (axisReflectReal α A) μ ν x =
      reflectedPlaquetteSign α μ ν *
        fieldStrength A μ ν
          (if α = μ ∨ α = ν then unshiftSite (axisReflectSite α x) α
            else axisReflectSite α x) := by
  have hα (j : Fin 4) (hj : j ≠ α) (z : Site4D L) :
      axisReflectReal α A (z, j) = A (axisReflectSite α z, j) := by
    simp [axisReflectReal, axisReflectPartner, hj]
  have ha (z : Site4D L) :
      axisReflectReal α A (z, α) = -A (unshiftSite (axisReflectSite α z) α, α) := by
    simp [axisReflectReal, axisReflectPartner]
  by_cases hμ : μ = α
  · subst μ
    by_cases hν : ν = α
    · subst ν
      simp [fieldStrength]
    · unfold fieldStrength fwdDiff reflectedPlaquetteSign
      simp only [hα ν hν, ha, axisReflectSite_shift_axis, axisReflectSite_shift_other α ν hν,
        true_or, ite_true, shift_unshiftSite, shift_unshift_comm]
      ring
  · by_cases hν : ν = α
    · subst ν
      unfold fieldStrength fwdDiff reflectedPlaquetteSign
      simp only [hα μ hμ, ha, axisReflectSite_shift_axis, axisReflectSite_shift_other α μ hμ,
        or_true, ite_true, shift_unshiftSite, shift_unshift_comm]
      ring
    · unfold fieldStrength fwdDiff reflectedPlaquetteSign
      simp only [Ne.symm hμ, Ne.symm hν, false_or, ite_false, one_mul, hα ν hν,
        hα μ hμ, axisReflectSite_shift_other α μ hμ, axisReflectSite_shift_other α ν hν]

section EvenAxis

variable [∀ μ, NeZero (L μ)]

theorem axisReflectSite_val (α : Fin 4) (hL : 2 ≤ L α) (x : Site4D L) :
    (axisReflectSite α x α).val =
      if (x α).val ≤ 1 then 1 - (x α).val else L α + 1 - (x α).val := by
  let _ : Fact (1 < L α) := ⟨hL⟩
  rw [show axisReflectSite α x α = 1 - x α by simp [axisReflectSite]]
  by_cases h : (x α).val ≤ 1
  · rw [ite_eq_left h, ZMod.val_sub (by simpa [ZMod.val_one] using h), ZMod.val_one]
  · rw [ite_eq_right h]
    have hlt := ZMod.val_lt (x α)
    have hc : ((L α + 1 - (x α).val : ℕ) : ZMod (L α)) = 1 - x α := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one,
        ZMod.natCast_zmod_val]
    rw [← hc, ZMod.val_natCast_of_lt (by omega)]

/-- Positive site half, including the spatial boundary slices. -/
def AxisPosSite (α : Fin 4) (M : ℕ) (x : Site4D L) : Prop :=
  1 ≤ (x α).val ∧ (x α).val ≤ M

instance (α : Fin 4) (M : ℕ) : DecidablePred (AxisPosSite (L := L) α M) := fun x ↦
  inferInstanceAs (Decidable (1 ≤ (x α).val ∧ (x α).val ≤ M))

theorem axisReflectSite_pos_iff (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (x : Site4D L) : AxisPosSite α M (axisReflectSite α x) ↔ ¬ AxisPosSite α M x := by
  unfold AxisPosSite
  have hlt := ZMod.val_lt (x α)
  rw [axisReflectSite_val α (by omega)]
  split_ifs <;> omega

abbrev PosAxisSite (α : Fin 4) (M : ℕ) := {x : Site4D L // AxisPosSite α M x}

abbrev NegAxisSite (α : Fin 4) (M : ℕ) := {x : Site4D L // ¬ AxisPosSite α M x}

/-- Genuine bijection of the two reflected site halves. -/
def axisPosNegEquiv (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M) :
    PosAxisSite (L := L) α M ≃ NegAxisSite (L := L) α M where
  toFun x := ⟨axisReflectSite α x.1, fun h ↦
    ((axisReflectSite_pos_iff α M hL hM x.1).mp h) x.property⟩
  invFun x := ⟨axisReflectSite α x.1, (axisReflectSite_pos_iff α M hL hM x.1).mpr x.property⟩
  left_inv x := Subtype.ext (axisReflectSite_involutive α x.1)
  right_inv x := Subtype.ext (axisReflectSite_involutive α x.1)

end EvenAxis

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
