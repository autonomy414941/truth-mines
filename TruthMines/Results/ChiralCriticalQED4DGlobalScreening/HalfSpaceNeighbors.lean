/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RealLinkReflectionGeometry

/-!
# Nearest-neighbour support at the two actual link cuts

With both halves indexed by the positive sites, the only crossing
entries are the diagonal ones on their two boundary slices. This
gives the diagonal crossing matrices needed for the two-cut identity.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
theorem axisPosSite_shift_other (α μ : Fin 4) (h : μ ≠ α) (M : ℕ) (x : Site4D L) :
    AxisPosSite α M (shiftSite x μ) ↔ AxisPosSite α M x := by
  simp [AxisPosSite, shiftSite, Ne.symm h]

omit [∀ μ, NeZero (L μ)] in
theorem axisPosSite_unshift_other (α μ : Fin 4) (h : μ ≠ α) (M : ℕ) (x : Site4D L) :
    AxisPosSite α M (unshiftSite x μ) ↔ AxisPosSite α M x := by
  simp [AxisPosSite, unshiftSite, Ne.symm h]

theorem positive_axis_shift_val (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (x : PosAxisSite (L := L) α M) :
    (shiftSite x.1 α α).val = (x.1 α).val + 1 := by
  let _ : Fact (1 < L α) := ⟨by omega⟩
  have hx : (x.1 α).val ≤ M := x.property.2
  have he : (x.1 α).val + 1 < L α := by omega
  simp [shiftSite, ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt he]

theorem positive_axis_unshift_val (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (x : PosAxisSite (L := L) α M) :
    (unshiftSite x.1 α α).val = (x.1 α).val - 1 := by
  let _ : Fact (1 < L α) := ⟨by omega⟩
  have hx : 1 ≤ (x.1 α).val := x.property.1
  simp only [unshiftSite, Function.update_self]
  rw [ZMod.val_sub (by simpa [ZMod.val_one] using hx), ZMod.val_one]

theorem firstCut_reflect_eq_unshift (α : Fin 4) (x : Site4D L)
    (hx : (x α).val = 1) :
    axisReflectSite α x = unshiftSite x α := by
  have hx' : x α = 1 := by rw [← ZMod.natCast_zmod_val (x α), hx, Nat.cast_one]
  ext ν
  by_cases h : ν = α
  · subst ν; simp [axisReflectSite, unshiftSite, hx']
  · simp [axisReflectSite, unshiftSite, h]

theorem secondCut_reflect_eq_shift (α : Fin 4) (M : ℕ) (hL : L α = 2 * M)
    (x : Site4D L) (hx : (x α).val = M) :
    axisReflectSite α x = shiftSite x α := by
  have hx' : x α = (M : ZMod (L α)) := by rw [← ZMod.natCast_zmod_val (x α), hx]
  have hzero : (2 * (M : ZMod (L α))) = 0 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← hL, ZMod.natCast_self]
  ext ν
  by_cases h : ν = α
  · subst ν
    simp only [axisReflectSite, shiftSite, Function.update_self, hx']
    have hn : -(M : ZMod (L α)) = (M : ZMod (L α)) := by
      apply neg_eq_iff_add_eq_zero.mpr
      simpa [two_mul] using hzero
    rw [sub_eq_add_neg, hn, add_comm]
  · simp [axisReflectSite, shiftSite, h]

/-- A forward link from a positive row to a reflected negative site
occurs exactly on the second cut, with equal reflected labels. -/
theorem positive_to_negative_forward_iff (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (x y : PosAxisSite (L := L) α M) (μ : Fin 4) :
    axisReflectSite α y.1 = shiftSite x.1 μ ↔
      μ = α ∧ (x.1 α).val = M ∧ x = y := by
  constructor
  · intro he
    have hn : ¬ AxisPosSite α M (shiftSite x.1 μ) := by
      rw [← he]
      exact fun h ↦ ((axisReflectSite_pos_iff α M hL hM y.1).mp h) y.property
    have hμ : μ = α := by
      by_contra h
      exact hn ((axisPosSite_shift_other α μ h M x.1).mpr x.property)
    subst μ
    have hv := positive_axis_shift_val α M hL hM x
    have hx := x.property
    unfold AxisPosSite at hn hx
    rw [hv] at hn
    have hcut : (x.1 α).val = M := by omega
    have hxy : axisReflectSite α y.1 = axisReflectSite α x.1 :=
      he.trans (secondCut_reflect_eq_shift α M hL x.1 hcut).symm
    have hz := congrArg (axisReflectSite α) hxy
    rw [axisReflectSite_involutive, axisReflectSite_involutive] at hz
    exact ⟨rfl, hcut, Subtype.ext hz.symm⟩
  · rintro ⟨hμ, hx, hxy⟩
    subst μ
    subst y
    exact secondCut_reflect_eq_shift α M hL x.1 hx

/-- A backward link from a positive row to a reflected negative site
occurs exactly on the first cut, with equal reflected labels. -/
theorem positive_to_negative_backward_iff (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (x y : PosAxisSite (L := L) α M) (μ : Fin 4) :
    x.1 = shiftSite (axisReflectSite α y.1) μ ↔
      μ = α ∧ (x.1 α).val = 1 ∧ x = y := by
  constructor
  · intro he
    have he' : axisReflectSite α y.1 = unshiftSite x.1 μ := by
      rw [he, unshift_shiftSite]
    have hn : ¬ AxisPosSite α M (unshiftSite x.1 μ) := by
      rw [← he']
      exact fun h ↦ ((axisReflectSite_pos_iff α M hL hM y.1).mp h) y.property
    have hμ : μ = α := by
      by_contra h
      exact hn ((axisPosSite_unshift_other α μ h M x.1).mpr x.property)
    subst μ
    have hv := positive_axis_unshift_val α M hL hM x
    have hx := x.property
    unfold AxisPosSite at hn hx
    rw [hv] at hn
    have hcut : (x.1 α).val = 1 := by omega
    have hxy : axisReflectSite α y.1 = axisReflectSite α x.1 :=
      he'.trans (firstCut_reflect_eq_unshift α x.1 hcut).symm
    have hz := congrArg (axisReflectSite α) hxy
    rw [axisReflectSite_involutive, axisReflectSite_involutive] at hz
    exact ⟨rfl, hcut, Subtype.ext hz.symm⟩
  · rintro ⟨hμ, hx, hxy⟩
    subst μ
    subst y
    rw [firstCut_reflect_eq_unshift α x.1 hx, shift_unshiftSite]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
