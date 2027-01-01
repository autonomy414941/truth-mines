/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RealLinkReflectionGeometry
import Mathlib.Tactic.Ring

/-!
# Boundary gauge shifts and real reflection folds

Crossing links are made identically zero by an explicit periodic
gauge gradient supported on the adjacent positive slices. The folded
fields preserve the selected strict half and are invariant under the
true link reflection, hence their crossing plaquettes vanish.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Crossing link in the selected coordinate direction. -/
def AxisCrossingLink (α : Fin 4) (M : ℕ) (p : Link4D L) : Prop :=
  p.2 = α ∧ ((p.1 α).val = 0 ∨ (p.1 α).val = M)

instance (α : Fin 4) (M : ℕ) : DecidablePred (AxisCrossingLink (L := L) α M) :=
  fun p ↦ inferInstanceAs (Decidable (p.2 = α ∧ ((p.1 α).val = 0 ∨ (p.1 α).val = M)))

/-- The strict positive link half, excluding the axis crossing
links themselves. -/
def AxisPosLink (α : Fin 4) (M : ℕ) (p : Link4D L) : Prop :=
  if p.2 = α then 1 ≤ (p.1 α).val ∧ (p.1 α).val < M
  else 1 ≤ (p.1 α).val ∧ (p.1 α).val ≤ M

instance (α : Fin 4) (M : ℕ) : DecidablePred (AxisPosLink (L := L) α M) :=
  fun p ↦ inferInstanceAs (Decidable (if p.2 = α then 1 ≤ (p.1 α).val ∧ (p.1 α).val < M
    else 1 ≤ (p.1 α).val ∧ (p.1 α).val ≤ M))

omit [∀ μ, NeZero (L μ)] in
theorem axisPosLink_not_crossing (α : Fin 4) (M : ℕ) (p : Link4D L)
    (hp : AxisPosLink α M p) : ¬ AxisCrossingLink α M p := by
  intro hc
  unfold AxisPosLink at hp
  obtain ⟨h, hc⟩ := hc
  rw [ite_eq_left h] at hp
  omega

omit [∀ μ, NeZero (L μ)] in
private theorem axisPartner_axisCoordinate (α : Fin 4) (x : Site4D L) :
    (axisReflectPartner α (x, α)).1 α = -(x α) := by
  simp only [axisReflectPartner, ite_true, unshiftSite, axisReflectSite, Function.update_self]
  ring

private theorem axisPartner_axisVal (α : Fin 4) (x : Site4D L) :
    ((axisReflectPartner α (x, α)).1 α).val =
      if (x α).val = 0 then 0 else L α - (x α).val := by
  rw [axisPartner_axisCoordinate]
  by_cases h : (x α).val = 0
  · rw [(ZMod.val_eq_zero _).mp h, neg_zero, ZMod.val_zero, ite_eq_left (by simp)]
  · let _ : NeZero (x α) := ⟨fun hx ↦ h (by simp [hx])⟩
    rw [ite_eq_right h, ZMod.val_neg_of_ne_zero]

theorem axisReflectPartner_crossing (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (p : Link4D L) :
    AxisCrossingLink α M (axisReflectPartner α p) ↔ AxisCrossingLink α M p := by
  rcases p with ⟨x, μ⟩
  by_cases hμ : μ = α
  · subst μ
    unfold AxisCrossingLink
    simp only [axisReflectPartner_snd, true_and]
    rw [axisPartner_axisVal]
    have hx := ZMod.val_lt (x α)
    split_ifs <;> omega
  · simp [AxisCrossingLink, axisReflectPartner_snd, hμ]

theorem axisReflectPartner_positive (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (p : Link4D L) (hp : ¬ AxisCrossingLink α M p) :
    AxisPosLink α M (axisReflectPartner α p) ↔ ¬ AxisPosLink α M p := by
  rcases p with ⟨x, μ⟩
  by_cases hμ : μ = α
  · subst μ
    unfold AxisPosLink
    simp only [axisReflectPartner_snd, ite_true]
    rw [axisPartner_axisVal]
    have hx := ZMod.val_lt (x α)
    have hn : ¬ ((x α).val = 0 ∨ (x α).val = M) := fun h ↦ hp ⟨rfl, h⟩
    split_ifs <;> omega
  · simp only [AxisPosLink, hμ, ite_false, axisReflectPartner]
    exact axisReflectSite_pos_iff α M hL hM x

/-- Explicit gauge function which erases all crossing links of an
external real field. -/
def boundaryGauge (α : Fin 4) (M : ℕ) (h : NoncompactGaugeConfig L) :
    Site4D L → ℝ :=
  fun x ↦ if (x α).val = 1 ∨ (x α).val = M + 1 then -h (unshiftSite x α, α) else 0

theorem boundaryGauge_kills_crossing (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (h : NoncompactGaugeConfig L) (p : Link4D L) (hp : AxisCrossingLink α M p) :
    (h + gaugeGradient (boundaryGauge α M h)) p = 0 := by
  rcases p with ⟨x, μ⟩
  obtain ⟨hμ, hx⟩ := hp
  change μ = α at hμ
  change (x α).val = 0 ∨ (x α).val = M at hx
  subst μ
  let _ : Fact (1 < L α) := ⟨by omega⟩
  have hlt : (x α).val + 1 < L α := by omega
  have hv : (shiftSite x α α).val = (x α).val + 1 := by
    simp [shiftSite, ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hlt]
  have hn : ¬ ((x α).val = 1 ∨ (x α).val = M + 1) := by omega
  have hs : (shiftSite x α α).val = 1 ∨ (shiftSite x α α).val = M + 1 := by rw [hv]; omega
  change h (x, α) + (boundaryGauge α M h (shiftSite x α) - boundaryGauge α M h x) = 0
  unfold boundaryGauge
  rw [ite_eq_left hs, ite_eq_right hn, unshift_shiftSite]
  ring

/-- Fold in the chosen half of an external field, with zero values
on the fixed crossing links. -/
def reflectionFold (α : Fin 4) (M : ℕ) (positive : Bool) (h : NoncompactGaugeConfig L) :
    NoncompactGaugeConfig L :=
  fun p ↦ if AxisCrossingLink α M p then 0
    else if AxisPosLink α M p ↔ positive = true then h p
    else axisReflectReal α h p

omit [∀ μ, NeZero (L μ)] in
theorem reflectionFold_of_pos (α : Fin 4) (M : ℕ) (h : NoncompactGaugeConfig L)
    (p : Link4D L) (hp : AxisPosLink α M p) :
    reflectionFold α M true h p = h p :=
  by simp [reflectionFold, axisPosLink_not_crossing α M p hp, hp]

omit [∀ μ, NeZero (L μ)] in
theorem reflectionFold_of_neg (α : Fin 4) (M : ℕ) (h : NoncompactGaugeConfig L)
    (p : Link4D L) (hc : ¬ AxisCrossingLink α M p) (hp : ¬ AxisPosLink α M p) :
    reflectionFold α M false h p = h p :=
  by simp [reflectionFold, hc, hp]

omit [∀ μ, NeZero (L μ)] in
theorem reflectionFold_crossing (α : Fin 4) (M : ℕ) (b : Bool) (h : NoncompactGaugeConfig L)
    (p : Link4D L) (hp : AxisCrossingLink α M p) :
    reflectionFold α M b h p = 0 := by simp [reflectionFold, hp]

/-- Both folded fields are exactly invariant under link reflection. -/
theorem reflectionFold_invariant (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (b : Bool) (h : NoncompactGaugeConfig L) :
    axisReflectReal α (reflectionFold α M b h) = reflectionFold α M b h := by
  funext p
  by_cases hc : AxisCrossingLink α M p
  · have hc' := (axisReflectPartner_crossing α M hL hM p).mpr hc
    simp [axisReflectReal, reflectionFold, hc, hc']
  · have hc' : ¬ AxisCrossingLink α M (axisReflectPartner α p) := fun hp ↦
      hc ((axisReflectPartner_crossing α M hL hM p).mp hp)
    have hp := axisReflectPartner_positive α M hL hM p hc
    simp only [reflectionFold, axisReflectReal, hc, hc', ite_false, axisReflectPartner_snd, axisReflectPartner_involutive]
    by_cases hpos : AxisPosLink α M p <;> by_cases hd : p.2 = α <;> cases b <;>
      simp [hpos, hp, hd]

/-- Actual crossing plaquettes involve the reflected axis and are
based at one of its two crossing slices. -/
def AxisCrossingPlaquette (α : Fin 4) (M : ℕ) (x : Site4D L) (μ ν : Fin 4) : Prop :=
  (α = μ ∨ α = ν) ∧ ((x α).val = 0 ∨ (x α).val = M)

theorem axisCrossingPlaquette_reflect_base (α : Fin 4) (M : ℕ) (hL : L α = 2 * M)
    (_hM : 2 ≤ M) (x : Site4D L) (μ ν : Fin 4) (hp : AxisCrossingPlaquette α M x μ ν) :
    unshiftSite (axisReflectSite α x) α = x := by
  ext β
  by_cases h : β = α
  · subst β
    have hx : (x α).val = 0 ∨ (x α).val = M := hp.2
    simp only [axisReflectSite, unshiftSite, Function.update_self]
    have hzero : (2 : ZMod (L α)) * x α = 0 := by
      rcases hx with h₀ | h₁
      · rw [(ZMod.val_eq_zero _).mp h₀, mul_zero]
      · have he : x α = (M : ZMod (L α)) := by rw [← ZMod.natCast_zmod_val (x α), h₁]
        rw [he, ← Nat.cast_ofNat, ← Nat.cast_mul, ← hL, ZMod.natCast_self]
    have hn : -(x α) = x α := neg_eq_iff_add_eq_zero.mpr (by simpa [two_mul] using hzero)
    calc
      _ = -(x α) := by ring
      _ = _ := hn
  · simp [axisReflectSite, unshiftSite, h]

/-- The curvature on every crossing plaquette of a fold vanishes
identically, not merely after integration. -/
theorem reflectionFold_crossing_curvature (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (b : Bool) (h : NoncompactGaugeConfig L) (x : Site4D L) (μ ν : Fin 4)
    (hp : AxisCrossingPlaquette α M x μ ν) :
    fieldStrength (reflectionFold α M b h) μ ν x = 0 := by
  have he := fieldStrength_axisReflectReal α (reflectionFold α M b h) μ ν x
  rw [reflectionFold_invariant α M hL hM, reflectedPlaquetteSign,
    ite_eq_left hp.1, ite_eq_left hp.1, axisCrossingPlaquette_reflect_base α M hL hM x μ ν hp,
    neg_one_mul] at he
  linarith

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
