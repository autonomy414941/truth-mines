/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ActualHalfAmplitude
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FinitePlaquetteLaw

/-!
# The frozen positive-half cylinder on the literal strict half support

The integer support bound in the public statement ensures that every
nonzero plaquette coordinate in the finite periodic lift uses only
strict positive links. Reflection of the infinite lattice lift is
exactly the reflected finite gauge configuration. Thus the actual
cylinder and its reflected copy evaluate on the independent half
coordinates respectively.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
theorem torusSiteOfZ4_reflect (α : Fin 4) (x : SiteZ4) :
    torusSiteOfZ4 L (linkReflectSiteZ4 α x) = axisReflectSite α (torusSiteOfZ4 L x) := by
  funext μ
  by_cases h : μ=α
  · subst μ
    simp [torusSiteOfZ4,linkReflectSiteZ4,axisReflectSite]
  · simp [torusSiteOfZ4,linkReflectSiteZ4,axisReflectSite,h]

omit [∀ μ, NeZero (L μ)] in
theorem torusSiteOfZ4_unshift (α : Fin 4) (x : SiteZ4) :
    torusSiteOfZ4 L (unshiftSiteZ4 x α) = unshiftSite (torusSiteOfZ4 L x) α := by
  funext μ
  by_cases h : μ=α
  · subst μ
    simp [torusSiteOfZ4,unshiftSiteZ4,unshiftSite]
  · simp [torusSiteOfZ4,unshiftSiteZ4,unshiftSite,h]

omit [∀ μ, NeZero (L μ)] in
theorem torusPlaquetteConfigZ4_reflection (α : Fin 4) (A : NoncompactGaugeConfig L) :
    reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 A) =
      torusPlaquetteConfigZ4 (axisReflectReal α A) := by
  funext x μ ν
  unfold reflectPlaquetteConfigZ4 torusPlaquetteConfigZ4 reflectedPlaquetteSiteZ4
  rw [fieldStrength_axisReflectReal]
  by_cases h : α=μ ∨ α=ν
  · simp [h,torusSiteOfZ4_unshift,torusSiteOfZ4_reflect]
  · simp [h,torusSiteOfZ4_reflect]

omit [∀ μ, NeZero (L μ)] in
private theorem axisPosLink_at_interior (α : Fin 4) (M : ℕ) (x : Site4D L)
    (hx1 : 1≤(x α).val) (hxM : (x α).val<M) (μ : Fin 4) :
    AxisPosLink α M (x,μ) := by
  change (if μ=α then 1≤(x α).val ∧ (x α).val<M else 1≤(x α).val ∧ (x α).val≤M)
  split_ifs
  · exact ⟨hx1,hxM⟩
  · exact ⟨hx1,hxM.le⟩

private theorem axisPosLink_shifted_interior (α : Fin 4) (M : ℕ)
    (hL : L α=2*M) (hM : 2≤M) (x : Site4D L)
    (hx1 : 1≤(x α).val) (hxM : (x α).val<M) (μ ν : Fin 4) (hne : μ≠ν) :
    AxisPosLink α M (shiftSite x μ,ν) := by
  by_cases h : μ=α
  · subst μ
    unfold AxisPosLink
    simp only [ite_eq_right (Ne.symm hne),shiftSite,Function.update_self]
    let : Fact (1<L α) := ⟨by omega⟩
    rw [ZMod.val_add,ZMod.val_one,Nat.mod_eq_of_lt (by omega)]
    omega
  · have he : (shiftSite x μ) α=x α := by simp [shiftSite,Ne.symm h]
    unfold AxisPosLink
    simp only [he]
    split_ifs <;> omega

theorem fieldStrength_congr_positive (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (A B : NoncompactGaugeConfig L) (hAB : ∀ p, AxisPosLink α M p → A p=B p)
    (x : Site4D L) (hx1 : 1≤(x α).val) (hxM : (x α).val<M) (μ ν : Fin 4) :
    fieldStrength A μ ν x=fieldStrength B μ ν x := by
  by_cases h : μ=ν
  · subst ν
    simp [fieldStrength]
  · unfold fieldStrength fwdDiff
    dsimp only
    rw [hAB _ (axisPosLink_shifted_interior α M hL hM x hx1 hxM μ ν h),
      hAB _ (axisPosLink_at_interior α M x hx1 hxM ν),
      hAB _ (axisPosLink_shifted_interior α M hL hM x hx1 hxM ν μ (Ne.symm h)),
      hAB _ (axisPosLink_at_interior α M x hx1 hxM μ)]

/-- Every actual cylinder specified in the frozen public claim
depends only on the strict positive half links of the lifted field. -/
theorem positiveHalfCylinder_congr (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4 → ℂ) (hΦ : IsPositiveHalfCylinderZ4 α supp Φ)
    (hupper : ∀ x∈supp, x α<(M:ℤ)) (A B : NoncompactGaugeConfig L)
    (hAB : ∀ p, AxisPosLink α M p → A p=B p) :
    Φ (torusPlaquetteConfigZ4 A)=Φ (torusPlaquetteConfigZ4 B) := by
  apply hΦ.2.2.2
  intro x hx μ ν
  have ht : ((torusSiteOfZ4 L x α).val : ℤ)=x α := by
    change ((x α : ZMod (L α)).val : ℤ)=x α
    rw [ZMod.val_intCast,Int.emod_eq_of_lt (by linarith [hΦ.1 x hx])]
    have h := hupper x hx
    omega
  have hx1 : 1≤(torusSiteOfZ4 L x α).val := by exact_mod_cast (ht.trans_ge (hΦ.1 x hx))
  have hxM : (torusSiteOfZ4 L x α).val<M := by
    exact_mod_cast (ht.trans_lt (hupper x hx))
  exact fieldStrength_congr_positive α M hL hM A B hAB _ hx1 hxM μ ν

def positiveHalfCylinderAmplitude (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (Φ : PlaquetteConfigZ4 → ℂ) (d : CoulombHalfData L α M) : ℂ :=
  Φ (torusPlaquetteConfigZ4 (positiveHalfExtension α M hL hM d))

theorem positiveHalfCylinderAmplitude_eq (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4 → ℂ) (hΦ : IsPositiveHalfCylinderZ4 α supp Φ)
    (hupper : ∀ x∈supp, x α<(M:ℤ)) (d : CoulombHalfProduct L α M) :
    Φ (torusPlaquetteConfigZ4 (fullHalfCoulombLinks α M hL hM d)) =
      positiveHalfCylinderAmplitude α M hL hM Φ d.1.1 :=
  positiveHalfCylinder_congr α M hL hM supp Φ hΦ hupper _ _
    (fullHalfCoulombLinks_pos α M hL hM d)

theorem reflectedHalfCylinderAmplitude_eq (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4 → ℂ) (hΦ : IsPositiveHalfCylinderZ4 α supp Φ)
    (hupper : ∀ x∈supp, x α<(M:ℤ)) (d : CoulombHalfProduct L α M) :
    Φ (reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 (fullHalfCoulombLinks α M hL hM d))) =
      positiveHalfCylinderAmplitude α M hL hM Φ d.1.2 := by
  rw [torusPlaquetteConfigZ4_reflection]
  exact positiveHalfCylinder_congr α M hL hM supp Φ hΦ hupper _ _
    (fullHalfCoulombLinks_reflected_pos α M hL hM d)

theorem positiveHalfCylinderAmplitude_continuous_bounded (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4 → ℂ) (hΦ : IsPositiveHalfCylinderZ4 α supp Φ) :
    Continuous (positiveHalfCylinderAmplitude (L := L) α M hL hM Φ) ∧
      ∃ C : ℝ, 0≤C ∧ ∀ a, ‖positiveHalfCylinderAmplitude α M hL hM Φ a‖≤C := by
  refine ⟨hΦ.2.1.comp (continuous_torusPlaquetteConfigZ4.comp
    (continuous_positiveHalfExtension α M hL hM)),?_⟩
  obtain ⟨C,hC⟩ := hΦ.2.2.1
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun _ ↦ hC _⟩

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
