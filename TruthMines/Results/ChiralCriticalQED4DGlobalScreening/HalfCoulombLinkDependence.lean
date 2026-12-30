/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HalfCoulombAction
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ReflectionFoldGeometry
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredReflectionMatrix
import Mathlib.Tactic.Ring

/-!
# Literal half dependence for the actual reflected Coulomb link field

The positive strict links depend only on the positive independent
half coordinates. The reflected positive strict links depend only
on the negative half coordinates, with the axial sign already
included in the coordinate chart. Neither depends on the two
crossing fields or their common holonomy scalar.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Actual full field reconstructed on the four-dimensional torus. -/
def fullHalfCoulombLinks (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfProduct L α M) : NoncompactGaugeConfig L :=
  sliceLinkField α M (halvesToSliceData α M hL hM d)

/-- Extend only a positive half by zero in the other half and
crossing variables. The extension is for evaluating strict-half
observables, not a replacement of the original full measure. -/
def positiveHalfExtension (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfData L α M) : NoncompactGaugeConfig L :=
  fullHalfCoulombLinks α M hL hM ((d,0),0)

private theorem halfCoulombLinks_spatial_pos (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfProduct L α M) (t : PosSliceTime (L α) M)
    (u : TransverseSite L α) (μ : TransverseDirection α) :
    fullHalfCoulombLinks α M hL hM d ((axisSliceEquiv α).symm (t.val,u),μ.val) =
      (d.1.1.1 t).val (u,μ) := by
  have h := congrFun (spatialSlice_sliceLinkField α M (halvesToSliceData α M hL hM d) t.val) (u,μ)
  change fullHalfCoulombLinks α M hL hM d ((axisSliceEquiv α).symm (t.val,u),μ.val) =
    ((halvesToSliceData α M hL hM d).1 t.val).val (u,μ) at h
  rw [halvesToSliceData_spatial_pos] at h
  exact h

private theorem halfCoulombLinks_spatial_neg (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfProduct L α M) (t : PosSliceTime (L α) M)
    (u : TransverseSite L α) (μ : TransverseDirection α) :
    fullHalfCoulombLinks α M hL hM d ((axisSliceEquiv α).symm (1-t.val,u),μ.val) =
      (d.1.2.1 t).val (u,μ) := by
  have h := congrFun
    (spatialSlice_sliceLinkField α M (halvesToSliceData α M hL hM d) (1-t.val)) (u,μ)
  change fullHalfCoulombLinks α M hL hM d ((axisSliceEquiv α).symm (1-t.val,u),μ.val) =
    ((halvesToSliceData α M hL hM d).1 (1-t.val)).val (u,μ) at h
  rw [halvesToSliceData_spatial_neg] at h
  exact h

private theorem halfCoulombLinks_axial_pos (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfProduct L α M) (t : PosInternalTime (L α) M)
    (u : TransverseSite L α) :
    fullHalfCoulombLinks α M hL hM d ((axisSliceEquiv α).symm (t.val,u),α) =
      (d.1.1.2 t).val u := by
  rw [fullHalfCoulombLinks,sliceLinkField_axial,halvesToSliceData_axial_pos]
  have ht0 : t.val.val ≠ 0 := by have := t.property; omega
  have htM : t.val.val ≠ M := by have := t.property; omega
  simp [twoCutPulse,axisSliceEquiv_axis,ht0,htM]

private theorem halfCoulombLinks_axial_neg (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfProduct L α M) (t : PosInternalTime (L α) M)
    (u : TransverseSite L α) :
    fullHalfCoulombLinks α M hL hM d ((axisSliceEquiv α).symm (-t.val,u),α) =
      -(d.1.2.2 t).val u := by
  have ht0 : t.val.val ≠ 0 := by have := t.property; omega
  let _ : NeZero t.val := ⟨fun he ↦ ht0 ((ZMod.val_eq_zero _).mpr he)⟩
  have hn : (-t.val).val = L α-t.val.val := ZMod.val_neg_of_ne_zero t.val
  have hn0 : (-t.val).val ≠ 0 := by rw [hn]; have := t.property; omega
  have hnM : (-t.val).val ≠ M := by rw [hn]; have := t.property; omega
  rw [fullHalfCoulombLinks,sliceLinkField_axial,halvesToSliceData_axial_neg]
  simp [twoCutPulse,axisSliceEquiv_axis,hn0,hnM]

omit [∀ μ, NeZero (L μ)] in
private theorem reflectSite_slice (α : Fin 4) (t : ZMod (L α)) (u : TransverseSite L α) :
    axisReflectSite α ((axisSliceEquiv α).symm (t,u)) = (axisSliceEquiv α).symm (1-t,u) := by
  ext ν
  by_cases h : ν=α
  · subst ν; simp [axisReflectSite,axisSliceEquiv_axis]
  · let j : TransverseDirection α := ⟨ν,h⟩
    change axisReflectSite α ((axisSliceEquiv α).symm (t,u)) j.val =
      (axisSliceEquiv α).symm (1-t,u) j.val
    simp [axisReflectSite,j.property,axisSliceEquiv_transverse]

omit [∀ μ, NeZero (L μ)] in
private theorem reflectPartner_slice_axial (α : Fin 4) (t : ZMod (L α)) (u : TransverseSite L α) :
    axisReflectPartner α ((axisSliceEquiv α).symm (t,u),α) =
      ((axisSliceEquiv α).symm (-t,u),α) := by
  unfold axisReflectPartner
  simp only [ite_true,reflectSite_slice]
  apply Prod.ext
  · ext ν
    by_cases h : ν=α
    · subst ν
      simp only [unshiftSite,Function.update_self,axisSliceEquiv_axis]
      ring
    · let j : TransverseDirection α := ⟨ν,h⟩
      change unshiftSite ((axisSliceEquiv α).symm (1-t,u)) α j.val =
        (axisSliceEquiv α).symm (-t,u) j.val
      simp [unshiftSite,j.property,axisSliceEquiv_transverse]
  · rfl

/-- Exact dependence of all true strict links of the positive half. -/
theorem fullHalfCoulombLinks_pos (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfProduct L α M) (p : Link4D L) (hp : AxisPosLink α M p) :
    fullHalfCoulombLinks α M hL hM d p = positiveHalfExtension α M hL hM d.1.1 p := by
  rcases p with ⟨x,μ⟩
  obtain ⟨⟨t,u⟩,rfl⟩ := (axisSliceEquiv α).symm.surjective x
  by_cases hμ : μ=α
  · subst μ
    let ht : PosInternalTime (L α) M := ⟨t,by simpa [AxisPosLink,axisSliceEquiv_axis] using hp⟩
    change fullHalfCoulombLinks α M hL hM d ((axisSliceEquiv α).symm (ht.val,u),α) =
      fullHalfCoulombLinks α M hL hM ((d.1.1,0),0) ((axisSliceEquiv α).symm (ht.val,u),α)
    rw [halfCoulombLinks_axial_pos,halfCoulombLinks_axial_pos]
  · let ht : PosSliceTime (L α) M := ⟨t,by simpa [AxisPosLink,hμ,axisSliceEquiv_axis] using hp⟩
    let j : TransverseDirection α := ⟨μ,hμ⟩
    change fullHalfCoulombLinks α M hL hM d ((axisSliceEquiv α).symm (ht.val,u),j.val) =
      fullHalfCoulombLinks α M hL hM ((d.1.1,0),0) ((axisSliceEquiv α).symm (ht.val,u),j.val)
    rw [halfCoulombLinks_spatial_pos,halfCoulombLinks_spatial_pos]

/-- Exact dependence of a reflected strict link on the independent
negative half only. -/
theorem fullHalfCoulombLinks_reflected_pos (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfProduct L α M) (p : Link4D L) (hp : AxisPosLink α M p) :
    axisReflectReal α (fullHalfCoulombLinks α M hL hM d) p =
      positiveHalfExtension α M hL hM d.1.2 p := by
  rcases p with ⟨x,μ⟩
  obtain ⟨⟨t,u⟩,rfl⟩ := (axisSliceEquiv α).symm.surjective x
  by_cases hμ : μ=α
  · subst μ
    let ht : PosInternalTime (L α) M := ⟨t,by simpa [AxisPosLink,axisSliceEquiv_axis] using hp⟩
    change axisReflectReal α (fullHalfCoulombLinks α M hL hM d) ((axisSliceEquiv α).symm (ht.val,u),α) =
      fullHalfCoulombLinks α M hL hM ((d.1.2,0),0) ((axisSliceEquiv α).symm (ht.val,u),α)
    simp only [axisReflectReal,ite_true,reflectPartner_slice_axial]
    rw [halfCoulombLinks_axial_neg,halfCoulombLinks_axial_pos,neg_neg]
  · let ht : PosSliceTime (L α) M := ⟨t,by simpa [AxisPosLink,hμ,axisSliceEquiv_axis] using hp⟩
    let j : TransverseDirection α := ⟨μ,hμ⟩
    change axisReflectReal α (fullHalfCoulombLinks α M hL hM d) ((axisSliceEquiv α).symm (ht.val,u),j.val) =
      fullHalfCoulombLinks α M hL hM ((d.1.2,0),0) ((axisSliceEquiv α).symm (ht.val,u),j.val)
    simp only [axisReflectReal,axisReflectPartner,j.property,ite_false,reflectSite_slice]
    rw [halfCoulombLinks_spatial_neg,halfCoulombLinks_spatial_pos]

omit [∀ μ, NeZero (L μ)] in
theorem axisReflectReal_add (α : Fin 4) (A B : NoncompactGaugeConfig L) :
    axisReflectReal α (A+B) = axisReflectReal α A + axisReflectReal α B := by
  funext p
  by_cases h : p.2=α
  · simp [axisReflectReal,h]
    abel
  · simp [axisReflectReal,h]

omit [∀ μ, NeZero (L μ)] in
/-- The complex reflected links are exactly the exponentials of
the reflected real potential. -/
theorem axisReflectLinks_periodicLinks (α : Fin 4) (e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    axisReflectLinks α (periodicLinks e₀ A) = periodicLinks e₀ (axisReflectReal α A) := by
  funext p
  have hpair : ((axisReflectPartner α p).1,p.2) = axisReflectPartner α p := by
    apply Prod.ext
    · rfl
    · exact (axisReflectPartner_snd α p).symm
  have hp : (p.1,p.2)=p := by cases p; rfl
  by_cases h : p.2=α
  · unfold axisReflectLinks periodicLinks
    rw [ite_eq_left h]
    change (starRingEnd ℂ) (linkU1 e₀ A (axisReflectPartner α p).1
        (axisReflectPartner α p).2) = _
    unfold linkU1 axisReflectReal
    rw [axisReflectPartner_snd,ite_eq_left h,← Complex.exp_conj]
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_neg,hpair,hp]
    ring_nf
  · unfold axisReflectLinks periodicLinks linkU1 axisReflectReal
    rw [ite_eq_right h,axisReflectPartner_snd,ite_eq_right h]
    simp only [hpair,hp]

theorem periodicLinks_fullHalfCoulomb_pos (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (e₀ : ℝ) (d : CoulombHalfProduct L α M) (h : NoncompactGaugeConfig L)
    (p : Link4D L) (hp : AxisPosLink α M p) :
    periodicLinks e₀ (fullHalfCoulombLinks α M hL hM d+h) p =
      periodicLinks e₀ (positiveHalfExtension α M hL hM d.1.1+h) p := by
  unfold periodicLinks linkU1
  simp only [Pi.add_apply]
  rw [fullHalfCoulombLinks_pos α M hL hM d p hp]

theorem periodicLinks_fullHalfCoulomb_reflected_pos (α : Fin 4) (M : ℕ)
    (hL : L α=2*M) (hM : 2≤M) (e₀ : ℝ) (d : CoulombHalfProduct L α M)
    (h : NoncompactGaugeConfig L) (p : Link4D L) (hp : AxisPosLink α M p) :
    axisReflectLinks α (periodicLinks e₀ (fullHalfCoulombLinks α M hL hM d+h)) p =
      periodicLinks e₀ (positiveHalfExtension α M hL hM d.1.2+axisReflectReal α h) p := by
  rw [axisReflectLinks_periodicLinks,axisReflectReal_add]
  unfold periodicLinks linkU1
  simp only [Pi.add_apply]
  rw [fullHalfCoulombLinks_reflected_pos α M hL hM d p hp]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
