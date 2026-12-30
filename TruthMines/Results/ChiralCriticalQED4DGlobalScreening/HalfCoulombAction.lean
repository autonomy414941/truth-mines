/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HalfCoulombProduct
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombSliceAction
import Mathlib.Tactic.Ring

/-!
# Exact reflected-half Maxwell energy

The original Maxwell action is exactly the sum of two copies of
one half action, two independent crossing-gradient energies,
and the two Gaussian differences of the corresponding transverse
boundary fields. The common holonomy scalar drops out.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Positive label of the initial boundary slice. -/
def firstHalfTime (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M) :
    PosSliceTime (L α) M :=
  ⟨1,by have h : (1 : ZMod (L α)).val = 1 := ZMod.val_natCast_of_lt (by omega)
        rw [h]
        omega⟩

/-- Positive label of the opposite boundary slice. -/
def lastHalfTime (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M) :
    PosSliceTime (L α) M :=
  ⟨(M : ZMod (L α)),by rw [ZMod.val_natCast_of_lt (by omega : M < L α)]; omega⟩

def internalEdgeStart (α : Fin 4) (M : ℕ) (t : PosInternalTime (L α) M) :
    PosSliceTime (L α) M :=
  ⟨t.val,⟨t.property.1,t.property.2.le⟩⟩

def internalEdgeEnd (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (t : PosInternalTime (L α) M) : PosSliceTime (L α) M :=
  ⟨t.val+1,by
    have h := t.property
    let _ : Fact (1 < L α) := ⟨by omega⟩
    rw [ZMod.val_add,ZMod.val_one,Nat.mod_eq_of_lt (by omega)]
    omega⟩

/-- The two boundary labels on either reflected half. -/
def halfBoundaryTime (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M) (b : Bool) :
    PosSliceTime (L α) M :=
  if b then lastHalfTime α M hL hM else firstHalfTime α M hL hM

/-- The actual strict-half magnetic, temporal internal, and axial
gradient energies. -/
def strictHalfMaxwellAction (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (d : CoulombHalfData L α M) : ℝ :=
  (∑ t, transverseMagneticEnergy α (d.1 t).val) +
    ∑ t, (transverseDifferenceEnergy α (d.1 (internalEdgeStart α M t)).val
      (d.1 (internalEdgeEnd α M hL hM t)).val + axialGradientEnergy α (d.2 t).val)

/-- The Gaussian boundary differences of corresponding half
configurations, on the two genuine crossing slices. -/
def boundaryDifferenceEnergy (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (d e : CoulombHalfData L α M) : ℝ :=
  ∑ b : Bool, transverseDifferenceEnergy α (d.1 (halfBoundaryTime α M hL hM b)).val
    (e.1 (halfBoundaryTime α M hL hM b)).val

theorem transverseDifferenceEnergy_comm (α : Fin 4) (B C : SpatialSliceField L α) :
    transverseDifferenceEnergy α B C = transverseDifferenceEnergy α C B := by
  unfold transverseDifferenceEnergy
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

theorem axialGradientEnergy_neg (α : Fin 4) (a : TransverseSite L α → ℝ) :
    axialGradientEnergy α (-a) = axialGradientEnergy α a := by
  unfold axialGradientEnergy
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  unfold transverseGradient
  simp only [Pi.neg_apply]
  ring

theorem halvesToSliceData_spatial_pos (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (d : CoulombHalfProduct L α M) (t : PosSliceTime (L α) M) :
    (halvesToSliceData α M hL hM d).1 t.val = d.1.1.1 t := by
  rw [← halfSliceTimeEquiv_inl α M hL hM t]
  simp [halvesToSliceData]

theorem halvesToSliceData_spatial_neg (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (d : CoulombHalfProduct L α M) (t : PosSliceTime (L α) M) :
    (halvesToSliceData α M hL hM d).1 (1-t.val) = d.1.2.1 t := by
  rw [← halfSliceTimeEquiv_inr α M hL hM t]
  simp [halvesToSliceData]

theorem halvesToSliceData_axial_pos (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (d : CoulombHalfProduct L α M) (t : PosInternalTime (L α) M) :
    (halvesToSliceData α M hL hM d).2.1 t.val = d.1.1.2 t := by
  have h : axialSliceTimeEquiv α M hL hM (Sum.inl (Sum.inl t)) = t.val := rfl
  rw [← h]
  simp [halvesToSliceData]

theorem halvesToSliceData_axial_neg (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (d : CoulombHalfProduct L α M) (t : PosInternalTime (L α) M) :
    (halvesToSliceData α M hL hM d).2.1 (-t.val) = -d.1.2.2 t := by
  have h : axialSliceTimeEquiv α M hL hM (Sum.inl (Sum.inr t)) = -t.val := rfl
  rw [← h]
  simp [halvesToSliceData]

theorem halvesToSliceData_axial_cross (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (d : CoulombHalfProduct L α M) (b : Bool) :
    (halvesToSliceData α M hL hM d).2.1 (if b then (M : ZMod (L α)) else 0) = d.2.1 b := by
  have h : axialSliceTimeEquiv α M hL hM (Sum.inr b) = (if b then (M : ZMod (L α)) else 0) := rfl
  rw [← h]
  simp [halvesToSliceData]

private theorem halfSpatialDifference_pos (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (d : CoulombHalfProduct L α M) (t : PosInternalTime (L α) M) :
    transverseDifferenceEnergy α
      ((halvesToSliceData α M hL hM d).1 t.val).val
      ((halvesToSliceData α M hL hM d).1 (t.val+1)).val =
    transverseDifferenceEnergy α (d.1.1.1 (internalEdgeStart α M t)).val
      (d.1.1.1 (internalEdgeEnd α M hL hM t)).val := by
  change transverseDifferenceEnergy α
      ((halvesToSliceData α M hL hM d).1 (internalEdgeStart α M t).val).val
      ((halvesToSliceData α M hL hM d).1 (internalEdgeEnd α M hL hM t).val).val = _
  rw [halvesToSliceData_spatial_pos,halvesToSliceData_spatial_pos]

private theorem halfSpatialDifference_neg (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (d : CoulombHalfProduct L α M) (t : PosInternalTime (L α) M) :
    transverseDifferenceEnergy α
      ((halvesToSliceData α M hL hM d).1 (-t.val)).val
      ((halvesToSliceData α M hL hM d).1 (-t.val+1)).val =
    transverseDifferenceEnergy α (d.1.2.1 (internalEdgeStart α M t)).val
      (d.1.2.1 (internalEdgeEnd α M hL hM t)).val := by
  have h₁ : -t.val = 1-(internalEdgeEnd α M hL hM t).val := by
    change -t.val = 1-(t.val+1)
    ring
  have h₂ : -t.val+1 = 1-(internalEdgeStart α M t).val := by
    change -t.val+1 = 1-t.val
    ring
  rw [h₂,h₁,halvesToSliceData_spatial_neg,halvesToSliceData_spatial_neg,
    transverseDifferenceEnergy_comm]

private theorem halfSpatialDifference_cross (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (d : CoulombHalfProduct L α M) (b : Bool) :
    transverseDifferenceEnergy α
      ((halvesToSliceData α M hL hM d).1 (if b then (M : ZMod (L α)) else 0)).val
      ((halvesToSliceData α M hL hM d).1 ((if b then (M : ZMod (L α)) else 0)+1)).val =
    transverseDifferenceEnergy α (d.1.1.1 (halfBoundaryTime α M hL hM b)).val
      (d.1.2.1 (halfBoundaryTime α M hL hM b)).val := by
  cases b
  · have h₁ : (0 : ZMod (L α)) = 1-(firstHalfTime α M hL hM).val := by
      change 0 = 1-1; simp
    have h₂ : (0 : ZMod (L α))+1 = (firstHalfTime α M hL hM).val := by
      change 0+1 = 1; simp
    simp only [Bool.false_eq_true, ite_false,halfBoundaryTime]
    rw [h₂,h₁,halvesToSliceData_spatial_pos,halvesToSliceData_spatial_neg,
      transverseDifferenceEnergy_comm]
  · have h₁ : (M : ZMod (L α)) = (lastHalfTime α M hL hM).val := rfl
    have hz : (2 : ZMod (L α))*(M : ZMod (L α)) = 0 := by
      rw [← Nat.cast_ofNat,← Nat.cast_mul,← hL,ZMod.natCast_self]
    have hn : -(M : ZMod (L α)) = M := neg_eq_iff_add_eq_zero.mpr (by simpa [two_mul] using hz)
    have h₂ : (M : ZMod (L α))+1 = 1-(lastHalfTime α M hL hM).val := by
      change (M : ZMod (L α))+1 = 1-M
      rw [sub_eq_add_neg,hn,add_comm]
    simp only [ite_true,halfBoundaryTime]
    rw [h₂,h₁,halvesToSliceData_spatial_pos,halvesToSliceData_spatial_neg]

/-- Exact full Maxwell energy in the actual independent reflected
half product. -/
theorem halfCoulomb_maxwellAction (α : Fin 4) (M : ℕ) (hL : L α = 2*M) (hM : 2 ≤ M)
    (d : CoulombHalfProduct L α M) :
    maxwellAction (sliceLinkField α M (halvesToSliceData α M hL hM d)) =
      strictHalfMaxwellAction α M hL hM d.1.1 +
        strictHalfMaxwellAction α M hL hM d.1.2 +
        boundaryDifferenceEnergy α M hL hM d.1.1 d.1.2 +
        ∑ b : Bool, axialGradientEnergy α (d.2.1 b).val := by
  rw [sliceLinkField_maxwellAction]
  simp only [Finset.sum_add_distrib]
  let q := halvesToSliceData α M hL hM d
  have hmag : (∑ t, transverseMagneticEnergy α (q.1 t).val) =
      (∑ t : PosSliceTime (L α) M, transverseMagneticEnergy α (d.1.1.1 t).val) +
      (∑ t : PosSliceTime (L α) M, transverseMagneticEnergy α (d.1.2.1 t).val) := by
    rw [← Equiv.sum_comp (halfSliceTimeEquiv α M hL hM) (fun t ↦ transverseMagneticEnergy α (q.1 t).val),
      Fintype.sum_sum_type]
    simp [q,halfSliceTimeEquiv_inl,halfSliceTimeEquiv_inr,halvesToSliceData_spatial_pos,halvesToSliceData_spatial_neg]
  have hdiff : (∑ t, transverseDifferenceEnergy α (q.1 t).val (q.1 (t+1)).val) =
      (∑ t : PosInternalTime (L α) M, transverseDifferenceEnergy α
        (d.1.1.1 (internalEdgeStart α M t)).val (d.1.1.1 (internalEdgeEnd α M hL hM t)).val) +
      (∑ t : PosInternalTime (L α) M, transverseDifferenceEnergy α
        (d.1.2.1 (internalEdgeStart α M t)).val (d.1.2.1 (internalEdgeEnd α M hL hM t)).val) +
      boundaryDifferenceEnergy α M hL hM d.1.1 d.1.2 := by
    rw [← Equiv.sum_comp (axialSliceTimeEquiv α M hL hM)
      (fun t ↦ transverseDifferenceEnergy α (q.1 t).val (q.1 (t+1)).val),
      Fintype.sum_sum_type,Fintype.sum_sum_type]
    change _ = _
    simp only [q,axialSliceTimeEquiv,Equiv.ofBijective_apply,axialSliceTimeMap,Sum.elim_inl,Sum.elim_inr,
      halfSpatialDifference_pos,halfSpatialDifference_neg,halfSpatialDifference_cross,boundaryDifferenceEnergy]
  have hgrad : (∑ t, axialGradientEnergy α (q.2.1 t).val) =
      (∑ t : PosInternalTime (L α) M, axialGradientEnergy α (d.1.1.2 t).val) +
      (∑ t : PosInternalTime (L α) M, axialGradientEnergy α (d.1.2.2 t).val) +
      ∑ b : Bool, axialGradientEnergy α (d.2.1 b).val := by
    rw [← Equiv.sum_comp (axialSliceTimeEquiv α M hL hM) (fun t ↦ axialGradientEnergy α (q.2.1 t).val),
      Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [q,axialSliceTimeEquiv,Equiv.ofBijective_apply,axialSliceTimeMap,Sum.elim_inl,Sum.elim_inr,
      halvesToSliceData_axial_pos,halvesToSliceData_axial_neg,halvesToSliceData_axial_cross,
      Submodule.coe_neg,axialGradientEnergy_neg]
  change (∑ t, transverseMagneticEnergy α (q.1 t).val) +
    (∑ t, transverseDifferenceEnergy α (q.1 t).val (q.1 (t+1)).val) +
    (∑ t, axialGradientEnergy α (q.2.1 t).val) = _
  rw [hmag,hdiff,hgrad]
  simp only [strictHalfMaxwellAction,Finset.sum_add_distrib]
  ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
