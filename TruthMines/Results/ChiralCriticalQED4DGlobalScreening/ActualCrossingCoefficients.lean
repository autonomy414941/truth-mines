/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HalfCoulombLinkDependence
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.WilsonHolonomyProjection
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CrossingMinorFactorization
import Mathlib.Tactic.Ring

/-!
# Actual crossing coefficients are phases of independent transverse fields

At the first cut the chosen positive-index crossing coefficient uses
the conjugate of the axial link at time zero; at the opposite cut it
uses minus the link at time M. On the actual common-scalar-zero
Coulomb chart, and a crossing-free external field, these phases are
linear real crossing-field observables. The Wilson spin masks retain
exactly the corresponding chiral positions.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
/-- Genuine backward axial shift in the existing slice chart. -/
theorem sliceSite_unshift_axis (α : Fin 4) (t : ZMod (L α)) (u : TransverseSite L α) :
    unshiftSite ((axisSliceEquiv α).symm (t,u)) α =
      (axisSliceEquiv α).symm (t-1,u) := by
  ext ν
  by_cases h : ν=α
  · subst ν; simp [unshiftSite,axisSliceEquiv_axis]
  · let j : TransverseDirection α := ⟨ν,h⟩
    change unshiftSite ((axisSliceEquiv α).symm (t,u)) α j.val =
      (axisSliceEquiv α).symm (t-1,u) j.val
    simp [unshiftSite,j.property,axisSliceEquiv_transverse]

/-- The full field with the actual common holonomy scalar removed. -/
def zeroScalarHalfLinks (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfProduct L α M) : NoncompactGaugeConfig L :=
  fullHalfCoulombLinks α M hL hM (d.1,(d.2.1,0))

theorem zeroScalarHalfLinks_crossing (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfProduct L α M) (b : Bool) (u : TransverseSite L α) :
    zeroScalarHalfLinks α M hL hM d
      ((axisSliceEquiv α).symm ((if b then (M : ZMod (L α)) else 0),u),α) =
      (d.2.1 b).val u := by
  rw [zeroScalarHalfLinks,fullHalfCoulombLinks,sliceLinkField_axial,halvesToSliceData_axial_cross]
  simp [halvesToSliceData]

/-- The actual supported staggered crossing rows. -/
def staggeredCrossEnabled (α : Fin 4) (M : ℕ) (x : PosAxisSite (L := L) α M) : Bool :=
  decide ((x.val α).val=1 ∨ (x.val α).val=M)

/-- Linear phase for each genuine positive-half crossing index.
The same phase is used for the corresponding selected left and
right crossing subsets. -/
def staggeredCrossLinear (α : Fin 4) (M : ℕ) (e₀ : ℝ)
    (x : PosAxisSite (L := L) α M) :
    (Bool → TransverseZeroMean L α) →ₗ[ℝ] ℝ where
  toFun a := if (x.val α).val=1 then -e₀*(a false).val (axisSliceEquiv α x.val).2
    else e₀*(a true).val (axisSliceEquiv α x.val).2
  map_add' a b := by
    by_cases h : (x.val α).val=1 <;> simp [h,Pi.add_apply,Submodule.coe_add] <;> ring
  map_smul' r a := by
    by_cases h : (x.val α).val=1 <;> simp [h,Pi.smul_apply,smul_eq_mul] <;> ring

theorem staggeredCrossCoefficient_actual_phase (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (e₀ : ℝ) (d : CoulombHalfProduct L α M) (h : NoncompactGaugeConfig L)
    (hh : ∀ p, AxisCrossingLink α M p → h p=0) (x : PosAxisSite (L := L) α M) :
    staggeredCrossCoefficient α M (periodicLinks e₀ (zeroScalarHalfLinks α M hL hM d+h)) x =
      phasedCutCoefficient (1/2) (staggeredFirstCut α M) (staggeredCrossEnabled α M)
        (fun y ↦ staggeredCrossLinear α M e₀ y d.2.1) x := by
  let u := (axisSliceEquiv α x.val).2
  have hx : x.val=(axisSliceEquiv α).symm (x.val α,u) := by
    change x.val=(axisSliceEquiv α).symm (axisSliceEquiv α x.val)
    exact ((axisSliceEquiv α).symm_apply_apply x.val).symm
  by_cases hfirst : (x.val α).val=1
  · have ht : x.val α=1 := by
      have he := ZMod.natCast_zmod_val (x.val α)
      rw [hfirst] at he
      simpa using he.symm
    have hbase : unshiftSite x.val α=(axisSliceEquiv α).symm (0,u) := by
      conv_lhs => rw [hx,ht,sliceSite_unshift_axis,sub_self]
    have hc : AxisCrossingLink α M (unshiftSite x.val α,α) := by
      rw [hbase]
      simp [AxisCrossingLink,axisSliceEquiv_axis]
    have hB : zeroScalarHalfLinks α M hL hM d (unshiftSite x.val α,α)=(d.2.1 false).val u := by
      rw [hbase]
      exact zeroScalarHalfLinks_crossing α M hL hM d false u
    rw [staggeredCrossCoefficient,ite_eq_left hfirst]
    unfold phasedCutCoefficient signedCrossingCoefficient staggeredFirstCut staggeredCrossEnabled
    simp only [hfirst,decide_true,true_or,ite_true]
    change ((1/2 : ℝ) : ℂ) * star (Complex.exp
      (((e₀*((zeroScalarHalfLinks α M hL hM d+h) (unshiftSite x.val α,α)) : ℝ) : ℂ)*Complex.I)) = _
    rw [Pi.add_apply,hB,hh _ hc,add_zero]
    change ((1/2 : ℝ) : ℂ)*star (crossingCharacter (e₀*(d.2.1 false).val u)) = _
    rw [crossingCharacter_star]
    congr 1
    unfold staggeredCrossLinear
    simp [hfirst,u,neg_mul]
  · by_cases hlast : (x.val α).val=M
    · have ht : x.val α=(M : ZMod (L α)) := by
        have he := ZMod.natCast_zmod_val (x.val α)
        rw [hlast] at he
        exact he.symm
      have hc : AxisCrossingLink α M (x.val,α) := by simp [AxisCrossingLink,hlast]
      have hB : zeroScalarHalfLinks α M hL hM d (x.val,α)=(d.2.1 true).val u := by
        conv_lhs => rw [hx,ht]
        exact zeroScalarHalfLinks_crossing α M hL hM d true u
      rw [staggeredCrossCoefficient,ite_eq_right hfirst,ite_eq_left hlast]
      unfold phasedCutCoefficient signedCrossingCoefficient staggeredFirstCut staggeredCrossEnabled
      simp only [hlast]
      have hne : M ≠ 1 := by omega
      change -((1/2 : ℝ) : ℂ)*Complex.exp
        (((e₀*((zeroScalarHalfLinks α M hL hM d+h) (x.val,α)) : ℝ) : ℂ)*Complex.I) = _
      rw [Pi.add_apply,hB,hh _ hc,add_zero]
      simp [hne,staggeredCrossLinear,hfirst,crossingCharacter,u]
    · simp [staggeredCrossCoefficient,phasedCutCoefficient,signedCrossingCoefficient,
        staggeredCrossEnabled,hfirst,hlast]

/-- Wilson upper mask keeps the exact chiral subset of the same
geometric crossing phase, with its original coefficient 2κ. -/
theorem wilsonCrossC_actual_phase (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (κ e₀ : ℝ) (d : CoulombHalfProduct L α M) (h : NoncompactGaugeConfig L)
    (hh : ∀ p, AxisCrossingLink α M p → h p=0) (p : HalfSpin L α M) :
    wilsonCrossC α M κ (periodicLinks e₀ (zeroScalarHalfLinks α M hL hM d+h)) p =
      phasedCutCoefficient (2*κ) (wilsonFirstCut α M) (wilsonLeftEnabled α M)
        (fun y ↦ staggeredCrossLinear α M e₀ y.1 d.2.1) p := by
  rw [wilsonCrossC_mask α M hM,staggeredCrossCoefficient_actual_phase α M hL hM e₀ d h hh]
  unfold phasedCutCoefficient signedCrossingCoefficient wilsonLeftEnabled
    staggeredCrossEnabled staggeredFirstCut wilsonFirstCut
  by_cases hfirst : (p.1.1 α).val=1 <;> by_cases hlast : (p.1.1 α).val=M <;>
    by_cases h2 : 2≤p.2.val <;> by_cases hs : p.2.val<2
  all_goals try omega
  all_goals simp [hfirst,hlast,h2,hs,staggeredFirstCut,show M≠1 by omega,show 1≠M by omega]
  all_goals ring

theorem wilsonCrossD_actual_phase (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (κ e₀ : ℝ) (d : CoulombHalfProduct L α M) (h : NoncompactGaugeConfig L)
    (hh : ∀ p, AxisCrossingLink α M p → h p=0) (p : HalfSpin L α M) :
    wilsonCrossD α M κ (periodicLinks e₀ (zeroScalarHalfLinks α M hL hM d+h)) p =
      phasedCutCoefficient (2*κ) (wilsonFirstCut α M) (wilsonRightEnabled α M)
        (fun y ↦ staggeredCrossLinear α M e₀ y.1 d.2.1) p := by
  rw [wilsonCrossD_mask α M hM,staggeredCrossCoefficient_actual_phase α M hL hM e₀ d h hh]
  unfold phasedCutCoefficient signedCrossingCoefficient wilsonRightEnabled
    staggeredCrossEnabled staggeredFirstCut wilsonFirstCut
  by_cases hfirst : (p.1.1 α).val=1 <;> by_cases hlast : (p.1.1 α).val=M <;>
    by_cases h2 : 2≤p.2.val <;> by_cases hs : p.2.val<2
  all_goals try omega
  all_goals simp [hfirst,hlast,h2,hs,staggeredFirstCut,show M≠1 by omega,show 1≠M by omega]
  all_goals ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
