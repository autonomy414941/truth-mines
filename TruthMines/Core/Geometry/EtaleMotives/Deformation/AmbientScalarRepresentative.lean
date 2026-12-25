/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ClosureSpecialization

/-! # Integral representatives of the time-section operation on the geometric normal cone -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
variable (base : X ⟶ Spec (.of k)) [LocallyOfFiniteType base] (I : X.IdealSheafData)
local notation "T" => globalDeformation I
local notation "C" => globalNormalCone I
local notation "j" => globalConeInclusion I
local notation "t" => timeSection I
local notation "hO" => scalarLineRankOne (X := T)
local notation "v" => scalarLineSection (t)
local notation "D" => sectionZeroScheme (hO) (v)
local notation "i" => sectionZeroImmersion (hO) (v)
local notation "e" => coneTimeZeroIso I
local notation "sT" => globalToOriginal I ≫ base
local notation "δ" => CycleDimensionFunction.ofField (sT)

theorem timeCycleCap_mk_cycle (Δ : CycleDimensionFunction T) (n : ℤ) (d : degreeCycles Δ (n+1)) :
    ∃ h : cycleRestrict ⟨(j),(j).isClosedEmbedding.injective⟩
      (SingularTame.scalarCut (t) d.val) ∈ degreeCycles (Δ.onClosed (j)) n,
    timeCycleCap I Δ n d = QuotientAddGroup.mk (⟨_,h⟩ : degreeCycles (Δ.onClosed (j)) n) := by
  let z := restrictGraded (Δ.onClosed (i)) Δ n ⟨(i),(i).isClosedEmbedding.injective⟩
    (fun _ ↦ rfl) (SingularTame.gradedScalarCut (t) Δ n d)
  let c := extendGraded (Δ.onClosed (i)) (Δ.onClosed (j)) n ⟨(e).inv,(e).inv.isClosedEmbedding.injective⟩
    (fun x ↦ congrArg (fun f : D ⟶ T ↦ (Δ).dim (f x)) (coneTimeZeroIso_inv_fac I)) z
  have he : c.val = cycleRestrict ⟨(j),(j).isClosedEmbedding.injective⟩
      (SingularTame.scalarCut (t) d.val) := by
    ext x
    obtain ⟨w,rfl⟩ := (e).inv.surjective x
    change cycleExtend _ z.val ((e).inv w) = _
    rw [show cycleExtend _ _ ((e).inv w) = _ from cycleExtend_apply_image (X := D) (Y := C)
      ⟨(e).inv,(e).inv.isClosedEmbedding.injective⟩ z.val w]
    exact congrArg (fun b : D ⟶ T ↦ (SingularTame.scalarCut (t) d.val) (b w)) (coneTimeZeroIso_inv_fac I).symm
  have hc := c.prop
  rw [he] at hc
  refine ⟨hc,?_⟩
  change toConeChow I Δ n (zeroSupportCycleCap (hO) (v) Δ n d) = _
  rw [SingularTame.scalarSupportCap_representation]
  exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext he)

theorem specializeAmbientClass_mk_cycle (n : ℤ) (d : degreeCycles (δ) (n+1)) :
    ∃ h : cycleRestrict ⟨(j),(j).isClosedEmbedding.injective⟩
      (SingularTame.scalarCut (t) d.val) ∈ degreeCycles (.ofField ((j) ≫ sT)) n,
    specializeAmbientClass base I n (QuotientAddGroup.mk d) =
      QuotientAddGroup.mk (⟨_,h⟩ : degreeCycles (.ofField ((j) ≫ sT)) n) := by
  obtain ⟨h,hv⟩ := timeCycleCap_mk_cycle I (δ) n d
  let ee := ofField_onClosed (j) (sT)
  have h' := h
  rw [ee] at h'
  refine ⟨h',?_⟩
  change specializationChowRegrade ee n (timeCycleCap I (δ) n d) = _
  rw [hv,specializationChowRegrade_mk ee n _ h h']
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
