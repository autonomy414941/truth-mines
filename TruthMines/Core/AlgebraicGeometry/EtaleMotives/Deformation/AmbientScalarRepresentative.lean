/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ClosureSpecialization

/-! # Integral representatives of the time-section operation on the geometric normal cone -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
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
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
