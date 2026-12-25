/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.ScalarCutProper
public import TruthMines.Core.Geometry.EtaleMotives.ProperCycleRestriction
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.TimeCoordinateNaturality
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ProperConeMorphisms
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.AmbientScalarRepresentative

/-! # Proper covariance on the special fibre of deformation to the normal cone -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
open ChowPush
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
variable (f : Y ⟶ X) [IsProper f] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (I : X.IdealSheafData)
attribute [local instance] morphism_proper_of_proper coneMap_proper_of_proper
local notation "J" => I.comap f
local notation "M" => morphism f I
local notation "C" => coneMap f I
local notation "i" => globalConeInclusion I
local notation "j" => globalConeInclusion (J)
local notation "sX" => globalToOriginal I ≫ s
local notation "sY" => globalToOriginal (J) ≫ f ≫ s

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] [IsProper f] [LocallyOfFiniteType s] in
theorem morphism_base : (M) ≫ sX = sY := morphism_over_assoc f I s
omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] [IsProper f] [LocallyOfFiniteType s] in
theorem coneMap_base : (C) ≫ (i) ≫ sX = (j) ≫ sY := by rw [coneMap_inclusion_assoc,morphism_base]

private theorem overPush_regrade {T S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian S]
    (g : T ⟶ S) [IsProper g] (b : S ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    (a : T ⟶ Spec (.of k)) [LocallyOfFiniteType a] (e : g ≫ b = a) (v : AlgebraicCycle T ℤ) :
    overPush g b v = nativePushHom g (CycleDimensionFunction.ofField a).dim
      (CycleDimensionFunction.ofField b).dim v := by subst a; rfl

/-- Proper covariance of the cut by the actual deformation time, as an equality of
classes on the two geometric special fibres, before any push to the ambient spaces. -/
theorem specializeAmbientClass_proper (p : ℤ) :
    (properChowPushOver (C) ((i) ≫ sX) ((j) ≫ sY) (coneMap_base f s I) p).comp
      (specializeAmbientClass (f ≫ s) (J) p) =
    (specializeAmbientClass s I p).comp
      (properChowPushOver (M) (sX) (sY) (morphism_base f s I) (p+1)) := by
  apply ChowGroup.hom_ext
  intro a
  let b := gradedPush (M) (.ofField (sY)) (.ofField (sX)) (p+1) a
  obtain ⟨hu,ha⟩ := specializeAmbientClass_mk_cycle (f ≫ s) (J) p a
  obtain ⟨hv,hb⟩ := specializeAmbientClass_mk_cycle s I p b
  change properChowPushOver (C) ((i) ≫ sX) ((j) ≫ sY) (coneMap_base f s I) p (specializeAmbientClass (f ≫ s) (J) p (QuotientAddGroup.mk a)) =
    specializeAmbientClass s I p (QuotientAddGroup.mk b)
  rw [ha,hb]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  let ei := (⟨(i),(i).isClosedEmbedding.injective⟩ : globalNormalCone I ↪ globalDeformation I)
  let ej := (⟨(j),(j).isClosedEmbedding.injective⟩ : globalNormalCone (J) ↪ globalDeformation (J))
  change nativePushHom (C) _ _ (cycleRestrict ej (SingularTame.scalarCut (timeSection (J)) a.val)) =
    cycleRestrict ei (SingularTame.scalarCut (timeSection I) (nativePushHom (M) _ _ a.val))
  rw [←overPush_regrade (M) (sX) (sY) (morphism_base f s I),
    ←overPush_regrade (C) ((i) ≫ sX) ((j) ≫ sY) (coneMap_base f s I)]
  rw [←cycleRestrict_overPush_immersion (j) (C) (M) (i) (coneMapCartesian f I).flip,
    ←morphism_timeSection f I,SingularTame.scalarCut_proper]
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChangeAmbient
