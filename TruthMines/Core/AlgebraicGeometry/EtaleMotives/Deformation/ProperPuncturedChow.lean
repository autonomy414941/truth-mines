/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperProductSquares
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperSpecialFiber
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperFlatChowSquare

/-! # Proper pushforward on punctured deformations
The same pushforward commutes both with restriction of a whole-family class and with
flat pullback from the original scheme. The comparison is made on integral cycles. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
open ChowPush
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
variable (f : Y ⟶ X) (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (I : X.IdealSheafData)
attribute [local instance] morphism_proper_of_proper coneMap_proper_of_proper
local notation "J" => I.comap f
local notation "M" => morphism f I
local notation "μG" => productMap f s I
local notation "G" => torusBase k
local notation "πX" => pullback.fst s (G)
local notation "πY" => pullback.fst (f ≫ s) (G)
local notation "jX" => productInclusion I s
local notation "jY" => productInclusion (J) (f ≫ s)
local notation "sX" => globalToOriginal I ≫ s
local notation "sY" => globalToOriginal (J) ≫ f ≫ s
local notation "ΔX" => CycleDimensionFunction.ofField (sX)
local notation "ΔY" => CycleDimensionFunction.ofField (sY)
local notation "εX" => CycleDimensionFunction.onOpen (ΔX) (jX)
local notation "εY" => CycleDimensionFunction.onOpen (ΔY) (jY)

def properPushPresentation {A B : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian B] (g : A ⟶ B) [IsProper g]
    (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b] {δ ε}
    (eδ : δ = CycleDimensionFunction.ofField (g ≫ b)) (eε : ε = CycleDimensionFunction.ofField b)
    (p : ℤ) : ChowGroup δ p →+ ChowGroup ε p := by subst δ; subst ε; exact properChowPush g b p

private theorem properPushPresentation_mk {A B : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian B] (g : A ⟶ B) [IsProper g]
    (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b] {δ ε} (eδ : δ = CycleDimensionFunction.ofField (g ≫ b))
    (eε : ε = CycleDimensionFunction.ofField b) (p : ℤ) (a : degreeCycles δ p) :
    properPushPresentation g b eδ eε p (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (gradedPush g δ ε p a) := by subst δ; subst ε; rfl

theorem productOpenGrading : (εX) = .ofField ((πX) ≫ s) :=
  (ofField_onOpen (jX) (sX)).trans (ofField_congr (productInclusion_toOriginal_assoc s I s))

instance productMap_lft [LocallyOfFiniteType f] : LocallyOfFiniteType (productMap f s I) :=
  MorphismProperty.of_isPullback (productMap_projectionCartesian f s I).flip (inferInstance : LocallyOfFiniteType f)

theorem productSourceGrading [LocallyOfFiniteType f] : (εY) = .ofField ((μG) ≫ (πX) ≫ s) :=
  (productOpenGrading (f ≫ s) (J)).trans (ofField_congr (productMap_fst_assoc f s I s).symm)

variable [IsProper f]

instance productMap_proper : IsProper (μG) :=
  MorphismProperty.of_isPullback (productMap_projectionCartesian f s I).flip (inferInstance : IsProper f)

def productProperPush (p : ℤ) : ChowGroup (εY) p →+ ChowGroup (εX) p :=
  properPushPresentation (μG) ((πX) ≫ s) (productSourceGrading f s I) (productOpenGrading s I) p

theorem productProperPush_mk (p : ℤ) (a : degreeCycles (εY) p) :
    productProperPush f s I p (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (gradedPush (μG) (εY) (εX) p a) :=
  properPushPresentation_mk (μG) ((πX) ≫ s) _ _ p a

theorem pullToPunctured_mk_fiberCycle (p : ℤ) (a : degreeCycles (.ofField s) p) :
    ∃ h : fiberPullCycle (πX) a.val ∈ degreeCycles (εX) (p+1),
    pullToPunctured s I p (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (⟨_,h⟩ : degreeCycles (εX) (p+1)) := by
  let t := (jX) ≫ sX
  have eq : (πX) ≫ s = t := (productInclusion_toOriginal_assoc s I s).symm
  let b := fiberPullGradedCompatible (πX) s t eq (productProjection_pureOne k s) p (p+1) rfl a
  let es := ofField_onOpen (jX) (sX)
  have hv : fiberPullCycle (πX) a.val ∈ degreeCycles (.ofField t) (p+1) := b.prop
  have hv' := es.symm ▸ hv
  refine ⟨hv',?_⟩
  change specializationChowRegrade es.symm _ (QuotientAddGroup.mk b) = _
  exact specializationChowRegrade_mk es.symm _ _ hv hv'

/-- The class of the flat punctured product is proper-covariant, before the special fibre is taken. -/
theorem productProperPush_pullToPunctured (p : ℤ) :
    (productProperPush f s I (p+1)).comp (pullToPunctured (f ≫ s) (J) p) =
      (pullToPunctured s I p).comp (properChowPush f s p) := by
  apply ChowGroup.hom_ext
  intro a
  let b := gradedPush f (.ofField (f ≫ s)) (.ofField s) p a
  change productProperPush f s I (p+1) (pullToPunctured (f ≫ s) (J) p (QuotientAddGroup.mk a)) =
    pullToPunctured s I p (QuotientAddGroup.mk b)
  obtain ⟨_,ha⟩ := pullToPunctured_mk_fiberCycle (f ≫ s) (J) p a
  obtain ⟨_,hb⟩ := pullToPunctured_mk_fiberCycle s I p b
  rw [ha,hb,productProperPush_mk]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change nativePushHom (μG) (εY).dim (εX).dim (fiberPullCycle (πY) a.val) =
    fiberPullCycle (πX) (nativePushHom f (.ofField (f ≫ s) : CycleDimensionFunction Y).dim (.ofField s : CycleDimensionFunction X).dim a.val)
  rw [productSourceGrading f s I,productOpenGrading s I]
  exact properFlat_cycle_square (productMap_projectionCartesian f s I) s a.val

private theorem overPush_base_eq {A B : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian A]
    [_root_.AlgebraicGeometry.IsNoetherian B] (g : A ⟶ B) [IsProper g]
    {b b' : B ⟶ Spec (.of k)} [LocallyOfFiniteType b] [LocallyOfFiniteType b'] (eq : b = b') :
    overPush g b = overPush g b' := by subst b'; rfl

/-- Proper pushforward of any whole-family lift restricts to the pushforward of its open restriction. -/
theorem productProperPush_openRestrict (p : ℤ) :
    (productProperPush f s I p).comp (openChowRestrict (jY) (ΔY) p) =
    (openChowRestrict (jX) (ΔX) p).comp
      (properChowPushOver (M) (sX) (sY) (morphism_over_assoc f I s) p) := by
  apply ChowGroup.hom_ext
  intro a
  change productProperPush f s I p (QuotientAddGroup.mk (openGradedRestrict (jY) (ΔY) p a)) = _
  rw [productProperPush_mk]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change nativePushHom (μG) (εY).dim (εX).dim (cycleRestrict _ a.val) =
    cycleRestrict _ (nativePushHom (M) (ΔY).dim (ΔX).dim a.val)
  generalize hval : (a.val : AlgebraicCycle _ ℤ) = x
  rw [productSourceGrading f s I,productOpenGrading s I,←ofField_congr (morphism_over_assoc f I s)]
  have h := cycleRestrict_overPush_immersion (jY) (μG) (M) (jX)
    (productMap_inclusionCartesian f s I).flip (sX) x
  rw [overPush_base_eq (μG) (productInclusion_toOriginal_assoc s I s)] at h
  exact h.symm
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
