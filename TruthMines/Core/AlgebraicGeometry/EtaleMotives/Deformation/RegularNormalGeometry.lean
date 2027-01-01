/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConormalBasis
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.CenterProduct
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ClosedConeBaseChange

/-! # The geometric normal cone on the true closed-centre charts -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)

abbrev affineNormalLinearSpace := Spec (CommRingCat.of (SymmetricAlgebra (R ⧸ I) I.Cotangent))

def affineConeEmbedding : coneChart I ⟶ affineNormalLinearSpace I :=
  Spec.map (CommRingCat.ofHom (normalSymmetricPresentation I).toRingHom)

instance : IsClosedImmersion (affineConeEmbedding I) :=
  IsClosedImmersion.spec_of_surjective _ (normalSymmetricPresentation_surjective I)

def affineNormalProjection : affineNormalLinearSpace I ⟶ Spec (CommRingCat.of (R ⧸ I)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) (SymmetricAlgebra (R ⧸ I) I.Cotangent)))

@[reassoc] theorem affineConeEmbedding_over :
    affineConeEmbedding I ≫ affineNormalProjection I = Spec.map (CommRingCat.ofHom (normalOverCenter I)) := by
  rw [affineConeEmbedding,affineNormalProjection,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext ((normalSymmetricPresentation I).commutes))

def affineRegularNormalIso (rs : List R) (h : RingTheory.Sequence.IsWeaklyRegular R rs) :
    coneChart (Ideal.ofList rs) ≅ affineNormalLinearSpace (Ideal.ofList rs) :=
  Scheme.Spec.mapIso (regularSequenceNormalBundleEquiv rs h).toRingEquiv.toCommRingCatIso.op

@[simp] theorem affineRegularNormalIso_hom (rs : List R) (h : RingTheory.Sequence.IsWeaklyRegular R rs) :
    (affineRegularNormalIso rs h).hom = affineConeEmbedding (Ideal.ofList rs) := rfl

/-- On a chart with regular coordinates the cone is an actual affine space of the correct
relative dimension, above the actual quotient ring, not merely an abstract space. -/
def NormalCoordinates.affineSpaceIso {I : Ideal R} {n : ℕ} (c : NormalCoordinates I n) :
    coneChart I ≅ Spec (CommRingCat.of (MvPolynomial (Fin n) (R ⧸ I))) :=
  Scheme.Spec.mapIso c.equiv.toCommRingCatIso.op

@[reassoc] theorem NormalCoordinates.affineSpaceIso_over {I : Ideal R} {n : ℕ} (c : NormalCoordinates I n) :
    c.affineSpaceIso.hom ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Fin n) (R := R ⧸ I))) =
      Spec.map (CommRingCat.ofHom (normalOverCenter I)) := by
  let F : CommRingCat.of (R ⧸ I) ⟶ CommRingCat.of (MvPolynomial (Fin n) (R ⧸ I)) :=
    CommRingCat.ofHom MvPolynomial.C
  let E : CommRingCat.of (MvPolynomial (Fin n) (R ⧸ I)) ⟶ CommRingCat.of (normalRing I) :=
    CommRingCat.ofHom c.equiv.toRingHom
  have eq : F ≫ E = CommRingCat.ofHom (normalOverCenter I) :=
    CommRingCat.hom_ext (RingHom.ext c.map_C)
  exact (Spec.map_comp F E).symm.trans (congrArg Spec.map eq)

variable {X : Scheme.{u}} (J : X.IdealSheafData)
local instance : Quiver.IsThin (gluing J).cover.I₀ := inferInstanceAs (Quiver.IsThin X.affineOpens)

/-- Restricting the global cone to the affine open of its scheme-theoretic centre is Cartesian. -/
theorem coneOverCenterChart (U : X.affineOpens) :
    IsPullback (Spec.map (CommRingCat.ofHom (normalOverCenter (J.ideal U))) :
      coneChart (J.ideal U) ⟶ Spec (J.subschemeCover.X U))
      ((coneGluing J).cover.f U) (J.subschemeCover.f U) (normalConeToCenter J) := by
  apply IsPullback.of_right (t := closedCenterCartesian J U)
  · rw [normalConeToCenter_ambient]
    have eq : Spec.map (CommRingCat.ofHom (normalOverCenter (J.ideal U))) ≫ J.glueDataObjι U =
        coneInclusion (J.ideal U) ≫ toOriginal (J.ideal U) ≫ U.2.isoSpec.inv := by
      rw [Scheme.IdealSheafData.glueDataObjι,← Category.assoc,← Spec.map_comp]
      rw [← Category.assoc (coneInclusion _)]
      apply congrArg (fun f ↦ f ≫ U.2.isoSpec.inv)
      change Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      exact CommRingCat.hom_ext (RingHom.ext fun r ↦ (specialize_constant (J.ideal U) r).symm)
    rw [eq]
    exact (coneChartCartesian J U).paste_horiz (chartIsPullback J U)
  · exact (chart_normalConeToCenter J U).symm

/-- Thus the actual pullback of the global normal cone to every regular centre chart is
the spectrum of the symmetric conormal algebra. The comparison is canonical and survives
changes of the generating sequence. -/
def regularCenterChartIso (U : X.affineOpens) (rs : List Γ(X,U.1))
    (hI : J.ideal U = Ideal.ofList rs) (h : RingTheory.Sequence.IsWeaklyRegular Γ(X,U.1) rs) :
    pullback (J.subschemeCover.f U) (normalConeToCenter J) ≅ affineNormalLinearSpace (J.ideal U) :=
  (coneOverCenterChart J U).isoPullback.symm ≪≫ (by
    rw [hI]
    exact affineRegularNormalIso rs h)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation