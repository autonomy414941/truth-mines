module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.EnvelopeRingSheafification
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! # Affine section envelopes sheafify to the genuine geometric ring

Both factors in the tensor product are actual structure-ring sections.
Comparing span colimits before and after restriction gives an isomorphism
onto the ordinary presheaf coproduct restricted to the affine basis. The
second map, to the geometric sheaf, is in general only locally bijective.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.Functor
open scoped TensorProduct AlgebraicGeometry

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X S : Scheme.{u}} (f : X ⟶ S)

abbrev basisOpposite (X : Scheme.{u}) := (Scheme.AffineZariskiSite.toOpensFunctor X).op

/-- The two endpoint embeddings are the canonical ring maps into the two
factors of the actual algebraic tensor product on every affine chart. -/
def siteEnvelopeLeft : siteRings X ⟶ siteTensorEnvelope f where
  app U := (forget₂ _ CommRingCat).map
    (CommAlgCat.binaryCofan (barChartAlgebra f U.unop) (barChartAlgebra f U.unop)).inl
  naturality U V e := by
    ext x
    let g := barChartHom f e.unop
    letI := siteGroundAlgebra f U.unop
    letI := siteGroundAlgebra f V.unop
    change g.hom x ⊗ₜ[baseGlobalSections S] (1 : affineSectionRing V.unop) =
      Algebra.TensorProduct.map g.hom g.hom (x ⊗ₜ[baseGlobalSections S] (1 : affineSectionRing U.unop))
    simp

def siteEnvelopeRight : siteRings X ⟶ siteTensorEnvelope f where
  app U := (forget₂ _ CommRingCat).map
    (CommAlgCat.binaryCofan (barChartAlgebra f U.unop) (barChartAlgebra f U.unop)).inr
  naturality U V e := by
    ext x
    let g := barChartHom f e.unop
    letI := siteGroundAlgebra f U.unop
    letI := siteGroundAlgebra f V.unop
    change (1 : affineSectionRing V.unop) ⊗ₜ[baseGlobalSections S] g.hom x =
      Algebra.TensorProduct.map g.hom g.hom ((1 : affineSectionRing U.unop) ⊗ₜ[baseGlobalSections S] x)
    simp

theorem siteEnvelopeNativePushout :
    IsPushout (whiskerLeft (basisOpposite X) (ordinaryGroundPresheaf f))
      (whiskerLeft (basisOpposite X) (ordinaryGroundPresheaf f))
      (siteEnvelopeLeft f) (siteEnvelopeRight f) := by
  apply IsPushout.of_forall_isPushout_app
  intro U
  change IsPushout ((ordinaryGroundPresheaf f).app (op U.unop.toOpens))
    ((ordinaryGroundPresheaf f).app (op U.unop.toOpens)) _ _
  rw [ordinaryGroundPresheaf_app]
  letI := siteGroundAlgebra f U.unop
  exact CommRingCat.isPushout_tensorProduct (baseGlobalSections S) (affineSectionRing U.unop) (affineSectionRing U.unop)

abbrev restrictRingDiagram (X : Scheme.{u}) :=
  (whiskeringLeft _ _ CommRingCat.{u}).obj (basisOpposite X)

theorem siteEnvelopeRestrictedPushout :
    IsPushout (whiskerLeft (basisOpposite X) (ordinaryGroundPresheaf f))
      (whiskerLeft (basisOpposite X) (ordinaryGroundPresheaf f))
      ((restrictRingDiagram X).map (pushout.inl (ordinaryGroundPresheaf f) (ordinaryGroundPresheaf f)))
      ((restrictRingDiagram X).map (pushout.inr (ordinaryGroundPresheaf f) (ordinaryGroundPresheaf f))) :=
  (IsPushout.of_hasPushout (ordinaryGroundPresheaf f) (ordinaryGroundPresheaf f)).map
    (restrictRingDiagram X)

/-- No sheaf condition is used in this comparison of genuine section
rings: it is already a pointwise isomorphism of ring presheaves. -/
def siteEnvelopePresheafIso :
    siteTensorEnvelope f ≅ basisOpposite X ⋙ ordinaryEnvelopePresheaf f :=
  (siteEnvelopeNativePushout f).isoIsPushout _ _ (siteEnvelopeRestrictedPushout f)

/-- The map from the presheaf of native section tensor rings to the
geometric tensor envelope on the ordinary scheme. -/
def siteEnvelopeUnit : siteTensorEnvelope f ⟶ basisOpposite X ⋙ (diagonalEnvelopeSheaf f).obj :=
  (siteEnvelopePresheafIso f).hom ≫ whiskerLeft (basisOpposite X) (ordinaryEnvelopeUnit f)

theorem siteEnvelopeUnit_local :
    (Scheme.AffineZariskiSite.grothendieckTopology X).W (siteEnvelopeUnit f) := by
  let K := Scheme.AffineZariskiSite.grothendieckTopology X
  let J := Opens.grothendieckTopology X
  let G := Scheme.AffineZariskiSite.toOpensFunctor X
  have h := ordinaryEnvelopeUnit_local f
  have := h.isLocallyInjective
  have := h.isLocallySurjective
  exact K.W.comp_mem _ _ (K.W.of_isIso _) ((K.W_iff_isLocallyBijective _).2
    ⟨Presheaf.isLocallyInjective_whisker K J G _, Presheaf.isLocallySurjective_whisker K J G _⟩)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
