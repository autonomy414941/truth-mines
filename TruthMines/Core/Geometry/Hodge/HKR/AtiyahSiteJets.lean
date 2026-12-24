module

public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahSiteTensors
public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahPrincipalPartsNaturality
public import TruthMines.Core.Geometry.Hodge.HKR.DiagramBarHochschild

/-! # The diagram of right-tensored first principal parts
Both endpoint actions and every restriction map are induced by the
actual diagonal ideal on the affine chart diagram.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct MonoidalCategory
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open ZariskiHKR SignedBar
universe u
variable {k : Type u} [CommRing k]

/-- Inclusion of the right endpoint in the first jet algebra is natural
in the whole commutative algebra; it is not an enveloping-linear section. -/
def rightJetNatural : 𝟭 (CommAlgCat.{u} k) ⟶ principalPartsFunctor where
  app A := CommAlgCat.ofHom ((Ideal.Quotient.mkₐ k ((KaehlerDifferential.ideal k A)^2)).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[k] Envelope k A))
  naturality A B e := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    change Ideal.Quotient.mk _ ((1 : B) ⊗ₜ[k] e.hom a) =
      principalMap e.hom (Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[k] a))
    rw [principalMap_mk, Algebra.TensorProduct.map_tmul, map_one]

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Before geometric sheafification, the jets are an honest diagram of
right modules over the structure ring, obtained from the diagram of algebras. -/
def siteRightJetDiagram : PresheafOfModulesOfCommRing (siteRings X) :=
  let A := siteChartDiagram f
  (diagramUnderModules A).obj (Under.mk ((Functor.rightUnitor A).inv ≫
    Functor.whiskerLeft A rightJetNatural))

/-- The presheaf of jet rings: both endpoints vary along each chart map. -/
abbrev siteJetRings := siteChartDiagram f ⋙ principalPartsFunctor ⋙ forget₂ _ CommRingCat.{u}

set_option backward.isDefEq.respectTransparency false in
/-- The right endpoint ring morphism into jets, simultaneously on all charts. -/
def siteJetRightRings : siteRings X ⟶ siteJetRings f where
  app U := (forget₂ _ CommRingCat).map (rightJetNatural.app (barChartAlgebra f U.unop))
  naturality U V g := by
    exact congrArg (fun e => (forget₂ _ CommRingCat).map e)
      (rightJetNatural.naturality (barChartHom f g.unop))

/-- Quotient of the two-endpoint algebra by the square of the diagonal ideal. -/
def jetQuotientNatural : tensorEnvelopeFunctor (k := k) ⟶ principalPartsFunctor where
  app A := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k ((KaehlerDifferential.ideal k A)^2))
  naturality A B g := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro c
    change Ideal.Quotient.mk _ (Algebra.TensorProduct.map g.hom g.hom c) =
      principalMap g.hom (Ideal.Quotient.mk _ c)
    rfl

/-- The enveloping ring acts through the jet quotient on the *left* of
the right-endpoint tensor. -/
def siteJetQuotientRings : siteTensorEnvelope f ⟶ siteJetRings f :=
  Functor.whiskerRight (Functor.whiskerLeft (siteChartDiagram f) jetQuotientNatural)
    (forget₂ _ CommRingCat)

/-- The right-tensored jet diagram, functorially: extend all coefficients
along the second endpoint, then restrict along the whole jet quotient.
This uses the native diagram-level scalar extension, not a new semilinear model. -/
def siteJetCoefficient :
    PresheafOfModulesOfCommRing (siteRings X) ⥤ PresheafOfModulesOfCommRing (siteTensorEnvelope f) :=
  GlobalHKR.diagramExtension (siteJetRightRings f) ⋙
    PresheafOfModulesOfCommRing.restrictScalars (siteJetQuotientRings f)

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
