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


section Fibers
open DiagonalDegreeOne
open scoped ChangeOfRings
attribute [local instance] rightJetAlgebra rightJetModule rightJetDistrib rightJetSMul
  envelopeJetAlg envelopeJetComm groundJetComm groundEnvelopeJetTower groundRightJetTower

set_option backward.isDefEq.respectTransparency false in
/-- The local component of the relative scalar-extension diagram is the
original two-endpoint module of jets, and its tensor uses the right endpoint. -/
def jetCoefficientFiberIso (A : CommAlgCat.{u} k) (M : ModuleCat.{u} A) :
    (ModuleCat.restrictScalars
      (Ideal.Quotient.mk ((KaehlerDifferential.ideal k A)^2) : Envelope k A →+* _)).obj
        ((ModuleCat.extendScalars (rightJetEntry A)).obj M) ≅ jetCoefficient A M := by
  let J := principalParts k A
  let q : envelopeAlg A →+* J := Ideal.Quotient.mk _
  let e := (extendScalarsTensorIso (B := principalParts k A) M).toLinearEquiv
  let Y := (ModuleCat.restrictScalars q).obj ((ModuleCat.extendScalars (rightJetEntry A)).obj M)
  change Y ≅ jetCoefficient A M
  refine (show Y ≃ₗ[envelopeAlg A] jetCoefficient A M from
    { e.toAddEquiv with map_smul' := ?_ }).toModuleIso
  intro c x
  change e (q c • (show (ModuleCat.extendScalars (rightJetEntry A)).obj M from x)) =
    c • (show J ⊗[A] M from e x)
  rw [e.map_smul]
  have hs (t : principalParts k A ⊗[A] M) : q c • t = c • t := by
    induction t using TensorProduct.inductionOn with
    | tmul j m =>
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      rfl
    | add t v ht hv => simp only [smul_add, ht, hv]
  exact hs (e x)

set_option backward.isDefEq.respectTransparency false in
theorem jetCoefficientFiberIso_tmul (A : CommAlgCat.{u} k) (M : ModuleCat.{u} A)
    (j : principalParts k A) (m : M) :
    (jetCoefficientFiberIso A M).hom (j ⊗ₜ[A,rightJetEntry A] m) = j ⊗ₜ[A] m := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Chart identification, compatible with arbitrary coefficient modules. -/
def siteJetCoefficientIso (M : PresheafOfModulesOfCommRing (siteRings X))
    (U : X.AffineZariskiSite) :
    ((siteJetCoefficient f).obj M).obj (op U) ≅
      jetCoefficient (barChartAlgebra f U) (M.obj (op U)) :=
  jetCoefficientFiberIso (barChartAlgebra f U) (M.obj (op U))

end Fibers

open scoped ChangeOfRings

/-- A section of the actual right scalar extension on a chart. -/
abbrev siteJetTmul (M : PresheafOfModulesOfCommRing (siteRings X))
    (U : X.AffineZariskiSite) (j : (siteJetRings f).obj (op U)) (m : M.obj (op U)) :
    ((siteJetCoefficient f).obj M).obj (op U) :=
  j ⊗ₜ[(siteRings X).obj (op U),((siteJetRightRings f).app (op U)).hom] m

set_option backward.isDefEq.respectTransparency false in
/-- Transition maps *both* the principal part and the arbitrary tensor
coefficient. In particular the leading factor need not be a scalar. -/
theorem siteJetTmul_res (M : PresheafOfModulesOfCommRing (siteRings X))
    {U V : X.AffineZariskiSite} (g : V ⟶ U)
    (j : (siteJetRings f).obj (op U)) (m : M.obj (op U)) :
    ((siteJetCoefficient f).obj M).map g.op (siteJetTmul f M U j m) =
      siteJetTmul f M V ((siteJetRings f).map g.op j) (M.map g.op m) := by
  let a := siteJetRightRings f
  let J := siteJetRings f
  let R := siteRings X
  have hs (W : X.AffineZariskiSiteᵒᵖ) (b : J.obj W) (x : M.obj W) :
      b • GlobalHKR.DiagramExtension.unitTensor a M W x =
        (b ⊗ₜ[R.obj W,(a.app W).hom] x) := by
    change b • ((1 : J.obj W) ⊗ₜ[R.obj W,(a.app W).hom] x) = _
    rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
  change GlobalHKR.DiagramExtension.transition a M g.op (j ⊗ₜ[R.obj (op U),(a.app (op U)).hom] m) = _
  rw [← hs]
  let T := GlobalHKR.DiagramExtension.transition a M g.op
  have ht := T.hom.map_smul j (GlobalHKR.DiagramExtension.unitTensor a M (op U) m)
  refine ht.trans ?_
  change (J.map g.op j) • (GlobalHKR.DiagramExtension.transition a M g.op
    (GlobalHKR.DiagramExtension.unitTensor a M (op U) m)) = _
  rw [GlobalHKR.DiagramExtension.transition_unit]
  exact hs _ _ _



end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
