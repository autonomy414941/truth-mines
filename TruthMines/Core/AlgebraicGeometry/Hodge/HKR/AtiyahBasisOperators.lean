module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahFirstOrderRepresentation
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahSiteSequence
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AffineEnvelopeSheafification

/-! # Ordinary principal parts and differential operators on a basis
Sections of the operator are required to commute with restriction.
Linearity and the commutator test are independent of the proposed
representing module. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR
universe u

section ModuleOperator
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) (M N : ModuleCat.{u} A)
attribute [local instance] IsScalarTower.of_compHom

/-- Relative differential operators on a module, using its canonical
ground action. The first-order condition is the scalar commutator test. -/
def moduleFirstOperator : Type u :=
  letI := Module.compHom M (algebraMap k A)
  letI := Module.compHom N (algebraMap k A)
  { D : M →ₗ[k] N // FirstOrder (A := A) D }

def moduleOperatorValue (D : moduleFirstOperator A M N) (m : M) : N :=
  letI := Module.compHom M (algebraMap k A)
  letI := Module.compHom N (algebraMap k A)
  (show { D : M →ₗ[k] N // FirstOrder (A := A) D } from D).val m

def moduleOperatorEquiv : (leftJetCoefficient A M ⟶ N) ≃ moduleFirstOperator A M N :=
  letI := Module.compHom M (algebraMap k A)
  letI := Module.compHom N (algebraMap k A)
  ModuleCat.homEquiv.trans (firstJetHomEquiv A)

@[simp] theorem moduleOperatorEquiv_value (G : leftJetCoefficient A M ⟶ N) (m : M) :
    moduleOperatorValue A M N (moduleOperatorEquiv A M N G) m = G (universalFirstJet A M m) := rfl

theorem moduleOperatorValue_ext {D E : moduleFirstOperator A M N}
    (h : ∀ m, moduleOperatorValue A M N D m = moduleOperatorValue A M N E m) : D = E := by
  letI := Module.compHom M (algebraMap k A)
  letI := Module.compHom N (algebraMap k A)
  exact Subtype.ext (LinearMap.ext h)

end ModuleOperator

variable {X S : Scheme.{u}} (f : X ⟶ S)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- First principal parts as a presheaf over the *left* endpoint, not the
split right-module sequence. -/
abbrev basisPrincipalParts := siteJetCoefficient f ⋙
  PresheafOfModulesOfCommRing.restrictScalars.{u} (siteEnvelopeLeft f)

/-- On each chart this object has the left action used in the representation theorem. -/
def basisFirstJetIso (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) (U : X.AffineZariskiSite) :
    ((basisPrincipalParts f).obj M).obj (op U) ≅ leftJetCoefficient (barChartAlgebra f U) (M.obj (op U)) :=
  (ModuleCat.restrictScalars ((siteEnvelopeLeft f).app (op U)).hom).mapIso (siteJetCoefficientIso f M U)

abbrev basisUniversalJet (M : PresheafOfModulesOfCommRing.{u} (siteRings X))
    (U : X.AffineZariskiSite) (m : M.obj (op U)) : ((basisPrincipalParts f).obj M).obj (op U) :=
  siteJetTmul f M U 1 m

theorem basisJetIso_universal (M : PresheafOfModulesOfCommRing.{u} (siteRings X))
    (U : X.AffineZariskiSite) (m : M.obj (op U)) :
    (basisFirstJetIso f M U).hom (basisUniversalJet f M U m) = universalFirstJet _ _ m := rfl

theorem basisUniversalJet_res (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) {U V : X.AffineZariskiSite}
    (i : V ⟶ U) (m : M.obj (op U)) :
    ((basisPrincipalParts f).obj M).map i.op (basisUniversalJet f M U m) =
      basisUniversalJet f M V (M.map i.op m) := by
  exact (siteJetTmul_res f M i 1 m).trans (congrArg (fun j => siteJetTmul f M V j (M.map i.op m))
    (((siteJetRings f).map i.op).hom.map_one))

variable (M N : PresheafOfModulesOfCommRing.{u} (siteRings X))

/-- An actual family of base-linear first-order operators on all affine
opens, compatible with every restriction; not defined as maps of jets. -/
structure BasisFirstOperator where
  app (U : X.AffineZariskiSite) : moduleFirstOperator (barChartAlgebra f U) (M.obj (op U)) (N.obj (op U))
  naturality {U V : X.AffineZariskiSite} (g : V ⟶ U) (m : M.obj (op U)) :
    moduleOperatorValue _ _ _ (app V) (M.map g.op m) =
      N.map g.op (moduleOperatorValue _ _ _ (app U) m)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
