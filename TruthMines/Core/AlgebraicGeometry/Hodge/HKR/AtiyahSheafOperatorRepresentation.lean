module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahBasisOperators
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricDerivedCoefficientChange

/-! # Representability of basis-local relative first-order operators on module sheaves
The left-linear lifts uniquely glue because jet sections of the form d(m)
generate the first-principal-parts module on every affine open. The last
step is the actual affine-basis module-sheafification adjunction.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable (M N : PresheafOfModulesOfCommRing.{u} (siteRings X))
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def chartFirstOperator (U : X.AffineZariskiSite)
    (G : ((basisPrincipalParts f).obj M).obj (op U) ⟶ N.obj (op U)) :=
  moduleOperatorEquiv _ _ _ ((basisFirstJetIso f M U).inv ≫ G)

def chartFirstLift (U : X.AffineZariskiSite)
    (D : moduleFirstOperator (barChartAlgebra f U) (M.obj (op U)) (N.obj (op U))) :=
  (basisFirstJetIso f M U).hom ≫ (moduleOperatorEquiv _ _ _).symm D

theorem chartFirstOperator_value (U : X.AffineZariskiSite)
    (G : ((basisPrincipalParts f).obj M).obj (op U) ⟶ N.obj (op U)) (m : M.obj (op U)) :
    moduleOperatorValue _ _ _ (chartFirstOperator f M N U G) m = G (basisUniversalJet f M U m) := by
  rw [chartFirstOperator, moduleOperatorEquiv_value, ← basisJetIso_universal f M U m]
  change G ((basisFirstJetIso f M U).inv ((basisFirstJetIso f M U).hom _)) = _
  exact congrArg (fun z => G z) (ConcreteCategory.congr_hom (basisFirstJetIso f M U).hom_inv_id (basisUniversalJet f M U m))

theorem chartFirstLift_value (U : X.AffineZariskiSite)
    (D : moduleFirstOperator (barChartAlgebra f U) (M.obj (op U)) (N.obj (op U))) (m : M.obj (op U)) :
    chartFirstLift f M N U D (basisUniversalJet f M U m) = moduleOperatorValue _ _ _ D m := by
  let e := moduleOperatorEquiv (barChartAlgebra f U) (M.obj (op U)) (N.obj (op U))
  change e.symm D ((basisFirstJetIso f M U).hom _) = _
  rw [basisJetIso_universal]
  exact congrArg (fun t => moduleOperatorValue (barChartAlgebra f U) (M.obj (op U)) (N.obj (op U)) t m) (e.apply_symm_apply D)

theorem basisJetHom_ext (U : X.AffineZariskiSite) {Q : ModuleCat.{u} (affineSectionRing U)}
    (G H : ((basisPrincipalParts f).obj M).obj (op U) ⟶ Q)
    (h : ∀ m, G (basisUniversalJet f M U m) = H (basisUniversalJet f M U m)) : G = H := by
  let e := basisFirstJetIso f M U
  apply (cancel_epi e.inv).mp
  apply (moduleOperatorEquiv (barChartAlgebra f U) (M.obj (op U)) Q).injective
  apply moduleOperatorValue_ext
  intro m
  rw [moduleOperatorEquiv_value, moduleOperatorEquiv_value, ← basisJetIso_universal f M U m]
  change G (e.inv (e.hom _)) = H (e.inv (e.hom _))
  have hp : e.inv (e.hom (basisUniversalJet f M U m)) = basisUniversalJet f M U m :=
    ConcreteCategory.congr_hom e.hom_inv_id _
  exact (congrArg (fun z => G z) hp).trans ((h m).trans (congrArg (fun z => H z) hp.symm))

def basisToOperator (G : (basisPrincipalParts f).obj M ⟶ N) : BasisFirstOperator f M N where
  app U := chartFirstOperator f M N U (G.app (op U))
  naturality {U V} i m := by
    rw [chartFirstOperator_value, chartFirstOperator_value, ← basisUniversalJet_res f M i m]
    exact PresheafOfModules.naturality_apply G i.op _

def operatorToBasis (D : BasisFirstOperator f M N) : (basisPrincipalParts f).obj M ⟶ N :=
  PresheafOfModulesOfCommRing.homMk (fun U => chartFirstLift f M N U.unop (D.app U.unop)) (by
    intro U V i
    apply basisJetHom_ext f M U.unop
    intro m
    change chartFirstLift f M N V.unop _ (((basisPrincipalParts f).obj M).map i _) =
      N.map i (chartFirstLift f M N U.unop _ _)
    exact (congrArg (fun z => chartFirstLift f M N V.unop (D.app V.unop) z)
      (basisUniversalJet_res f M i.unop m)).trans ((chartFirstLift_value f M N V.unop (D.app V.unop) (M.map i m)).trans
        ((D.naturality i.unop m).trans (congrArg (fun z => N.map i z) (chartFirstLift_value f M N U.unop (D.app U.unop) m).symm))))

/-- All first-order operators on the basis, not just those already known
to have a principal-parts lift, are represented by the two-endpoint jet. -/
def basisFirstJetHomEquiv : ((basisPrincipalParts f).obj M ⟶ N) ≃ BasisFirstOperator f M N where
  toFun := basisToOperator f M N
  invFun := operatorToBasis f M N
  left_inv G := by
    apply PresheafOfModules.hom_ext
    intro U
    apply basisJetHom_ext f M U.unop
    intro m
    exact (chartFirstLift_value f M N U.unop _ m).trans (chartFirstOperator_value f M N U.unop _ m)
  right_inv D := by
    have h : (basisToOperator f M N (operatorToBasis f M N D)).app = D.app := by
      funext U
      apply moduleOperatorValue_ext
      intro m
      exact (chartFirstOperator_value f M N U _ m).trans (chartFirstLift_value f M N U _ m)
    have extApp {P Q : BasisFirstOperator f M N} (h : P.app = Q.app) : P = Q := by
      cases P; cases Q; cases h; rfl
    exact extApp h

/-- First principal parts with their left action as a functor on ordinary
module sheaves, using associated sheaves rather than naive pointwise tensors. -/
abbrev sheafPrincipalParts := ordinaryChartSections X ⋙ basisPrincipalParts f ⋙ ordinaryModuleSheafification X

/-- An operator is a compatible family on the affine basis, with the ordinary
commutator test there. No module of principal parts enters the definition. -/
abbrev sheafFirstOperator (E F : X.Modules) :=
  BasisFirstOperator f ((ordinaryChartSections X).obj E) ((ordinaryChartSections X).obj F)

/-- Principal parts represent such operators on arbitrary module sheaves. -/
def sheafFirstJetHomEquiv (E F : X.Modules) :
    ((sheafPrincipalParts f).obj E ⟶ F) ≃ sheafFirstOperator f E F :=
  ((ordinaryCoefficientSectionAdj X).homEquiv _ _).trans (basisFirstJetHomEquiv f _ _)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
