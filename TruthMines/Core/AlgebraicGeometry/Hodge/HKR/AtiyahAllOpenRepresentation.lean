module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahGlobalOperatorDescent

/-! # The ordinary commutator definition on all opens, including nonaffine opens -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) (E F : X.Modules)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev groundOver (U : X.Opens) : baseGlobalSections S ⟶ Γ(X,U) := f.appLE ⊤ U (by simp)
abbrev restrictSection (N : X.Modules) {U V : X.Opens} (i : V ≤ U) (m : N.val.obj (op U)) :
    N.val.obj (op V) := N.val.map (homOfLE i).op m
abbrev restrictScalar {U V : X.Opens} (i : V ≤ U) (a : Γ(X,U)) : Γ(X,V) :=
  X.presheaf.map (homOfLE i).op a

theorem restrictSection_smul (N : X.Modules) {U V : X.Opens} (i : V ≤ U) (a : Γ(X,U))
    (m : N.val.obj (op U)) : restrictSection N i (a • m) = restrictScalar i a • restrictSection N i m :=
  N.val.map_smul _ _ _

theorem restrictSection_sub (N : X.Modules) {U V : X.Opens} (i : V ≤ U) (m n : N.val.obj (op U)) :
    restrictSection N i (m-n) = restrictSection N i m - restrictSection N i n :=
  (N.val.map (homOfLE i).op).hom.map_sub m n

theorem restrictGround {U V : X.Opens} (i : V ≤ U) (r : baseGlobalSections S) :
    restrictScalar i (groundOver f U r) = groundOver f V r :=
  ConcreteCategory.congr_hom (f.appLE_map (U := ⊤) (show U ≤ f ⁻¹ᵁ ⊤ from by simp) (homOfLE i).op) r

abbrev globalOpValue (D : sheafFirstOperator f E F) (U : X.Opens) (m : E.val.obj (op U)) :
    F.val.obj (op U) := (globalOperatorAddMap f E F D).hom.app (op U) m

theorem globalOpValue_affine (D : sheafFirstOperator f E F) (V : X.AffineZariskiSite) (m : E.val.obj (op V.toOpens)) :
    globalOpValue f E F D V.toOpens m = moduleOperatorValue _ _ _ (D.app V) m :=
  globalOperatorAddMap_affine f E F D V m

theorem restrictOperatorValue (D : sheafFirstOperator f E F) {U V : X.Opens} (i : V ≤ U)
    (m : E.val.obj (op U)) :
    restrictSection F i (globalOpValue f E F D U m) = globalOpValue f E F D V (restrictSection E i m) :=
  globalOperatorAddMap_res f E F D i m

theorem globalOp_ground (D : sheafFirstOperator f E F) (U : X.Opens)
    (r : baseGlobalSections S) (m : E.val.obj (op U)) :
    globalOpValue f E F D U (groundOver f U r • m) = groundOver f U r • globalOpValue f E F D U m := by
  apply module_section_ext_affine F U
  intro V i
  change restrictSection F i _ = restrictSection F i _
  simp only [restrictOperatorValue, restrictSection_smul, restrictGround]
  simp only [globalOpValue_affine]
  exact moduleOperator_ground (barChartAlgebra f V) _ _ (D.app V) r (restrictSection E i m)

theorem globalOp_commutator (D : sheafFirstOperator f E F) (U : X.Opens)
    (a b : Γ(X,U)) (m : E.val.obj (op U)) :
    globalOpValue f E F D U (a • (b • m)) - a • globalOpValue f E F D U (b • m) =
      b • (globalOpValue f E F D U (a • m) - a • globalOpValue f E F D U m) := by
  apply module_section_ext_affine F U
  intro V i
  change restrictSection F i _ = restrictSection F i _
  simp only [restrictSection_sub, restrictSection_smul, restrictOperatorValue]
  simp only [globalOpValue_affine]
  exact moduleOperator_commutator (barChartAlgebra f V) _ _ (D.app V) (restrictScalar i a) (restrictScalar i b) _

abbrev additiveValue {E F : X.Modules} (g : moduleAdditiveSheaf E ⟶ moduleAdditiveSheaf F) (U : X.Opens)
    (m : E.val.obj (op U)) : F.val.obj (op U) := g.hom.app (op U) m

/-- Standard all-open definition: an additive sheaf map, ground-linear on
every open, whose scalar commutator is linear over all local functions. -/
structure OrdinaryFirstOperator where
  map : moduleAdditiveSheaf E ⟶ moduleAdditiveSheaf F
  ground (U : X.Opens) (r : baseGlobalSections S) (m : E.val.obj (op U)) :
    additiveValue map U (groundOver f U r • m) = groundOver f U r • additiveValue map U m
  order (U : X.Opens) (a b : Γ(X,U)) (m : E.val.obj (op U)) :
    additiveValue map U (a • (b • m)) - a • additiveValue map U (b • m) =
      b • (additiveValue map U (a • m) - a • additiveValue map U m)

def extendOrdinaryOperator (D : sheafFirstOperator f E F) : OrdinaryFirstOperator f E F :=
  ⟨globalOperatorAddMap f E F D, globalOp_ground f E F D, globalOp_commutator f E F D⟩

def restrictOrdinaryOperator (D : OrdinaryFirstOperator f E F) : sheafFirstOperator f E F where
  app U := by
    letI := siteGroundAlgebra f U
    let M := ((ordinaryChartSections X).obj E).obj (op U)
    let N := ((ordinaryChartSections X).obj F).obj (op U)
    letI := Module.compHom M (groundMap f U).hom
    letI := Module.compHom N (groundMap f U).hom
    exact ⟨{ toFun := fun m => D.map.hom.app (op U.toOpens) m
             map_add' := fun x y => (D.map.hom.app (op U.toOpens)).hom.map_add x y
             map_smul' := fun r m => D.ground U.toOpens r m }, D.order U.toOpens⟩
  naturality {U V} i m := ConcreteCategory.congr_hom
    (D.map.hom.naturality ((Scheme.AffineZariskiSite.toOpensFunctor X).map i).op) m

def allOpenOperatorEquiv : sheafFirstOperator f E F ≃ OrdinaryFirstOperator f E F where
  toFun := extendOrdinaryOperator f E F
  invFun := restrictOrdinaryOperator f E F
  left_inv D := by
    have e : (restrictOrdinaryOperator f E F (extendOrdinaryOperator f E F D)).app = D.app := by
      funext U
      apply moduleOperatorValue_ext
      exact globalOperatorAddMap_affine f E F D U
    have extApp {P Q : sheafFirstOperator f E F} (h : P.app = Q.app) : P = Q := by
      cases P; cases Q; cases h; rfl
    exact extApp e
  right_inv D := by
    have e : (extendOrdinaryOperator f E F (restrictOrdinaryOperator f E F D)).map = D.map := by
      apply (affineAdditiveEquiv (X := X)).inverse.map_injective
      apply (fullyFaithfulSheafToPresheaf _ _).map_injective
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.hom_ext
      ext m
      exact globalOperatorAddMap_affine f E F _ U.unop m
    have extMap {P Q : OrdinaryFirstOperator f E F} (h : P.map = Q.map) : P = Q := by
      cases P; cases Q; cases h; rfl
    exact extMap e

/-- The classical representing property, with the independent all-open
notion of differential operator on the right. -/
def ordinaryJetOperatorEquiv [IsAffine S] [IsSeparated f] :
    ((geometricLeftJets f).obj E ⟶ F) ≃ OrdinaryFirstOperator f E F :=
  (geometricFirstJetHomEquiv f E F).trans (allOpenOperatorEquiv f E F)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
