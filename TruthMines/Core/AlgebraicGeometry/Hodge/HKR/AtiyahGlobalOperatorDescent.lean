module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricFirstPrincipalSequence

/-! # Extending compatible differential operators to every open by sheaf descent
The underlying map is an actual morphism of sheaves of abelian groups;
linearity and the double commutator will be tested independently.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) (E F : X.Modules)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev moduleAdditiveSheaf (E : X.Modules) := (SheafOfModules.toSheaf X.ringCatSheaf).obj E

def moduleOperatorAdd {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) (M N : ModuleCat.{u} A)
    (D : moduleFirstOperator A M N) : M →+ N :=
  letI := Module.compHom M (algebraMap k A)
  letI := Module.compHom N (algebraMap k A)
  (show { D : M →ₗ[k] N // FirstOrder (A := A) D } from D).val.toAddHom

theorem moduleOperator_ground {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) (M N : ModuleCat.{u} A)
    (D : moduleFirstOperator A M N) (r : k) (m : M) :
    moduleOperatorValue A M N D (algebraMap k A r • m) = algebraMap k A r • moduleOperatorValue A M N D m := by
  letI := Module.compHom M (algebraMap k A)
  letI := Module.compHom N (algebraMap k A)
  exact (show { D : M →ₗ[k] N // FirstOrder (A := A) D } from D).val.map_smul r m

theorem moduleOperator_commutator {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) (M N : ModuleCat.{u} A)
    (D : moduleFirstOperator A M N) (a b : A) (m : M) :
    moduleOperatorValue A M N D (a • (b • m)) - a • moduleOperatorValue A M N D (b • m) =
      b • (moduleOperatorValue A M N D (a • m) - a • moduleOperatorValue A M N D m) := by
  letI := Module.compHom M (algebraMap k A)
  letI := Module.compHom N (algebraMap k A)
  exact (show { D : M →ₗ[k] N // FirstOrder (A := A) D } from D).property a b m

abbrev affineAdditiveEquiv := Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := AddCommGrpCat.{u})

def restrictedOperatorAddMap (D : sheafFirstOperator f E F) :
    (affineAdditiveEquiv (X := X)).inverse.obj (moduleAdditiveSheaf E) ⟶
      (affineAdditiveEquiv (X := X)).inverse.obj (moduleAdditiveSheaf F) :=
  ⟨{ app := fun U => AddCommGrpCat.ofHom (moduleOperatorAdd (barChartAlgebra f U.unop)
        (((ordinaryChartSections X).obj E).obj U) (((ordinaryChartSections X).obj F).obj U) (D.app U.unop))
     naturality := fun {U V} i => by
       apply AddCommGrpCat.hom_ext
       ext x
       exact D.naturality i.unop x }⟩

def globalOperatorAddMap (D : sheafFirstOperator f E F) : moduleAdditiveSheaf E ⟶ moduleAdditiveSheaf F :=
  (affineAdditiveEquiv (X := X)).fullyFaithfulInverse.preimage (restrictedOperatorAddMap f E F D)

theorem globalOperatorAddMap_affine (D : sheafFirstOperator f E F) (U : X.AffineZariskiSite)
    (m : E.val.obj (op U.toOpens)) :
    (globalOperatorAddMap f E F D).hom.app (op U.toOpens) m =
      moduleOperatorValue _ _ _ (D.app U) m := by
  let A := affineAdditiveEquiv (X := X)
  let K := restrictedOperatorAddMap f E F D
  have h := congrArg (fun q : A.inverse.obj (moduleAdditiveSheaf E) ⟶ A.inverse.obj (moduleAdditiveSheaf F) =>
    q.hom.app (op U)) (A.fullyFaithfulInverse.map_preimage K)
  exact ConcreteCategory.congr_hom h m

/-- The ordinary additive extension commutes with restriction to every open,
including a nonaffine one. -/
theorem globalOperatorAddMap_res (D : sheafFirstOperator f E F) {U V : X.Opens} (h : V ≤ U)
    (m : E.val.obj (op U)) :
    F.val.map (homOfLE h).op ((globalOperatorAddMap f E F D).hom.app (op U) m) =
      (globalOperatorAddMap f E F D).hom.app (op V) (E.val.map (homOfLE h).op m) :=
  (ConcreteCategory.congr_hom ((globalOperatorAddMap f E F D).hom.naturality (homOfLE h).op) m).symm

/-- It is enough to compare ordinary sections on genuine affine subopens
of the given open, by sheaf separation. -/
theorem module_section_ext_affine (U : X.Opens) {s t : F.val.obj (op U)}
    (h : ∀ (V : X.AffineZariskiSite) (i : V.toOpens ≤ U),
      F.val.map (homOfLE i).op s = F.val.map (homOfLE i).op t) : s = t := by
  apply TopCat.Presheaf.IsSheaf.section_ext (F := (moduleAdditiveSheaf F).obj) (U := op U) (moduleAdditiveSheaf F).property
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  exact ⟨V, hVU, hxV, h ⟨V,hV⟩ hVU⟩

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
