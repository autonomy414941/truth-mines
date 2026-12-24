module

public import TruthMines.Core.Geometry.Hodge.HKR.GlobalSchemeHKR
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-! # The structure sheaf represents derived global sections

The computation takes place in all sheaves of modules, rather than only in
quasi-coherent modules. Evaluation of a map from the structure sheaf at its
global unit extends to an isomorphism on the entire injective cochain complex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex Opposite
open CochainComplex.HomComplex

namespace TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def unitGlobalSections {X : Scheme.{u}} (M : X.Modules) :
    (SheafOfModules.unit X.ringCatSheaf ⟶ M) ≃+ (ordinaryGlobalSections X).obj M := by
  let t : ∀ U : (TopologicalSpace.Opens X)ᵒᵖ, op (⊤ : TopologicalSpace.Opens X) ⟶ U :=
    fun _ => (homOfLE le_top).op
  let e : M.sections ≃ (ordinaryGlobalSections X).obj M :=
    { toFun := fun s => s.val (op ⊤)
      invFun := fun x => PresheafOfModules.sectionsMk (fun U => M.val.map (t U) x)
        (fun {U V} h => by rw [← M.val.map_comp_apply]; exact M.val.congr_map_apply (Subsingleton.elim _ _) x)
      left_inv := fun s => PresheafOfModules.sections_ext _ _ (fun U => s.property (t U))
      right_inv := fun x => by
        change M.val.map (t (op ⊤)) x = x
        have h : t (op ⊤) = 𝟙 _ := Subsingleton.elim _ _
        rw [h, M.val.map_id]; rfl }
  exact { M.unitHomEquiv.trans e with map_add' := fun _ _ => rfl }

private abbrev sectionsAb (X : Scheme.{u}) :=
  ordinaryGlobalSections X ⋙ forget₂ (ModuleCat (Γ(X, ⊤))) AddCommGrpCat

/-- Evaluation at the unit is a cochain isomorphism, not just an
identification of the degree-zero maps. -/
private def unitHomComplexIso {X : Scheme.{u}} (K : CochainComplex X.Modules ℤ) :
    CochainComplex.HomComplex
        ((CochainComplex.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)) K ≅
      ((sectionsAb X).mapHomologicalComplex _).obj K :=
  HomologicalComplex.Hom.isoOfComponents (fun n =>
    ((Cochain.fromSingleEquiv (C := X.Modules) (K := K) (X := SheafOfModules.unit X.ringCatSheaf)
      (zero_add n)).trans (unitGlobalSections (K.X n))).toAddCommGrpIso)
    (fun n m _ => by
      apply ConcreteCategory.hom_ext
      intro z
      obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective z n (zero_add n)
      change ((sectionsAb X).map (K.d n m)) ((unitGlobalSections _)
        (Cochain.fromSingleEquiv (zero_add n) (Cochain.fromSingleMk f (zero_add n)))) =
        unitGlobalSections _ (Cochain.fromSingleEquiv (zero_add m)
          (δ n m (Cochain.fromSingleMk f (zero_add n))))
      rw [Cochain.δ_fromSingleMk _ _ _ m (zero_add m), Cochain.fromSingleEquiv_fromSingleMk,
        Cochain.fromSingleEquiv_fromSingleMk]
      rfl)

/-- For every module sheaf on a scheme and every nonnegative degree,
Ext from its structure sheaf computes ordinary sheaf-module cohomology. -/
@[no_expose] def structureSheafExtGlobalSections {X : Scheme.{u}} (M : X.Modules) (n : ℕ) :
    Abelian.Ext.{u} (SheafOfModules.unit X.ringCatSheaf) M n ≃+
      ((ordinaryGlobalSections X).rightDerived n).obj M := by
  let I := InjectiveResolution.of M
  let e := ComplexShape.embeddingUpNat
  let G := ordinaryGlobalSections X
  let V := forget₂ (ModuleCat (Γ(X, ⊤))) AddCommGrpCat
  let L := (G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let a := (homologyFunctor _ _ (n : ℤ)).mapIso (unitHomComplexIso I.cochainComplex)
  let b := (homologyFunctor _ _ (n : ℤ)).mapIso (ResolvedCap.mapExtendIso (sectionsAb X) e I.cocomplex)
  let c := (((sectionsAb X).mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendHomologyIso e
    (show e.f n = (n : ℤ) from rfl)
  let d := (L.sc n).mapHomologyIso V
  let z := V.mapIso (I.isoRightDerivedObj G n).symm
  exact I.extAddEquivCohomologyClass.trans <| (homologyAddEquiv _ _ _).symm.trans <|
    (a ≪≫ b ≪≫ c ≪≫ d ≪≫ z).addCommGroupIsoToAddEquiv

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR
