module

public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.EnoughInjectives

/-!
# Acyclicity of skyscraper sheaves at points

For an abelian sheaf on a locally small site with a geometric point, the
actual skyscraper functor is exact. Its higher global-sections cohomology
vanishes by the exact-functor adjunction on Ext: the geometric fibre of
the constant integral sheaf is the projective abelian group of integers.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite Abelian AddCommGrpCat

universe u v w

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) [HasSheafify J AddCommGrpCat.{w}]

/-- The geometric fibre of a constant abelian sheaf is its original coefficient group. -/
def constantSheafFiberIso (A : AddCommGrpCat.{w}) :
    Φ.sheafFiber.obj ((constantSheaf J AddCommGrpCat.{w}).obj A) ≅ A :=
  ((Φ.presheafToSheafCompSheafFiberIso AddCommGrpCat.{w}).app
    ((Functor.const Cᵒᵖ).obj A)) ≪≫
    (colimit.isColimit ((Functor.const (Φ.fiber.Elementsᵒᵖ)).obj A)).coconePointUniqueUpToIso
      (isColimitConstCocone _ A)

private theorem uliftZMultiplesAddEquiv_apply (A : AddCommGrpCat.{w})
    (f : AddCommGrpCat.of (ULift.{w} ℤ) ⟶ A) :
    uliftZMultiplesAddEquiv A f = f (ULift.up 1) := rfl

private theorem uliftZMultiplesAddEquiv_symm_apply_one (A : AddCommGrpCat.{w}) (x : A) :
    (uliftZMultiplesAddEquiv A).symm x (ULift.up 1) = x := by
  rw [← uliftZMultiplesAddEquiv_apply, AddEquiv.apply_symm_apply]

/-- Integral coefficients are projective in the category of abelian groups. -/
private theorem uliftInt_projective : Projective (AddCommGrpCat.of (ULift.{w} ℤ)) where
  factors := by
    intro E X f e he
    obtain ⟨x, hx⟩ := (AddCommGrpCat.epi_iff_surjective e).1 inferInstance
      (uliftZMultiplesAddEquiv _ f)
    refine ⟨(uliftZMultiplesAddEquiv _).symm x, ?_⟩
    apply (uliftZMultiplesAddEquiv _).injective
    rw [uliftZMultiplesAddEquiv_apply, ConcreteCategory.comp_apply,
      uliftZMultiplesAddEquiv_symm_apply_one]
    exact hx

/-- A product of copies of a surjective abelian group map is an epimorphism. -/
private theorem piConst_epi {A B : AddCommGrpCat.{w}} (f : A ⟶ B) [Epi f] (I : Type w) :
    Epi (Limits.Pi.map (fun _ : I ↦ f)) := by
  apply (AddCommGrpCat.epi_iff_surjective _).2
  intro y
  choose x hx using fun i : I ↦
    (AddCommGrpCat.epi_iff_surjective f).1 inferInstance (Limits.Pi.π (fun _ : I ↦ B) i y)
  refine ⟨(Limits.Concrete.productEquiv (fun _ : I ↦ A)).symm x, ?_⟩
  apply (Limits.Concrete.productEquiv (fun _ : I ↦ B)).injective
  funext i
  rw [Limits.Concrete.productEquiv_apply_apply, Limits.Concrete.productEquiv_apply_apply,
    ← ConcreteCategory.comp_apply, Limits.Pi.map_π, ConcreteCategory.comp_apply,
    Limits.Concrete.productEquiv_symm_apply_π, hx i]

omit [HasSheafify J AddCommGrpCat.{w}] in
/-- The actual skyscraper functor sends epimorphisms to epimorphisms. -/
theorem skyscraper_preservesEpis :
    (Φ.skyscraperSheafFunctor (A := AddCommGrpCat.{w})).PreservesEpimorphisms where
  preserves f hf := by
    apply Functor.epi_of_epi_map (sheafToPresheaf J AddCommGrpCat.{w})
    change Epi (Φ.skyscraperPresheafFunctor.map f)
    let (X : Cᵒᵖ) : Epi ((Φ.skyscraperPresheafFunctor.map f).app X) := by
      change Epi (Limits.Pi.map (fun _ : Φ.fiber.obj X.unop ↦ f))
      exact piConst_epi f _
    exact NatTrans.epi_of_epi_app _

/-- Right adjoint, exact skyscraper functor. -/
theorem skyscraper_preservesFiniteColimits :
    PreservesFiniteColimits (Φ.skyscraperSheafFunctor (A := AddCommGrpCat.{w})) := by
  let S := Φ.skyscraperSheafFunctor (A := AddCommGrpCat.{w})
  let : S.Additive := S.additive_of_preserves_binary_products
  let : S.PreservesEpimorphisms := skyscraper_preservesEpis Φ
  let : S.PreservesHomology := S.preservesHomology_of_preservesEpis_and_kernels
  exact S.preservesFiniteColimits_of_preservesHomology

variable [LocallySmall.{w} C] [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]

/-- Skyscrapers at a point are acyclic for global sections. -/
theorem skyscraper_acyclic (A : AddCommGrpCat.{w}) (n : ℕ) :
    Subsingleton (Sheaf.H (Φ.skyscraperSheaf A) (n+1)) := by
  let S := Φ.skyscraperSheafFunctor (A := AddCommGrpCat.{w})
  let T := Φ.sheafFiber (A := AddCommGrpCat.{w})
  let : S.Additive := S.additive_of_preserves_binary_products
  let : T.Additive := by
    dsimp [T, GrothendieckTopology.Point.sheafFiber, GrothendieckTopology.Point.presheafFiber]
    infer_instance
  let : HasExt.{w} AddCommGrpCat.{w} := hasExt_of_enoughInjectives _
  let : PreservesFiniteColimits S := skyscraper_preservesFiniteColimits Φ
  let : Projective (T.obj ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) :=
    Projective.of_iso (constantSheafFiberIso Φ _).symm uliftInt_projective
  let e : Ext (T.obj ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) A (n+1)
      ≃+ Sheaf.H (Φ.skyscraperSheaf A) (n+1) := Φ.skyscraperSheafAdjunction.extEquiv
  refine subsingleton_of_forall_eq 0 fun x ↦ e.symm.injective ?_
  rw [map_zero]
  exact Ext.eq_zero_of_projective (e.symm x)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
