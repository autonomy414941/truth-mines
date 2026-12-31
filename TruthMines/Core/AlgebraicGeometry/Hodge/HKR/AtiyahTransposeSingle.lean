module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahRawDerivedAdjunction
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-! # The resolved adjunction takes a single-target class to its degreewise adjoint -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open CochainComplex CochainComplex.HomComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type w} [Category.{v} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) [F.Additive] [G.Additive]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Transposing a cocycle valued in one degree introduces no extra sign or
scalar. The conclusion is an equality of cocycles, not just their classes. -/
theorem transposeSingleCocycle (P : CochainComplex C ℤ) {M : D} {p q n p' : ℤ}
    (h : p+n=q) (hp : p'+1=p) (v : F.obj (P.X p) ⟶ M)
    (hv : F.map (P.d p' p) ≫ v = 0) :
    ∃ hc, (transposedCoefficientCocycle a
        (Cocycle.toSingleMk (K := (F.mapHomologicalComplex _).obj P) v h p' hp hv)).postcomp
        ((singleMapHomologicalComplex G (.up ℤ) q).hom.app M) =
      Cocycle.toSingleMk ((a.homEquiv _ _) v) h p' hp hc := by
  have hc : P.d p' p ≫ a.homEquiv _ _ v = 0 := by
    rw [← a.homEquiv_naturality_left, hv]
    exact (a.homAddEquiv _ _).map_zero
  refine ⟨hc, ?_⟩
  apply Subtype.ext
  apply (Cochain.toSingleEquiv h).injective
  let z := Cocycle.toSingleMk (K := (F.mapHomologicalComplex _).obj P) v h p' hp hv
  let i := (singleMapHomologicalComplex G (.up ℤ) q).hom.app M
  change (((transposedCoefficientCocycle a z).val.comp (Cochain.ofHom i) (add_zero n)).v p q h) ≫
      (singleObjXSelf (.up ℤ) q (G.obj M)).hom = (Cochain.toSingleEquiv h) (Cochain.toSingleMk _ h)
  rw [Cochain.toSingleEquiv_toSingleMk]
  simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  change ((a.homEquiv _ _) ((Cochain.toSingleMk (K := (F.mapHomologicalComplex (.up ℤ)).obj P) v h).v p q h) ≫ i.f q) ≫ _ = _
  rw [Cochain.toSingleMk_v]
  simp only [i, singleMapHomologicalComplex_hom_app_self, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← a.homEquiv_naturality_right, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
