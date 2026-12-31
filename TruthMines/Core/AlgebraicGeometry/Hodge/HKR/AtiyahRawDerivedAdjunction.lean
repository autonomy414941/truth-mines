module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCoefficientNaturality

/-! # Computing the resolved adjunction on a representative before resolving the target
A raw cocycle can target a noninjective coefficient object. After choosing
a map to a K-injective complex, the resolved adjunction simply sends its
representative through the original degreewise adjunction then applies the
image of the chosen coefficient map. The coefficient complex is not
required to be injective, and the left adjoint need not preserve projectives.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open CochainComplex CochainComplex.HomComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem rawPostcompose {K L M : CochainComplex C ℤ} {n : ℤ}
    (z : Cocycle K L n) (i : L ⟶ M) :
    ShiftedHom.map (Cocycle.equivHomShift.symm (z.postcomp i)) Q =
      (ShiftedHom.map (Cocycle.equivHomShift.symm z) Q) ≫ (Q.map i)⟦n⟧' := by
  change Q.map _ ≫ _ = (Q.map _ ≫ _) ≫ _
  rw [Cocycle.equivHomShift_symm_postcomp, Functor.map_comp, Category.assoc]
  simpa only [Category.assoc, Functor.comp_map] using
    congrArg (fun a => Q.map (Cocycle.equivHomShift.symm z) ≫ a) ((Q.commShiftIso n).hom.naturality i)

variable {D : Type w} [Category.{v} D] [Abelian D] [HasDerivedCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) [F.Additive] [G.Additive]
  {P : CochainComplex C ℤ} [P.IsKProjective] {I J : CochainComplex D ℤ} [J.IsKInjective] {n : ℤ}

/-- Explicit evaluation, even if the original coefficient complex I is not
K-injective. -/
theorem resolvedAdjunction_onOriginalCocycle
    (z : Cocycle ((F.mapHomologicalComplex _).obj P) I n) (i : I ⟶ J) :
    resolvedAdjointHomEquiv a P J n
      (ShiftedHom.map (Cocycle.equivHomShift.symm z) Q ≫ (Q.map i)⟦n⟧') =
      ShiftedHom.map (Cocycle.equivHomShift.symm (transposedCoefficientCocycle a z)) Q ≫
        (Q.map ((G.mapHomologicalComplex _).map i))⟦n⟧' := by
  rw [← rawPostcompose, ← rawPostcompose, ← transposedCoefficientCocycle_postcomp]
  have h := resolvedAdjointHomEquiv_mk a (z.postcomp i)
  simpa only [resolvedCoefficientHom_mk, ShiftedHom.map] using h

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
