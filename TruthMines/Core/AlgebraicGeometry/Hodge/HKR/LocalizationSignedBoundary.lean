module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GradedBoundaryInterchange

/-! # Signed shift compatibility after deriving a natural boundary

The representative can be changed by an arbitrary isomorphism.
Ordinary naturality after localization, not the selection of particular
roofs for higher-degree maps, is what permits sliding a whole word. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
universe u v s w
variable {C : Type u} [Category.{v} C] [HasShift C ℤ]
variable {D : Type w} [Category.{s} D] [Preadditive D] [HasShift D ℤ]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P G : C ⥤ D} [P.CommShift ℤ] [G.CommShift ℤ]
variable {F : D ⥤ D} [F.CommShift ℤ] (e : P ⋙ F ≅ G) [NatTrans.CommShift e.hom ℤ]
variable (a : 𝟭 D ⟶ F ⋙ shiftFunctor D (1 : ℤ)) (b : P ⟶ G ⋙ shiftFunctor D (1 : ℤ))

theorem signedBoundary_of_factor
    (h : ∀ M, a.app (P.obj M) ≫ (e.hom.app M)⟦(1 : ℤ)⟧' = b.app M) (M : C) (n : ℤ)
    (hh : b.app (M⟦n⟧) ≫ ((G.commShiftIso n).hom.app M)⟦(1 : ℤ)⟧' =
      n.negOnePow • ((P.commShiftIso n).hom.app M ≫ (b.app M)⟦n⟧' ≫
        (shiftFunctorComm D 1 n).hom.app (G.obj M))) :
    a.app ((P.obj M)⟦n⟧) ≫ ((F.commShiftIso n).hom.app (P.obj M))⟦(1 : ℤ)⟧' =
      n.negOnePow • ((a.app (P.obj M))⟦n⟧' ≫ (shiftFunctorComm D 1 n).hom.app (F.obj (P.obj M))) := by
  let s := (P.commShiftIso n).hom.app M
  let k := (F.commShiftIso n).hom.app (P.obj M)
  let t := e.hom.app M
  have he : F.map s ≫ k ≫ t⟦n⟧' = e.hom.app (M⟦n⟧) ≫ (G.commShiftIso n).hom.app M := by
    simpa only [Functor.commShiftIso_comp_hom_app, Category.assoc] using e.hom.shift_app_comm n M
  have hn : s ≫ a.app ((P.obj M)⟦n⟧) = a.app (P.obj (M⟦n⟧)) ≫ (F.map s)⟦(1 : ℤ)⟧' := a.naturality s
  have ht : (shiftFunctorComm D 1 n).hom.app (F.obj (P.obj M)) ≫ t⟦n⟧'⟦(1 : ℤ)⟧' =
      t⟦(1 : ℤ)⟧'⟦n⟧' ≫ (shiftFunctorComm D 1 n).hom.app (G.obj M) :=
    ((shiftFunctorComm D 1 n).hom.naturality t).symm
  apply (cancel_epi s).mp
  apply (cancel_mono (t⟦n⟧'⟦(1 : ℤ)⟧')).mp
  simp only [Category.assoc, Linear.comp_units_smul, Linear.units_smul_comp]
  rw [← Category.assoc s, hn, Category.assoc]
  rw [← (shiftFunctor D (1 : ℤ)).map_comp k (t⟦n⟧'), ← (shiftFunctor D (1 : ℤ)).map_comp,
    he, CategoryTheory.Functor.map_comp, ← Category.assoc, h, hh, ht,
    ← (shiftFunctor D n).map_comp_assoc (a.app (P.obj M)) (t⟦(1 : ℤ)⟧'), h]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
