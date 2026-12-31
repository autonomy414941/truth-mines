module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.HomCongr

/-! # Detecting an adjunction counit on fibres

For a commuting square of right adjoints into a category of point objects,
the mate on a fibre determines the counit on that fibre. This is applied
to the actual stalk and direct-image functors of module sheaves.
-/

@[expose] public section

open CategoryTheory

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

variable {C D P Q : Type*} [Category* C] [Category* D] [Category* P] [Category* Q]
  {F : C ⥤ D} {G : D ⥤ C} (A : F ⊣ G)
  {U : C ⥤ P} {V : P ⥤ C} (B : U ⊣ V)
  {T : D ⥤ Q} {W : Q ⥤ D} (E : T ⊣ W)
  {H : Q ⥤ P} (k : W ⋙ G ≅ H ⋙ V)

/-- A fully faithful restriction of stalk scalars and an invertible
direct-image stalk map force the pullback/direct-image counit to be
invertible after taking the source stalk. -/
theorem isIso_fiber_counit_of_mate (M : D) [H.Full] [H.Faithful]
    (b : U.obj (G.obj M) ⟶ H.obj (T.obj M)) [IsIso b]
    (hb : B.homEquiv _ _ b = G.map (E.unit.app M) ≫ k.hom.app (T.obj M)) :
    IsIso (T.map (A.counit.app M)) := by
  apply isIso_of_coyoneda_map_bijective
  intro N
  let e : (T.obj (F.obj (G.obj M)) ⟶ N) ≃ (U.obj (G.obj M) ⟶ H.obj N) :=
    (E.homEquiv _ _).trans ((A.homEquiv _ _).trans
      ((Iso.homCongr (Iso.refl _) (k.app N)).trans (B.homEquiv _ _).symm))
  let v : (T.obj M ⟶ N) ≃ (U.obj (G.obj M) ⟶ H.obj N) :=
    (Functor.FullyFaithful.ofFullyFaithful H).homEquiv.trans
      (Iso.homCongr (asIso b).symm (Iso.refl _))
  have hw (z : T.obj M ⟶ N) : e (T.map (A.counit.app M) ≫ z) = v z := by
    apply (B.homEquiv _ _).injective
    change B.homEquiv _ _ ((B.homEquiv _ _).symm _) = B.homEquiv _ _ (_ ≫ _ ≫ 𝟙 _)
    rw [Equiv.apply_symm_apply, Category.comp_id]
    change 𝟙 _ ≫ A.homEquiv _ _ (E.homEquiv _ _ (T.map (A.counit.app M) ≫ z)) ≫
      k.hom.app N = B.homEquiv _ _ (b ≫ H.map z)
    rw [Category.id_comp, E.homEquiv_naturality_left, A.homEquiv_naturality_right,
      B.homEquiv_naturality_right, hb]
    have hc : A.homEquiv _ _ (A.counit.app M) = 𝟙 _ := by
      rw [← A.homEquiv_symm_id]; exact Equiv.apply_symm_apply _ _
    rw [hc, Category.id_comp, E.homEquiv_unit, G.map_comp, Category.assoc, Category.assoc]
    exact congrArg (G.map (E.unit.app M) ≫ ·) (k.hom.naturality z)
  have hv : (fun z : T.obj M ⟶ N => T.map (A.counit.app M) ≫ z) = fun z => e.symm (v z) := by
    funext z
    exact e.eq_symm_apply.mpr (hw z)
  exact hv ▸ e.symm.bijective.comp v.bijective

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
