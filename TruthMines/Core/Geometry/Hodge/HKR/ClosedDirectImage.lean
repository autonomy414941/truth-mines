module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Exact direct image of modules under a closed immersion

The direct image on structure modules is exact for arbitrary coefficients:
the abelian stalks on the closed subset are the original stalks, and those
off it vanish. No affine or quasi-coherent reduction is used.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.Presheaf

namespace TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

universe u

/-- Forgetting the scalar action preserves finite colimits of scheme modules.
Compute the colimit as the associated sheaf of the presheaf-module colimit. -/
theorem forgetModuleSheaf_preservesFiniteColimits (X : Scheme.{u}) :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf) := by
  let R := X.ringCatSheaf
  let A := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
  let U := SheafOfModules.toSheaf.{u} R
  let B := SheafOfModules.forget.{u} R
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  have ce : B ⋙ A ≅ 𝟭 _ := asIso adj.counit
  have e := PresheafOfModules.sheafificationCompToSheaf.{u} (𝟙 R.obj)
  constructor
  intro J _ _
  constructor
  intro K
  let K' := K ⋙ B
  have : PreservesColimit K' (A ⋙ U) := preservesColimit_of_natIso K' e.symm
  have : PreservesColimit (K' ⋙ A) U :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves A (colimit.isColimit K'))
      (isColimitOfPreserves (A ⋙ U) (colimit.isColimit K'))
  exact preservesColimit_of_iso_diagram U ((Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft K ce ≪≫ K.rightUnitor)

variable {X Y : Scheme.{u}}

private abbrev stalks (X : Scheme.{u}) (p : X) : X.Modules ⥤ Ab.{u} :=
  Scheme.Modules.toPresheaf X ⋙ stalkFunctor Ab p

private def stalkPushMap (f : X ⟶ Y) (x : X) :
    Scheme.Modules.pushforward f ⋙ stalks Y (f x) ⟶ stalks X x where
  app M := M.presheaf.stalkPushforward Ab f.base x
  naturality {M N} h := by
    apply stalk_hom_ext
    intro V hxV
    simp only [Functor.comp_map, Category.assoc]
    change (((f.base _* M.presheaf).germ V (f x) hxV) ≫
        (stalkFunctor Ab (f x)).map (((Scheme.Modules.pushforward f).map h).mapPresheaf) ≫
          N.presheaf.stalkPushforward Ab f.base x) =
      ((f.base _* M.presheaf).germ V (f x) hxV) ≫
        M.presheaf.stalkPushforward Ab f.base x ≫ (stalkFunctor Ab x).map h.mapPresheaf
    simp

private theorem outsideStalkZero (f : X ⟶ Y) [IsClosedImmersion f]
    (M : X.Modules) {y : Y} (hy : y ∉ Set.range f) :
    IsZero ((stalks Y y).obj ((Scheme.Modules.pushforward f).obj M)) := by
  let P := (Scheme.Modules.pushforward f).obj M
  let O : Y.Opens := ⟨(Set.range f)ᶜ, f.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  rw [IsZero.iff_id_eq_zero]
  apply stalk_hom_ext
  intro V hyV
  change P.presheaf.germ V y hyV ≫ 𝟙 _ = _ ≫ 0
  rw [Category.comp_id, comp_zero]
  let W := V ⊓ O
  have hyW : y ∈ W := ⟨hyV, hy⟩
  have he : f ⁻¹ᵁ W = ⊥ := by
    ext x
    change (f x ∈ V ∧ f x ∉ Set.range f) ↔ False
    simp
  have hT := (TopCat.Sheaf.isTerminalOfEqEmpty
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) he)
  have hz : IsZero (P.presheaf.obj (op W)) :=
    (IsZero.iff_id_eq_zero _).2 (hT.hom_ext _ _)
  rw [← P.presheaf.germ_res (homOfLE (inf_le_left : W ≤ V)) y hyW]
  rw [hz.eq_of_src (P.presheaf.germ W y hyW) 0, comp_zero]

/-- Direct image along an actual closed immersion preserves exact complexes
in the abelian category of all sheaves of modules. -/
@[no_expose]
theorem closedPushforward_preservesHomology (f : X ⟶ Y) [IsClosedImmersion f] :
    (Scheme.Modules.pushforward f).PreservesHomology := by
  let U (T : Scheme.{u}) := SheafOfModules.toSheaf.{u} T.ringCatSheaf
  have h₁ := forgetModuleSheaf_preservesFiniteColimits X
  have h₂ := forgetModuleSheaf_preservesFiniteColimits Y
  apply ((Scheme.Modules.pushforward f).exact_tfae.out 1 2).mp
  intro K hex
  apply ((K.map (Scheme.Modules.pushforward f)).exact_map_iff_of_faithful (U Y)).mp
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro y
  by_cases h : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := h
    let α := stalkPushMap f x
    have each (M : X.Modules) : IsIso (α.app M) :=
      TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
        f.isClosedEmbedding.isInducing M.presheaf x
    have : IsIso α := NatTrans.isIso_iff_isIso_app.mpr each
    let e := asIso α
    have h' := ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (K.map (U X))).mp
      (hex.map (U X))) x
    exact ShortComplex.exact_of_iso (K.mapNatIso e.symm) h'
  · apply ShortComplex.exact_of_isZero_X₂
    exact outsideStalkZero f K.X₂ h

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR
