module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.LeftResolution
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Projective resolutions before sheafification

Module presheaves admit projective resolutions which remain projective on
every chart. This assertion concerns presheaves, not sheaves: the latter
need not have enough projectives. It allows comparison with the actual
chartwise two-sided Hochschild bar before descent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite PresheafOfModules

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

variable {C : Type u} [SmallCategory.{u} C] (R : Cᵒᵖ ⥤ RingCat.{u})

/-- Free presheaves on representables are projective by evaluation:
epimorphisms of module presheaves are surjective at every object. -/
theorem freeRepresentable_projective (U : C) : Projective ((free R).obj (yoneda.obj U)) where
  factors h f _ := by
    obtain ⟨m, hm⟩ := PresheafOfModules.surjective_of_epi f (op U) (freeYonedaEquiv h)
    exact ⟨freeYonedaEquiv.symm m, freeYonedaEquiv.injective (by
      rw [freeYonedaEquiv_comp, Equiv.apply_symm_apply, hm])⟩

/-- The canonical presentation by all local sections supplies enough
projective module presheaves. No generators are postulated. -/
theorem modulePresheaf_enoughProjectives : EnoughProjectives (PresheafOfModules.{u} R) where
  presentation M := by
    have (m : M.Elements) : Projective m.freeYoneda := freeRepresentable_projective R m.1.unop
    exact ⟨⟨M.freeYonedaCoproduct, M.fromFreeYonedaCoproduct⟩⟩

/-- Evaluation of a projective module presheaf remains projective, since
it is a retract of a coproduct of ordinary free modules on hom-sets. -/
theorem projectiveEvaluation (U : Cᵒᵖ) (M : PresheafOfModules.{u} R) [Projective M] :
    Projective (M.obj U) := by
  let E := evaluation R U
  let r : Retract M M.freeYonedaCoproduct :=
    ⟨Projective.factorThru (𝟙 M) M.fromFreeYonedaCoproduct, M.fromFreeYonedaCoproduct, by simp⟩
  have (m : M.Elements) : Projective (E.obj m.freeYoneda) :=
    inferInstanceAs (Projective ((ModuleCat.free (R.obj U)).obj ((yoneda.obj m.1.unop).obj U)))
  have : Projective (E.obj M.freeYonedaCoproduct) :=
    Projective.of_iso (PreservesCoproduct.iso E (Elements.freeYoneda (M := M))).symm inferInstance
  exact (r.map E).projective

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
