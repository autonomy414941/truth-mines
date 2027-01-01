/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! # Sectionwise surjectivity of quotients on affine opens

The affine quasi-coherent equivalence, not an assumption that every
sheaf epimorphism is surjective on global sections, gives these lifts.
-/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem sections_epi_on_spec {R : CommRingCat.{u}} {E F : (Spec R).Modules}
    [E.IsQuasicoherent] [F.IsQuasicoherent] (q : E ⟶ F) [Epi q] :
    Function.Surjective (q.app ⊤) := by
  let P := SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf
  let E' : P.FullSubcategory := ⟨E,inferInstanceAs (E.IsQuasicoherent)⟩
  let F' : P.FullSubcategory := ⟨F,inferInstanceAs (F.IsQuasicoherent)⟩
  let α : E' ⟶ F' := P.homMk q
  have : Epi α := P.ι.epi_of_epi_map (inferInstanceAs (Epi q))
  let G := (tildeEquiv (R := R)).inverse
  have : Epi (G.map α) := inferInstance
  exact (ModuleCat.epi_iff_surjective (G.map α)).mp this

/-- An epimorphism between quasi-coherent sheaves is surjective on the
sections of each affine open, even if the entire base is not affine. -/
theorem surjective_on_affine_of_epi {X : Scheme.{u}} {E F : X.Modules}
    [E.IsQuasicoherent] [F.IsQuasicoherent] (q : E ⟶ F) [Epi q] (U : X.affineOpens) :
    Function.Surjective (q.app U.val) := by
  let j := U.property.isoSpec.inv ≫ U.val.ι
  let G := Scheme.Modules.restrictFunctor j
  let I := Scheme.Modules.restrictFunctorIsoPullback j
  have : Epi (G.map q) := by
    have : Epi ((I.inv.app E) ≫ G.map q) := by
      rw [← I.inv.naturality q]
      infer_instance
    exact epi_of_epi (I.inv.app E) (G.map q)
  have H := sections_epi_on_spec (G.map q)
  change Function.Surjective (q.app (j ''ᵁ ⊤)) at H
  have he : (j ''ᵁ ⊤) = U.val := j.image_top_eq_opensRange.trans
    ((Scheme.Hom.opensRange_comp_of_isIso _ _).trans U.val.opensRange_ι)
  rwa [he] at H
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
