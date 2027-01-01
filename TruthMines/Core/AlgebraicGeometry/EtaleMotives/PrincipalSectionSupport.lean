/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SupportedCartierOpen

/-! # The scheme-theoretic zero fibre of a function as a section of the trivial line -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
local notation "O" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)

theorem scalarLineRankOne : IsRankOneSchemeModule O := isRankOneSchemeModule_of_globalFrame (Iso.refl _)

def scalarLineSection (a : Γ(X,⊤)) : Γ(O,⊤) := a

theorem principalSectionZeroIdeal (a : Γ(X,⊤)) :
    sectionZeroIdeal (scalarLineRankOne (X := X)) (scalarLineSection a) =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {a}) := by
  apply idealSheaf_eq_of_comap_cover (fun _ : X ↦ (⊤ : X.Opens)) (fun x ↦ ⟨x,trivial⟩)
  intro x
  let U : X.Opens := ⊤
  let e : RationalFrame O := ⟨U,⟨x,trivial⟩,restrictGlobalModuleFrame (Iso.refl O) U⟩
  rw [sectionZeroIdeal_restrict_frame (scalarLineRankOne (X := X)) _ e le_rfl,globalIdeal_comap,
    Ideal.map_span,Set.image_singleton,openSectionIdeal]
  apply congrArg Scheme.IdealSheafData.ofIdealTop
  apply congrArg (fun b : Γ(U.toScheme,⊤) ↦ Ideal.span {b})
  have he : sectionFrameCoordinate e (scalarLineSection a) U le_rfl = a := by
    change X.presheaf.map (𝟙 (op (⊤ : X.Opens))) a = a
    simp
  rw [he]
  change U.topIso.inv a = U.ι.appTop a
  rw [Scheme.Opens.ι_appTop,Scheme.Opens.topIso_inv]
  rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
