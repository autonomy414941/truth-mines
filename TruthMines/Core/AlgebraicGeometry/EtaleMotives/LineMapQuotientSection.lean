/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RingedSitePicardTensor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleChowClass

/-! # A map of invertible sheaves as a section of their quotient line

The construction uses an actual tensor inverse of the domain in the
Zariski site Picard group. No global trivialization of either line is
assumed. The first Chow class is the difference of the two classes. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X : Scheme.{u}} {A B : X.Modules}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An inverse of this specific line as an actual tensor sheaf. -/
structure SchemeLineInverse (A : X.Modules) where
  dual : X.Modules
  line : IsRankOneSchemeModule dual
  pairing : sheafTensor X.sheaf A dual ≅ SheafOfModules.unit X.ringCatSheaf

/-- Existence is the true tensor-invertibility theorem on the Zariski site. -/
def schemeLineInverseOf (hA : IsRankOneSchemeModule A) : SchemeLineInverse A := by
  let L : SiteLineBundle X.sheaf := ⟨A,(locallyInhabited_frame_iff_scheme A).mpr hA⟩
  let N := (siteLineBundle_tensor_inverse X.sheaf L).choose
  exact ⟨N.1,(locallyInhabited_frame_iff_scheme N.1).mp N.2,(siteLineBundle_tensor_inverse X.sheaf L).choose_spec.some⟩

namespace SchemeLineInverse
variable (D : SchemeLineInverse A)

/-- The quotient B⊗A⁻¹, used only for maps of genuine lines. -/
abbrev quotient (B : X.Modules) : X.Modules := sheafTensor X.sheaf B D.dual

/-- A line map defines a regular global section of B⊗A⁻¹. -/
def mapSection (b : A ⟶ B) : Γ(D.quotient B,⊤) :=
  (D.pairing.inv ≫ sheafTensorMap X.sheaf b (𝟙 D.dual)).val.app (op ⊤) (1 : Γ(X,⊤))

theorem quotient_chowClass [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
    (δ : CycleDimensionFunction X) (hA : IsRankOneSchemeModule A) (hB : IsRankOneSchemeModule B) :
    lineBundleChowClass δ (isRankOneSchemeModule_tensor hB D.line) =
      lineBundleChowClass δ hB - lineBundleChowClass δ hA := by
  have hz : lineBundleChowClass δ (isRankOneSchemeModule_tensor hA D.line) = 0 :=
    lineBundleChowClass_of_globalFrame δ D.pairing.symm
  rw [lineBundleChowClass_tensor δ hA D.line] at hz
  rw [lineBundleChowClass_tensor δ hB D.line]
  rw [eq_sub_iff_add_eq,add_assoc,add_comm (lineBundleChowClass δ D.line) _,hz,add_zero]

end SchemeLineInverse
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
