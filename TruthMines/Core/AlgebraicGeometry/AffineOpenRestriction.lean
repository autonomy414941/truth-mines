/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Restriction between affine open charts

For an inclusion of affine opens, restriction of sections induces the inclusion
between their spectra and is flat. These facts do not depend on a glued family. -/

open AlgebraicGeometry CategoryTheory

@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction

universe u
variable {X : Scheme.{u}}

/-- The restriction of the structure sheaf along an inclusion of affine opens. -/
def affineRestriction {U V : X.affineOpens} (h : U ≤ V) : Γ(X,V.1) ⟶ Γ(X,U.1) :=
  X.presheaf.map (homOfLE (show U.1 ≤ V.1 from h)).op

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Under the canonical affine charts, the spectrum of restriction is the inclusion. -/
theorem specMap_affineRestriction {U V : X.affineOpens} (h : U ≤ V) :
    Spec.map (affineRestriction h) ≫ V.2.isoSpec.inv =
      U.2.isoSpec.inv ≫ X.homOfLE h := by
  rw [← cancel_epi U.2.isoSpec.hom]
  simp only [← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  change (U.1.toSpecΓ ≫ Spec.map (X.presheaf.map _)) ≫ V.2.isoSpec.inv = _
  rw [Scheme.Opens.toSpecΓ_SpecMap_presheaf_map,Category.assoc,IsAffineOpen.toSpecΓ_isoSpec_inv,Category.comp_id]

/-- Restricting to a smaller affine open is flat on coordinate rings. -/
theorem flat_affineRestriction {U V : X.affineOpens} (h : U ≤ V) :
    (affineRestriction h).hom.Flat := by
  have hh := Scheme.Hom.flat_appLE (𝟙 X) V.property U.property (show U.val ≤ (𝟙 X) ⁻¹ᵁ V.val from h)
  simpa [Scheme.Hom.appLE,affineRestriction,Category.id_comp] using hh

end TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction
