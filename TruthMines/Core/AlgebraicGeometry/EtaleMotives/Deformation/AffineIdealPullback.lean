/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineIdealSheafPullback
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ClosedConeBaseChange

/-! # Base change of the closed centre
The centre is the scheme-theoretic pullback under an arbitrary morphism. -/

open CategoryTheory _root_.AlgebraicGeometry Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}}

namespace ChangeAmbient
open CategoryTheory.Limits
variable (f : Y ⟶ X) (I : X.IdealSheafData)

/-- The single projection of centres, for arbitrary morphisms, including open immersions. -/
abbrev centerMap := (I.comapIso f).hom ≫ pullback.snd f I.subschemeι

theorem centerCartesian :
    IsPullback ((I.comap f).subschemeι) (centerMap f I) f I.subschemeι := by
  apply IsPullback.of_iso_pullback _ (I.comapIso f)
  · exact I.comapIso_hom_fst f
  · rfl
  · constructor
    rw [← I.comapIso_hom_fst f,Category.assoc,pullback.condition]
    rfl

end ChangeAmbient

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
