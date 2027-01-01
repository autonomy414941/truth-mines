/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.AffineIdealPullback
public import Mathlib.AlgebraicGeometry.AffineSpace

/-! # The closed centre at time zero in the relative affine line

The centre is the scheme-theoretic image of the given closed subscheme
under the actual zero section. Its base change is the corresponding centre
for the inverse-image ideal, even for a nonflat morphism. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity

universe u
variable {X Y : Scheme.{u}}

/-- The time-zero section of the relative affine line. -/
def axisZero (X : Scheme.{u}) : X ⟶ 𝔸(PUnit.{u+1}; X) :=
  AffineSpace.homOfVector (𝟙 X) (fun _ ↦ 0)

@[reassoc (attr := simp)]
theorem axisZero_over (X : Scheme.{u}) : axisZero X ≫ 𝔸(PUnit.{u+1}; X) ↘ X = 𝟙 X :=
  AffineSpace.homOfVector_over _ _

@[simp]
theorem axisZero_coordinate (X : Scheme.{u}) (i : PUnit.{u+1}) :
    (axisZero X).appTop (AffineSpace.coord X i) = 0 :=
  AffineSpace.homOfVector_appTop_coord _ _ _

instance axisZero_closed (X : Scheme.{u}) : IsClosedImmersion (axisZero X) := by
  have : IsClosedImmersion (axisZero X ≫ 𝔸(PUnit.{u+1}; X) ↘ X) := by rw [axisZero_over]; infer_instance
  exact IsClosedImmersion.of_comp (axisZero X) (𝔸(PUnit.{u+1}; X) ↘ X)

@[reassoc]
theorem axisZero_natural (f : Y ⟶ X) :
    axisZero Y ≫ AffineSpace.map PUnit.{u+1} f = f ≫ axisZero X := by
  apply AffineSpace.hom_ext
  · simp
  · intro i
    simp

theorem axisZero_square (f : Y ⟶ X) :
    IsPullback (axisZero Y) f (AffineSpace.map PUnit.{u+1} f) (axisZero X) := by
  apply IsPullback.of_right (t := (AffineSpace.isPullback_map (n := PUnit.{u+1}) f).flip)
    _ (axisZero_natural f)
  simp only [axisZero_over]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- The closed subscheme at time zero is preserved by every base change. -/
theorem axisCenter_baseChange (I : X.IdealSheafData) (f : Y ⟶ X) :
    (I.map (axisZero X)).comap (AffineSpace.map PUnit.{u+1} f) = (I.comap f).map (axisZero Y) := by
  let S := (ChangeAmbient.centerCartesian f I).paste_horiz (axisZero_square f)
  change ((I.subschemeι ≫ axisZero X).ker).comap _ = ((I.comap f).subschemeι ≫ axisZero Y).ker
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← S.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso]

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
