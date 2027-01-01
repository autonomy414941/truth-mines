/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.ExceptionalMarkedSection
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletedTimeCoordinates
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveScalarFunctions
/-! # Affine coordinates for the ideal-valued time
The positive parameter on the completed exceptional component is checked
against the pullback of the original affine coordinate as a function on
the whole blowup chart, before passing to the exceptional fibre. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
local notation "J" => I.map (infinitySection X)
local notation "K" => I.map (axisZero X)
local notation "L" => center (I.ideal U)
local notation "o" => affineBlowupInInfinity I
local notation "B" => infinityReesChart I U
local notation "D" => divisorInBlowup J
local notation "Z" => exceptionalEmbedding L

/-- Factorization of the normalized polynomial chart through the open
time patch. This is a Cartesian lift on schemes. -/
def affineTimeReesChart : overAffine L ⟶ scheme K :=
  (flat_base_change J (infinityChart X)).lift B (blowupProjection L ≫ ambientTimeChart U)
    ((infinityReesChart_over I U).trans (Category.assoc _ _ _).symm) ≫
      (eqToIso (congrArg scheme (infinityCenter_chart I).symm)).inv

@[reassoc] theorem affineTimeReesChart_infinity :
    affineTimeReesChart I U ≫ o = B := by
  let f := (flat_base_change J (infinityChart X)).lift B (blowupProjection L ≫ ambientTimeChart U)
    ((infinityReesChart_over I U).trans (Category.assoc _ _ _).symm)
  let e := eqToIso (congrArg scheme (infinityCenter_chart I).symm)
  change (f ≫ e.inv) ≫ (e.hom ≫ baseChangeMap J (infinityChart X)) = B
  rw [Category.assoc,Iso.inv_hom_id_assoc]; exact (flat_base_change J (infinityChart X)).lift_fst ..

@[reassoc] theorem affineTimeReesChart_over :
    affineTimeReesChart I U ≫ projection K = blowupProjection L ≫ ambientTimeChart U := by
  apply (cancel_mono (infinityChart X)).1
  rw [Category.assoc,←affineTimeBlowup_over,←Category.assoc,affineTimeReesChart_infinity,
    infinityReesChart_over,Category.assoc]

instance affineTimeReesChart_open : IsOpenImmersion (affineTimeReesChart I U) := by
  have h : IsOpenImmersion (affineTimeReesChart I U ≫ o) := by rw [affineTimeReesChart_infinity]; infer_instance
  exact IsOpenImmersion.of_comp (affineTimeReesChart I U) o

theorem affineTimeReesChart_ideal :
    (divisorInBlowup K).ker.comap (affineTimeReesChart I U) = (Z).ker := by
  rw [←affineExceptionalKer,←Scheme.IdealSheafData.comap_comp,affineTimeReesChart_infinity]
  exact ker_comap_open_square D Z (exceptionalOnInfinityChart I U) B (exceptionalOnInfinityChart_square I U)

@[reassoc] theorem completedChart_toAffineTime :
    completedConeChart I U ≫ exceptionalToAffineTimeBlowup I =
      ((projectiveCompletionIso (I.ideal U)).inv ≫ Z) ≫ affineTimeReesChart I U := by
  apply (cancel_mono o).1
  simp only [Category.assoc,exceptionalToAffineTimeBlowup_over,affineTimeReesChart_infinity,
    completedConeChart,exceptionalOnInfinityChart_over]

theorem ambientTimeChart_coordinate (V : X.affineOpens) :
    (ambientTimeChart V).appTop (localTimeCoordinate X) =
      (Scheme.ΓSpecIso (.of (Polynomial Γ(X,V.val)))).inv Polynomial.X := by
  simp only [ambientTimeChart,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,localTimeCoordinate,
    AffineSpace.map_appTop_coord,ChowPush.ProjectiveLine.nativeAffineIso_inv_coord]

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
