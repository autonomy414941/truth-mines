/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonInteriorDensityHarnack
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatLiftDensityGradientL5
import Mathlib.Tactic

/-! # Isometric sections of the actual physical radial density charts

The signed extensions of the regular density profiles are smooth and
even in each radial coordinate. Thus restriction along these linear
sections recovers the actual signed scalar profile on the entire plane,
not merely its values off the radial axes.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def densityMeridianSection4:E₂→L[ℝ]E₄:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 0,0,0,z 1]
    map_add':=by intro x y;ext i;fin_cases i <;> simp
    map_smul':=by intro a z;ext i;fin_cases i <;> simp}:E₂→ₗ[ℝ]E₄).toContinuousLinearMap

def densityMeridianSection6:E₂→L[ℝ]Euclidean 6:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 0,0,0,z 1,0,0]
    map_add':=by intro x y;ext i;fin_cases i <;> simp
    map_smul':=by intro a z;ext i;fin_cases i <;> simp}:E₂→ₗ[ℝ]Euclidean 6).toContinuousLinearMap

theorem densityMeridianSection4_norm (z:E₂):‖densityMeridianSection4 z‖=‖z‖:=by
  have E:‖densityMeridianSection4 z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,Fin.sum_univ_two]
    simp [densityMeridianSection4,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (densityMeridianSection4 z),norm_nonneg z]

theorem densityMeridianSection6_norm (z:E₂):‖densityMeridianSection6 z‖=‖z‖:=by
  have E:‖densityMeridianSection6 z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_six,Fin.sum_univ_two]
    simp [densityMeridianSection6,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (densityMeridianSection6 z),norm_nonneg z]

theorem densityMeridianSection4_opNorm:‖densityMeridianSection4‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [densityMeridianSection4_norm,one_mul]

theorem densityMeridianSection6_opNorm:‖densityMeridianSection6‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [densityMeridianSection6_norm,one_mul]

theorem densityMeridianSection4_radialPoint (z:E₂):
    radialPoint4 (densityMeridianSection4 z)=(|z 0|,z 1):=by
  have he:‖radialProj4 (densityMeridianSection4 z)‖^2=(z 0)^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp [radialProj4_apply,densityMeridianSection4,Real.norm_eq_abs,sq_abs]
  apply Prod.ext
  · change ‖radialProj4 (densityMeridianSection4 z)‖=|z 0|
    nlinarith [he,sq_abs (z 0),abs_nonneg (z 0),norm_nonneg (radialProj4 (densityMeridianSection4 z))]
  · rfl

theorem densityMeridianSection6_radialPoint (z:E₂):
    radialPoint6 (densityMeridianSection6 z)=(|z 0|,|z 1|):=by
  have he:‖radialProj6Left (densityMeridianSection6 z)‖^2=(z 0)^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp [radialProj6Left_apply,densityMeridianSection6,Real.norm_eq_abs,sq_abs]
  have hf:‖radialProj6Right (densityMeridianSection6 z)‖^2=(z 1)^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp [radialProj6Right_apply,densityMeridianSection6,Real.norm_eq_abs,sq_abs]
  apply Prod.ext
  · change ‖radialProj6Left (densityMeridianSection6 z)‖=|z 0|
    nlinarith [he,sq_abs (z 0),abs_nonneg (z 0),norm_nonneg (radialProj6Left (densityMeridianSection6 z))]
  · change ‖radialProj6Right (densityMeridianSection6 z)‖=|z 1|
    nlinarith [hf,sq_abs (z 1),abs_nonneg (z 1),norm_nonneg (radialProj6Right (densityMeridianSection6 z))]

theorem densityMeridianSection4_projection (z:E₂)(hz:0≤z 0):
    radialSignedFlatProjection 1 (densityMeridianSection4 z)=z:=by
  rw [radialSignedFlatProjection4_eq,densityMeridianSection4_radialPoint,abs_of_nonneg hz]
  ext i;fin_cases i <;> rfl

theorem densityMeridianSection6_projection (z:E₂)(hz:0≤z 0)(hz':0≤z 1):
    doubleRadialFlatProjection 1 1 (densityMeridianSection6 z)=z:=by
  rw [doubleRadialFlatProjection6_eq,densityMeridianSection6_radialPoint,abs_of_nonneg hz,abs_of_nonneg hz']
  ext i;fin_cases i <;> rfl

theorem densityMeridianSection4_horizonCenter (c:ℝ):
    densityMeridianSection4 (microscopicEuclidean (0,c))=nativeOpenHorizonCenter4 c:=by
  ext i;fin_cases i <;> rfl

theorem densityMeridianSection4_distance (x y:E₂):
    dist (densityMeridianSection4 x) (densityMeridianSection4 y)=dist x y:=by
  rw [dist_eq_norm,dist_eq_norm,←map_sub,densityMeridianSection4_norm]

theorem densityMeridianSection6_distance (x y:E₂):
    dist (densityMeridianSection6 x) (densityMeridianSection6 y)=dist x y:=by
  rw [dist_eq_norm,dist_eq_norm,←map_sub,densityMeridianSection6_norm]

theorem cornerPhysicalDensityMeridian_eq (S:Space)(right north:Bool)(z:E₂):
    cornerPhysicalDensityLift6 S right north (densityMeridianSection6 z)=
      cornerPhysicalDensityProfile S right north (z 0,z 1):=by
  change cornerPhysicalDensityProfile S right north (radialPoint6 (densityMeridianSection6 z))=_
  rw [densityMeridianSection6_radialPoint]
  have he:=cornerPhysicalDensityProfile_even S right north
  rcases le_total 0 (z 0) with hx|hx <;> rcases le_total 0 (z 1) with hy|hy
  · rw [abs_of_nonneg hx,abs_of_nonneg hy]
  · rw [abs_of_nonneg hx,abs_of_nonpos hy,he.2]
  · rw [abs_of_nonpos hx,abs_of_nonneg hy,he.1]
  · rw [abs_of_nonpos hx,abs_of_nonpos hy,he.1,he.2]

theorem axisPhysicalDensityMeridian_eq (S:Space)(north:Bool)(c:ℝ)(z:E₂):
    axisPhysicalDensityLift4 S north c (densityMeridianSection4 z)=
      axisPhysicalDensityProfile S north c (z 0,z 1):=by
  change axisPhysicalDensityProfile S north c (radialPoint4 (densityMeridianSection4 z))=_
  rw [densityMeridianSection4_radialPoint]
  rcases le_total 0 (z 0) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,axisPhysicalDensityProfile_even]

theorem horizonPhysicalDensityMeridian_eq (S:Space)(right:Bool)(z:E₂):
    horizonDensityLift4 S right (densityMeridianSection4 z)=
      horizonDensityProfile S right (z 0,z 1):=by
  change horizonDensityProfile S right (radialPoint4 (densityMeridianSection4 z))=_
  rw [densityMeridianSection4_radialPoint]
  rcases le_total 0 (z 0) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,horizonDensityProfile_even]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
