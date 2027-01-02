/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeConcreteFiniteRadialLift
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalDensityMeridians
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticSignedRegularC1
import Mathlib.Tactic

/-! # Finite-order meridional restriction of the actual radial lifts

The true Euclidean meridians are linear isometries. The bounded
Hölder affine restriction has a uniform norm, including a translated
ordinary-axis center. Actual local evenness identifies the signed
plane values with the nonnegative radial coordinates; no regularity
of the original field outside the matched ball is needed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped NNReal ContDiff Topology
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "E₇" => EuclideanSpace ℝ (Fin 7)
local notation "E₈" => EuclideanSpace ℝ (Fin 8)

private theorem meridian_opNorm {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (J:E₂→L[ℝ]E)(hJ:∀z,‖J z‖=‖z‖):‖J‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z;rw [hJ,one_mul]

/-- Actual double radial signed meridional restriction. -/
theorem finiteLocal_doubleRadial_restrict
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (J:E₂→L[ℝ]E)(hJ:∀z,‖J z‖=‖z‖)
    (P:E→OrbitPlane)(hP:∀z:E₂,P (J z)=(|z 0|,|z 1|))
    {m:ℕ}{α:ℝ≥0}(hα₁:α≤1)(F:OrbitPlane→ℝ)(b:ℝ)
    (hx:∀d s,|d|≤b→|s|≤b→F (-d,s)=F (d,s))
    (hy:∀d s,|d|≤b→|s|≤b→F (d,-s)=F (d,s))
    (V:BoundedHolder E ℝ m α)(hV:EqOn V (F∘P) (closedBall 0 b)):
    ∃W:BoundedHolder E₂ ℝ m α,EqOn W (F∘euclideanPlane) (closedBall 0 b)∧
      ‖W‖≤2*‖V‖:=by
  let W:=BoundedHolder.affineHolder J 0 (meridian_opNorm J hJ) hα₁ V
  refine ⟨W,?_,BoundedHolder.norm_affineHolder_le _ _ _ _ _⟩
  intro z hz
  have hzb:‖z‖≤b:=by simpa only [mem_closedBall,dist_zero_right] using hz
  have hd:|z 0|≤b:=(microscopic_coordinate_abs_le z 0).trans hzb
  have hs:|z 1|≤b:=(microscopic_coordinate_abs_le z 1).trans hzb
  have hJz:J z∈closedBall 0 b:=by rw [mem_closedBall,dist_zero_right,hJ];exact hzb
  rw [show W z=V (J z) by rw [BoundedHolder.affineHolder_apply,add_zero],hV hJz]
  change F (P (J z))=F (euclideanPlane z)
  rw [hP,euclideanPlane_apply]
  have Hx:F (|z 0|,|z 1|)=F (z 0,|z 1|):=by
    rcases le_total 0 (z 0) with H|H
    · rw [abs_of_nonneg H]
    · rw [abs_of_nonpos H]
      exact hx _ _ hd (by simpa only [abs_abs] using hs)
  have Hy:F (z 0,|z 1|)=F (z 0,z 1):=by
    rcases le_total 0 (z 1) with H|H
    · rw [abs_of_nonneg H]
    · rw [abs_of_nonpos H]
      exact hy _ _ hd hs
  exact Hx.trans Hy

/-- Actual normal-first signed meridional restriction from a
centered lifted ball to the genuine translated planar ball. -/
theorem finiteLocal_singleRadial_restrict
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (J:E₂→L[ℝ]E)(hJ:∀z,‖J z‖=‖z‖)
    (P:E→OrbitPlane)(hP:∀z:E₂,P (J z)=(|z 0|,z 1))
    {m:ℕ}{α:ℝ≥0}(hα₁:α≤1)(F:OrbitPlane→ℝ)(t b:ℝ)
    (he:∀d s,|d|≤b→|s-t|≤b→F (-d,s)=F (d,s))
    (V:BoundedHolder E ℝ m α)
    (hV:EqOn V (fun z=>F ((P z).1,t+(P z).2)) (closedBall 0 b)):
    ∃W:BoundedHolder E₂ ℝ m α,
      EqOn W (F∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) b)∧
      ‖W‖≤2*‖V‖:=by
  let c:=microscopicEuclidean (0,t)
  let W:=BoundedHolder.affineHolder J (-J c) (meridian_opNorm J hJ) hα₁ V
  refine ⟨W,?_,BoundedHolder.norm_affineHolder_le _ _ _ _ _⟩
  intro z hz
  let w:=z-c
  have hw:‖w‖≤b:=mem_closedBall.mp hz
  have hcoord0:w 0=z 0:=by simp [w,c,microscopicEuclidean]
  have hcoord1:w 1=z 1-t:=by simp [w,c,microscopicEuclidean]
  have hd:|z 0|≤b:=by rw [←hcoord0];exact (microscopic_coordinate_abs_le w 0).trans hw
  have hs:|z 1-t|≤b:=by rw [←hcoord1];exact (microscopic_coordinate_abs_le w 1).trans hw
  have hJw:J w∈closedBall 0 b:=by rw [mem_closedBall,dist_zero_right,hJ];exact hw
  have hWz:W z=V (J w):=by
    rw [BoundedHolder.affineHolder_apply]
    change V (J z+ -J c)=V (J (z-c))
    rw [map_sub,sub_eq_add_neg]
  rw [hWz,hV hJw]
  change F ((P (J w)).1,t+(P (J w)).2)=F (euclideanPlane z)
  rw [hP,hcoord0,hcoord1,euclideanPlane_apply,show t+(z 1-t)=z 1 by ring]
  rcases le_total 0 (z 0) with H|H
  · rw [abs_of_nonneg H]
  · rw [abs_of_nonpos H]
    exact he _ _ hd hs

/-- The literal Euclidean 22 signed meridian, with unused block
coordinates equal to zero. -/
def radialMeridianSection22:E₂→L[ℝ]E₄:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 0,0,z 1,0]
    map_add':=by intro x y;ext i;fin_cases i <;> simp
    map_smul':=by intro a z;ext i;fin_cases i <;> simp}:E₂→ₗ[ℝ]E₄).toContinuousLinearMap

theorem radialMeridianSection22_norm (z:E₂):‖radialMeridianSection22 z‖=‖z‖:=by
  have H:‖radialMeridianSection22 z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [radialMeridianSection22,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (radialMeridianSection22 z),norm_nonneg z]

theorem radialMeridianSection22_point (z:E₂):
    radialPoint22 (radialMeridianSection22 z)=(|z 0|,|z 1|):=by
  change (‖radialProj22Left (radialMeridianSection22 z)‖,‖radialProj22Right (radialMeridianSection22 z)‖)=_
  have H0:‖radialProj22Left (radialMeridianSection22 z)‖^2=(z 0)^2:=by
    rw [radialProj22Left_norm_sq];simp [radialMeridianSection22]
  have H1:‖radialProj22Right (radialMeridianSection22 z)‖^2=(z 1)^2:=by
    rw [radialProj22Right_norm_sq];simp [radialMeridianSection22]
  apply Prod.ext
  · change ‖radialProj22Left (radialMeridianSection22 z)‖=|z 0|
    nlinarith [H0,sq_abs (z 0),abs_nonneg (z 0),norm_nonneg (radialProj22Left (radialMeridianSection22 z))]
  · change ‖radialProj22Right (radialMeridianSection22 z)‖=|z 1|
    nlinarith [H1,sq_abs (z 1),abs_nonneg (z 1),norm_nonneg (radialProj22Right (radialMeridianSection22 z))]

/-- The literal Euclidean 26 signed meridian, with unused block
coordinates equal to zero. -/
def radialMeridianSection26:E₂→L[ℝ]E₈:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 0,0,z 1,0,0,0,0,0]
    map_add':=by intro x y;ext i;fin_cases i <;> simp
    map_smul':=by intro a z;ext i;fin_cases i <;> simp}:E₂→ₗ[ℝ]E₈).toContinuousLinearMap

theorem radialMeridianSection26_norm (z:E₂):‖radialMeridianSection26 z‖=‖z‖:=by
  have H:‖radialMeridianSection26 z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [radialMeridianSection26,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (radialMeridianSection26 z),norm_nonneg z]

theorem radialMeridianSection26_point (z:E₂):
    radialPoint26 (radialMeridianSection26 z)=(|z 0|,|z 1|):=by
  change (‖radialProj26Left (radialMeridianSection26 z)‖,‖radialProj26Right (radialMeridianSection26 z)‖)=_
  have H0:‖radialProj26Left (radialMeridianSection26 z)‖^2=(z 0)^2:=by
    rw [radialProj26Left_norm_sq];simp [radialMeridianSection26]
  have H1:‖radialProj26Right (radialMeridianSection26 z)‖^2=(z 1)^2:=by
    rw [radialProj26Right_norm_sq];simp [radialMeridianSection26]
  apply Prod.ext
  · change ‖radialProj26Left (radialMeridianSection26 z)‖=|z 0|
    nlinarith [H0,sq_abs (z 0),abs_nonneg (z 0),norm_nonneg (radialProj26Left (radialMeridianSection26 z))]
  · change ‖radialProj26Right (radialMeridianSection26 z)‖=|z 1|
    nlinarith [H1,sq_abs (z 1),abs_nonneg (z 1),norm_nonneg (radialProj26Right (radialMeridianSection26 z))]

/-- The literal Euclidean 61 signed meridian, with unused block
coordinates equal to zero. -/
def radialMeridianSection61:E₂→L[ℝ]E₇:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 0,0,0,0,0,0,z 1]
    map_add':=by intro x y;ext i;fin_cases i <;> simp
    map_smul':=by intro a z;ext i;fin_cases i <;> simp}:E₂→ₗ[ℝ]E₇).toContinuousLinearMap

theorem radialMeridianSection61_norm (z:E₂):‖radialMeridianSection61 z‖=‖z‖:=by
  have H:‖radialMeridianSection61 z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [radialMeridianSection61,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (radialMeridianSection61 z),norm_nonneg z]

theorem radialMeridianSection61_point (z:E₂):
    radialPoint61 (radialMeridianSection61 z)=(|z 0|,z 1):=by
  have H0:‖radialProj61 (radialMeridianSection61 z)‖^2=(z 0)^2:=by
    rw [radialProj61_norm_sq];simp [radialMeridianSection61]
  apply Prod.ext
  · change ‖radialProj61 (radialMeridianSection61 z)‖=|z 0|
    nlinarith [H0,sq_abs (z 0),abs_nonneg (z 0),norm_nonneg (radialProj61 (radialMeridianSection61 z))]
  · rfl

theorem finiteLocal_lift22_restrict {m:ℕ}{α:ℝ≥0}(hα₁:α≤1)(F:OrbitPlane→ℝ)(b:ℝ)
    (hx:∀d s,|d|≤b→|s|≤b→F (-d,s)=F (d,s))
    (hy:∀d s,|d|≤b→|s|≤b→F (d,-s)=F (d,s))
    (V:BoundedHolder E₄ ℝ m α)(hV:EqOn V (lift22 F) (closedBall 0 b)):
    ∃W:BoundedHolder E₂ ℝ m α,EqOn W (F∘euclideanPlane) (closedBall 0 b)∧‖W‖≤2*‖V‖:=
  finiteLocal_doubleRadial_restrict radialMeridianSection22 radialMeridianSection22_norm radialPoint22
    radialMeridianSection22_point hα₁ F b hx hy V hV

theorem finiteLocal_lift6_restrict {m:ℕ}{α:ℝ≥0}(hα₁:α≤1)(F:OrbitPlane→ℝ)(b:ℝ)
    (hx:∀d s,|d|≤b→|s|≤b→F (-d,s)=F (d,s))
    (hy:∀d s,|d|≤b→|s|≤b→F (d,-s)=F (d,s))
    (V:BoundedHolder E₆ ℝ m α)(hV:EqOn V (lift6 F) (closedBall 0 b)):
    ∃W:BoundedHolder E₂ ℝ m α,EqOn W (F∘euclideanPlane) (closedBall 0 b)∧‖W‖≤2*‖V‖:=
  finiteLocal_doubleRadial_restrict densityMeridianSection6 densityMeridianSection6_norm radialPoint6
    densityMeridianSection6_radialPoint hα₁ F b hx hy V hV

theorem finiteLocal_lift26_restrict {m:ℕ}{α:ℝ≥0}(hα₁:α≤1)(F:OrbitPlane→ℝ)(b:ℝ)
    (hx:∀d s,|d|≤b→|s|≤b→F (-d,s)=F (d,s))
    (hy:∀d s,|d|≤b→|s|≤b→F (d,-s)=F (d,s))
    (V:BoundedHolder E₈ ℝ m α)(hV:EqOn V (lift26 F) (closedBall 0 b)):
    ∃W:BoundedHolder E₂ ℝ m α,EqOn W (F∘euclideanPlane) (closedBall 0 b)∧‖W‖≤2*‖V‖:=
  finiteLocal_doubleRadial_restrict radialMeridianSection26 radialMeridianSection26_norm radialPoint26
    radialMeridianSection26_point hα₁ F b hx hy V hV

theorem finiteLocal_lift3_restrict {m:ℕ}{α:ℝ≥0}(hα₁:α≤1)(F:OrbitPlane→ℝ)(t b:ℝ)
    (he:∀d s,|d|≤b→|s-t|≤b→F (-d,s)=F (d,s))
    (V:BoundedHolder E₃ ℝ m α)(hV:EqOn V (lift3 (fun p=>F (p.1,t+p.2))) (closedBall 0 b)):
    ∃W:BoundedHolder E₂ ℝ m α,EqOn W (F∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) b)∧
      ‖W‖≤2*‖V‖:=
  finiteLocal_singleRadial_restrict staticRegularSection3 staticRegularSection3_norm radialPoint
    staticRegularSection3_radialPoint hα₁ F t b he V hV

theorem finiteLocal_lift4_restrict {m:ℕ}{α:ℝ≥0}(hα₁:α≤1)(F:OrbitPlane→ℝ)(t b:ℝ)
    (he:∀d s,|d|≤b→|s-t|≤b→F (-d,s)=F (d,s))
    (V:BoundedHolder E₄ ℝ m α)(hV:EqOn V (lift4 (fun p=>F (p.1,t+p.2))) (closedBall 0 b)):
    ∃W:BoundedHolder E₂ ℝ m α,EqOn W (F∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) b)∧
      ‖W‖≤2*‖V‖:=
  finiteLocal_singleRadial_restrict densityMeridianSection4 densityMeridianSection4_norm radialPoint4
    densityMeridianSection4_radialPoint hα₁ F t b he V hV

theorem finiteLocal_lift61_restrict {m:ℕ}{α:ℝ≥0}(hα₁:α≤1)(F:OrbitPlane→ℝ)(t b:ℝ)
    (he:∀d s,|d|≤b→|s-t|≤b→F (-d,s)=F (d,s))
    (V:BoundedHolder E₇ ℝ m α)(hV:EqOn V (lift61 (fun p=>F (p.1,t+p.2))) (closedBall 0 b)):
    ∃W:BoundedHolder E₂ ℝ m α,EqOn W (F∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) b)∧
      ‖W‖≤2*‖V‖:=
  finiteLocal_singleRadial_restrict radialMeridianSection61 radialMeridianSection61_norm radialPoint61
    radialMeridianSection61_point hα₁ F t b he V hV

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
