/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicParallelFrameGauge
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCoordinates
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFrameTorsionIdentity

/-!
# Constant radial connection of the actual boosted parallel frame

The logarithmic radial derivative is minus the signed radius times
the affine radial derivative. Boosting the transported time vector
by Γ/r and the transported radial vector by r gives exactly the
constant diagonal connection (1,-1,0,0,0). No asymptotic connection
condition is substituted into the radial system.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S:HorizonShell4} (c:NormalChart4 S)

def boostedParallelFrame (Γ:E4→ℝ) (F:E→FrameColumns) (z:E) : Matrix I I ℝ :=
  fun a i=>c.parallelScale Γ z i*F z i a

def radialBoostRate (i:I) : ℝ := if i=0 then 1 else if i=1 then -1 else 0

def radialBoostConnection : Matrix I I ℝ := Matrix.diagonal radialBoostRate

lemma D1_radius (z:E) : D 1 (fun y:E=>y 1) z=1 := by
  unfold D Coordinate.partialAlong
  change fderiv ℝ (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ) z (e 1)=1
  rw [ContinuousLinearMap.fderiv]
  simp [e]

lemma parallelScale_radial_rate (Γ:E4→ℝ) {z:E} (hr:z 1≠0)
    (hG:DifferentiableAt ℝ (c.chartCalibration Γ) z) (i:I) :
    (-z 1)*D 1 (fun y=>c.parallelScale Γ y i) z=
      radialBoostRate i*c.parallelScale Γ z i := by
  by_cases hi:i=0
  · subst i
    simp only [parallelScale,radialBoostRate,ite_true,one_mul]
    let f:E→ℝ:=fun y=>c.chartCalibration Γ y/y 1
    have hrd:DifferentiableAt ℝ (fun y:E=>y 1) z:=
      (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).differentiableAt
    have hInv:DifferentiableAt ℝ (fun y:E=>(y 1)⁻¹) z:=
      (differentiableAt_inv (𝕜:=ℝ) hr).comp z hrd
    have hf:DifferentiableAt ℝ f z:=by
      simpa only [f,div_eq_mul_inv] using hG.fun_mul hInv
    have hne:(fun y:E=>f y*y 1)=ᶠ[𝓝 z] c.chartCalibration Γ := by
      filter_upwards [(isOpen_ne.preimage (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous).mem_nhds hr] with y hy
      exact div_mul_cancel₀ _ hy
    have he:=D_congr_nhds (i:=1) hne
    rw [show D 1 (fun y=>f y*y 1) z=D 1 f z*z 1+f z*D 1 (fun y:E=>y 1) z from
      Coordinate.partialAlong_mul e hf hrd 1, D1_radius] at he
    have hd : D 1 f z=(D 1 (c.chartCalibration Γ) z*z 1-c.chartCalibration Γ z*1)/(z 1)^2 := by
      change D 1 f z*z 1+f z*1=D 1 (c.chartCalibration Γ) z at he
      apply (eq_div_iff (pow_ne_zero _ hr)).mpr
      dsimp [f] at he
      have hh:=congrArg (fun x:ℝ=>x*z 1) he
      field_simp [hr] at hh
      nlinarith only [hh]
    change (-z 1)*D 1 f z=c.chartCalibration Γ z/z 1
    rw [hd,c.chartCalibration_radial_derivative Γ z hG]
    field_simp [hr]
    ring
  · by_cases hj:i=1
    · subst i
      simp only [parallelScale,radialBoostRate,hi,ite_false,ite_true,D1_radius,neg_mul,one_mul,mul_one]
    · simp only [parallelScale,radialBoostRate,hi,hj,ite_false,zero_mul]
      rw [show D 1 (fun _ :E=>(1:ℝ)) z=0 from Coordinate.partialAlong_const e 1 1 z,mul_zero]

/-- The radial gauge identity of the actual scaled frame, in its
literal affine-coordinate connection form. -/
theorem boostedParallelFrame_radial_connection {U:Set E} (hU:IsOpen U)
    {g:MetricField} {Γ:E4→ℝ} {F:E→FrameColumns}
    (hF:ContDiffOn ℝ ∞ F U)
    (hG:ContDiffOn ℝ ∞ (c.chartCalibration Γ) U)
    (hr:∀ y∈U,y 1≠0)
    (hdF:∀ y∈U,(c.boostedParallelFrame Γ F y).det≠0)
    (hder:∀ y∈U,∀ i a:I,
      D 1 (fun z=>F z i a) y= -∑ b:I,c.Γc g y a 1 b*F y i b)
    {z:E} (hz:z∈U) :
    connectionAlong (coordinateMovingConnection (fun i y a b=>c.Γc g y a i b)
      (c.boostedParallelFrame Γ F)) (fun y=>c.chartScaledFrame Γ y 1) z =
      radialBoostConnection := by
  let B:=c.boostedParallelFrame Γ F
  let X:=fun y=>c.chartScaledFrame Γ y 1
  let G:=fun i y a b=>c.Γc g y a i b
  have hscale (i:I):ContDiffOn ℝ ∞ (fun y=>c.parallelScale Γ y i) U := by
    unfold parallelScale
    split
    · exact hG.div (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.contDiffOn hr
    · split
      · exact (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.contDiffOn
      · exact contDiffOn_const
  have hF' (i a:I):ContDiffOn ℝ ∞ (fun y=>F y i a) U:=
    contDiffOn_pi.mp (contDiffOn_pi.mp hF i) a
  have hX (i:I):X z i= -z 1*e 1 i := by
    simp [X,chartScaledFrame,Pi.smul_apply,smul_eq_mul]
  have hD (a i:I):matrixDirection X B z a i=
      (-z 1)*(D 1 (fun y=>c.parallelScale Γ y i) z*F z i a+
        c.parallelScale Γ z i*D 1 (fun y=>F y i a) z) := by
    unfold matrixDirection cylDirection
    simp_rw [hX,e,Pi.single_apply,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single 1]
    · simp only [ite_true]
      congr 1
      exact Coordinate.partialAlong_mul e
        (((hscale i).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
        (((hF' i a).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) 1
    · intro j _ hj; simp [hj,Ne.symm hj]
    · simp
  have hΓ (a b:I):connectionAlong G X z a b=(-z 1)*c.Γc g z a 1 b := by
    unfold connectionAlong
    simp_rw [hX,e,Pi.single_apply,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single 1]
    · simp [G]
    · intro i _ hi; simp [hi,Ne.symm hi]
    · simp
  have heq : matrixDirection X B z+connectionAlong G X z*B z=B z*radialBoostConnection := by
    ext a i
    simp only [Matrix.add_apply,Matrix.mul_apply,hD,hΓ,hder z hz,
      B,boostedParallelFrame,radialBoostConnection,Matrix.mul_diagonal]
    rw [show (∑ b:I,-z 1*c.Γc g z a 1 b*(c.parallelScale Γ z i*F z i b))=
      (-z 1)*c.parallelScale Γ z i*∑ b:I,c.Γc g z a 1 b*F z i b by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _=>by ring]
    have hrate:=c.parallelScale_radial_rate Γ (hr z hz)
      ((hG.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) i
    calc
      _=(-z 1)*D 1 (fun y=>c.parallelScale Γ y i) z*F z i a := by ring
      _ = _ := by
        rw [hrate,Finset.sum_eq_single i]
        · simp [Matrix.diagonal_apply];ring
        · intro x _ hx; simp [Matrix.diagonal_apply,hx]
        · simp
  have h:=connectionAlong_gauge (Γ:=G) (F:=B) (X:=X) (hdF z hz)
  rw [heq] at h
  have hh:=congrArg (fun M:Matrix I I ℝ=>(B z)⁻¹*M) h
  change (B z)⁻¹*(B z*connectionAlong (coordinateMovingConnection G B) X z)=
    (B z)⁻¹*(B z*radialBoostConnection) at hh
  rw [←mul_assoc,←mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdF z hz)),one_mul,one_mul] at hh
  exact hh

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
