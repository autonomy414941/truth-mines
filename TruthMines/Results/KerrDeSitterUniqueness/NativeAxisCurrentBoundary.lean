/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisCurrentGeometry
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Open-edge regularity and pointwise bounds for the true currents

The uncorrected current vanishes on the corresponding open edge.
The corrected current there equals the actual density gradient.
The norm estimate assumes only the explicit local relative twist bound.
It is not a uniform density or semicircle trace estimate.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem axis_point_in_rect (north:Bool){x:ℝ}(hx:x∈Ioo 0 Real.pi):
    ((x,if north then 0 else Real.pi):OrbitPlane)∈closedOrbitRect2:=by
  refine ⟨Ioo_subset_Icc_self hx,?_⟩
  cases north <;> simp [Real.pi_pos.le]

private theorem horizon_point_in_rect (left:Bool){y:ℝ}(hy:y∈Ioo 0 Real.pi):
    ((if left then 0 else Real.pi,y):OrbitPlane)∈closedOrbitRect2:=by
  refine ⟨?_,Ioo_subset_Icc_self hy⟩
  cases left <;> simp [Real.pi_pos.le]

/-- Both literal axis currents have their actual smooth extension at
each point of the selected open axis. In particular the uncorrected
flux vanishes and the corrected current is the density gradient. -/
theorem nativeAxisCurrent_open_axis (S:Space)(T:GlobalTwist S)(north:Bool)
    {x:ℝ}(hx:x∈Ioo 0 Real.pi)(i:Fin 2):
    let z:OrbitPlane:=(x,if north then 0 else Real.pi)
    ContDiffAt ℝ ∞ (nativeAxisCurrent S T north i) z ∧
    ContDiffAt ℝ ∞ (nativeAxisConserved S T north i) z ∧
    nativeAxisCurrent S T north i z=0 ∧
    nativeAxisConserved S T north i z=d S.μ i (nativeCurrentDensity S) z:=by
  let z:OrbitPlane:=(x,if north then 0 else Real.pi)
  have hz:=axis_point_in_rect north hx
  have hu:0<S.U z:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) (S.quotient_pos z hz).1
  have hv: S.V z=0:=by
    cases north <;> simp [z,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
  have hρ:nativeCurrentDensity S z=0:=by simp [nativeCurrentDensity,hv]
  have hb:=nativeAxisNormalizedTwist_smoothAt S T north (S.quotient_pos z hz).2.ne'
    (show 1+relativeAxisSign north*Real.cos z.2≠0 by cases north <;> norm_num [z,relativeAxisSign])
  have hρs:=(nativeCurrentDensity_smooth S).contDiffAt (x:=z)
  have hus:=d_smoothAt S.μ i ((U_smooth S).contDiffAt.log hu.ne')
  have hJ:ContDiffAt ℝ ∞ (nativeAxisCurrent S T north i) z:=
    (contDiffAt_const.mul (hρs.mul hus)).add
      (contDiffAt_const.mul ((hρs.mul hb).mul (nativeCurrentTwist_smooth S T i).contDiffAt))
  have hJ0:nativeAxisCurrent S T north i z=0:=by simp [nativeAxisCurrent,hρ]
  refine ⟨hJ,(d_smoothAt S.μ i hρs).add hJ,hJ0,?_⟩
  change nativeAxisConserved S T north i z=d S.μ i (nativeCurrentDensity S) z
  simp [nativeAxisConserved,hJ0]

/-- Actual smooth horizon extension at every open horizon point, for
either axial twist normalization. The entire vector, hence its normal
component, has the stated boundary value. -/
theorem nativeHorizonCurrent_open_horizon (S:Space)(T:GlobalTwist S)(north left:Bool)
    {y:ℝ}(hy:y∈Ioo 0 Real.pi)(i:Fin 2):
    let z:OrbitPlane:=(if left then 0 else Real.pi,y)
    ContDiffAt ℝ ∞ (nativeHorizonCurrent S i) z ∧
    ContDiffAt ℝ ∞ (nativeHorizonConserved S T north i) z ∧
    nativeHorizonCurrent S i z=0 ∧
    nativeHorizonConserved S T north i z=d S.μ i (nativeCurrentDensity S) z:=by
  let z:OrbitPlane:=(if left then 0 else Real.pi,y)
  have hz:=horizon_point_in_rect left hy
  have hv:0<S.V z:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (S.quotient_pos z hz).2
  have hu:S.U z=0:=by
    cases left <;> simp [z,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U]
  have hρ:nativeCurrentDensity S z=0:=by simp [nativeCurrentDensity,hu]
  have hden:1+relativeAxisSign north*Real.cos z.2≠0:=by
    have H:Real.sin y^2=(1-relativeAxisSign north*Real.cos y)*(1+relativeAxisSign north*Real.cos y):=by
      cases north <;> simp [relativeAxisSign] <;> nlinarith [Real.sin_sq_add_cos_sq y]
    intro h
    change 1+relativeAxisSign north*Real.cos y=0 at h
    exact (pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne') (by rw [H,h,mul_zero])
  have hb:=nativeAxisNormalizedTwist_smoothAt S T north (S.quotient_pos z hz).2.ne' hden
  have hρs:=(nativeCurrentDensity_smooth S).contDiffAt (x:=z)
  have hvs:=d_smoothAt S.μ i ((V_smooth S).contDiffAt.log hv.ne')
  have hP:ContDiffAt ℝ ∞ (nativeHorizonCurrent S i) z:=
    contDiffAt_const.mul (hρs.mul hvs)
  have hK:ContDiffAt ℝ ∞ (nativeHorizonConserved S T north i) z:=
    ((d_smoothAt S.μ i hρs).add hP).sub
      (contDiffAt_const.mul ((hρs.mul hb).mul (nativeCurrentTwist_smooth S T i).contDiffAt))
  have hP0:nativeHorizonCurrent S i z=0:=by simp [nativeHorizonCurrent,hρ]
  refine ⟨hP,hK,hP0,?_⟩
  change nativeHorizonConserved S T north i z=d S.μ i (nativeCurrentDensity S) z
  simp [nativeHorizonConserved,hP0,hρ]

/-- Constant density normalization commutes exactly with the physical
divergence, including the zero scale. -/
theorem current_divergence_scale (μ c:ℝ)(F:Fin 2→OrbitPlane→ℝ)(z:OrbitPlane):
    divergence μ (fun i w=>c*F i w) z=c*divergence μ F z:=by
  by_cases hc:c=0
  · simp [hc,divergence,d,directional_const]
  · unfold divergence
    simp_rw [d_scale_nonzero μ _ hc]
    rw [Finset.mul_sum]

def currentVector (F:Fin 2→OrbitPlane→ℝ)(z:OrbitPlane):EuclideanSpace ℝ (Fin 2):=
  WithLp.toLp 2 (fun i=>F i z)

def currentNorm (F:Fin 2→OrbitPlane→ℝ)(z:OrbitPlane):ℝ:=‖currentVector F z‖

theorem currentNorm_eq (F:Fin 2→OrbitPlane→ℝ)(z:OrbitPlane):
    currentNorm F z=Real.sqrt (∑ i,(F i z)^2):=by
  unfold currentNorm currentVector
  rw [PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs,sq_abs]

theorem nativeCurrentTwist_norm (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:0<S.V z):
    currentNorm (nativeCurrentTwist S T) z=
      Real.sqrt (targetTwistEnergy S.μ (actualTargetBackground S T) z):=by
  rw [currentNorm_eq,targetTwistEnergy_eq_sum_B]
  simp_rw [nativeCurrentTwist_eq_target S T _ hz]

private theorem currentVector_affine_norm_le {r b B:ℝ}(hr:0≤r)(hb:|b|≤B)
    (u v w:EuclideanSpace ℝ (Fin 2)):
    ‖u-(2*r)•v+(2*r*b)•w‖≤‖u‖+2*r*(‖v‖+B*‖w‖):=by
  have hr2:0≤2*r:=by positivity
  calc
    _ ≤ ‖u-(2*r)•v‖+‖(2*r*b)•w‖:=norm_add_le _ _
    _ ≤ ‖u‖+‖(2*r)•v‖+‖(2*r*b)•w‖:=
      by gcongr; exact norm_sub_le _ _
    _ = ‖u‖+2*r*(‖v‖+|b| *‖w‖):=by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,show |2*r*b| = |2*r| * |b| from abs_mul _ _,abs_of_nonneg hr2]
      ring
    _ ≤ _:=by gcongr

/-- Literal physical Euclidean norm estimate for the corrected axis
current under the explicit pointwise |b| bound. -/
theorem nativeAxisConserved_norm_le (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior){B:ℝ}(hb:|nativeAxisNormalizedTwist S T north z|≤B):
    currentNorm (nativeAxisConserved S T north) z≤
      currentNorm (fun i=>d S.μ i (nativeCurrentDensity S)) z+
        2*nativeCurrentDensity S z*
          (currentNorm (fun i=>d S.μ i (fun w=>Real.log (S.U w))) z+
            B*Real.sqrt (targetTwistEnergy S.μ (actualTargetBackground S T) z)):=by
  let r:=nativeCurrentDensity S z
  let b:=nativeAxisNormalizedTwist S T north z
  let u:=currentVector (fun i=>d S.μ i (nativeCurrentDensity S)) z
  let v:=currentVector (fun i=>d S.μ i (fun w=>Real.log (S.U w))) z
  let w:=currentVector (nativeCurrentTwist S T) z
  have hr:0≤r:=(mul_pos (U_pos S hz) (V_pos S hz)).le
  have h:currentVector (nativeAxisConserved S T north) z=u-(2*r)•v+(2*r*b)•w:=by
    ext i
    change nativeAxisConserved S T north i z=
      d S.μ i (nativeCurrentDensity S) z-2*r*d S.μ i (fun w=>Real.log (S.U w)) z+
        2*r*b*nativeCurrentTwist S T i z
    unfold nativeAxisConserved nativeAxisCurrent r b
    ring
  have hnorm:‖w‖=Real.sqrt (targetTwistEnergy S.μ (actualTargetBackground S T) z):=
    nativeCurrentTwist_norm S T (V_pos S hz)
  unfold currentNorm
  rw [h,←hnorm]
  exact currentVector_affine_norm_le hr hb u v w

/-- The corresponding exact Euclidean bound for the corrected horizon
current, with its opposite twist sign. -/
theorem nativeHorizonConserved_norm_le (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior){B:ℝ}(hb:|nativeAxisNormalizedTwist S T north z|≤B):
    currentNorm (nativeHorizonConserved S T north) z≤
      currentNorm (fun i=>d S.μ i (nativeCurrentDensity S)) z+
        2*nativeCurrentDensity S z*
          (currentNorm (fun i=>d S.μ i (fun w=>Real.log (S.V w))) z+
            B*Real.sqrt (targetTwistEnergy S.μ (actualTargetBackground S T) z)):=by
  let r:=nativeCurrentDensity S z
  let b:=-nativeAxisNormalizedTwist S T north z
  let u:=currentVector (fun i=>d S.μ i (nativeCurrentDensity S)) z
  let v:=currentVector (fun i=>d S.μ i (fun w=>Real.log (S.V w))) z
  let w:=currentVector (nativeCurrentTwist S T) z
  have hr:0≤r:=(mul_pos (U_pos S hz) (V_pos S hz)).le
  have h:currentVector (nativeHorizonConserved S T north) z=u-(2*r)•v+(2*r*b)•w:=by
    ext i
    change nativeHorizonConserved S T north i z=
      d S.μ i (nativeCurrentDensity S) z-2*r*d S.μ i (fun w=>Real.log (S.V w)) z+
        2*r*b*nativeCurrentTwist S T i z
    unfold nativeHorizonConserved nativeHorizonCurrent r b
    ring
  have hnorm:‖w‖=Real.sqrt (targetTwistEnergy S.μ (actualTargetBackground S T) z):=
    nativeCurrentTwist_norm S T (V_pos S hz)
  unfold currentNorm
  rw [h,←hnorm]
  exact currentVector_affine_norm_le hr (by simpa [b] using hb) u v w

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
