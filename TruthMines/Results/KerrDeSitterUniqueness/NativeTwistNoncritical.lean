/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMeridianLocalGerms
public import TruthMines.Core.Analysis.EllipticRegularity.Nodal.FourRays
import Mathlib.Tactic

/-! # Noncriticality of the actual twist on the interior and both horizons

The frozen scalar conductivity germ is nonconstant by the distinct
polar values. Four alternating rays of a critical germ contradict the
actual connected strict sign regions. At a horizon the argument uses
the full reflected meridian and the axially invariant three-dimensional
lift, never a uniformly elliptic equation at the degenerate boundary.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticRegularity.Nodal

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem planarRay_circleRay (θ:ℝ):planarRay θ=circleRay θ:=by
  ext i
  fin_cases i <;> simp [planarRay,circleRay,stdBasis]

theorem meridianPlaneRay_embed (θ:ℝ):meridianPlaneRay θ=meridianEmbed (circleRay θ):=by
  ext i
  fin_cases i <;> simp [meridianPlaneRay,meridianEmbed,circleRay,stdBasis]

theorem horizonTwist3_axial_rotation (S:Space)(Q:GlobalTwist S)(right:Bool)
    (y θ:ℝ)(v:E₃):
    horizonTwist3 S Q right (axisVector3 y+axialRotation θ v)=
      horizonTwist3 S Q right (axisVector3 y+v):=by
  let z:=axisVector3 y+axialRotation θ v
  let w:=axisVector3 y+v
  have z0:z 0=Real.cos θ*v 0-Real.sin θ*v 1:=by simp [z,axisVector3,axialRotation,stdBasis]
  have z1:z 1=Real.sin θ*v 0+Real.cos θ*v 1:=by simp [z,axisVector3,axialRotation,stdBasis]
  have z2:z 2=y+v 2:=by simp [z,axisVector3,axialRotation,stdBasis]
  have w0:w 0=v 0:=by simp [w,axisVector3]
  have w1:w 1=v 1:=by simp [w,axisVector3]
  have w2:w 2=y+v 2:=by simp [w,axisVector3]
  have H:‖radialProj z‖^2=‖radialProj w‖^2:=by
    rw [radialNorm_sq,radialNorm_sq,z0,z1,w0,w1]
    calc
      _=(Real.cos θ^2+Real.sin θ^2)*((v 0)^2+(v 1)^2):=by ring
      _=_:=by rw [Real.cos_sq_add_sin_sq,one_mul]
  have E:‖radialProj z‖=‖radialProj w‖:=by nlinarith [norm_nonneg (radialProj z),norm_nonneg (radialProj w)]
  change horizonTwist S Q right (‖radialProj z‖,z 2)=horizonTwist S Q right (‖radialProj w‖,w 2)
  rw [E,z2,w2]

theorem nativeInteriorTwist_noncritical (S:Space)(Q:GlobalTwist S)(hJ:Q.J≠0)
    {z:E₂}(hz:z∈interiorDomain2 S):
    ¬(d S.μ 0 Q.Y (horizonOrbit S false (euclideanPlane z))=0∧
      d S.μ 1 Q.Y (horizonOrbit S false (euclideanPlane z))=0):=by
  intro h
  let u:=interiorTwist2 S Q
  have hc:fderiv ℝ u z=0:=by
    ext v
    change fderiv ℝ (interiorTwist2 S Q) z v=0
    rw [interiorTwist2_deriv,h.1,h.2]
    simp
  obtain ⟨θ0,θ1,θ2,θ3,R,h01,h12,h23,h30,hR,hS⟩:=conductivity_critical_planar_four_rays
    (interiorDomain2_open S) (interiorDomain2_convex S).isPreconnected
    (interiorConductivity2_smoothOn S) (interiorTwist2_smooth S Q).contDiffOn
    (fun _ h=>interiorConductivity2_pos S h) (fun _ h=>interiorConductivity2_equation S Q h)
    hz hc (interiorTwist2_nonconstant S Q hJ z)
  obtain ⟨ε,e,B⟩:=interiorMeridian_small_ball S hz
  let R' := min R ε
  have rp:0<R':=lt_min hR e
  have m (r:ℝ)(hr:r∈Ioc (0:ℝ) R'):r∈Ioc (0:ℝ) R:=
    ⟨hr.1,hr.2.trans (min_le_left _ _)⟩
  have inside (θ r:ℝ)(hr:r∈Ioc (0:ℝ) R'):z+r•circleRay θ∈meridianStrip S false:=by
    apply B
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,norm_circleRay,mul_one]
    exact hr.2.trans (min_le_right _ _)
  have signs (r:ℝ)(hr:r∈Ioc (0:ℝ) R'):=hS r (m r hr)
  have P:=nativeInteriorMeridian_signPaths S Q hJ hz
  apply no_alternating_rays_of_signPaths z P.1 P.2 h01 h12 h23 h30 rp
  · intro r hr
    exact ⟨inside _ r hr,sub_pos.mp (by simpa only [planarRay_circleRay] using (signs r hr).1)⟩
  · intro r hr
    exact ⟨inside _ r hr,sub_pos.mp (by simpa only [planarRay_circleRay] using (signs r hr).2.2.1)⟩
  · intro r hr
    exact ⟨inside _ r hr,sub_neg.mp (by simpa only [planarRay_circleRay] using (signs r hr).2.1)⟩
  · intro r hr
    exact ⟨inside _ r hr,sub_neg.mp (by simpa only [planarRay_circleRay] using (signs r hr).2.2.2)⟩

theorem nativeHorizonTwist_noncritical (S:Space)(Q:GlobalTwist S)(right:Bool)(hJ:Q.J≠0)
    {y:ℝ}(hy:y∈Ioo (0:ℝ) Real.pi):
    d S.μ 1 Q.Y (horizonOrbit S right (0,y))≠0:=by
  intro h
  let u:=horizonTwist3 S Q right
  let z:=axisVector3 y
  let p:=meridianVector2 0 y
  let f:=meridianTwist S Q right
  have hc:fderiv ℝ u z=0:=by
    ext v
    change fderiv ℝ (horizonTwist3 S Q right) (axisVector3 y) v=0
    rw [horizonTwist3_axis_deriv]
    change orbD 1 Q.Y (horizonOrbit S right (0,y))=0 at h
    rw [h,zero_mul]
  have hrot:∀t,(fun v=>u (z+axialRotation t v))=ᶠ[𝓝 0] fun v=>u (z+v):=
    fun t=>Eventually.of_forall (horizonTwist3_axial_rotation S Q right y t)
  obtain ⟨θ0,θ1,θ2,θ3,R,s,h01,h12,h23,h30,hR,hs,hS⟩:=conductivity_critical_axial_four_rays
    (horizonCylinder3_open S) (horizonCylinder3_convex S).isPreconnected
    (horizonConductivity3_smoothOn S right) (horizonTwist3_smooth S Q right).contDiffOn
    (fun _ h=>horizonConductivity3_pos S right h) (fun _ h=>horizonConductivity3_equation S Q right h)
    (axisVector3_mem S hy) hc (horizonTwist3_nonconstant S Q right hJ z) hrot
  have e0:u z=f p:=by
    change horizonTwist3 S Q right (axisVector3 y)=meridianTwist S Q right (meridianVector2 0 y)
    rw [horizonTwist3_axisVector]
    unfold meridianTwist Function.comp
    rw [meridianVector2_apply]
    rfl
  have er (r θ:ℝ):u (z+r•meridianPlaneRay θ)=f (p+r•circleRay θ):=by
    rw [meridianPlaneRay_embed]
    exact horizonTwist3_meridian_translate S Q right y r _
  obtain ⟨ε,e,B⟩:=horizonMeridian_small_ball S hy
  let R':=min R ε
  have rp:0<R':=lt_min hR e
  have m (r:ℝ)(hr:r∈Ioc (0:ℝ) R'):r∈Ioc (0:ℝ) R:=
    ⟨hr.1,hr.2.trans (min_le_left _ _)⟩
  have inside (θ r:ℝ)(hr:r∈Ioc (0:ℝ) R'):p+r•circleRay θ∈meridianStrip S true:=by
    apply B
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,norm_circleRay,mul_one]
    exact hr.2.trans (min_le_right _ _)
  have signs (r:ℝ)(hr:r∈Ioc (0:ℝ) R'):
      0<s*(f (p+r•circleRay θ0)-f p) ∧ 0<(-s)*(f (p+r•circleRay θ1)-f p) ∧
      0<s*(f (p+r•circleRay θ2)-f p) ∧ 0<(-s)*(f (p+r•circleRay θ3)-f p):=by
    have H:=hS r (m r hr)
    change 0<s*(u (z+r•meridianPlaneRay θ0)-u z) ∧ 0<(-s)*(u (z+r•meridianPlaneRay θ1)-u z) ∧
      0<s*(u (z+r•meridianPlaneRay θ2)-u z) ∧ 0<(-s)*(u (z+r•meridianPlaneRay θ3)-u z) at H
    rw [er,er,er,er,e0] at H
    exact H
  have P:=nativeHorizonMeridian_signPaths S Q right hJ hy
  rcases hs with rfl|rfl
  · apply no_alternating_rays_of_signPaths p P.1 P.2 h01 h12 h23 h30 rp
    · intro r hr
      exact ⟨inside _ r hr,by linarith [(signs r hr).1]⟩
    · intro r hr
      exact ⟨inside _ r hr,by linarith [(signs r hr).2.2.1]⟩
    · intro r hr
      exact ⟨inside _ r hr,by linarith [(signs r hr).2.1]⟩
    · intro r hr
      exact ⟨inside _ r hr,by linarith [(signs r hr).2.2.2]⟩
  · apply no_alternating_rays_of_signPaths_neg p P.1 P.2 h01 h12 h23 h30 rp
    · intro r hr
      exact ⟨inside _ r hr,by linarith [(signs r hr).1]⟩
    · intro r hr
      exact ⟨inside _ r hr,by linarith [(signs r hr).2.2.1]⟩
    · intro r hr
      exact ⟨inside _ r hr,by linarith [(signs r hr).2.1]⟩
    · intro r hr
      exact ⟨inside _ r hr,by linarith [(signs r hr).2.2.2]⟩

theorem nativeHorizonTwist_both_noncritical (S:Space)(Q:GlobalTwist S)(hJ:Q.J≠0):
    (∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (0,y)≠0)∧
      (∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (Real.pi,y)≠0):=by
  constructor
  · intro y hy
    simpa [horizonOrbit] using nativeHorizonTwist_noncritical S Q false hJ hy
  · intro y hy
    simpa [horizonOrbit] using nativeHorizonTwist_noncritical S Q true hJ hy

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
