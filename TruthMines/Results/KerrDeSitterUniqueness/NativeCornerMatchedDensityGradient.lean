/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedDensity
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonGradient
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskFrameBochner
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerFields
import Mathlib.Tactic

/-! # Matched reflected corner density on the whole signed disk

The genuine odd density solves the signed equation on both sides of the
edge and at its fixed points. Matching the positive density by a scalar
exponential does not change the potential. A local C¹ estimate follows
from the actual fourth moment of that potential and an explicitly supplied
value bound; no such uniform inputs are inferred here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem logCornerR_lap_reflect (S:Space)(T:GlobalTwist S)
    (left north upper:Bool)(r0:ℝ)(p:OrbitPlane):
    conformalLaplacian 1 (logCornerR S T left north r0)
      (cornerThetaReflect (cornerNormalOffset upper) p)=
      -conformalLaplacian 1 (logCornerR S T left north r0) p:=by
  let R:=logCornerR S T left north r0
  let e:=cornerNormalOffset upper
  have Rs:ContDiff ℝ ∞ R:=logCornerR_smooth S T left north r0
  have hodd:R∘cornerThetaReflect e=fun q=>(-1:ℝ)*R q:=by
    funext q
    change R (cornerThetaReflect e q)=_
    cases upper
    · simpa [e,cornerNormalOffset,R] using logCornerR_reflected_axis S T left north r0 q
    · simpa [e,cornerNormalOffset,R] using logCornerR_reflected_horizon S T left north r0 q
  have h:=cornerThetaReflect_laplacian e (z:=p) (f:=R) Rs.contDiffAt
  rw [hodd,corner_lap_scale 1 (-1) Rs.contDiffAt] at h
  simpa [R,e] using h.symm

private theorem cornerNormalDensity_packed_lap (S:Space)(T:GlobalTwist S)
    (left north upper:Bool)(r0:ℝ)(p:OrbitPlane):
    Δ (cornerNormalDensity S T left north upper r0) (microscopicEuclidean p)=
      conformalLaplacian 1 (logCornerR S T left north r0) (cornerNormalOrbit upper p):=by
  let f:=cornerNormalDensity S T left north upper r0
  have fs:ContDiff ℝ ∞ f:=cornerNormalDensity_smooth S T left north upper r0
  have h:=retainedPacked_laplacianOn (U:=univ) isOpen_univ fs.contDiffOn
    (show microscopicEuclidean p∈(univ:Set E₂) by simp)
  rw [show f∘microscopicEuclidean=logCornerR S T left north r0∘cornerNormalOrbit upper from
    cornerNormal_packed_eq S T left north upper r0,cornerNormal_laplacian upper
      (logCornerR_smooth S T left north r0)] at h
  exact h.symm

/-- The actual native flat Laplacian has the same odd normal parity
as the globally smooth physical density. -/
theorem cornerNormalDensity_laplacian_odd (S:Space)(T:GlobalTwist S)
    (left north upper:Bool)(r0 x t:ℝ):
    Δ (cornerNormalDensity S T left north upper r0) (microscopicEuclidean (-x,t))=
      -Δ (cornerNormalDensity S T left north upper r0) (microscopicEuclidean (x,t)):=by
  rw [cornerNormalDensity_packed_lap,cornerNormalDensity_packed_lap,
    cornerNormal_reflect,logCornerR_lap_reflect]

private theorem cornerNormal_reflect_mem_ball {t h:ℝ}{z:E₂}
    (hz:z∈ball (microscopicEuclidean (0,t)) h):
    microscopicEuclidean (-z 0,z 1)∈ball (microscopicEuclidean (0,t)) h:=by
  rw [mem_ball,dist_eq_norm] at hz ⊢
  have hn:‖microscopicEuclidean (-z 0,z 1)-microscopicEuclidean (0,t)‖=
      ‖z-microscopicEuclidean (0,t)‖:=by
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    simp [microscopicEuclidean,PiLp.sub_apply,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
  rwa [hn]

/-- The actual signed density equation includes the edge and its
negative side, not just the interior half disk. -/
theorem cornerNormalDensity_equation_signed (S:Space)(T:GlobalTwist S)
    (left north upper:Bool){r0 h t₀:ℝ}
    (hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    (hh:0<h)(ht:h<t₀)(hθ:h≤Real.pi/4)
    {z:E₂}(hz:z∈ball (microscopicEuclidean (0,t₀)) (h/2)):
    Δ (cornerNormalDensity S T left north upper r0) z=
      -cornerNormalPotential S left north upper r0 z *
        cornerNormalDensity S T left north upper r0 z:=by
  let f:=cornerNormalDensity S T left north upper r0
  let Q:=cornerNormalPotential S left north upper r0
  let d:=actualCorner_retainedOddDensityData S T left north upper hr hrx hry hh ht hθ
  have hpack:microscopicEuclidean (z 0,z 1)=z:=by
    rw [← euclideanPlane_apply z,microscopicEuclidean_leftInv]
  rcases lt_trichotomy 0 (z 0) with hp|he|hn
  · have hd:=d.equation z hz hp
    change Δ f z=-Q z*f z
    linarith only [hd]
  · have h0:z 0=0:=he.symm
    have hf:=cornerNormalDensity_odd S T left north upper r0 (z 0) (z 1)
    have hl:=cornerNormalDensity_laplacian_odd S T left north upper r0 (z 0) (z 1)
    rw [h0,neg_zero] at hf hl
    have hpack0:microscopicEuclidean (0,z 1)=z:=by simpa only [h0] using hpack
    rw [hpack0] at hf hl
    change Δ f z=-Q z*f z
    have hf0:f z=0:=by dsimp [f]; linarith only [hf]
    rw [hf0,mul_zero]
    dsimp [f]
    linarith only [hl]
  · let z':=microscopicEuclidean (-z 0,z 1)
    have hz':z'∈ball (microscopicEuclidean (0,t₀)) (h/2):=cornerNormal_reflect_mem_ball hz
    have hp':0<z' 0:=by change 0< -z 0; linarith
    have hE:=d.equation z' hz' hp'
    have hf:=cornerNormalDensity_odd S T left north upper r0 (z 0) (z 1)
    have hQ:=cornerNormalPotential_even S left north upper r0 (z 0) (z 1)
    have hl:=cornerNormalDensity_laplacian_odd S T left north upper r0 (z 0) (z 1)
    rw [hpack] at hf hQ hl
    change f z'= -f z at hf
    change Q z'=Q z at hQ
    change Δ f z'= -Δ f z at hl
    change Δ f z'= -(Q z'*f z') at hE
    change Δ f z=-Q z*f z
    rw [hf,hQ,hl] at hE
    linarith only [hE]

/-- Matching a genuine density by the exponential of the reference
logarithmic mean. The normalizing parameter requires no boundedness. -/
def cornerNormalMatchedDensity (S:Space)(T:GlobalTwist S)
    (left north upper:Bool)(r0 m:ℝ)(z:E₂):ℝ:=
  cornerNormalDensity S T left north upper r0 z/Real.exp m

theorem cornerNormalMatchedDensity_smooth (S:Space)(T:GlobalTwist S)
    (left north upper:Bool)(r0 m:ℝ):
    ContDiff ℝ ∞ (cornerNormalMatchedDensity S T left north upper r0 m):=
  (cornerNormalDensity_smooth S T left north upper r0).div_const _

theorem cornerNormalMatchedDensity_equation (S:Space)(T:GlobalTwist S)
    (left north upper:Bool){r0 h t₀:ℝ}
    (hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    (hh:0<h)(ht:h<t₀)(hθ:h≤Real.pi/4)(m:ℝ)
    {z:E₂}(hz:z∈ball (microscopicEuclidean (0,t₀)) (h/2)):
    Δ (cornerNormalMatchedDensity S T left north upper r0 m) z=
      -(cornerNormalPotential S left north upper r0 z *
        cornerNormalMatchedDensity S T left north upper r0 m z):=by
  let f:=cornerNormalDensity S T left north upper r0
  have E:cornerNormalMatchedDensity S T left north upper r0 m=
      fun y=>(Real.exp m)⁻¹*f y:=by
    funext y
    simp [cornerNormalMatchedDensity,f,div_eq_mul_inv,mul_comm]
  rw [E,planar_laplacian_const_mul (cornerNormalDensity_smooth S T left north upper r0)]
  have h:=cornerNormalDensity_equation_signed S T left north upper hr hrx hry hh ht hθ hz
  change Δ f z=_ at h
  rw [h]
  ring

/-- Uniform conditional signed-disk first derivative estimate. Both
the value bound and the potential moment are explicit hypotheses about
the actual physical functions. No family amplitude estimate is assumed
to follow from the geometric setup alone. -/
theorem nativeCornerMatched_normal_density_gradient_bound {h D N:ℝ}
    (hh:0<h)(hD:0≤D)(hN:0≤N):
    ∃C≥0,∀ (S:Space)(T:GlobalTwist S)(left north upper:Bool)
      (r0 m t₀:ℝ),0<r0 → r0<S.μ*Real.pi → r0<Real.pi → h<t₀ → h≤Real.pi/4 →
      let c:=microscopicEuclidean (0,t₀)
      let u:=cornerNormalMatchedDensity S T left north upper r0 m
      let Q:=cornerNormalPotential S left north upper r0
      (∀z∈closedBall c (h/4),|u z|≤D)→
      IntegrableOn (fun z=>|Q z|^(4:ℝ)) (ball c (h/4))→
      (∫ z in ball c (h/4),|Q z|^(4:ℝ))≤N→
      IntegrableOn (fun z=>|Δ u z|^(4:ℝ)) (ball c (h/4))∧
      (∫ z in ball c (h/4),|Δ u z|^(4:ℝ))≤D^(4:ℝ)*N∧
      IntegrableOn (fun z=>‖fderiv ℝ u z‖) (closedBall c (h/8))∧
      ∀z∈closedBall c (h/8),‖fderiv ℝ u z‖≤C:=by
  let r:=h/16
  have hr:0<r:=by dsimp [r]; positivity
  let B:=(D^(4:ℝ)*N)^(1/4:ℝ)
  have hB:0≤B:=Real.rpow_nonneg (by positivity) _
  let C:=2*((surfaceMass*D/r+2*Real.sqrt r*(surfaceMass/2)^(3/4:ℝ)*B)/(surfaceMass/2))
  refine ⟨C,by have H:=surfaceMass_pos;positivity,?_⟩
  intro S T left north upper r0 m t₀ hr0 hrx hry ht hθ
  dsimp only
  let c:=microscopicEuclidean (0,t₀)
  let u:=cornerNormalMatchedDensity S T left north upper r0 m
  let Q:=cornerNormalPotential S left north upper r0
  intro hval hQ hQmoment
  have us:ContDiff ℝ ∞ u:=cornerNormalMatchedDensity_smooth S T left north upper r0 m
  have hL:Continuous (Δ u):=laplacian_continuous us
  have hi:IntegrableOn (fun z=>|Δ u z|^(4:ℝ)) (ball c (h/4)):=
    continuous_integrableOn_ball (hL.abs.rpow_const (fun _=>Or.inr (by norm_num))) _ _
  have hE(z:E₂)(hz:z∈ball c (h/4)):Δ u z=-(Q z*u z):=
    cornerNormalMatchedDensity_equation S T left north upper hr0 hrx hry hh ht hθ m
      (ball_subset_ball (by linarith: h/4≤h/2) hz)
  have hP:(∫ z in ball c (h/4),|Δ u z|^(4:ℝ))≤D^(4:ℝ)*N:=by
    calc
      _≤∫ z in ball c (h/4),D^(4:ℝ)*|Q z|^(4:ℝ):=by
        apply setIntegral_mono_on hi (hQ.const_mul _) measurableSet_ball
        intro z hz
        rw [hE z hz,abs_neg,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (hval z (ball_subset_closedBall hz)) (by norm_num))
          (Real.rpow_nonneg (abs_nonneg _) _)
      _≤_:=by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hQmoment (Real.rpow_nonneg hD _)
  have hnorm:diskFourthNorm (Δ u) c (h/4)≤B:=
    Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball
      (fun z hz=>Real.rpow_nonneg (abs_nonneg _) _)) hP (by norm_num)
  have hgi:IntegrableOn (fun z=>‖fderiv ℝ u z‖) (closedBall c (h/8)):=
    ((us.continuous_fderiv (by simp)).norm).continuousOn.integrableOn_compact
      (isCompact_closedBall c (h/8))
  refine ⟨hi,hP,hgi,?_⟩
  intro z hz
  have hzc:dist z c≤h/8:=mem_closedBall.mp hz
  have hsub:closedBall z r⊆closedBall c (h/4):=by
    intro y hy
    have hyz:=mem_closedBall.mp hy
    have H:=dist_triangle y z c
    exact mem_closedBall.mpr (by dsimp [r] at hyz; linarith)
  have hsub':ball z r⊆ball c (h/4):=by
    intro y hy
    have hyz:=mem_ball.mp hy
    have H:=dist_triangle y z c
    exact mem_ball.mpr (by dsimp [r] at hyz; linarith)
  have hgrad:=signed_poisson_fderiv_bound hr (by linarith:r<2*r) us.contDiffOn
    (fun y hy=>hval y (hsub hy))
  have hf:= (diskFourthNorm_mono_of_continuous hL hsub').trans hnorm
  have hA:0≤2*Real.sqrt r*(surfaceMass/2)^(3/4:ℝ):=by have H:=surfaceMass_pos;positivity
  have hS:0≤surfaceMass/2:=by have H:=surfaceMass_pos;positivity
  exact hgrad.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hf hA) _) hS) (by norm_num))

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
