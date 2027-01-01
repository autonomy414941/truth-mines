/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLocalElementaryFlatnessTensor
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOddBoundaryDensityLift
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic

/-! # Smooth radial coordinates for the filled three-sphere

The normal Cartesian disk coordinate has length equal to the
inward polar angle. Its sine radial image and inverse arcsine
radial map are smooth at the origin by actual smooth odd division
and the even radial lift. The surviving unit circle uses its
genuine complex normalization. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere

def sineRadialRatio (r:ℝ):ℝ:=if r=0 then 1 else Real.sin r/r
def arcsineRadialRatio (r:ℝ):ℝ:=if r=0 then 1 else Real.arcsin r/r

def radialSin (x:ℂ):ℂ:=sineRadialRatio ‖x‖ • x
def radialArcsin (x:ℂ):ℂ:=arcsineRadialRatio ‖x‖ • x
def radialCos (x:ℂ):ℝ:=Real.cos ‖x‖

@[simp] theorem radialSin_zero:radialSin 0=0:=by simp [radialSin]
@[simp] theorem radialArcsin_zero:radialArcsin 0=0:=by simp [radialArcsin]
@[simp] theorem radialCos_zero:radialCos 0=1:=by simp [radialCos]

theorem norm_radialSin (x:ℂ):‖radialSin x‖=|Real.sin ‖x‖|:=by
  by_cases hx:x=0
  · simp [hx]
  · have hn:0<‖x‖:=norm_pos_iff.mpr hx
    rw [radialSin,sineRadialRatio,ite_eq_right hn.ne',norm_smul,Real.norm_eq_abs,abs_div,
      abs_of_nonneg hn.le,div_mul_cancel₀ _ hn.ne']

theorem norm_radialSin_of_lt (x:ℂ)(hx:‖x‖<Real.pi/2):‖radialSin x‖=Real.sin ‖x‖:=by
  rw [norm_radialSin,abs_of_nonneg]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (norm_nonneg _) (by linarith [Real.pi_pos])

theorem norm_radialArcsin (x:ℂ):‖radialArcsin x‖=Real.arcsin ‖x‖:=by
  by_cases hx:x=0
  · simp [hx]
  · have hn:0<‖x‖:=norm_pos_iff.mpr hx
    rw [radialArcsin,arcsineRadialRatio,ite_eq_right hn.ne',norm_smul,Real.norm_eq_abs,abs_div,
      abs_of_nonneg hn.le,div_mul_cancel₀ _ hn.ne',
      abs_of_nonneg (Real.arcsin_nonneg.mpr hn.le)]

theorem radialArcsin_radialSin (x:ℂ)(hx:‖x‖<Real.pi/2):radialArcsin (radialSin x)=x:=by
  by_cases hz:x=0
  · simp [hz]
  have hn:0<‖x‖:=norm_pos_iff.mpr hz
  have hs:0<Real.sin ‖x‖:=Real.sin_pos_of_pos_of_lt_pi hn (by linarith [Real.pi_pos])
  rw [radialArcsin,norm_radialSin_of_lt x hx,arcsineRadialRatio,ite_eq_right hs.ne',
    Real.arcsin_sin (by linarith [Real.pi_pos]) hx.le,radialSin,sineRadialRatio,ite_eq_right hn.ne',
    smul_smul,div_mul_div_comm,mul_comm (Real.sin ‖x‖) ‖x‖,div_self (mul_ne_zero hn.ne' hs.ne'),one_smul]

theorem radialSin_radialArcsin (x:ℂ)(hx:‖x‖<1):radialSin (radialArcsin x)=x:=by
  by_cases hz:x=0
  · simp [hz]
  have hn:0<‖x‖:=norm_pos_iff.mpr hz
  have ha:0<Real.arcsin ‖x‖:=Real.arcsin_pos.mpr hn
  rw [radialSin,norm_radialArcsin,sineRadialRatio,ite_eq_right ha.ne',
    Real.sin_arcsin (by linarith) hx.le,radialArcsin,arcsineRadialRatio,ite_eq_right hn.ne',
    smul_smul,div_mul_div_comm,mul_comm (Real.arcsin ‖x‖) ‖x‖,div_self (mul_ne_zero hn.ne' ha.ne'),one_smul]

theorem radialSin_polar (r:ℝ)(hr:0≤r)(c:Circle):
    radialSin (r • (c:ℂ))=Real.sin r • (c:ℂ):=by
  have H:‖r • (c:ℂ)‖=r:=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,Circle.norm_coe,mul_one]
  rw [radialSin,H]
  by_cases hz:r=0
  · simp [hz]
  rw [sineRadialRatio,ite_eq_right hz,smul_smul,div_mul_cancel₀ _ hz]

theorem radialArcsin_polar (r:ℝ)(hr:0≤r)(c:Circle):
    radialArcsin (r • (c:ℂ))=Real.arcsin r • (c:ℂ):=by
  have H:‖r • (c:ℂ)‖=r:=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,Circle.norm_coe,mul_one]
  rw [radialArcsin,H]
  by_cases hz:r=0
  · simp [hz]
  rw [arcsineRadialRatio,ite_eq_right hz,smul_smul,div_mul_cancel₀ _ hz]

/-- Sine divided by the normal radius is a smooth even coefficient
in the lift. At zero the Cartesian vector vanishes. -/
theorem radialSin_smooth:ContDiff ℝ ∞ radialSin:=by
  let f:OrbitPlane→ℝ:=fun p=>Real.sin p.1
  obtain ⟨a,as,ae,af,_⟩:=smooth_odd_density_division
    (Real.contDiff_sin.comp contDiff_fst : ContDiff ℝ ∞ f)
    (fun x y=>Real.sin_neg x)
  have hs:ContDiff ℝ ∞ (fun x:ℂ=>a (‖x‖,0)):=
    (even_lift_contDiff (E:=ℂ) as ae).comp (contDiff_id.prodMk contDiff_const)
  have E:radialSin=fun x:ℂ=>a (‖x‖,0) • x:=by
    funext x
    by_cases hx:x=0
    · simp [hx]
    have hn:‖x‖≠0:=norm_ne_zero_iff.mpr hx
    have J:Real.sin ‖x‖=‖x‖*a (‖x‖,0):=af (‖x‖,0)
    rw [radialSin,sineRadialRatio,ite_eq_right hn,J,mul_div_cancel_left₀ _ hn]
  rw [E]
  exact hs.smul contDiff_id

theorem radialCos_smooth:ContDiff ℝ ∞ radialCos:=by
  let f:OrbitPlane→ℝ:=fun p=>Real.cos p.1
  have H:ContDiff ℝ ∞ (fun x:ℂ=>f (‖x‖,(0:ℝ))):=
    (even_lift_contDiff (E:=ℂ) (Real.contDiff_cos.comp contDiff_fst : ContDiff ℝ ∞ f)
      (fun x y=>Real.cos_neg x)).comp (contDiff_id.prodMk contDiff_const)
  exact H

/-- The actual arcsine radial map is smooth throughout the open unit
disk. A compact smooth odd extension near zero allows the same
smooth division argument there. -/
theorem radialArcsin_smoothOn:ContDiffOn ℝ ∞ radialArcsin (ball (0:ℂ) 1):=by
  let b:ContDiffBump (0:ℝ):=⟨1/4,1/2,by norm_num,by norm_num⟩
  let F:ℝ→ℝ:=fun r=>b r*Real.arcsin r
  have hFs:ContDiff ℝ ∞ F:=by
    rw [contDiff_iff_contDiffAt]
    intro r
    by_cases hr:|r|<1
    · have H:=abs_lt.mp hr
      exact b.contDiffAt.mul (Real.contDiffAt_arcsin (ne_of_gt H.1) (ne_of_lt H.2))
    · have hv:r∉tsupport (b:ℝ→ℝ):=by
        rw [b.tsupport_eq,mem_closedBall,Real.dist_eq,sub_zero]
        change ¬ |r|≤1/2
        intro h
        exact hr (h.trans_lt (by norm_num))
      have E:(b:ℝ→ℝ)=ᶠ[𝓝 r] 0:=notMem_tsupport_iff_eventuallyEq.mp hv
      have J:F=ᶠ[𝓝 r] (fun _:ℝ=>(0:ℝ)):=E.mono fun s hs=>by simp [F,hs]
      exact contDiffAt_const.congr_of_eventuallyEq J
  have hFo(r:ℝ):F (-r)= -F r:=by simp only [F,b.neg,Real.arcsin_neg,mul_neg]
  let f:OrbitPlane→ℝ:=fun p=>F p.1
  obtain ⟨a,as,ae,af,_⟩:=smooth_odd_density_division
    (hFs.comp contDiff_fst : ContDiff ℝ ∞ f) (fun x y=>hFo x)
  have hs:ContDiff ℝ ∞ (fun x:ℂ=>a (‖x‖,0) • x):=
    ((even_lift_contDiff (E:=ℂ) as ae).comp (contDiff_id.prodMk contDiff_const)).smul contDiff_id
  have hNear:ContDiffAt ℝ ∞ radialArcsin (0:ℂ):=by
    have E:radialArcsin=ᶠ[𝓝 (0:ℂ)](fun x:ℂ=>a (‖x‖,0) • x):=by
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show (0:ℝ)<1/4 by norm_num)] with x hx
      by_cases hz:x=0
      · simp [hz]
      have hn:‖x‖≠0:=norm_ne_zero_iff.mpr hz
      have hb:b ‖x‖=1:=b.one_of_mem_closedBall (by
        rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
        exact (mem_ball_zero_iff.mp hx).le)
      have J:Real.arcsin ‖x‖=‖x‖*a (‖x‖,0):=by
        have H:=af (‖x‖,0)
        change b ‖x‖*Real.arcsin ‖x‖=‖x‖*a (‖x‖,0) at H
        rwa [hb,one_mul] at H
      rw [radialArcsin,arcsineRadialRatio,ite_eq_right hn,J,mul_div_cancel_left₀ _ hn]
    exact hs.contDiffAt.congr_of_eventuallyEq E
  intro x hx
  by_cases hz:x=0
  · subst x
    exact hNear.contDiffWithinAt
  have hn:0<‖x‖:=norm_pos_iff.mpr hz
  have ht:‖x‖<1:=mem_ball_zero_iff.mp hx
  have normS:ContDiffAt ℝ ∞ (fun y:ℂ=>‖y‖) x:=contDiffAt_norm ℝ hz
  have arcsS:= (Real.contDiffAt_arcsin (n:=∞) (x:=‖x‖) (by linarith) (ne_of_lt ht)).comp x normS
  have H:ContDiffAt ℝ ∞ (fun y:ℂ=>(Real.arcsin ‖y‖/‖y‖) • y) x:=
    (arcsS.div normS hn.ne').smul contDiffAt_id
  have Q:radialArcsin=ᶠ[𝓝 x](fun y:ℂ=>(Real.arcsin ‖y‖/‖y‖) • y):=by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    simp only [radialArcsin,arcsineRadialRatio,ite_eq_right (norm_ne_zero_iff.mpr hy)]
  exact (H.congr_of_eventuallyEq Q).contDiffWithinAt

/-- The actual normalized complex direction, totalized only outside
the nonzero domain. -/
def normalizeCircle (z:ℂ):Circle:=
  if h:z=0 then 1 else ⟨‖z‖⁻¹ • z,by
    have hn:0<‖z‖:=norm_pos_iff.mpr h
    change ‖z‖⁻¹ • z ∈ sphere (0:ℂ) 1
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg hn.le,inv_mul_cancel₀ hn.ne']⟩

theorem normalizeCircle_coe {z:ℂ}(hz:z≠0):(normalizeCircle z:ℂ)=‖z‖⁻¹ • z:=by
  rw [normalizeCircle,dite_eq_right hz]

theorem norm_smul_normalizeCircle (z:ℂ):‖z‖ • (normalizeCircle z:ℂ)=z:=by
  by_cases hz:z=0
  · simp [hz]
  rw [normalizeCircle_coe hz,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]

theorem normalizeCircle_smul_pos (r:ℝ)(hr:0<r)(c:Circle):normalizeCircle (r • (c:ℂ))=c:=by
  have hn:‖r • (c:ℂ)‖=r:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,Circle.norm_coe,mul_one]
  have hz:r • (c:ℂ)≠0:=by
    apply norm_ne_zero_iff.mp
    rw [hn]
    exact hr.ne'
  apply Circle.ext
  rw [normalizeCircle_coe hz,hn,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
