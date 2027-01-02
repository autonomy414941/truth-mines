/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneCancellationKernel
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfFlux
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneCancellationKernel
import Mathlib.Tactic

/-! # Smooth regularization of the planar Green logarithm

The regularization has a genuine positive approximate-identity
Laplacian. Its disk mass follows from the native circle flux identity.
The reflected difference vanishes on the actual diameter.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def regularGreenLog (e a b:ℝ)(y:Plane):ℝ :=
  (1/(4*Real.pi))*Real.log (halfGreenSq a b y+e^2)

def regularGreenMass (e a b:ℝ)(y:Plane):ℝ :=
  e^2/(Real.pi*(halfGreenSq a b y+e^2)^2)

def regularHalfPlaneGreen (e:ℝ)(z y:Plane):ℝ :=
  regularGreenLog e (z 0) (-z 1) y-regularGreenLog e (z 0) (z 1) y

private theorem regSq_pos {e:ℝ}(he:0<e)(a b:ℝ)(y:Plane):
    0<halfGreenSq a b y+e^2:=by
  unfold halfGreenSq
  positivity

theorem regularGreenLog_smooth {e:ℝ}(he:0<e)(a b:ℝ):
    ContDiff ℝ ∞ (regularGreenLog e a b) :=
  contDiff_const.mul (((halfGreenSq_smooth a b).add contDiff_const).log
    (fun y=>(regSq_pos he a b y).ne'))

theorem regularGreenMass_continuous {e:ℝ}(he:0<e)(a b:ℝ):
    Continuous (regularGreenMass e a b) :=by
  unfold regularGreenMass
  exact continuous_const.div (continuous_const.mul (((halfGreenSq_cont a b).add continuous_const).pow 2))
    (fun y=>mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ (regSq_pos he a b y).ne'))

private theorem regSq_partial (e a b:ℝ)(y:Plane)(i:Fin 2):
    partialDeriv i (fun w=>halfGreenSq a b w+e^2) y=
       2*(y i-(if i=0 then a else b)) :=by
  rw [partialDeriv_add (halfGreenSq_diff a b y) (differentiableAt_const _),
    partialDeriv_const,add_zero,halfGreenSq_partial]

theorem regularGreenLog_partial {e:ℝ}(he:0<e)(a b:ℝ)(y:Plane)(i:Fin 2):
    partialDeriv i (regularGreenLog e a b) y=
      (1/(2*Real.pi))*(y i-(if i=0 then a else b))/(halfGreenSq a b y+e^2) :=by
  let f:Plane→ℝ:=fun w=>halfGreenSq a b w+e^2
  have hf:DifferentiableAt ℝ f y:=(halfGreenSq_diff a b y).add_const _
  have hn:f y≠0:=(regSq_pos he a b y).ne'
  change partialDeriv i (fun w=>(1/(4*Real.pi))*Real.log (f w)) y=_
  rw [partialDeriv_smul (target_log_diff hf hn),target_partial_log hf hn]
  change (1/(4*Real.pi))*(partialDeriv i (fun w=>halfGreenSq a b w+e^2) y/f y)=_
  rw [regSq_partial]
  dsimp [f]
  ring

theorem regularGreenLog_laplacian {e:ℝ}(he:0<e)(a b:ℝ)(y:Plane):
    Laplacian.laplacian (regularGreenLog e a b) y=regularGreenMass e a b y:=by
  let f:Plane→ℝ:=fun w=>halfGreenSq a b w+e^2
  have hf:DifferentiableAt ℝ f y:=(halfGreenSq_diff a b y).add_const _
  have hn:f y≠0:=(regSq_pos he a b y).ne'
  have hs:=regularGreenLog_smooth he a b
  have H(i:Fin 2):partialDeriv i (partialDeriv i (regularGreenLog e a b)) y=
      (1/(2*Real.pi))*(f y-2*(y i-(if i=0 then a else b))^2)/(f y)^2:=by
    let c:ℝ:=if i=0 then a else b
    let q:Plane→ℝ:=fun w=>w i-c
    have hq:DifferentiableAt ℝ q y:=(target_coord_diff i y).sub_const _
    have Hq:partialDeriv i q y=1:=by
      unfold q
      rw [partialDeriv_sub (target_coord_diff i y) (differentiableAt_const c),
        partialDeriv_const,partialDeriv_coord]
      simp
    have E:partialDeriv i (regularGreenLog e a b)=fun w=>(1/(2*Real.pi))*(q w/f w):=by
      funext w
      rw [regularGreenLog_partial he];dsimp [q,c,f];ring
    rw [E,partialDeriv_smul (target_div_diff hq hf hn),target_partial_div hq hf hn,Hq]
    have hd:partialDeriv i f y=2*q y:=regSq_partial e a b y i
    rw [hd]
    dsimp [q,c]
    ring
  rw [←divergence_planarGradient hs y,
    coordDiv_eq_sum_partial ((planarGradient_smooth hs).differentiable (by simp) y)]
  change (∑i:Fin 2,partialDeriv i (partialDeriv i (regularGreenLog e a b)) y)=_
  simp_rw [H]
  rw [Fin.sum_univ_two]
  simp only [ite_true,show (1:Fin 2)≠0 by decide,ite_false]
  unfold regularGreenMass
  dsimp [f]
  have h:=regSq_pos he a b y
  field_simp [h.ne',Real.pi_ne_zero]
  unfold halfGreenSq
  ring

theorem regularHalfPlaneGreen_smooth {e:ℝ}(he:0<e)(z:Plane):
    ContDiff ℝ ∞ (regularHalfPlaneGreen e z):=
  (regularGreenLog_smooth he (z 0) (-z 1)).sub (regularGreenLog_smooth he (z 0) (z 1))

theorem regularHalfPlaneGreen_laplacian {e:ℝ}(he:0<e)(z y:Plane):
    Laplacian.laplacian (regularHalfPlaneGreen e z) y=
      regularGreenMass e (z 0) (-z 1) y-regularGreenMass e (z 0) (z 1) y:=by
  unfold regularHalfPlaneGreen
  have h1:ContDiffAt ℝ 2 (regularGreenLog e (z 0) (-z 1)) y:=
    (regularGreenLog_smooth he (z 0) (-z 1)).contDiffAt.of_le (by simp)
  have h2:ContDiffAt ℝ 2 (regularGreenLog e (z 0) (z 1)) y:=
    (regularGreenLog_smooth he (z 0) (z 1)).contDiffAt.of_le (by simp)
  change Laplacian.laplacian (regularGreenLog e (z 0) (-z 1)-regularGreenLog e (z 0) (z 1)) y=_
  rw [h1.laplacian_sub h2]
  simp only [Pi.sub_apply,regularGreenLog_laplacian he]

theorem regularHalfPlaneGreen_boundary {e:ℝ}(he:0<e)(z y:Plane)(hy:y 1=0):
    regularHalfPlaneGreen e z y=0 ∧
    partialDeriv 1 (regularHalfPlaneGreen e z) y=
      z 1/(Real.pi*((y 0-z 0)^2+(z 1)^2+e^2)):=by
  constructor
  · unfold regularHalfPlaneGreen regularGreenLog halfGreenSq
    simp [hy]
  · unfold regularHalfPlaneGreen
    rw [partialDeriv_sub ((regularGreenLog_smooth he (z 0) (-z 1)).differentiable (by simp) y)
      ((regularGreenLog_smooth he (z 0) (z 1)).differentiable (by simp) y),
      regularGreenLog_partial he,regularGreenLog_partial he]
    simp [halfGreenSq,hy]
    have h:0<(y 0-z 0)^2+(z 1)^2+e^2:=by positivity
    field_simp [Real.pi_ne_zero,h.ne']
    ring

theorem regularGreenMass_nonneg (e a b:ℝ)(y:Plane):
    0≤regularGreenMass e a b y:=by unfold regularGreenMass;positivity

theorem regularHalfPlaneGreen_nonneg_le {e:ℝ}(he:0<e)
    {z y:Plane}(hz:0≤z 1)(hy:0≤y 1)(hne:y≠z):
    0≤regularHalfPlaneGreen e z y ∧ regularHalfPlaneGreen e z y≤flatHalfPlaneGreen z y:=by
  let d:=halfGreenSq (z 0) (z 1) y
  have hd:0<d:=sq_dist_pos hne
  have hr:0<d+e^2:=regSq_pos he _ _ _
  have hprod:0≤4*z 1*y 1:=by positivity
  have E:regularHalfPlaneGreen e z y=(1/(4*Real.pi))*Real.log (1+4*z 1*y 1/(d+e^2)):=by
    unfold regularHalfPlaneGreen regularGreenLog
    rw [←mul_sub,←Real.log_div (regSq_pos he (z 0) (-z 1) y).ne' hr.ne',
      reflectedSq_eq]
    congr 2
    change (d+4*z 1*y 1+e^2)/(d+e^2)=_
    field_simp [hr.ne']
    ring
  rw [E]
  refine ⟨mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity))),?_⟩
  unfold flatHalfPlaneGreen
  rw [←halfGreenSq_norm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.log_le_log (by positivity)
    (add_le_add_right (div_le_div_of_nonneg_left hprod hd (le_add_of_nonneg_right (sq_nonneg e))) 1)

/-- Native disk mass of the positive regularization, not a stipulated
delta approximation. -/
theorem regularGreenMass_disk {e s:ℝ}(he:0<e)(hs:0<s)(c:Plane):
    (∫ y in ball c s,regularGreenMass e (c 0) (c 1) y)=s^2/(s^2+e^2):=by
  let u:=regularGreenLog e 0 0
  have hu:ContDiff ℝ ∞ u:=regularGreenLog_smooth he 0 0
  have H(r:ℝ):sphereIntegral u r=(1/(2:ℝ))*Real.log (r^2+e^2):=by
    unfold sphereIntegral
    have E:(fun w:UnitSphere 2=>u (r•(w:Plane)))=
        fun _=>(1/(4*Real.pi))*Real.log (r^2+e^2):=by
      funext w
      unfold u regularGreenLog
      rw [show halfGreenSq 0 0 (r•(w:Plane))=‖r•(w:Plane)‖^2 from by
        simpa using halfGreenSq_norm (0:Plane) (r•(w:Plane))]
      rw [norm_smul,unitSphere_norm,Real.norm_eq_abs,mul_one,sq_abs]
    rw [E,integral_const,←surfaceMass,surfaceMass_eq_two_pi]
    simp only [smul_eq_mul]
    field_simp [Real.pi_ne_zero];ring
  have Hd:HasDerivAt (sphereIntegral u) (s/(s^2+e^2)) s:=by
    rw [show sphereIntegral u=(fun r:ℝ=>(1/(2:ℝ))*Real.log (r^2+e^2)) from funext H]
    have h:0<s^2+e^2:=by positivity
    have D:=(((hasDerivAt_pow 2 s).add_const (e^2)).log h.ne').const_mul (1/2:ℝ)
    convert D using 1 <;> ring
  have Hb:=sphereIntegral_hasDerivAt_of_pos hu hs
  have Hmass:=Hb.unique Hd
  have hM:(∫ y in ball (0:Plane) s,Laplacian.laplacian u y)=s^2/(s^2+e^2):=by
    have h:0<s^2+e^2:=by positivity
    field_simp [hs.ne',h.ne'] at Hmass ⊢
    nlinarith only [Hmass]
  rw [←hM]
  have E:(fun y=>regularGreenMass e (c 0) (c 1) y)=
      fun y=>regularGreenMass e 0 0 (y-c):=by
    funext y
    unfold regularGreenMass halfGreenSq
    simp only [PiLp.sub_apply,sub_zero]
  rw [E,integral_ball_sub_translate]
  apply integral_congr_ae
  filter_upwards with y
  exact (regularGreenLog_laplacian he 0 0 y).symm

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
