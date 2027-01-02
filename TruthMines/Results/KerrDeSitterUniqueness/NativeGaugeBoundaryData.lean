/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFixedSpinFirstLaw
import Mathlib.Tactic

/-! # Exact two-ended conformal gauge boundary data

Zero area variation is exactly the compatibility condition for
the primitive of the weighted tangential displacement. The
singularity of `e^q = sin y * v₀ exp a` is removed by the true
smooth sine division, not by assigning arbitrary pole values.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def horizonDensityFactor (S:Space)(x y:ℝ):ℝ:=S.v₀ (x,y)*Real.exp (S.a (x,y))

theorem horizonDensityFactor_pos (S:Space)(x y:ℝ):0<horizonDensityFactor S x y:=
  mul_pos (vProfile_pos S (x,y)) (Real.exp_pos _)

theorem horizonDensityFactor_smooth (S:Space)(x:ℝ):ContDiff ℝ ∞ (horizonDensityFactor S x):=
  (S.v₀_smooth.mul (Real.contDiff_exp.comp S.a_smooth)).comp (contDiff_const.prodMk contDiff_id)

theorem meridianDensity_factor (S:Space)(x y:ℝ):
    meridianDensity S (x,y)=Real.sin y*horizonDensityFactor S x y:=by
  unfold meridianDensity horizonDensityFactor TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  ring

theorem horizonDensityFactor_even (S:Space)(x y:ℝ):
    horizonDensityFactor S x (-y)=horizonDensityFactor S x y:=by
  unfold horizonDensityFactor
  rw [(S.v₀_reflected x y).2.2.1,(S.a_reflected x y).2.2.1]

theorem horizonDensityFactor_top (S:Space)(x y:ℝ):
    horizonDensityFactor S x (2*Real.pi-y)=horizonDensityFactor S x y:=by
  unfold horizonDensityFactor
  rw [(S.v₀_reflected x y).2.2.2,(S.a_reflected x y).2.2.2]

def horizonGaugePrimitive (S:Space)(L:RegularVariation)(x y:ℝ):ℝ:=
  ∫t in (0:ℝ)..y,meridianDensity S (x,t)*L.s (x,t)

theorem horizonGaugePrimitive_rate (S:Space)(L:RegularVariation)(x y:ℝ):
    HasDerivAt (horizonGaugePrimitive S L x) (meridianDensity S (x,y)*L.s (x,y)) y:=by
  have C:Continuous (fun t=>meridianDensity S (x,t)*L.s (x,t)):=
    ((meridianDensity_smooth S).mul L.s_smooth |>.comp (contDiff_const.prodMk contDiff_id)).continuous
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 y)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt

theorem horizonGaugePrimitive_smooth (S:Space)(L:RegularVariation)(x:ℝ):
    ContDiff ℝ ∞ (horizonGaugePrimitive S L x):=by
  have H:deriv (horizonGaugePrimitive S L x)=fun t=>meridianDensity S (x,t)*L.s (x,t):=
    funext fun t=>(horizonGaugePrimitive_rate S L x t).deriv
  apply contDiff_infty_iff_deriv.2
  refine ⟨fun t=>(horizonGaugePrimitive_rate S L x t).differentiableAt,?_⟩
  rw [H]
  exact ((meridianDensity_smooth S).mul L.s_smooth).comp (contDiff_const.prodMk contDiff_id)

theorem horizonGaugePrimitive_reflect (S:Space)(L:RegularVariation)(x:ℝ)
    (he:∀y,L.s (x,-y)=L.s (x,y))
    (ht:∀y,L.s (x,2*Real.pi-y)=L.s (x,y)):
    (∀y,horizonGaugePrimitive S L x (-y)=horizonGaugePrimitive S L x y)∧
    (∀y,horizonGaugePrimitive S L x (2*Real.pi-y)=horizonGaugePrimitive S L x y):=by
  let A:=horizonGaugePrimitive S L x
  let g:=fun y=>meridianDensity S (x,y)*L.s (x,y)
  have H(y:ℝ):HasDerivAt A (g y) y:=horizonGaugePrimitive_rate S L x y
  have g0(y:ℝ):g (-y)= -g y:=by
    dsimp [g]
    rw [meridianDensity_factor,meridianDensity_factor,horizonDensityFactor_even,Real.sin_neg,he]
    ring
  have gπ(y:ℝ):g (2*Real.pi-y)= -g y:=by
    dsimp [g]
    rw [meridianDensity_factor,meridianDensity_factor,horizonDensityFactor_top,ht,Real.sin_sub]
    simp
  constructor
  · intro y
    let E:=fun t=>A (-t)-A t
    have df(t:ℝ):HasDerivAt E 0 t:=by
      have U:HasDerivAt (fun x=>A (-x)) (g (-t)*(-1)) t:=
        (H (-t)).comp t (hasDerivAt_id t).neg
      have V:=U.sub (H t)
      rw [g0] at V
      convert V using 1
      ring
    have h:=is_const_of_deriv_eq_zero (fun t=>(df t).differentiableAt) (fun t=>(df t).deriv) y 0
    change A (-y)-A y=A (-0)-A 0 at h
    simpa using sub_eq_zero.mp (show A (-y)-A y=0 by simpa using h)
  · intro y
    let E:=fun t=>A (2*Real.pi-t)-A t
    have df(t:ℝ):HasDerivAt E 0 t:=by
      have U:HasDerivAt (fun z=>A (2*Real.pi-z)) (g (2*Real.pi-t)*(0-1)) t:=
        (H (2*Real.pi-t)).comp t ((hasDerivAt_const t (2*Real.pi)).sub (hasDerivAt_id t))
      have V:=U.sub (H t)
      rw [gπ] at V
      convert V using 1
      ring
    have h:=is_const_of_deriv_eq_zero (fun t=>(df t).differentiableAt) (fun t=>(df t).deriv) y Real.pi
    change A (2*Real.pi-y)-A y=A (2*Real.pi-Real.pi)-A Real.pi at h
    rw [show 2*Real.pi-Real.pi=Real.pi by ring,sub_self] at h
    exact sub_eq_zero.mp h

private theorem gauge_sine_nonzero_dense : Dense {t:ℝ|Real.sin t≠0}:=by
  intro t
  change t∈closure {z:ℝ|Real.sin z≠0}
  rw [show {z:ℝ|Real.sin z≠0}=({z:ℝ|Real.sin z=0})ᶜ from rfl,closure_compl]
  intro ht
  have hn:=mem_interior_iff_mem_nhds.mp ht
  have H:(fun _ :ℝ=>0)=ᶠ[𝓝 t] Real.sin := by
    filter_upwards [hn] with z hz
    exact Eq.symm hz
  have hy:Real.sin t=0 := (show t∈{z:ℝ|Real.sin z=0} from mem_of_mem_nhds hn)
  have hc:Real.cos t=0:=
    ((Real.hasDerivAt_sin t).congr_of_eventuallyEq H).unique (hasDerivAt_const t (0:ℝ))
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Smooth odd endpoint data, with the literal primitive identity
on the entire reflected real line. This is the Dirichlet datum
for the two-ended harmonic conjugate construction. -/
theorem exists_horizonGaugeDatum (S:Space)(L:RegularVariation)(x:ℝ)
    (he:∀y,L.s (x,-y)=L.s (x,y))
    (ht:∀y,L.s (x,2*Real.pi-y)=L.s (x,y))
    (hArea:horizonAreaDifferential S L x=0):
    ∃η:ℝ→ℝ,ContDiff ℝ ∞ η ∧ (∀y,η (-y)=-η y) ∧
      (∀y,η (2*Real.pi-y)=-η y) ∧ η 0=0 ∧ η Real.pi=0 ∧
      (∀y,meridianDensity S (x,y)*η y= -horizonGaugePrimitive S L x y) ∧
      ∀y,HasDerivAt (fun t=>meridianDensity S (x,t)*η t)
        (-(meridianDensity S (x,y)*L.s (x,y))) y:=by
  let A:=horizonGaugePrimitive S L x
  have As:ContDiff ℝ ∞ A:=horizonGaugePrimitive_smooth S L x
  obtain ⟨Aeven,Atop⟩:=horizonGaugePrimitive_reflect S L x he ht
  have A0:A 0=0:=by simp [A,horizonGaugePrimitive]
  have Aπ:A Real.pi=0:=by
    change 2*Real.pi*A Real.pi=0 at hArea
    exact (mul_eq_zero.mp hArea).resolve_left (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have Ap:Function.Periodic A (2*Real.pi):=SmoothAxisDivision.two_reflections_periodic Aeven Atop
  have Az:∀y,Real.sin y=0→A y=0:=by
    intro y hy
    obtain ⟨n,hn⟩:=Real.sin_eq_zero_iff.mp hy
    have en:n=2*(n/2)∨n=2*(n/2)+1:=by omega
    rcases en with e|e
    · have d:y=0+(n/2:ℤ)*(2*Real.pi):=by
        rw [←hn]
        rw [show (n:ℝ)=2*((n/2:ℤ):ℝ) by exact_mod_cast e]
        ring
      rw [d]
      exact (Ap.int_mul (n/2) 0).trans A0
    · have d:y=Real.pi+(n/2:ℤ)*(2*Real.pi):=by
        rw [←hn]
        rw [show (n:ℝ)=2*((n/2:ℤ):ℝ)+1 by exact_mod_cast e]
        ring
      rw [d]
      exact (Ap.int_mul (n/2) Real.pi).trans Aπ
  obtain ⟨B,Bs,Bfac⟩:=smooth_divideY (f:=fun p:OrbitPlane=>A p.2) (As.comp contDiff_snd)
    (fun p hp=>Az p.2 hp)
  let b:=fun y=>B (0,y)
  have bs:ContDiff ℝ ∞ b:=Bs.comp (contDiff_const.prodMk contDiff_id)
  have bf(y:ℝ):A y=Real.sin y*b y:=Bfac (0,y)
  let η:=fun y=> -b y/horizonDensityFactor S x y
  have ηs:ContDiff ℝ ∞ η:=bs.neg.div (horizonDensityFactor_smooth S x)
    (fun y=>(horizonDensityFactor_pos S x y).ne')
  have fac(y:ℝ):meridianDensity S (x,y)*η y= -A y:=by
    rw [meridianDensity_factor,bf]
    dsimp [η]
    field_simp [(horizonDensityFactor_pos S x y).ne']
  have bo:∀y,b (-y)=-b y:=by
    have E:EqOn (fun y=>b (-y)) (fun y=> -b y) {y:ℝ|Real.sin y≠0}:=by
      intro y hy
      have H:Real.sin (-y)*b (-y)=Real.sin y*b y:=by
        rw [←bf,←bf]
        exact Aeven y
      rw [Real.sin_neg] at H
      exact (mul_left_cancel₀ (show Real.sin y≠0 from hy) (show Real.sin y*b (-y)=Real.sin y*(-b y) by linarith))
    exact fun y=>(E.closure (bs.continuous.comp continuous_neg) bs.continuous.neg)
      (gauge_sine_nonzero_dense y)
  have bt:∀y,b (2*Real.pi-y)=-b y:=by
    have E:EqOn (fun y=>b (2*Real.pi-y)) (fun y=> -b y) {y:ℝ|Real.sin y≠0}:=by
      intro y hy
      have H:Real.sin (2*Real.pi-y)*b (2*Real.pi-y)=Real.sin y*b y:=by
        rw [←bf,←bf]
        exact Atop y
      rw [Real.sin_sub] at H
      simp only [Real.sin_two_pi,Real.cos_two_pi,zero_mul,one_mul,zero_sub] at H
      exact mul_left_cancel₀ (show Real.sin y≠0 from hy)
        (show Real.sin y*b (2*Real.pi-y)=Real.sin y*(-b y) by linarith)
    exact fun y=>(E.closure (bs.continuous.comp (continuous_const.sub continuous_id)) bs.continuous.neg)
      (gauge_sine_nonzero_dense y)
  have ηo(y:ℝ):η (-y)=-η y:=by
    unfold η
    rw [bo,horizonDensityFactor_even]
    ring
  have ηt(y:ℝ):η (2*Real.pi-y)=-η y:=by
    unfold η
    rw [bt,horizonDensityFactor_top]
    ring
  have η0:η 0=0:=by have H:=ηo 0; rw [neg_zero] at H; linarith
  have ηπ:η Real.pi=0:=by have H:=ηt Real.pi; rw [show 2*Real.pi-Real.pi=Real.pi by ring] at H; linarith
  refine ⟨η,ηs,ηo,ηt,η0,ηπ,fac,fun y=>?_⟩
  rw [show (fun t=>meridianDensity S (x,t)*η t)=fun t=> -A t from funext fac]
  exact (horizonGaugePrimitive_rate S L x y).neg

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
