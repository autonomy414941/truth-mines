/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannInteriorCritical
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannHorizonLap
import Mathlib.Tactic

/-! # The true drift and even weighted Laplacian at an open horizon

The density vanishes at the horizon. The limiting drift is not
obtained by setting the derivative of its logarithm to zero there.
The normal logarithmic derivative has a cotangent singularity and
pairs with the vanishing normal derivative of a smooth even scalar
to give its normal second derivative. The tangential drift remains
present. This gives the genuine limit of the two drift components
in the EF2 frame. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Matrix
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

theorem ef2Band_V_pos (S:Space){p:OrbitPlane}(hp:p.2∈Ioo 0 Real.pi):0<S.V p:=
  mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2) (vProfile_pos S p)

theorem ef2Band_logRadius_C3 (S:Space)(T:GlobalTwist S){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi):ContDiffAt ℝ 3 (logRadius (nativeAreaFields S T)) p:=
  ((V_smooth S).contDiffAt.of_le (by simp)).log (ef2Band_V_pos S hp).ne'

theorem ef2Band_K_C3 (S:Space)(T:GlobalTwist S){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi):ContDiffAt ℝ 3 (nativeAreaFields S T).k p:=
  (S.a_smooth.contDiffAt.of_le (by simp)).add (ef2Band_logRadius_C3 S T hp)

theorem horizonInterior_filter_neBot {x:ℝ}(hx:x=0∨x=Real.pi):
    NeBot (𝓝[Ioo (0:ℝ) Real.pi] x):=by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [closure_Ioo Real.pi_pos.ne]
  rcases hx with rfl|rfl
  · exact ⟨le_rfl,Real.pi_pos.le⟩
  · exact ⟨Real.pi_pos.le,le_rfl⟩

def ef2HorizonDensityDot (S:Space)(f:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  S.μ⁻¹^2*orbD 0 (orbD 0 f) p+(cotY p+orbD 1 (regularRhoLog S) p)*orbD 1 f p

theorem nativeDensityDot_horizon_tendsto (S:Space)(T:GlobalTwist S)
    {f:OrbitPlane→ℝ}{x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi)
    (hf:ContDiffAt ℝ 2 f (x,y))(h0:orbD 0 f (x,y)=0):
    Tendsto (fun t:ℝ=>conformalDot S.μ (logDensity (nativeAreaFields S T)) f (t,y))
      (𝓝[Ioo (0:ℝ) Real.pi] x) (𝓝 (ef2HorizonDensityDot S f (x,y))):=by
  let L:=𝓝[Ioo (0:ℝ) Real.pi] x
  have hs:Tendsto (fun t:ℝ=>(t,y)) L (𝓝 (x,y)):=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have D(i:OrbitSlot):ContDiffAt ℝ 1 (orbD i f) (x,y):=
    directional_contDiffAt (n:=1) (planarBasis i) hf
  have d0t:Tendsto (fun t:ℝ=>orbD 0 f (t,y)) L (𝓝 0):=by
    have H:Tendsto (fun t:ℝ=>orbD 0 f (t,y)) L (𝓝 (orbD 0 f (x,y))):=
      (D 0).continuousAt.tendsto.comp hs
    rwa [h0] at H
  have d1t:Tendsto (fun t:ℝ=>orbD 1 f (t,y)) L (𝓝 (orbD 1 f (x,y))):=
    (D 1).continuousAt.tendsto.comp hs
  have rt(i:OrbitSlot):Tendsto (fun t:ℝ=>orbD i (regularRhoLog S) (t,y)) L
      (𝓝 (orbD i (regularRhoLog S) (x,y))):=
    (orbD_smooth (regularRhoLog_smooth S) i).continuous.continuousAt.tendsto.comp hs
  have singular:=horizon_cot_mul_derivative_tendsto hx hf h0
  have normal:=singular.add ((rt 0).mul d0t)
  rw [mul_zero,add_zero] at normal
  have ct:Tendsto (fun _:ℝ=>Real.cos y/Real.sin y) L (𝓝 (Real.cos y/Real.sin y)):=tendsto_const_nhds
  have tangent:=(ct.add (rt 1)).mul d1t
  have H:=(normal.const_mul (S.μ⁻¹^2)).add tangent
  change Tendsto _ L (𝓝 (ef2HorizonDensityDot S f (x,y))) at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have r:=nativeLogDensity_rate S T (show (t,y)∈Exterior from ⟨ht,hy⟩)
  change _=S.μ⁻¹^2*(orbD 0 (logDensity (nativeAreaFields S T)) (t,y)*orbD 0 f (t,y))+
    orbD 1 (logDensity (nativeAreaFields S T)) (t,y)*orbD 1 f (t,y)
  rw [r.1,r.2]
  unfold cotX cotY
  ring

theorem nativeWeightedLap_horizon_even_tendsto (S:Space)(T:GlobalTwist S)
    {f:OrbitPlane→ℝ}{x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi)
    (hf:ContDiffAt ℝ 2 f (x,y))(h0:orbD 0 f (x,y)=0):
    Tendsto (fun t:ℝ=>Bochner.lap S.μ (nativeAreaFields S T).k (logDensity (nativeAreaFields S T)) f (t,y))
      (𝓝[Ioo (0:ℝ) Real.pi] x)
      (𝓝 (scale (nativeAreaFields S T).k (x,y)*(conformalLaplacian S.μ f (x,y)+ef2HorizonDensityDot S f (x,y)))):=by
  let L:=𝓝[Ioo (0:ℝ) Real.pi] x
  have hs:Tendsto (fun t:ℝ=>(t,y)) L (𝓝 (x,y)):=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have D(i:OrbitSlot):ContDiffAt ℝ 1 (orbD i f) (x,y):=
    directional_contDiffAt (n:=1) (planarBasis i) hf
  have DD(i:OrbitSlot):ContDiffAt ℝ 0 (orbD i (orbD i f)) (x,y):=
    directional_contDiffAt (n:=0) (planarBasis i) (D i)
  have A(i:OrbitSlot):Tendsto (fun t:ℝ=>orbD i (orbD i f) (t,y)) L
      (𝓝 (orbD i (orbD i f) (x,y))):=(DD i).continuousAt.tendsto.comp hs
  have B:Tendsto (fun t:ℝ=>conformalLaplacian S.μ f (t,y)) L
      (𝓝 (conformalLaplacian S.μ f (x,y))):=( (A 0).const_mul (S.μ⁻¹^2)).add (A 1)
  have C:Tendsto (fun t:ℝ=>scale (nativeAreaFields S T).k (t,y)) L
      (𝓝 (scale (nativeAreaFields S T).k (x,y))):=
    (scale_C (ef2Band_K_C3 S T (p:=(x,y)) hy)).continuousAt.tendsto.comp hs
  exact C.mul (B.add (nativeDensityDot_horizon_tendsto S T hx hy hf h0))

private theorem ef2Normal_derivative_zero_of_reflections {f:OrbitPlane→ℝ}
    (hf:ContDiff ℝ ∞ f) (hL:∀x y,f (-x,y)=f (x,y))
    (hR:∀x y,f (2*Real.pi-x,y)=f (x,y)) {x y:ℝ}(hx:x=0∨x=Real.pi):
    orbD 0 f (x,y)=0:=by
  have H(t:ℝ):orbD 0 f (-t,y)= -orbD 0 f (t,y):=by
    simpa using orbD_signX hf 1 (fun t u=>by simpa using hL t u) 0 t y
  rcases hx with rfl|rfl
  · have e:=H 0
    rw [neg_zero] at e
    linarith
  · have hp:Function.Periodic f (2*Real.pi,0):=by
      intro p
      change f (p.1+2*Real.pi,p.2+0)=f p
      rw [add_zero,show p.1+2*Real.pi=2*Real.pi-(-p.1) by ring,hR,hL]
    have e:=orbD_periodicX hf hp 0 (-Real.pi,y)
    change orbD 0 f (-Real.pi+2*Real.pi,y+0)=orbD 0 f (-Real.pi,y) at e
    rw [show -Real.pi+2*Real.pi=Real.pi by ring,add_zero,H] at e
    linarith

theorem ef2Normal_logRadius_horizon_zero (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi):
    orbD 0 (logRadius (nativeAreaFields S T)) (x,y)=0:=by
  have hL(u v:ℝ):S.V (-u,v)=S.V (u,v):=by
    simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,(S.v₀_reflected u v).1]
  have hR(u v:ℝ):S.V (2*Real.pi-u,v)=S.V (u,v):=by
    simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,(S.v₀_reflected u v).2.1]
  have h:=ef2Normal_derivative_zero_of_reflections (V_smooth S) hL hR (x:=x) (y:=y) hx
  change directional (planarBasis 0) (fun w=>Real.log (S.V w)) (x,y)=0
  rw [dir_chain ((V_smooth S).differentiable (by simp) (x,y))
    (Real.hasDerivAt_log (ef2Band_V_pos S (p:=(x,y)) hy).ne')]
  change (S.V (x,y))⁻¹*orbD 0 S.V (x,y)=_
  rw [h,mul_zero]

theorem ef2Normal_twist_horizon_zero (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x=0∨x=Real.pi):orbD 0 T.Y (x,y)=0:=
  ef2Normal_derivative_zero_of_reflections T.smooth T.reflectX T.reflectRight hx

/-- The actual one-sided limit of the EF2 density drift. -/
def ef2HorizonDrift (S:Space)(T:GlobalTwist S)(p:OrbitPlane):EF2Vec:=
  fun a=>if a=0 then 2*scale (nativeAreaFields S T).k p*ef2HorizonDensityDot S (logRadius (nativeAreaFields S T)) p
    else scale (nativeAreaFields S T).k p*ef2HorizonDensityDot S T.Y p/(S.V p)^2

theorem ef2ActualDrift_horizon_tendsto (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi)(a:Fin 2):
    Tendsto (fun t:ℝ=>ef2ActualDrift S.μ (nativeAreaFields S T) (t,y) a)
      (𝓝[Ioo (0:ℝ) Real.pi] x) (𝓝 (ef2HorizonDrift S T (x,y) a)):=by
  let F:=nativeAreaFields S T
  let L:=𝓝[Ioo (0:ℝ) Real.pi] x
  have hs:Tendsto (fun t:ℝ=>(t,y)) L (𝓝 (x,y)):=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hk:Tendsto (fun t:ℝ=>scale F.k (t,y)) L (𝓝 (scale F.k (x,y))):=
    (scale_C (ef2Band_K_C3 S T (p:=(x,y)) hy)).continuousAt.tendsto.comp hs
  have hv:Tendsto (fun t:ℝ=>S.V (t,y)) L (𝓝 (S.V (x,y))):=
    (V_smooth S).continuous.continuousAt.tendsto.comp hs
  fin_cases a
  · have h:=nativeDensityDot_horizon_tendsto S T hx hy
      ((ef2Band_logRadius_C3 S T (p:=(x,y)) hy).of_le (by norm_num)) (ef2Normal_logRadius_horizon_zero S T hx hy)
    exact (hk.const_mul 2).mul h
  · have h:=nativeDensityDot_horizon_tendsto S T hx hy
      (T.smooth.contDiffAt.of_le (by simp)) (ef2Normal_twist_horizon_zero S T (y:=y) hx)
    exact (hk.mul h).div (hv.pow 2) (pow_ne_zero _ (ef2Band_V_pos S (p:=(x,y)) hy).ne')

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
