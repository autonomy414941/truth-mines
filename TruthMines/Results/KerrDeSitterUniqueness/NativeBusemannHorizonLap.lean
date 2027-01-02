/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannAxisBoundary
public import TruthMines.Results.KerrDeSitterUniqueness.RegularTwistEquation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHarmonicRectangle
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic

/-! # Limit of the genuine weighted Laplacian at an open horizon

The actual density is U V, so the logarithmic density derivative
has one cotangent singularity in the normal coordinate. At a
smooth critical point the normal derivative divided by distance to
the horizon tends to the second normal derivative. Consequently
the horizon limit of the true weighted Laplacian has twice the
normal second derivative. The sign at a reflected maximum is
nonpositive. This argument does not claim a global bound on the
Busemann quantity. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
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

/-- The actual singular coefficient, including the regular part.
This equality is only used on the open physical rectangle. -/
theorem nativeLogDensity_rate (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:z∈Exterior):
    orbD 0 (logDensity (nativeAreaFields S T)) z=cotX z+orbD 0 (regularRhoLog S) z ∧
    orbD 1 (logDensity (nativeAreaFields S T)) z=cotY z+orbD 1 (regularRhoLog S) z:=by
  have hU: DifferentiableAt ℝ S.U z:=(U_smooth S).differentiable (by simp) z
  have hV: DifferentiableAt ℝ S.V z:=(V_smooth S).differentiable (by simp) z
  have hu:=U_pos S hz
  have hv:=V_pos S hz
  have hsx:Real.sin z.1≠0:=(Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).ne'
  have hsy:Real.sin z.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2).ne'
  have D(i:OrbitSlot):orbD i (logDensity (nativeAreaFields S T)) z=
      orbD i S.U z/S.U z+orbD i S.V z/S.V z:=by
    change directional (planarBasis i) (fun w=>Real.log ((S.U*S.V) w)) z=_
    rw [dir_chain (hU.mul hV) (Real.hasDerivAt_log (mul_ne_zero hu.ne' hv.ne'))]
    change (S.U z*S.V z)⁻¹*orbD i (fun w=>S.U w*S.V w) z=_
    rw [orbD_mul_at hU hV]
    field_simp [hu.ne',hv.ne']
  have r(i:OrbitSlot):orbD i (regularRhoLog S) z=
      orbD i (regularLogU S) z+orbD i (regularLogV S) z:=by
    change fderiv ℝ ((regularLogU S)+(regularLogV S)) z (planarBasis i)=_
    rw [fderiv_add ((regularLogU_smooth S).differentiable (by simp) z)
      ((regularLogV_smooth S).differentiable (by simp) z),add_apply]
  have u0:orbD 0 S.U z/S.U z=orbD 0 (regularLogU S) z+cotX z:=by
    rw [nativeU_sineExp]
    exact sineExp_ratio (regularLogU_smooth S) 0 0 hsx
  have u1:orbD 1 S.U z/S.U z=orbD 1 (regularLogU S) z:=by
    rw [nativeU_sineExp]
    simpa using sineExp_ratio (regularLogU_smooth S) 0 1 (p:=z) hsx
  have v0:orbD 0 S.V z/S.V z=orbD 0 (regularLogV S) z:=by
    rw [nativeV_sineExp]
    simpa using sineExp_ratio (regularLogV_smooth S) 1 0 (p:=z) hsy
  have v1:orbD 1 S.V z/S.V z=orbD 1 (regularLogV S) z+cotY z:=by
    rw [nativeV_sineExp]
    exact sineExp_ratio (regularLogV_smooth S) 1 1 hsy
  constructor <;> rw [D,r]
  · rw [u0,v0]; ring
  · rw [u1,v1]; ring

private theorem in_open_ne_horizon {x t:ℝ}(hx:x=0∨x=Real.pi)(ht:t∈Ioo 0 Real.pi):t≠x:=by
  rcases hx with rfl|rfl
  · exact ht.1.ne'
  · exact ht.2.ne

private theorem horizon_filter_le_punctured {x:ℝ}(hx:x=0∨x=Real.pi):
    𝓝[Ioo (0:ℝ) Real.pi] x≤𝓝[≠] x:=
  nhdsWithin_mono _ (fun _ ht=>in_open_ne_horizon hx ht)

theorem horizon_distance_mul_cot_tendsto {x:ℝ}(hx:x=0∨x=Real.pi):
    Tendsto (fun t:ℝ=>(t-x)*(Real.cos t/Real.sin t))
      (𝓝[Ioo (0:ℝ) Real.pi] x) (𝓝 1):=by
  have hs:Real.sin x=0:=by rcases hx with rfl|rfl <;> simp
  have hc:Real.cos x≠0:=by rcases hx with rfl|rfl <;> simp
  have A:Tendsto (fun t:ℝ=>Real.sin t/(t-x)) (𝓝[Ioo (0:ℝ) Real.pi] x)
      (𝓝 (Real.cos x)):=by
    have E:slope Real.sin x=(fun t:ℝ=>Real.sin t/(t-x)):=by
      funext t; rw [slope_def_field,hs,sub_zero]
    rw [←E]
    exact (Real.hasDerivAt_sin x).tendsto_slope.mono_left (horizon_filter_le_punctured hx)
  have B: Tendsto (fun t:ℝ=>Real.cos t) (𝓝[Ioo (0:ℝ) Real.pi] x) (𝓝 (Real.cos x)):=
    Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have C:=B.div A hc
  rw [div_self hc] at C
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hsin:Real.sin t≠0:=(Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  have ht':t-x≠0:=sub_ne_zero.mpr (in_open_ne_horizon hx ht)
  change Real.cos t/(Real.sin t/(t-x))=(t-x)*(Real.cos t/Real.sin t)
  field_simp [hsin,ht']

private theorem hasDerivAt_sliceX_local {f:OrbitPlane→ℝ}{x y:ℝ}
    (hf:DifferentiableAt ℝ f (x,y)):
    HasDerivAt (fun t=>f (t,y)) (orbD 0 f (x,y)) x:=
  hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

private theorem hasDerivAt_sliceY_local {f:OrbitPlane→ℝ}{x y:ℝ}
    (hf:DifferentiableAt ℝ f (x,y)):
    HasDerivAt (fun t=>f (x,t)) (orbD 1 f (x,y)) y:=
  hf.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

theorem horizon_cot_mul_derivative_tendsto {f:OrbitPlane→ℝ}{x y:ℝ}
    (hx:x=0∨x=Real.pi)(hf:ContDiffAt ℝ 2 f (x,y))(h0:orbD 0 f (x,y)=0):
    Tendsto (fun t:ℝ=>(Real.cos t/Real.sin t)*orbD 0 f (t,y))
      (𝓝[Ioo (0:ℝ) Real.pi] x) (𝓝 (orbD 0 (orbD 0 f) (x,y))):=by
  have hd:ContDiffAt ℝ 1 (orbD 0 f) (x,y):=directional_contDiffAt (n:=1) (planarBasis 0) hf
  have A:=hasDerivAt_sliceX_local (hd.differentiableAt (by norm_num))
  have B:Tendsto (fun t:ℝ=>orbD 0 f (t,y)/(t-x)) (𝓝[Ioo (0:ℝ) Real.pi] x)
      (𝓝 (orbD 0 (orbD 0 f) (x,y))):=by
    have E:slope (fun t:ℝ=>orbD 0 f (t,y)) x=(fun t:ℝ=>orbD 0 f (t,y)/(t-x)):=by
      funext t; rw [slope_def_field,h0,sub_zero]
    rw [←E]
    exact A.tendsto_slope.mono_left (horizon_filter_le_punctured hx)
  have C:=(horizon_distance_mul_cot_tendsto hx).mul B
  rw [one_mul] at C
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht':t-x≠0:=sub_ne_zero.mpr (in_open_ne_horizon hx ht)
  field_simp [ht']

/-- True limiting operator at an open horizon critical point. -/
theorem nativeWeightedLap_horizon_tendsto (S:Space)(T:GlobalTwist S){f:OrbitPlane→ℝ}{x y:ℝ}
    (hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi)(hf:ContDiffAt ℝ 2 f (x,y))
    (h0:orbD 0 f (x,y)=0)(h1:orbD 1 f (x,y)=0):
    Tendsto (fun t:ℝ=>Bochner.lap S.μ (nativeAreaFields S T).k (logDensity (nativeAreaFields S T)) f (t,y))
      (𝓝[Ioo (0:ℝ) Real.pi] x) (𝓝 (scale (nativeAreaFields S T).k (x,y)*
        (2*S.μ⁻¹^2*orbD 0 (orbD 0 f) (x,y)+orbD 1 (orbD 1 f) (x,y)))):=by
  let L:=𝓝[Ioo (0:ℝ) Real.pi] x
  have hs:Tendsto (fun t:ℝ=>(t,y)) L (𝓝 (x,y)):=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have D(i:OrbitSlot):ContDiffAt ℝ 1 (orbD i f) (x,y):=
    directional_contDiffAt (n:=1) (planarBasis i) hf
  have DD(i:OrbitSlot):ContDiffAt ℝ 0 (orbD i (orbD i f)) (x,y):=
    directional_contDiffAt (n:=0) (planarBasis i) (D i)
  have d0t:Tendsto (fun t:ℝ=>orbD 0 f (t,y)) L (𝓝 0):=by
    have H: Tendsto (fun t:ℝ=>orbD 0 f (t,y)) L (𝓝 (orbD 0 f (x,y))):= (D 0).continuousAt.tendsto.comp hs
    rwa [h0] at H
  have d1t:Tendsto (fun t:ℝ=>orbD 1 f (t,y)) L (𝓝 0):=by
    have H: Tendsto (fun t:ℝ=>orbD 1 f (t,y)) L (𝓝 (orbD 1 f (x,y))):= (D 1).continuousAt.tendsto.comp hs
    rwa [h1] at H
  have dd0t: Tendsto (fun t:ℝ=>orbD 0 (orbD 0 f) (t,y)) L (𝓝 (orbD 0 (orbD 0 f) (x,y))):=
    (DD 0).continuousAt.tendsto.comp hs
  have dd1t: Tendsto (fun t:ℝ=>orbD 1 (orbD 1 f) (t,y)) L (𝓝 (orbD 1 (orbD 1 f) (x,y))):=
    (DD 1).continuousAt.tendsto.comp hs
  have rt(i:OrbitSlot):Tendsto (fun t:ℝ=>orbD i (regularRhoLog S) (t,y)) L
      (𝓝 (orbD i (regularRhoLog S) (x,y))):=
    (orbD_smooth (regularRhoLog_smooth S) i).continuous.continuousAt.tendsto.comp hs
  have singular:=horizon_cot_mul_derivative_tendsto hx hf h0
  have normal:=singular.add ((rt 0).mul d0t)
  rw [mul_zero,add_zero] at normal
  have ct:Tendsto (fun _:ℝ=>Real.cos y/Real.sin y) L (𝓝 (Real.cos y/Real.sin y)):=tendsto_const_nhds
  have tangent:=(ct.add (rt 1)).mul d1t
  rw [mul_zero] at tangent
  have hv:0<S.V (x,y):=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S (x,y))
  have hk:ContDiffAt ℝ ∞ (nativeAreaFields S T).k (x,y):=
    S.a_smooth.contDiffAt.add ((V_smooth S).contDiffAt.log hv.ne')
  have sk:Tendsto (fun t:ℝ=>scale (nativeAreaFields S T).k (t,y)) L
      (𝓝 (scale (nativeAreaFields S T).k (x,y))):=
    (scale_C hk).continuousAt.tendsto.comp hs
  have H:=sk.mul (((dd0t.const_mul (S.μ⁻¹^2)).add dd1t).add
    ((normal.const_mul (S.μ⁻¹^2)).add tangent))
  rw [add_zero] at H
  have E:scale (nativeAreaFields S T).k (x,y)*
      (S.μ⁻¹^2*orbD 0 (orbD 0 f) (x,y)+orbD 1 (orbD 1 f) (x,y)+S.μ⁻¹^2*orbD 0 (orbD 0 f) (x,y))=
      scale (nativeAreaFields S T).k (x,y)*(2*S.μ⁻¹^2*orbD 0 (orbD 0 f) (x,y)+orbD 1 (orbD 1 f) (x,y)):=by ring
  rw [E] at H
  apply H.congr'

  filter_upwards [self_mem_nhdsWithin] with t ht
  have r:=nativeLogDensity_rate S T (show (t,y)∈Exterior from ⟨ht,hy⟩)
  unfold Bochner.lap
  change _=scale (nativeAreaFields S T).k (t,y)*
    (S.μ⁻¹^2*orbD 0 (orbD 0 f) (t,y)+orbD 1 (orbD 1 f) (t,y)+
    (S.μ⁻¹^2*(orbD 0 (logDensity (nativeAreaFields S T)) (t,y)*orbD 0 f (t,y))+
       orbD 1 (logDensity (nativeAreaFields S T)) (t,y)*orbD 1 f (t,y)))
  rw [r.1,r.2]
  unfold cotX cotY
  ring


/-- A local reflected maximum of a smooth scalar in the positive
angular band is an actual two-dimensional local maximum. -/
theorem localMaximum_horizon_of_band_reflections {f:OrbitPlane→ℝ}{x y:ℝ}
    (hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi)(hm:IsMaxOn f closedOrbitRect2 (x,y))
    (he:∀u v, v∈Ioo 0 Real.pi→
      f (-u,v)=f (u,v) ∧ f (2*Real.pi-u,v)=f (u,v)):
    IsLocalMax f (x,y):=by
  rcases hx with rfl|rfl
  · have O:IsOpen (Ioo (-Real.pi) Real.pi×ˢIoo (0:ℝ) Real.pi):=isOpen_Ioo.prod isOpen_Ioo
    have hp:(0,y)∈Ioo (-Real.pi) Real.pi×ˢIoo (0:ℝ) Real.pi:=
      ⟨⟨by linarith [Real.pi_pos],Real.pi_pos⟩,hy⟩
    filter_upwards [O.mem_nhds hp] with q hq
    rcases le_total 0 q.1 with e|e
    · exact hm ⟨⟨e,hq.1.2.le⟩,Ioo_subset_Icc_self hq.2⟩
    · have z:(-q.1,q.2)∈closedOrbitRect2:=
        ⟨⟨by linarith,by linarith [hq.1.1]⟩,Ioo_subset_Icc_self hq.2⟩
      have H:=hm z
      change f (-q.1,q.2)≤f (0,y) at H
      rw [(he q.1 q.2 hq.2).1] at H
      exact H
  · have O:IsOpen (Ioo 0 (2*Real.pi)×ˢIoo (0:ℝ) Real.pi):=isOpen_Ioo.prod isOpen_Ioo
    have hp:(Real.pi,y)∈Ioo 0 (2*Real.pi)×ˢIoo (0:ℝ) Real.pi:=
      ⟨⟨Real.pi_pos,by linarith [Real.pi_pos]⟩,hy⟩
    filter_upwards [O.mem_nhds hp] with q hq
    rcases le_total q.1 Real.pi with e|e
    · exact hm ⟨⟨hq.1.1.le,e⟩,Ioo_subset_Icc_self hq.2⟩
    · have z:(2*Real.pi-q.1,q.2)∈closedOrbitRect2:=
        ⟨⟨by linarith [hq.1.2],by linarith⟩,Ioo_subset_Icc_self hq.2⟩
      have H:=hm z
      change f (2*Real.pi-q.1,q.2)≤f (Real.pi,y) at H
      rw [(he q.1 q.2 hq.2).2] at H
      exact H

theorem nativeWeightedLap_horizon_localMax (S:Space)(T:GlobalTwist S){f:OrbitPlane→ℝ}{x y:ℝ}
    (hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi)(hf:ContDiffAt ℝ 2 f (x,y))
    (hm:IsLocalMax f (x,y)):
    ∃ l≤0,Tendsto (fun t:ℝ=>Bochner.lap S.μ (nativeAreaFields S T).k (logDensity (nativeAreaFields S T)) f (t,y))
      (𝓝[Ioo (0:ℝ) Real.pi] x) (𝓝 l):=by
  have h0(i:OrbitSlot):orbD i f (x,y)=0:=by
    unfold orbD
    rw [hm.fderiv_eq_zero]
    rfl
  have D(i:OrbitSlot):orbD i (orbD i f) (x,y)≤0:=
    TruthMines.Results.KerrDeSitterUniqueness.Comparison.directionalSecond_nonpos_of_localMax
      (v:=planarBasis i) hf hm
  refine ⟨scale (nativeAreaFields S T).k (x,y)*
    (2*S.μ⁻¹^2*orbD 0 (orbD 0 f) (x,y)+orbD 1 (orbD 1 f) (x,y)),?_,
    nativeWeightedLap_horizon_tendsto S T hx hy hf (h0 0) (h0 1)⟩
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (D 0)) (D 1))

/-- Application to the literal Busemann extension at a positive
closed-rectangle maximum on an open horizon. The log is used only
near that positive point; its behavior at zeros is immaterial. -/
theorem nativeBusemannLogLap_horizon_max (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi)
    (hpos:0<nativeBusemannF S T (x,y))
    (hm:IsMaxOn (nativeBusemannF S T) closedOrbitRect2 (x,y)):
    ∃ l≤0,Tendsto (fun t:ℝ=>Bochner.lap S.μ (nativeAreaFields S T).k (logDensity (nativeAreaFields S T))
        (fun z=>Real.log (nativeBusemannF S T z)) (t,y))
      (𝓝[Ioo (0:ℝ) Real.pi] x) (𝓝 l):=by
  have hs:=nativeBusemannF_smoothAt_band S T (z:=(x,y)) hy
  have hm':IsLocalMax (nativeBusemannF S T) (x,y):=
    localMaximum_horizon_of_band_reflections hx hy hm (nativeBusemannF_horizon_reflections S T)
  have hl:IsLocalMax (fun z=>Real.log (nativeBusemannF S T z)) (x,y):=by
    filter_upwards [hm',hs.continuousAt.tendsto.eventually (lt_mem_nhds hpos)] with z hz hzp
    exact Real.log_le_log hzp hz
  have hc:ContDiffAt ℝ 2 (fun z=>Real.log (nativeBusemannF S T z)) (x,y):=
    (hs.log hpos.ne').of_le (by simp)
  exact nativeWeightedLap_horizon_localMax S T hx hy hc hl

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
