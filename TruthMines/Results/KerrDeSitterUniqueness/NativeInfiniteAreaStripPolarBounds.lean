/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripApproximation
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.DistanceScalarTests
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Polar time bounds for actual near-minimizing strip bridges

The finite-window geodesic is the verified intrinsic pseudodistance
isometry, not an assumed smooth parametrization. The genuine scalar
height test and vertical competitors give the four polar bounds.
Only finite-window geodesics and the true infinite-strip infimum
are claimed here; there is no limiting curve or polar smoothness
statement.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

private theorem window_distance_finite {F:Fields}{R:ℝ}
    (hF:ContinuousOn (completionDensity F) (finiteAreaStrip R))
    {p q:OrbitPlane}(hp:p∈finiteAreaStrip R)(hq:q∈finiteAreaStrip R):
    areaDistance 1 F (finiteAreaStrip R) p q≠⊤:=by
  obtain ⟨K,hK⟩:=exists_areaDistance_bound (μ:=1)
    ((convex_Icc (-R) R).prod (convex_Icc 0 Real.pi)) (isCompact_Icc.prod isCompact_Icc) hF
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hK p hp q hq)

private theorem window_height_lower {F:Fields}{R c:ℝ}(hc:0<c)
    (hF:ContinuousOn (completionDensity F) (finiteAreaStrip R))
    (hlo:∀p∈finiteAreaStrip R,c*Real.sin p.2≤completionDensity F p)
    {p q:OrbitPlane}(hp:p∈finiteAreaStrip R)(hq:q∈finiteAreaStrip R):
    c*|Real.cos q.2-Real.cos p.2|≤finiteAreaDistance 1 F (finiteAreaStrip R) p q:=by
  have fin:=window_distance_finite hF hp hq
  rw [mul_comm c]
  apply (le_div_iff₀ hc).mp
  rw [div_eq_inv_mul]
  have H:=areaDistance_test_bound (μ:=1) hF (u:=fun z:OrbitPlane=>Real.cos z.2)
    (fun z _=>Real.contDiff_cos.contDiffAt.comp z contDiffAt_snd)
    (show 0≤c⁻¹ by positivity) (p:=p) (q:=q) ?_ fin
  · simpa only [finiteAreaDistance,mul_comm] using H
  · intro z hz v
    have d:HasFDerivAt (fun p:OrbitPlane=>Real.cos p.2)
        ((-Real.sin z.2)•ContinuousLinearMap.snd ℝ ℝ ℝ) z:=
      (Real.hasDerivAt_cos z.2).comp_hasFDerivAt z (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    rw [d.fderiv]
    change |(-Real.sin z.2)*v.2|≤_
    have sn:=Real.sin_nonneg_of_nonneg_of_le_pi hz.2.1 hz.2.2
    rw [abs_mul,abs_neg,abs_of_nonneg sn]
    have w0:0≤completionDensity F z:=(mul_nonneg hc.le sn).trans (hlo z hz)
    have V:|v.2|≤Real.sqrt ((1*v.1)^2+v.2^2):=by
      rw [←Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have S:Real.sin z.2≤c⁻¹*|completionDensity F z|:=by
      rw [abs_of_nonneg w0,←div_eq_inv_mul]
      exact (le_div_iff₀ hc).2 (by linarith [hlo z hz])
    calc
      _≤(c⁻¹*|completionDensity F z|)*|v.2|:=mul_le_mul_of_nonneg_right S (abs_nonneg _)
      _≤_:=by
        unfold areaSpeed
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left V (by positivity)

private theorem window_vertical_upper {F:Fields}{R C:ℝ}(_hC:0≤C)
    (hF:ContinuousOn (completionDensity F) (finiteAreaStrip R))
    (hw:∀p∈finiteAreaStrip R,0≤completionDensity F p∧completionDensity F p≤C*Real.sin p.2)
    {x y z:ℝ}(hx:x∈Icc (-R) R)(hy:0≤y)(hyz:y≤z)(hz:z≤Real.pi):
    finiteAreaDistance 1 F (finiteAreaStrip R) (x,y) (x,z)≤C*(Real.cos y-Real.cos z):=by
  let γ:ℝ→OrbitPlane:=fun t=>(x,y+t*(z-y))
  have reg(t:ℝ):ContDiffAt ℝ 1 γ t:=
    contDiffAt_const.prodMk (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const))
  have derivγ(t:ℝ):HasDerivAt γ (0,z-y) t:=by
    have H:HasDerivAt (fun t:ℝ=>y+t*(z-y)) (z-y) t:=by
      simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const (z-y)).const_add y
    exact (hasDerivAt_const t x).prodMk H
  have img:MapsTo γ (Icc 0 1) (finiteAreaStrip R):=by
    intro t ht
    exact ⟨hx,⟨by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hyz),hy],
      by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hyz),hz]⟩⟩
  have h0:γ 0=(x,y):=by simp [γ]
  have h1:γ 1=(x,z):=by simp [γ]
  have L:=areaDistance_le (HasAreaChain.arc (μ:=1) (F:=F) γ (fun t _=>reg t) img)
  rw [h0,h1,areaArcLength_eq_integral 1 F hF (fun t _=>reg t) img] at L
  have speed(t:ℝ)(ht:t∈Icc 0 1):areaSpeed 1 F (γ t) (deriv γ t)≤
      C*(z-y)*Real.sin (y+t*(z-y)):=by
    rw [(derivγ t).deriv,areaSpeed]
    change |completionDensity F (γ t)| * Real.sqrt ((1*(0:ℝ))^2+(z-y)^2)≤_
    rw [abs_of_nonneg (hw _ (img ht)).1]
    simp only [mul_zero,zero_pow (by norm_num:2≠0),zero_add,Real.sqrt_sq_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hyz)]
    calc
      _≤(C*Real.sin (γ t).2)*(z-y):=mul_le_mul_of_nonneg_right (hw _ (img ht)).2 (sub_nonneg.mpr hyz)
      _=_:=by unfold γ;ring
  have spc:=speed_continuous 1 F hF (fun t _=>reg t) img
  have hc:Continuous (fun t:ℝ=>C*(z-y)*Real.sin (y+t*(z-y))):=by fun_prop
  have H:=intervalIntegral.integral_mono_on zero_le_one
    (spc.intervalIntegrable_of_Icc (μ:=volume) zero_le_one) (hc.intervalIntegrable (μ:=volume) _ _) speed
  have EI:(∫t in (0:ℝ)..1,C*(z-y)*Real.sin (y+t*(z-y)))=C*(Real.cos y-Real.cos z):=by
    let P:ℝ→ℝ:=fun t=> -C*Real.cos (y+t*(z-y))
    have dP(t:ℝ):HasDerivAt P (C*(z-y)*Real.sin (y+t*(z-y))) t:=by
      have D:HasDerivAt (fun t:ℝ=>y+t*(z-y)) (z-y) t:=by
        simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const (z-y)).const_add y
      convert (D.cos.const_mul (-C)) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>dP t) (hc.intervalIntegrable _ _)]
    simp [P]
    ring
  rw [EI] at H
  have T:=ENNReal.toReal_mono ENNReal.ofReal_ne_top L
  rw [ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg zero_le_one (fun t _=>areaSpeed_nonneg 1 F _ _))] at T
  exact T.trans H

private theorem window_axis_zero {F:Fields}{R y C:ℝ}
    (hy:y=0∨y=Real.pi)
    (hF:∀p∈finiteAreaStrip R,0≤completionDensity F p∧completionDensity F p≤
      C*Real.sin p.2)
    {x x':ℝ}(hx:x∈Icc (-R) R)(hx':x'∈Icc (-R) R):
    finiteAreaDistance 1 F (finiteAreaStrip R) (x,y) (x',y)=0:=by
  let γ:ℝ→OrbitPlane:=fun t=>((1-t)*x+t*x',y)
  have reg(t:ℝ):ContDiffAt ℝ 1 γ t:=
    ((contDiffAt_const.sub contDiffAt_id).mul contDiffAt_const |>.add
      (contDiffAt_id.mul contDiffAt_const)).prodMk contDiffAt_const
  have yQ:y∈Icc 0 Real.pi:=by rcases hy with e|e <;> rw [e] <;> exact
    (by constructor <;> linarith [Real.pi_pos])
  have img:MapsTo γ (Icc 0 1) (finiteAreaStrip R):=by
    intro t ht
    refine ⟨?_,yQ⟩
    change (1-t)*x+t*x'∈Icc (-R) R
    exact (convex_Icc (-R) R) hx hx' (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hAx(t:ℝ)(ht:t∈Icc 0 1):F.axial (γ t)=0:=by
    obtain ⟨h0,h1⟩:=hF _ (img ht)
    have sy:Real.sin (γ t).2=0:=by change Real.sin y=0;rcases hy with e|e <;> rw [e] <;> simp
    rw [sy,mul_zero] at h1
    have H:completionDensity F (γ t)=0:=le_antisymm h1 h0
    change F.axial (γ t)*Real.exp (F.conformal (γ t))=0 at H
    exact (mul_eq_zero.mp H).resolve_right (Real.exp_ne_zero _)
  have H:=areaDistance_le (HasAreaChain.arc (μ:=1) (F:=F) γ (fun t _=>reg t) img)
  rw [areaArcLength_axis hAx,show γ 0=(x,y) by simp [γ],show γ 1=(x',y) by simp [γ] ] at H
  unfold finiteAreaDistance
  rw [le_antisymm H bot_le,ENNReal.toReal_zero]

private theorem window_triangle {F:Fields}{R:ℝ}
    (hF:ContinuousOn (completionDensity F) (finiteAreaStrip R))
    {p q r:OrbitPlane}(hp:p∈finiteAreaStrip R)(hq:q∈finiteAreaStrip R)
    (hr:r∈finiteAreaStrip R):
    finiteAreaDistance 1 F (finiteAreaStrip R) p r≤
      finiteAreaDistance 1 F (finiteAreaStrip R) p q+finiteAreaDistance 1 F (finiteAreaStrip R) q r:=by
  have A:=window_distance_finite hF hp hq
  have B:=window_distance_finite hF hq hr
  have T:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨A,B⟩)
    (areaDistance_triangle 1 F (finiteAreaStrip R) p q r)
  rw [ENNReal.toReal_add A B] at T
  exact T

private theorem window_pole_upper {F:Fields}{R c C:ℝ}(hc:0<c)(hC:0≤C)(hR:0<R)
    (hF:ContinuousOn (completionDensity F) (finiteAreaStrip R))
    (hlo:∀p∈finiteAreaStrip R,c*Real.sin p.2≤completionDensity F p)
    (hhi:∀p∈finiteAreaStrip R,completionDensity F p≤C*Real.sin p.2)
    {p:OrbitPlane}(hp:p∈finiteAreaStrip R):
    finiteAreaDistance 1 F (finiteAreaStrip R) (0,0) p≤C*(1-Real.cos p.2)∧
      finiteAreaDistance 1 F (finiteAreaStrip R) p (0,Real.pi)≤C*(1+Real.cos p.2):=by
  let D:=finiteAreaStrip R
  have hx:(0:ℝ)∈Icc (-R) R:=⟨by linarith,hR.le⟩
  have hW(q:OrbitPlane)(hq:q∈D):0≤completionDensity F q∧completionDensity F q≤C*Real.sin q.2:=
    ⟨(mul_nonneg hc.le (Real.sin_nonneg_of_nonneg_of_le_pi hq.2.1 hq.2.2)).trans (hlo q hq),hhi q hq⟩
  have hN:(p.1,0)∈D:=⟨hp.1,⟨le_rfl,Real.pi_pos.le⟩⟩
  have hS:(p.1,Real.pi)∈D:=⟨hp.1,⟨Real.pi_pos.le,le_rfl⟩⟩
  have hN0:(0,0)∈D:=⟨hx,⟨le_rfl,Real.pi_pos.le⟩⟩
  have hS0:(0,Real.pi)∈D:=⟨hx,⟨Real.pi_pos.le,le_rfl⟩⟩
  have A:=window_axis_zero (F:=F) (R:=R) (Or.inl rfl) hW hx hp.1
  have B:=window_axis_zero (F:=F) (R:=R) (Or.inr rfl) hW hp.1 hx
  have N:=window_vertical_upper hC hF hW hp.1 le_rfl hp.2.1 hp.2.2
  have S:=window_vertical_upper hC hF hW hp.1 hp.2.1 hp.2.2 le_rfl
  have T:=window_triangle hF hN0 hN hp
  have U:=window_triangle hF hp hS hS0
  rw [Real.cos_zero] at N
  rw [Real.cos_pi] at S
  constructor <;> linarith

/-- Actual near-infimum finite-rectangle geodesic with both upper and
lower polar height/time bounds. Its distance-isometric parametrization
is inherited directly from the genuine compact pseudodistance. -/
theorem infiniteAreaStrip_near_minimizing_geodesic {F:Fields}{c C ε:ℝ}
    (hc:0<c)(hC:0≤C)(hε:0<ε)
    (hF:ContinuousOn (completionDensity F) infiniteAreaStrip)
    (hlo:∀p∈infiniteAreaStrip,c*Real.sin p.2≤completionDensity F p)
    (hhi:∀p∈infiniteAreaStrip,completionDensity F p≤C*Real.sin p.2):
    let d:=finiteAreaDistance 1 F infiniteAreaStrip (0,0) (0,Real.pi)
    ∃R>0,let D:=finiteAreaStrip R
      let dR:=finiteAreaDistance 1 F D (0,0) (0,Real.pi)
      d≤dR∧dR<d+ε∧
      ∃γ:Icc (0:ℝ) dR→D,
        (∀t,finiteAreaDistance 1 F D (0,0) (γ t).val=t.val∧
          finiteAreaDistance 1 F D (γ t).val (0,Real.pi)=dR-t.val)∧
        (∀s t,finiteAreaDistance 1 F D (γ s).val (γ t).val=|s.val-t.val|)∧
        ∀t, c*(1-Real.cos (γ t).val.2)≤t.val∧
          t.val≤C*(1-Real.cos (γ t).val.2)∧
          c*(1+Real.cos (γ t).val.2)≤dR-t.val∧
          dR-t.val≤C*(1+Real.cos (γ t).val.2):=by
  intro d
  obtain ⟨_,R,hR,hloD,hhiD⟩:=infiniteAreaStrip_finite_approximation hF hε
  let D:=finiteAreaStrip R
  let dR:=finiteAreaDistance 1 F D (0,0) (0,Real.pi)
  have Freg:=hF.mono (finiteAreaStrip_subset R)
  have hlow(p:OrbitPlane)(hp:p∈D):c*Real.sin p.2≤completionDensity F p:=hlo p (finiteAreaStrip_subset R hp)
  have high(p:OrbitPlane)(hp:p∈D):completionDensity F p≤C*Real.sin p.2:=hhi p (finiteAreaStrip_subset R hp)
  have hx:(0:ℝ)∈Icc (-R) R:=⟨by linarith,hR.le⟩
  let p:D:=⟨(0,0),⟨hx,⟨le_rfl,Real.pi_pos.le⟩⟩⟩
  let q:D:=⟨(0,Real.pi),⟨hx,⟨Real.pi_pos.le,le_rfl⟩⟩⟩
  obtain ⟨γ,ends,isom⟩:=exists_area_geodesic (μ:=1)
    ((convex_Icc (-R) R).prod (convex_Icc 0 Real.pi)) (isCompact_Icc.prod isCompact_Icc) Freg p q
  refine ⟨R,hR,hloD,hhiD,γ,ends,isom,?_⟩
  intro t
  have l:=window_height_lower hc Freg hlow p.property (γ t).property
  have r:=window_height_lower hc Freg hlow (γ t).property q.property
  obtain ⟨N,S⟩:=window_pole_upper hc hC hR Freg hlow high (γ t).property
  have en:=ends t
  change c*|Real.cos (γ t).val.2-Real.cos 0|≤_ at l
  change c*|Real.cos Real.pi-Real.cos (γ t).val.2|≤_ at r
  rw [Real.cos_zero,abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _)),neg_sub] at l
  rw [Real.cos_pi,abs_of_nonpos (by linarith [Real.neg_one_le_cos (γ t).val.2]),neg_sub] at r
  change finiteAreaDistance 1 F D (0,0) (γ t).val=t.val∧
    finiteAreaDistance 1 F D (γ t).val (0,Real.pi)=dR-t.val at en
  rw [en.1] at l N
  rw [en.2] at r S
  exact ⟨l,N,by linarith only [r],S⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
end
