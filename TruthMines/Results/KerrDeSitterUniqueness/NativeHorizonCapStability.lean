/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonCapVariation
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic

/-! # Stability of the actual minimizing horizon caps

The inner endpoint is fixed, while the polar endpoint can slide on
the collapsed rod. An inward graph is a true competitor for the
specified area distance. A smooth nonnegative approximation of the
absolute value preserves the inner endpoint and transfers the
nonnegative second variation to every signed smooth test. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness

def horizonCapLower (north:Bool)(y:ℝ):ℝ:=if north then 0 else y
def horizonCapUpper (north:Bool)(y:ℝ):ℝ:=if north then y else Real.pi
def horizonCapPole (north:Bool):ℝ:=if north then 0 else Real.pi

private theorem capEndpoints {y:ℝ}(hy:y∈Ioo (0:ℝ) Real.pi)(north:Bool):
    0≤horizonCapLower north y ∧ horizonCapLower north y≤horizonCapUpper north y ∧
      horizonCapUpper north y≤Real.pi:=by
  cases north <;> simp [horizonCapLower,horizonCapUpper,hy.1.le,hy.2.le]

theorem horizonCapGraphLength_ge_of_minimizing (S:Space)(T:GlobalTwist S)
    (north:Bool){x y:ℝ}(hx:x∈Icc (0:ℝ) Real.pi)(hy:y∈Ioo (0:ℝ) Real.pi)
    {d:ℝ→ℝ}(hd:ContDiff ℝ ∞ d)(hfix:d y=0)(t:ℝ)
    (hin:∀v∈Icc (horizonCapLower north y) (horizonCapUpper north y),x+t*d v/S.μ∈Icc 0 Real.pi)
    (hmin:finiteAreaDistance S.μ (nativeAreaFields S T) closedOrbitRect2
      (0,horizonCapPole north) (x,y)=∫v in horizonCapLower north y..horizonCapUpper north y,
        meridianDensity S (x,v)):
    (∫v in horizonCapLower north y..horizonCapUpper north y,meridianDensity S (x,v))≤
      horizonCapGraphLength S x (horizonCapLower north y) (horizonCapUpper north y) d t:=by
  let F:=nativeAreaFields S T
  let D:=closedOrbitRect2
  have cv:Convex ℝ D:=(convex_Icc _ _).prod (convex_Icc _ _)
  have cp:IsCompact D:=isCompact_Icc.prod isCompact_Icc
  have eq:completionDensity F=meridianDensity S:=rfl
  have WC:ContinuousOn (completionDensity F) D:=by rw [eq];exact (meridianDensity_smooth S).continuous.continuousOn
  have qD:((x,y):OrbitPlane)∈D:=⟨hx,hy.1.le,hy.2.le⟩
  have H:=horizonCapGraphDistance_le S T x t (capEndpoints hy north).1
    (capEndpoints hy north).2.1 (capEndpoints hy north).2.2 hd hin
  cases north
  · simp only [horizonCapLower,horizonCapUpper,horizonCapPole,Bool.false_eq_true,ite_false] at hin hmin H ⊢
    have bD:((0,Real.pi):OrbitPlane)∈D:=⟨⟨le_rfl,Real.pi_pos.le⟩,Real.pi_pos.le,le_rfl⟩
    have gD:((x+t*d Real.pi/S.μ,Real.pi):OrbitPlane)∈D:=
      ⟨hin Real.pi ⟨hy.2.le,le_rfl⟩,Real.pi_pos.le,le_rfl⟩
    have hz:finiteAreaDistance S.μ F D (x+t*d Real.pi/S.μ,Real.pi) (0,Real.pi)=0:=
      collapsed_axis_zero gD bD rfl rfl
        (fun q _ hq=>by change S.V q=0; simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,hq])
    have tri:=finiteAreaDistance_triangle (μ:=S.μ) cv cp WC qD gD bD
    rw [hz,add_zero] at tri
    have sym:finiteAreaDistance S.μ F D (0,Real.pi) (x,y)=
        finiteAreaDistance S.μ F D (x,y) (0,Real.pi):=by unfold finiteAreaDistance;rw [areaDistance_symm]
    change finiteAreaDistance S.μ F D (0,Real.pi) (x,y)=_ at hmin
    rw [←hmin,sym]
    simpa [hfix] using tri.trans (by simpa [hfix] using H)
  · simp only [horizonCapLower,horizonCapUpper,horizonCapPole,ite_true] at hin hmin H ⊢
    have aD:((0,0):OrbitPlane)∈D:=⟨⟨le_rfl,Real.pi_pos.le⟩,le_rfl,Real.pi_pos.le⟩
    have gD:((x+t*d 0/S.μ,0):OrbitPlane)∈D:=
      ⟨hin 0 ⟨le_rfl,hy.1.le⟩,le_rfl,Real.pi_pos.le⟩
    have hz:finiteAreaDistance S.μ F D (0,0) (x+t*d 0/S.μ,0)=0:=
      collapsed_axis_zero aD gD rfl rfl
        (fun q _ hq=>by change S.V q=0; simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,hq])
    have tri:=finiteAreaDistance_triangle (μ:=S.μ) cv cp WC aD gD qD
    rw [hz,zero_add] at tri
    change finiteAreaDistance S.μ F D (0,0) (x,y)=_ at hmin
    rw [←hmin]
    exact tri.trans (by simpa [hfix] using H)

theorem horizonCapGraphLength_localMin_of_inward (S:Space)(T:GlobalTwist S)
    (north:Bool){x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo (0:ℝ) Real.pi)
    {d:ℝ→ℝ}(hd:ContDiff ℝ ∞ d)(hfix:d y=0)
    (hn:∀v∈Icc (horizonCapLower north y) (horizonCapUpper north y),0≤d v)
    (hmin:finiteAreaDistance S.μ (nativeAreaFields S T) closedOrbitRect2
      (0,horizonCapPole north) (x,y)=∫v in horizonCapLower north y..horizonCapUpper north y,
        meridianDensity S (x,v)):
    IsLocalMin (horizonCapGraphLength S x (horizonCapLower north y) (horizonCapUpper north y) d) 0:=by
  let a:=horizonCapLower north y
  let b:=horizonCapUpper north y
  have hab:a≤b:=(capEndpoints hy north).2.1
  have hc:IsCompact (Icc a b):=isCompact_Icc
  obtain ⟨ym,hm,hmax⟩:=hc.exists_isMaxOn (nonempty_Icc.mpr hab) hd.continuous.abs.continuousOn
  let M:=|d ym|+1
  have M0:0<M:=by dsimp [M];positivity
  let δ:=S.μ*Real.pi/M
  have δ0:0<δ:=div_pos (mul_pos S.μ_pos Real.pi_pos) M0
  have HA : Tendsto (fun t:ℝ=>|t|) (𝓝 0) (𝓝 0):=by
    have H : Tendsto (fun t:ℝ=>|t|) (𝓝 0) (𝓝 |(0:ℝ)|):=continuous_abs.continuousAt
    simpa only [abs_zero] using H
  have window:∀ᶠ t:ℝ in 𝓝 0,|t|<δ:=HA.eventually (eventually_lt_nhds δ0)
  have Habs(t:ℝ):horizonCapGraphLength S x a b d |t|=horizonCapGraphLength S x a b d t:=by
    by_cases h:0≤t
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),horizonCapGraphLength_reflected S hx]
  filter_upwards [window] with t ht
  have hcap(v:ℝ)(hv:v∈Icc a b):0≤|t| *d v/S.μ ∧ |t| *d v/S.μ<Real.pi:=by
    have B:d v≤M:=by
      have E:=hmax hv
      change |d v|≤|d ym| at E
      dsimp [M]; linarith [le_abs_self (d v)]
    refine ⟨div_nonneg (mul_nonneg (abs_nonneg _) (hn v hv)) S.μ_pos.le,?_⟩
    apply (div_lt_iff₀ S.μ_pos).2
    have A:|t| *d v≤|t| *M:=mul_le_mul_of_nonneg_left B (abs_nonneg _)
    have E:|t| *M<δ * M:=mul_lt_mul_of_pos_right ht M0
    have hδ:δ * M=S.μ*Real.pi:=div_mul_cancel₀ _ M0.ne'
    rw [hδ] at E
    linarith
  change horizonCapGraphLength S x a b d 0≤horizonCapGraphLength S x a b d t
  rw [horizonCapGraphLength_zero,←Habs t]
  rcases hx with e|e
  · apply horizonCapGraphLength_ge_of_minimizing S T north
      (by rw [e]; exact ⟨le_rfl,Real.pi_pos.le⟩) hy hd hfix _ _ hmin
    intro v hv
    rw [e,zero_add]
    exact ⟨(hcap v hv).1,(hcap v hv).2.le⟩
  · rw [←horizonCapGraphLength_reflected S (Or.inr e) a b d |t|]
    apply horizonCapGraphLength_ge_of_minimizing S T north
      (by rw [e]; exact ⟨Real.pi_pos.le,le_rfl⟩) hy hd hfix _ _ hmin
    intro v hv
    rw [e]
    simp only [neg_mul,neg_div]
    constructor <;> linarith [(hcap v hv).1,(hcap v hv).2]

private theorem capLocalMin_second_nonneg {f:ℝ→ℝ} {x:ℝ}
    (h:IsLocalMin f x)(hc:ContinuousAt f x):0≤deriv (deriv f) x:=by
  by_contra! hn
  have hm:=isLocalMax_of_deriv_deriv_neg hn h.deriv_eq_zero hc
  have E:f=ᶠ[𝓝 x] fun _=>f x:=by
    filter_upwards [h,hm] with q hq kq using le_antisymm kq hq
  have H:=E.deriv.deriv_eq
  simp at H
  linarith

theorem horizonCapIndex_nonneg_of_inward (S:Space)(T:GlobalTwist S)(north:Bool)
    {x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo (0:ℝ) Real.pi)
    {d:ℝ→ℝ}(hd:ContDiff ℝ ∞ d)(hfix:d y=0)
    (hn:∀v∈Icc (horizonCapLower north y) (horizonCapUpper north y),0≤d v)
    (hmin:finiteAreaDistance S.μ (nativeAreaFields S T) closedOrbitRect2
      (0,horizonCapPole north) (x,y)=∫v in horizonCapLower north y..horizonCapUpper north y,
        meridianDensity S (x,v)):
    0≤horizonCapIndex S x (horizonCapLower north y) (horizonCapUpper north y) d:=by
  have H:=capLocalMin_second_nonneg (horizonCapGraphLength_localMin_of_inward S T north hx hy hd hfix hn hmin)
    (horizonCapGraphLength_continuous S x _ _ hd).continuousAt
  rwa [horizonCapGraphLength_second_variation S x (capEndpoints hy north).2.1 hd] at H

/-- The inner endpoint remains fixed for the signed-test approximation,
so the genuine minimizing cap is stable for all smooth tests
vanishing there, not only for nonnegative tests. -/
theorem horizonCapIndex_nonneg (S:Space)(T:GlobalTwist S)(north:Bool)
    {x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo (0:ℝ) Real.pi)
    {d:ℝ→ℝ}(hd:ContDiff ℝ ∞ d)(hfix:d y=0)
    (hmin:finiteAreaDistance S.μ (nativeAreaFields S T) closedOrbitRect2
      (0,horizonCapPole north) (x,y)=∫v in horizonCapLower north y..horizonCapUpper north y,
        meridianDensity S (x,v)):
    0≤horizonCapIndex S x (horizonCapLower north y) (horizonCapUpper north y) d:=by
  let a:=horizonCapLower north y
  let b:=horizonCapUpper north y
  have hab:a≤b:=(capEndpoints hy north).2.1
  let Q:=graphJacobiPotential S x
  let U:=∫v in a..b,|Q v| * |d v|
  have Qc:Continuous Q:=(graphJacobiPotential_smooth S x).continuous
  have dc:Continuous (deriv d):=(contDiff_infty_iff_deriv.mp hd).2.continuous
  have Wc:Continuous (fun v=>meridianDensity S (x,v)):=(meridianDensity_smooth S).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hc(v:ℝ)(hv:v∈Icc a b):0≤meridianDensity S (x,v):=by
    have h0:=((capEndpoints hy north).1.trans hv.1)
    have h1:=hv.2.trans (capEndpoints hy north).2.2
    unfold meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1)
      (vProfile_pos S _).le) (Real.exp_nonneg _)
  have hreg(e:ℝ)(he:0<e):0≤horizonCapIndex S x a b d+2*e*U:=by
    let g:=fun v=>Real.sqrt ((d v)^2+e^2)
    let f:=fun v=>g v-e
    have hspos(v:ℝ):0<(d v)^2+e^2:=by positivity
    have gs:ContDiff ℝ ∞ g:=((hd.pow 2).add contDiff_const).sqrt (fun v=>(hspos v).ne')
    have fs:ContDiff ℝ ∞ f:=gs.sub contDiff_const
    have gp(v:ℝ):0<g v:=Real.sqrt_pos.2 (hspos v)
    have g2(v:ℝ):(g v)^2=(d v)^2+e^2:=Real.sq_sqrt (hspos v).le
    have f0(v:ℝ):0≤f v:=by
      dsimp [f]
      nlinarith [g2 v,gp v,sq_nonneg (d v)]
    have fe(v:ℝ):(f v)^2=(d v)^2-2*e*f v:=by
      dsimp [f]
      nlinarith only [g2 v]
    have fAbs(v:ℝ):f v≤|d v|:=by
      have E:=fe v
      have H:=mul_nonneg he.le (f0 v)
      nlinarith [f0 v,abs_nonneg (d v),sq_abs (d v)]
    have fy:f y=0:=by simp [f,g,hfix,Real.sqrt_sq he.le]
    have fd(v:ℝ):HasDerivAt f (d v*deriv d v/g v) v:=by
      have H:HasDerivAt (fun v=>(d v)^2+e^2) (2*d v*deriv d v) v:=by
        simpa using (((hd.differentiable (by simp) v).hasDerivAt).pow 2).add_const (e^2)
      have F:=((Real.hasDerivAt_sqrt (hspos v).ne').comp v H).sub_const e
      convert F using 1
      · rfl
      · dsimp [g]
        field_simp [(gp v).ne']
    have fD(v:ℝ):(deriv f v)^2≤(deriv d v)^2:=by
      rw [(fd v).deriv,div_pow,mul_pow,g2]
      apply (div_le_iff₀ (hspos v)).2
      nlinarith only [mul_nonneg (sq_nonneg e) (sq_nonneg (deriv d v))]
    have B:=horizonCapIndex_nonneg_of_inward S T north hx hy fs fy (fun v _=>f0 v) hmin
    have fc:Continuous (deriv f):=(contDiff_infty_iff_deriv.mp fs).2.continuous
    have c1:Continuous (fun v=>meridianDensity S (x,v)*(deriv f v)^2+Q v*(f v)^2):=
      (Wc.mul (fc.pow 2)).add (Qc.mul (fs.continuous.pow 2))
    have c2:Continuous (fun v=>meridianDensity S (x,v)*(deriv d v)^2+Q v*(d v)^2):=
      (Wc.mul (dc.pow 2)).add (Qc.mul (hd.continuous.pow 2))
    have c3:Continuous (fun v=>2*e*(|Q v| * |d v|)):=
      continuous_const.mul (Qc.abs.mul hd.continuous.abs)
    have C: (∫v in a..b,meridianDensity S (x,v)*(deriv f v)^2+Q v*(f v)^2) ≤
        ∫v in a..b,(meridianDensity S (x,v)*(deriv d v)^2+Q v*(d v)^2)+2*e*(|Q v| * |d v|):=by
      apply intervalIntegral.integral_mono_on hab (c1.intervalIntegrable _ _)
        ((c2.add c3).intervalIntegrable _ _)
      intro v hv
      rw [fe]
      have H1:=mul_le_mul_of_nonneg_left (fD v) (hc v hv)
      have H2:=mul_le_mul_of_nonneg_right (neg_le_abs (Q v)) (f0 v)
      have H3:=mul_le_mul_of_nonneg_left (fAbs v) (abs_nonneg (Q v))
      have H4:=mul_le_mul_of_nonneg_left (H2.trans H3) (show 0≤2*e by positivity)
      change meridianDensity S (x,v)*(deriv f v)^2+Q v*((d v)^2-2*e*f v) ≤
        meridianDensity S (x,v)*(deriv d v)^2+Q v*(d v)^2+2*e*(|Q v| * |d v|)
      nlinarith only [H1,H4]
    rw [intervalIntegral.integral_add (c2.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at C
    exact B.trans C
  by_contra! h
  have hc':Continuous (fun e:ℝ=>horizonCapIndex S x a b d+2*e*U):=by fun_prop
  have hn0:(fun e:ℝ=>horizonCapIndex S x a b d+2*e*U) 0<0:=by simpa [a,b] using h
  have Ev:∀ᶠ e:ℝ in 𝓝 0,horizonCapIndex S x a b d+2*e*U<0:=
    hc'.continuousAt.tendsto.eventually (eventually_lt_nhds hn0)
  have Ev':∀ᶠ e:ℝ in 𝓝[>] 0,horizonCapIndex S x a b d+2*e*U<0:=
    Ev.filter_mono nhdsWithin_le_nhds
  obtain ⟨e,hn,he⟩:=(Ev'.and self_mem_nhdsWithin).exists
  exact (not_lt_of_ge (hreg e he)) hn

/-- At a crossing with both literal horizon caps distance-minimizing,
the total graph index is nonnegative on the codimension-one
subspace of tests vanishing at the crossing ordinate. -/
theorem horizonGraphIndex_nonneg_at_cap_crossing (S:Space)(T:GlobalTwist S)
    {x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo (0:ℝ) Real.pi)
    (hNorth:finiteAreaDistance S.μ (nativeAreaFields S T) closedOrbitRect2 (0,0) (x,y)=
      ∫v in (0:ℝ)..y,meridianDensity S (x,v))
    (hSouth:finiteAreaDistance S.μ (nativeAreaFields S T) closedOrbitRect2 (0,Real.pi) (x,y)=
      ∫v in y..Real.pi,meridianDensity S (x,v))
    {d:ℝ→ℝ}(hd:ContDiff ℝ ∞ d)(hfix:d y=0):
    0≤horizonGraphIndex S x d:=by
  have hN:0≤horizonCapIndex S x 0 y d:=horizonCapIndex_nonneg S T true hx hy hd hfix hNorth
  have hS:0≤horizonCapIndex S x y Real.pi d:=horizonCapIndex_nonneg S T false hx hy hd hfix hSouth
  rw [←horizonCapIndex_split S x y hd]
  exact add_nonneg hN hS

end TruthMines.Results.KerrDeSitterUniqueness
end
