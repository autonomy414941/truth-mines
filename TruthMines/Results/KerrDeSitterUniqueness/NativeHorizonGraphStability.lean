/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonGraphMinimum
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Axisymmetric stability of a minimizing horizon

A minimizing horizon has an even graph-area functional under its
actual reflection. For nonnegative inward variations the optical
distance comparison supplies a local minimum. Smoothing the absolute
value of an arbitrary test by `sqrt (d^2 + ε^2)` transfers the
nonnegative quadratic variation to all smooth axisymmetric tests,
including sign-changing ones. This does not assert strict stability,
which requires the separate lapse-flow splitting argument. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

def minimumHorizon (S:Space) (x:ℝ):Prop :=
  (x=0 ∨ x=Real.pi) ∧
  2*Real.pi*(∫ y in (0:ℝ)..Real.pi,meridianDensity S (x,y)) =
    min S.horizonAreaLeft S.horizonAreaRight

theorem graphArea_at_zero (S:Space) (x:ℝ) (d:ℝ→ℝ):
    graphArea S x d 0=2*Real.pi*(∫y in (0:ℝ)..Real.pi,meridianDensity S (x,y)):=by
  simp [graphArea,graphKernel]

theorem graphArea_continuous (S:Space) (x:ℝ) {d:ℝ→ℝ} (hd:ContDiff ℝ ∞ d):
    Continuous (graphArea S x d):=by
  unfold graphArea
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ:=volume) (f:=fun t y=>graphKernel S x d (t,y))
      (graphKernel_smooth S x hd).continuous 0 Real.pi)

theorem graphArea_reflected (S:Space) {x:ℝ} (hx:x=0∨x=Real.pi) (d:ℝ→ℝ) (t:ℝ):
    graphArea S x d (-t)=graphArea S x d t:=by
  unfold graphArea
  congr 1
  apply intervalIntegral.integral_congr
  intro y _
  have V:meridianDensity S (x+(-t)*d y/S.μ,y)=meridianDensity S (x+t*d y/S.μ,y):=by
    unfold meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    change Real.sin y*S.v₀ (x+(-t)*d y/S.μ,y)*Real.exp (S.a (x+(-t)*d y/S.μ,y))=_
    rcases hx with e|e
    · subst x
      rw [show 0+(-t)*d y/S.μ=-(0+t*d y/S.μ) by ring,
        (S.v₀_reflected _ y).1,(S.a_reflected _ y).1]
    · subst x
      rw [show Real.pi+(-t)*d y/S.μ=2*Real.pi-(Real.pi+t*d y/S.μ) by ring,
        (S.v₀_reflected _ y).2.1,(S.a_reflected _ y).2.1]
  simp only [graphKernel]
  rw [V,neg_sq]

theorem graphArea_localMin_of_inward (S:Space) {x:ℝ} (hx:minimumHorizon S x)
    {d:ℝ→ℝ}(hd:ContDiff ℝ ∞ d)(hn:∀y∈Icc (0:ℝ) Real.pi,0≤d y):
    IsLocalMin (graphArea S x d) 0:=by
  have hc:IsCompact (Icc (0:ℝ) Real.pi):=isCompact_Icc
  obtain ⟨ym,hm,hmax⟩:=hc.exists_isMaxOn
    ⟨0,⟨le_rfl,Real.pi_pos.le⟩⟩ hd.continuous.abs.continuousOn
  let M:=|d ym|+1
  have M0:0<M:=by dsimp [M];positivity
  let δ:=S.μ*Real.pi/M
  have δ0:0<δ:=div_pos (mul_pos S.μ_pos Real.pi_pos) M0
  have HA : Tendsto (fun t:ℝ=>|t|) (𝓝 0) (𝓝 0):=by
    have H : Tendsto (fun t:ℝ=>|t|) (𝓝 0) (𝓝 |(0:ℝ)|):=
      continuous_abs.continuousAt
    simpa only [abs_zero] using H
  have window:∀ᶠ t:ℝ in 𝓝 0,|t|<δ:=HA.eventually (eventually_lt_nhds δ0)
  have Habs(t:ℝ):graphArea S x d |t|=graphArea S x d t:=by
    by_cases h:0≤t
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),graphArea_reflected S hx.1]
  filter_upwards [window] with t ht
  have hcap(y:ℝ)(hy:y∈Icc 0 Real.pi):0≤|t| *d y/S.μ ∧ |t| *d y/S.μ<Real.pi:=by
    have B:d y≤M:=by
      have E:=hmax hy
      change |d y|≤|d ym| at E
      dsimp [M]; linarith [le_abs_self (d y)]
    refine ⟨div_nonneg (mul_nonneg (abs_nonneg _) (hn y hy)) S.μ_pos.le,?_⟩
    apply (div_lt_iff₀ S.μ_pos).2
    have A:|t| *d y≤|t| *M:=mul_le_mul_of_nonneg_left B (abs_nonneg _)
    have E:|t| *M<δ * M:=mul_lt_mul_of_pos_right ht M0
    have hδ:δ * M=S.μ*Real.pi:=div_mul_cancel₀ _ M0.ne'
    rw [hδ] at E
    linarith
  rw [graphArea_at_zero,hx.2,←Habs t]
  rcases hx.1 with e|e
  · apply graphArea_ge_min_horizons S x |t| hd
    intro y hy
    rw [e,zero_add]
    exact ⟨(hcap y hy).1,(hcap y hy).2.le⟩
  · rw [←graphArea_reflected S (Or.inr e) d |t|]
    apply graphArea_ge_min_horizons S x (- |t|) hd
    intro y hy
    rw [e]
    simp only [neg_mul,neg_div]
    constructor <;> linarith [(hcap y hy).1,(hcap y hy).2]

private theorem localMin_second_nonneg {f:ℝ→ℝ} {x:ℝ}
    (h:IsLocalMin f x)(hc:ContinuousAt f x):
    0≤deriv (deriv f) x:=by
  by_contra! hn
  have hm:=isLocalMax_of_deriv_deriv_neg hn h.deriv_eq_zero hc
  have E:f=ᶠ[𝓝 x] fun _=>f x:=by
    filter_upwards [h,hm] with q hq kq using le_antisymm kq hq
  have H:=E.deriv.deriv_eq
  simp at H
  linarith

theorem horizonGraphIndex_nonneg_of_inward (S:Space) {x:ℝ} (hx:minimumHorizon S x)
    {d:ℝ→ℝ}(hd:ContDiff ℝ ∞ d)(hn:∀y∈Icc (0:ℝ) Real.pi,0≤d y):
    0≤horizonGraphIndex S x d:=by
  have H:=localMin_second_nonneg (graphArea_localMin_of_inward S hx hd hn)
    (graphArea_continuous S x hd).continuousAt
  rw [graphArea_second_variation S x hd] at H
  by_contra! hn
  exact (not_lt_of_ge H) (mul_neg_of_pos_of_neg (by positivity) hn)

private theorem axisDensity_nonneg (S:Space) {y:ℝ}(hy:y∈Icc 0 Real.pi) (x:ℝ):
    0≤meridianDensity S (x,y):=by
  unfold meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
    (vProfile_pos S (x,y)).le) (Real.exp_nonneg _)

/-- The quadratic form is nonnegative for every smooth axisymmetric
test, with no sign condition. -/
theorem horizonGraphIndex_nonneg (S:Space) {x:ℝ} (hx:minimumHorizon S x)
    {d:ℝ→ℝ}(hd:ContDiff ℝ ∞ d):0≤horizonGraphIndex S x d:=by
  let Q:=fun y=>S.μ⁻¹^2*orbD 0 (orbD 0 (meridianDensity S)) (x,y)
  let U:=∫y in (0:ℝ)..Real.pi,Q y
  have Qc:Continuous Q:=continuous_const.mul
    ((orbD_smooth (orbD_smooth (meridianDensity_smooth S) 0) 0).continuous.comp
      (continuous_const.prodMk continuous_id))
  have dc:Continuous (deriv d):=(contDiff_infty_iff_deriv.mp hd).2.continuous
  have Wc:Continuous (fun y=>meridianDensity S (x,y)):=(meridianDensity_smooth S).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hreg(e:ℝ)(he:0<e):0≤horizonGraphIndex S x d+e^2*U:=by
    let f:=fun y=>Real.sqrt ((d y)^2+e^2)
    have hspos (y:ℝ):0<(d y)^2+e^2:=by positivity
    have fs:ContDiff ℝ ∞ f:=((hd.pow 2).add contDiff_const).sqrt (fun y=>(hspos y).ne')
    have fp(y:ℝ):0<f y:=Real.sqrt_pos.2 (hspos y)
    have f2(y:ℝ):(f y)^2=(d y)^2+e^2:=Real.sq_sqrt (hspos y).le
    have fd(y:ℝ):HasDerivAt f (d y*deriv d y/f y) y:=by
      have H:HasDerivAt (fun y=>(d y)^2+e^2) (2*d y*deriv d y) y:=by
        simpa using (((hd.differentiable (by simp) y).hasDerivAt).pow 2).add_const (e^2)
      have F:=(Real.hasDerivAt_sqrt (hspos y).ne').comp y H
      convert F using 1
      · rfl
      · dsimp [f]
        field_simp [(fp y).ne']
    have fD(y:ℝ):(deriv f y)^2≤(deriv d y)^2:=by
      rw [(fd y).deriv,div_pow,mul_pow,f2]
      apply (div_le_iff₀ (hspos y)).2
      nlinarith only [mul_nonneg (sq_nonneg e) (sq_nonneg (deriv d y))]
    have B:=horizonGraphIndex_nonneg_of_inward S hx fs (fun y _=>(fp y).le)
    have fc:Continuous (deriv f):=(contDiff_infty_iff_deriv.mp fs).2.continuous
    have c1:Continuous (fun y=>meridianDensity S (x,y)*(deriv f y)^2+Q y*(f y)^2):=
      (Wc.mul (fc.pow 2)).add (Qc.mul (fs.continuous.pow 2))
    have c2:Continuous (fun y=>meridianDensity S (x,y)*(deriv d y)^2+Q y*(d y)^2):=
      (Wc.mul (dc.pow 2)).add (Qc.mul (hd.continuous.pow 2))
    have C: (∫y in (0:ℝ)..Real.pi,meridianDensity S (x,y)*(deriv f y)^2+Q y*(f y)^2) ≤
        ∫y in (0:ℝ)..Real.pi,(meridianDensity S (x,y)*(deriv d y)^2+Q y*(d y)^2)+e^2*Q y:=by
      apply intervalIntegral.integral_mono_on Real.pi_pos.le (c1.intervalIntegrable _ _)
        ((c2.add (continuous_const.mul Qc)).intervalIntegrable _ _)
      intro y hy
      rw [f2]
      change meridianDensity S (x,y)*(deriv f y)^2+Q y*(d y^2+e^2) ≤
        meridianDensity S (x,y)*(deriv d y)^2+Q y*d y^2+e^2*Q y
      linarith only [mul_le_mul_of_nonneg_left (fD y) (axisDensity_nonneg S hy x)]
    have c3:IntervalIntegrable (fun y=>e^2*Q y) volume 0 Real.pi:=
      (continuous_const.mul Qc).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (c2.intervalIntegrable _ _) c3,
      intervalIntegral.integral_const_mul] at C
    exact B.trans C
  by_contra! h
  have hc:Continuous (fun e:ℝ=>horizonGraphIndex S x d+e^2*U):=by fun_prop
  have Hc:ContinuousAt (fun e:ℝ=>horizonGraphIndex S x d+e^2*U) 0:=hc.continuousAt
  have hn0:(fun e:ℝ=>horizonGraphIndex S x d+e^2*U) 0<0:=by simpa using h
  have E:∀ᶠ e:ℝ in 𝓝 0,horizonGraphIndex S x d+e^2*U<0 :=
    Hc.tendsto.eventually (eventually_lt_nhds hn0)
  have E':∀ᶠ e:ℝ in 𝓝[>] 0,horizonGraphIndex S x d+e^2*U<0:=
    E.filter_mono nhdsWithin_le_nhds
  obtain ⟨e,hn,he⟩:=(E'.and self_mem_nhdsWithin).exists
  have h0:0<e:=he
  exact (not_lt_of_ge (hreg e h0)) hn

end TruthMines.Results.KerrDeSitterUniqueness
