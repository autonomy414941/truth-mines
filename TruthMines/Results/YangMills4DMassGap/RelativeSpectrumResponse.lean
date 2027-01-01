/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.RelativeGapContinuation
public import TruthMines.Results.YangMills4DMassGap.TwoTrajectoryResponse
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! # Transfer-spectrum response with the actual partition normalization

The common positive transfer spectrum is an explicit hypothesis.
Its shorter-time margin dominates the whole absolutely continuous
interpolation. Taking sums of the individual gap-weight estimates
gives the true defect estimate without assuming termwise
differentiation or any pre-existing small defect along the path.
A derivative of the actual partition defect, whenever present,
has the same bound, including at the endpoints.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.InterpolatedResponse

structure RelativeSpectrum (ι:Type*) (L K a b B:ℝ) where
  E : ι→ℝ→ℝ
  gap_pos : ∀ j t,t∈Icc (0:ℝ) 1→0<E j t
  gap_ac : ∀ j,AbsolutelyContinuousOnInterval (E j) 0 1
  gap_variation : ∀ j,∀ᵐ t:ℝ,t∈Icc (0:ℝ) 1→
    |deriv (E j) t|≤K*E j t*(a+b*min ((E j t)^2) 1)
  short_trace_summable : Summable (fun j=>Real.exp (-(L/2)*E j 0))
  short_trace_bound : (∑' j,Real.exp (-(L/2)*E j 0))≤B

variable {ι:Type*}{L K a b B:ℝ}

def RelativeSpectrum.trace (S:RelativeSpectrum ι L K a b B)(r t:ℝ):ℝ:=
  ∑' j,Real.exp (-(r*L)*S.E j t)

def RelativeSpectrum.defect (S:RelativeSpectrum ι L K a b B)(t:ℝ):ℝ:=
  2*Real.log (1+S.trace 1 t)-Real.log (1+S.trace 2 t)

private theorem RelativeSpectrum.weight_le_initial (S:RelativeSpectrum ι L K a b B)
    (hL:0<L)(hK:0≤K)(ha:0≤a)(hb:0≤b)
    (hsmall:K*(a+b)≤Real.log (4/3:ℝ)){r t:ℝ}(hr:1≤r)(ht:t∈Icc (0:ℝ) 1)(j:ι):
    Real.exp (-(r*L)*S.E j t)≤Real.exp (-(L/2)*S.E j 0):=by
  have h:=relativeGap_continuation hK ha hb (S.gap_ac j) (S.gap_pos j) (S.gap_variation j) hsmall ht
  apply Real.exp_le_exp.mpr
  have H:=mul_le_mul_of_nonneg_left h.1 hL.le
  have hpos:S.E j 0>0:=S.gap_pos j 0 (by simp)
  have h₁: L*S.E j t≤(r*L)*S.E j t:=by
    have h₂:=mul_le_mul_of_nonneg_right hr (mul_nonneg hL.le (S.gap_pos j t ht).le)
    nlinarith only [h₂]
  nlinarith only [H,h₁,mul_pos hL hpos]

theorem RelativeSpectrum.trace_summable (S:RelativeSpectrum ι L K a b B)
    (hL:0<L)(hK:0≤K)(ha:0≤a)(hb:0≤b)
    (hsmall:K*(a+b)≤Real.log (4/3:ℝ)){r t:ℝ}(hr:1≤r)(ht:t∈Icc (0:ℝ) 1):
    Summable (fun j=>Real.exp (-(r*L)*S.E j t)):=
  Summable.of_nonneg_of_le (fun _=>(Real.exp_pos _).le)
    (S.weight_le_initial hL hK ha hb hsmall hr ht) S.short_trace_summable

theorem RelativeSpectrum.trace_nonneg (S:RelativeSpectrum ι L K a b B)(r t:ℝ):
    0≤S.trace r t:=tsum_nonneg fun _=>(Real.exp_pos _).le

/-- All-time trace differences are bounded by the same genuine
initial trace, with the respective time multiplier. -/
theorem RelativeSpectrum.trace_difference (S:RelativeSpectrum ι L K a b B)
    (hL:0<L)(hK:0≤K)(ha:0≤a)(hb:0≤b)
    (hsmall:K*(a+b)≤Real.log (4/3:ℝ)){r x y:ℝ}(hr:1≤r)
    (hx:x∈Icc (0:ℝ) 1)(hy:y∈Icc (0:ℝ) 1):
    |S.trace r y-S.trace r x|≤r*spectralVariationCoefficient L K a b*B*|y-x|:=by
  let C:=r*spectralVariationCoefficient L K a b
  let w:=fun j=>Real.exp (-(L/2)*S.E j 0)
  have hC:0≤C:=mul_nonneg (zero_le_one.trans hr) (spectralVariationCoefficient_nonneg hK ha hb)
  have hdom:Summable (fun j=>C*w j*|y-x|):=(S.short_trace_summable.mul_left C).mul_right _
  have hpt(j:ι):|Real.exp (-(r*L)*S.E j y)-Real.exp (-(r*L)*S.E j x)|≤C*w j*|y-x|:=
    relativeGap_weight_difference hL hK ha hb hr (S.gap_ac j) (S.gap_pos j) (S.gap_variation j) hsmall hx hy
  have hsum:Summable (fun j=>|Real.exp (-(r*L)*S.E j y)-Real.exp (-(r*L)*S.E j x)|):=
    Summable.of_nonneg_of_le (fun _=>abs_nonneg _) hpt hdom
  have hs:=S.trace_summable hL hK ha hb hsmall hr hx
  have ht:=S.trace_summable hL hK ha hb hsmall hr hy
  unfold RelativeSpectrum.trace
  rw [←ht.tsum_sub hs]
  calc
    _≤∑' j,|Real.exp (-(r*L)*S.E j y)-Real.exp (-(r*L)*S.E j x)|:=by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f:=fun j=>Real.exp (-(r*L)*S.E j y)-Real.exp (-(r*L)*S.E j x))
        (by simpa only [Real.norm_eq_abs] using hsum)
    _≤∑' j,C*w j*|y-x|:=hsum.tsum_le_tsum hpt hdom
    _=C*(∑' j,w j)*|y-x|:=by rw [tsum_mul_right,tsum_mul_left]
    _≤_:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left S.short_trace_bound hC) (abs_nonneg _)

private theorem log_one_add_difference_oneSided {x y:ℝ}(hx:0≤x)(hy:0≤y):
    Real.log (1+x)-Real.log (1+y)≤|x-y|:=by
  by_cases h:x≤y
  · have H:=Real.log_le_log (by positivity : 0<1+x) (show 1+x≤1+y by linarith)
    linarith only [H,abs_nonneg (x-y)]
  · have h':y≤x:=le_of_lt (lt_of_not_ge h)
    have H:=Real.log_le_sub_one_of_pos (div_pos (by positivity : 0<1+x) (by positivity : 0<1+y))
    rw [Real.log_div (by positivity : 1+x≠0) (by positivity : 1+y≠0)] at H
    rw [abs_of_nonneg (sub_nonneg.mpr h')]
    calc
      _≤(1+x)/(1+y)-1:=H
      _=(x-y)/(1+y):=by field_simp;ring
      _≤x-y:=div_le_self (sub_nonneg.mpr h') (by linarith)

private theorem log_one_add_difference {x y:ℝ}(hx:0≤x)(hy:0≤y):
    |Real.log (1+x)-Real.log (1+y)|≤|x-y|:=by
  have H:=log_one_add_difference_oneSided hx hy
  have G:=log_one_add_difference_oneSided hy hx
  rw [abs_sub_comm y x] at G
  exact abs_le.mpr ⟨by linarith only [G],H⟩

/-- The full defect is uniformly Lipschitz on the physical
interpolation, with the exact constant of Theorem 1. -/
theorem RelativeSpectrum.defect_difference (S:RelativeSpectrum ι L K a b B)
    (hL:0<L)(hK:0≤K)(ha:0≤a)(hb:0≤b)
    (hsmall:K*(a+b)≤Real.log (4/3:ℝ)){x y:ℝ}
    (hx:x∈Icc (0:ℝ) 1)(hy:y∈Icc (0:ℝ) 1):
    |S.defect y-S.defect x|≤4*spectralVariationCoefficient L K a b*B*|y-x|:=by
  have h₁:|Real.log (1+S.trace 1 y)-Real.log (1+S.trace 1 x)|≤
      1*spectralVariationCoefficient L K a b*B*|y-x|:=
    (log_one_add_difference (S.trace_nonneg _ _) (S.trace_nonneg _ _)).trans
      (S.trace_difference hL hK ha hb hsmall le_rfl hx hy)
  have h₂:|Real.log (1+S.trace 2 y)-Real.log (1+S.trace 2 x)|≤
      2*spectralVariationCoefficient L K a b*B*|y-x|:=
    (log_one_add_difference (S.trace_nonneg _ _) (S.trace_nonneg _ _)).trans
      (S.trace_difference hL hK ha hb hsmall (by norm_num) hx hy)
  unfold RelativeSpectrum.defect
  calc
    _=|2*(Real.log (1+S.trace 1 y)-Real.log (1+S.trace 1 x))-
          (Real.log (1+S.trace 2 y)-Real.log (1+S.trace 2 x))|:=by congr 1;ring
    _≤|2*(Real.log (1+S.trace 1 y)-Real.log (1+S.trace 1 x))|+
          |Real.log (1+S.trace 2 y)-Real.log (1+S.trace 2 x)|:=by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (2*(Real.log (1+S.trace 1 y)-Real.log (1+S.trace 1 x))) (0:ℝ)
        (Real.log (1+S.trace 2 y)-Real.log (1+S.trace 2 x))
    _≤2*(1*spectralVariationCoefficient L K a b*B*|y-x|)+
          2*spectralVariationCoefficient L K a b*B*|y-x|:=by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂
    _=_:=by ring

/-- A derivative on the closed parameter interval inherits a genuine
pairwise variation bound. Both one-sided endpoint limits are used,
so an a.e. gap hypothesis need not be replaced by differentiability
at the endpoints. -/
theorem abs_derivative_le_of_interval_difference {F:ℝ→ℝ}{t d C:ℝ}
    (ht:t∈Icc (0:ℝ) 1)(hderiv:HasDerivAt F d t)
    (hpair:∀x∈Icc (0:ℝ) 1,∀y∈Icc (0:ℝ) 1,|F y-F x|≤C*|y-x|):
    |d|≤C:=by
  have hslope(y:ℝ)(hy:y∈Icc (0:ℝ) 1)(hne:y≠t):|slope F t y|≤C:=by
    rw [slope_fun_def_field,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr (hpair t ht y hy)
  by_cases h:t<1
  · let : NeBot (𝓝[Ioo t 1] t):=left_nhdsWithin_Ioo_neBot h
    have hlim:Tendsto (slope F t) (𝓝[Ioo t 1] t) (𝓝 d):=
      (hasDerivWithinAt_iff_tendsto_slope' (show t∉Ioo t 1 by simp)).mp hderiv.hasDerivWithinAt
    exact le_of_tendsto hlim.abs (eventually_mem_nhdsWithin.mono fun y hy=>
      hslope y ⟨ht.1.trans hy.1.le,hy.2.le⟩ hy.1.ne')
  · have ht1:t=1:=le_antisymm ht.2 (le_of_not_gt h)
    have ht0:0<t:=by rw [ht1];norm_num
    let : NeBot (𝓝[Ioo 0 t] t):=right_nhdsWithin_Ioo_neBot ht0
    have hlim:Tendsto (slope F t) (𝓝[Ioo 0 t] t) (𝓝 d):=
      (hasDerivWithinAt_iff_tendsto_slope' (show t∉Ioo 0 t by simp)).mp hderiv.hasDerivWithinAt
    exact le_of_tendsto hlim.abs (eventually_mem_nhdsWithin.mono fun y hy=>
      hslope y ⟨hy.1.le,hy.2.le.trans ht.2⟩ hy.2.ne)

/-- Cancellation of the extensive ground-state factor in the actual
two partition functions. -/
theorem RelativeSpectrum.partition_defect_eq (S:RelativeSpectrum ι L K a b B)
    (Zs Zd c:ℝ→ℝ)
    (hs:∀ t∈Icc (0:ℝ) 1,Zs t=Real.exp (L*c t)*(1+S.trace 1 t))
    (hd:∀ t∈Icc (0:ℝ) 1,Zd t=Real.exp (2*L*c t)*(1+S.trace 2 t))
    {t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    2*Real.log (Zs t)-Real.log (Zd t)=S.defect t:=by
  have h₁:0<1+S.trace 1 t:=by linarith [S.trace_nonneg 1 t]
  have h₂:0<1+S.trace 2 t:=by linarith [S.trace_nonneg 2 t]
  rw [hs t ht,hd t ht,Real.log_mul (Real.exp_pos _).ne' h₁.ne',
    Real.log_mul (Real.exp_pos _).ne' h₂.ne',Real.log_exp,Real.log_exp]
  unfold RelativeSpectrum.defect
  ring

/-- A derivative of the true defect under the common normalized
transfer-spectrum representation satisfies the exact response
estimate, without any bound on the crossover index. -/
theorem RelativeSpectrum.partition_response (S:RelativeSpectrum ι L K a b B)
    (hL:0<L)(hK:0≤K)(ha:0≤a)(hb:0≤b)
    (hsmall:K*(a+b)≤Real.log (4/3:ℝ))
    (Zs Zd c:ℝ→ℝ)
    (hs:∀ t∈Icc (0:ℝ) 1,Zs t=Real.exp (L*c t)*(1+S.trace 1 t))
    (hd:∀ t∈Icc (0:ℝ) 1,Zd t=Real.exp (2*L*c t)*(1+S.trace 2 t))
    {t d:ℝ}(ht:t∈Icc (0:ℝ) 1)
    (hderiv:HasDerivAt (fun t=>2*Real.log (Zs t)-Real.log (Zd t)) d t):
    |d|≤4*spectralVariationCoefficient L K a b*B:=by
  apply abs_derivative_le_of_interval_difference ht hderiv
  intro x hx y hy
  rw [S.partition_defect_eq Zs Zd c hs hd hy,S.partition_defect_eq Zs Zd c hs hd hx]
  exact S.defect_difference hL hK ha hb hsmall hx hy

end TruthMines.Results.YangMills4DMassGap.InterpolatedResponse
