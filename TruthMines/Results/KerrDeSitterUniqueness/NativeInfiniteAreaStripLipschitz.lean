/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripCalibration
import Mathlib.Tactic

/-! # Uniform compact interior ranges of recentered area geodesics

The exact finite-window distance parameter is rescaled to [0,1].
The four polar elapsed-time bounds place every truncated parameter
interval in a fixed positive cosine band. The genuine local inverse
distance estimate then becomes a global Lipschitz bound by a finite
subdivision. The midpoint recentering controls the actual range,
without any assertion about a varying-weight limit.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff ENNReal BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

abbrev AreaUnitInterval:=Icc (0:ℝ) 1

def areaScaledParameter {d:ℝ}(hd:0≤d)(s:AreaUnitInterval):Icc (0:ℝ) d:=
  ⟨d*s.val,⟨mul_nonneg hd s.property.1,by nlinarith [mul_nonneg hd (sub_nonneg.mpr s.property.2)]⟩⟩

def areaScaledPoint {R d:ℝ}(hd:0≤d)(γ:Icc (0:ℝ) d→finiteAreaStrip R)
    (s:AreaUnitInterval):OrbitPlane:=(γ (areaScaledParameter hd s)).val

def areaParameterMidpoint:AreaUnitInterval:=⟨1/2,by norm_num⟩

def areaRecenteredPoint {R d:ℝ}(hd:0≤d)(γ:Icc (0:ℝ) d→finiteAreaStrip R)
    (s:AreaUnitInterval):OrbitPlane:=
  areaScaledPoint hd γ s-((areaScaledPoint hd γ areaParameterMidpoint).1,0)

private theorem recentered_dist_eq {R d:ℝ}(hd:0≤d)(γ:Icc (0:ℝ) d→finiteAreaStrip R)
    (s t:AreaUnitInterval):
    dist (areaRecenteredPoint hd γ s) (areaRecenteredPoint hd γ t)=
      dist (areaScaledPoint hd γ s) (areaScaledPoint hd γ t):=by
  rw [dist_eq_norm,dist_eq_norm]
  unfold areaRecenteredPoint
  congr 1
  abel

private theorem duration_of_polar_bounds {c C d:ℝ}(hc:0<c)(hd:0≤d)
    {R:ℝ}(γ:Icc (0:ℝ) d→finiteAreaStrip R)
    (hb:∀t,c*(1-Real.cos (γ t).val.2)≤t.val∧t.val≤C*(1-Real.cos (γ t).val.2)∧
      c*(1+Real.cos (γ t).val.2)≤d-t.val∧d-t.val≤C*(1+Real.cos (γ t).val.2)):
    2*c≤d∧d≤2*C:=by
  let t:Icc (0:ℝ) d:=⟨d,hd,le_rfl⟩
  obtain ⟨lo,hi,rem,_⟩:=hb t
  change c*(1+Real.cos (γ t).val.2)≤d-d at rem
  have h:Real.cos (γ t).val.2= -1:=by
    have den:1+Real.cos (γ t).val.2≤0:=by
      by_contra! hn
      have H:=mul_pos hc hn
      linarith
    linarith [Real.neg_one_le_cos (γ t).val.2]
  rw [h] at lo hi
  change c*(1-(-1:ℝ))≤d at lo
  change d≤C*(1-(-1:ℝ)) at hi
  constructor <;> linarith

/-- On every fixed interior fractional time interval, the recentered
finite-strip geodesics have a uniform Lipschitz constant and bounded
actual Euclidean range. All input time/weight hypotheses remain
literal; this theorem does not extract or identify a limiting curve. -/
theorem finiteAreaStrip_recentered_lipschitz {c C τ:ℝ}
    (hc:0<c)(hC:0≤C)(hτ:0<τ)(hτ':τ<1/2):
    ∃L≥0,∃M≥0,∀(F:Fields)(R d:ℝ)(hd:0≤d),
      ContinuousOn (completionDensity F) (finiteAreaStrip R)→
      (∀p∈finiteAreaStrip R,c*Real.sin p.2≤completionDensity F p)→
      ∀γ:Icc (0:ℝ) d→finiteAreaStrip R,
      (∀s t,finiteAreaDistance 1 F (finiteAreaStrip R) (γ s).val (γ t).val=|s.val-t.val|)→
      (∀t,c*(1-Real.cos (γ t).val.2)≤t.val∧t.val≤C*(1-Real.cos (γ t).val.2)∧
        c*(1+Real.cos (γ t).val.2)≤d-t.val∧d-t.val≤C*(1+Real.cos (γ t).val.2))→
      (∀s t:AreaUnitInterval,s.val∈Icc τ (1-τ)→t.val∈Icc τ (1-τ)→
        dist (areaRecenteredPoint hd γ s) (areaRecenteredPoint hd γ t)≤L*|s.val-t.val|)∧
      (∀s:AreaUnitInterval,s.val∈Icc τ (1-τ)→‖areaRecenteredPoint hd γ s‖≤M):=by
  let κ:=2*c*τ/(C+1)
  have hk:0<κ:=by unfold κ;positivity
  obtain ⟨δ,hδ,K,hK,H⟩:=finiteAreaStrip_band_coordinate_bound hc hk
  let L:=K*(2*C)
  let M:=L+Real.pi
  have hL:0≤L:=by unfold L;positivity
  refine ⟨L,hL,M,by unfold M;positivity,?_⟩
  intro F R d hd hFc hlo γ isom hb
  obtain ⟨dlo,dhi⟩:=duration_of_polar_bounds hc hd γ hb
  let P:=areaScaledPoint hd γ
  let Q:=areaRecenteredPoint hd γ
  have hband(s:AreaUnitInterval)(hs:s.val∈Icc τ (1-τ)):areaCosineBand κ (P s):=by
    obtain ⟨_,A,_,B⟩:=hb (areaScaledParameter hd s)
    change d*s.val≤C*(1-Real.cos (P s).2) at A
    change d-d*s.val≤C*(1+Real.cos (P s).2) at B
    have h1:2*c*τ≤d*s.val:=by
      nlinarith only [mul_le_mul_of_nonneg_right dlo hτ.le,mul_le_mul_of_nonneg_left hs.1 hd]
    have h2:2*c*τ≤d-d*s.val:=by
      have ht:τ≤1-s.val:=by linarith [hs.2]
      nlinarith only [mul_le_mul_of_nonneg_right dlo hτ.le,mul_le_mul_of_nonneg_left ht hd]
    have hθ:(P s).2∈Icc 0 Real.pi:=(γ (areaScaledParameter hd s)).property.2
    refine ⟨hθ,?_ ,?_⟩
    · unfold κ
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [h1,A,Real.cos_le_one (P s).2]
    · unfold κ
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [h2,B,Real.neg_one_le_cos (P s).2]
  have iso(s t:AreaUnitInterval):finiteAreaDistance 1 F (finiteAreaStrip R) (P s) (P t)=
      d*|s.val-t.val|:=by
    have E:=isom (areaScaledParameter hd s) (areaScaledParameter hd t)
    change finiteAreaDistance 1 F (finiteAreaStrip R) (P s) (P t)=|d*s.val-d*t.val| at E
    rw [E,←mul_sub,abs_mul,abs_of_nonneg hd]
  have small(s t:AreaUnitInterval)(hs:s.val∈Icc τ (1-τ))(ht:t.val∈Icc τ (1-τ))
      (h:d*|s.val-t.val|≤δ):dist (Q s) (Q t)≤K*d*|s.val-t.val|:=by
    have E:=H F R hFc hlo (P s) (P t) (γ (areaScaledParameter hd s)).property
      (γ (areaScaledParameter hd t)).property (hband s hs) (hband t ht) (by rwa [iso])
    rw [recentered_dist_eq]
    rw [iso] at E
    exact E.trans_eq (by ring)
  obtain ⟨n,hn⟩:=exists_nat_gt (max 1 (2*C/δ))
  have hn0:0<(n:ℝ):=(by norm_num: (0:ℝ)<1).trans ((le_max_left _ _).trans_lt hn)
  have hstep:2*C/(n:ℝ)≤δ:=by
    apply (div_le_iff₀ hn0).2
    have H':2*C/δ<(n:ℝ):=(le_max_right _ _).trans_lt hn
    have H'':2*C<(n:ℝ)*δ:=(div_lt_iff₀ hδ).1 H'
    linarith
  have ordered(s t:AreaUnitInterval)(hs:s.val∈Icc τ (1-τ))(ht:t.val∈Icc τ (1-τ))
      (hst:s.val≤t.val):dist (Q s) (Q t)≤L*(t.val-s.val):=by
    let u:ℕ→AreaUnitInterval:=fun i=>⟨s.val+(t.val-s.val)*((min i n:ℕ):ℝ)/(n:ℝ),by
      have h0:0≤((min i n:ℕ):ℝ)/(n:ℝ):=by positivity
      have h1:((min i n:ℕ):ℝ)/(n:ℝ)≤1:=(div_le_iff₀ hn0).2
        (by simpa only [one_mul,Nat.cast_le] using (min_le_right i n))
      have A:0≤(t.val-s.val)*(((min i n:ℕ):ℝ)/(n:ℝ)):=mul_nonneg (sub_nonneg.mpr hst) h0
      have B: (t.val-s.val)*(((min i n:ℕ):ℝ)/(n:ℝ))≤t.val-s.val:=
        (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hst)).trans_eq (mul_one _)
      change 0≤s.val+(t.val-s.val)*((min i n:ℕ):ℝ)/(n:ℝ)∧
        s.val+(t.val-s.val)*((min i n:ℕ):ℝ)/(n:ℝ)≤1
      rw [mul_div_assoc]
      constructor <;> linarith [s.property.1,t.property.2,A,B]⟩
    have u0:u 0=s:=by apply Subtype.ext;simp [u]
    have un:u n=t:=by
      apply Subtype.ext
      simp only [u,min_self]
      field_simp [hn0.ne']
      ring
    have uu(i:ℕ):(u i).val∈Icc τ (1-τ):=by
      have h0:0≤((min i n:ℕ):ℝ)/(n:ℝ):=by positivity
      have h1:((min i n:ℕ):ℝ)/(n:ℝ)≤1:=(div_le_iff₀ hn0).2
        (by simpa only [one_mul,Nat.cast_le] using (min_le_right i n))
      have A:0≤(t.val-s.val)*(((min i n:ℕ):ℝ)/(n:ℝ)):=mul_nonneg (sub_nonneg.mpr hst) h0
      have B: (t.val-s.val)*(((min i n:ℕ):ℝ)/(n:ℝ))≤t.val-s.val:=
        (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hst)).trans_eq (mul_one _)
      change τ≤s.val+(t.val-s.val)*((min i n:ℕ):ℝ)/(n:ℝ)∧
        s.val+(t.val-s.val)*((min i n:ℕ):ℝ)/(n:ℝ)≤1-τ
      rw [mul_div_assoc]
      constructor <;> linarith [hs.1,ht.2,A,B]
    have step(i:ℕ)(hi:i∈Finset.range n):
        dist (Q (u i)) (Q (u (i+1)))≤K*d*((t.val-s.val)/(n:ℝ)):=by
      have iN:i<n:=Finset.mem_range.mp hi
      have e:(u (i+1)).val-(u i).val=(t.val-s.val)/(n:ℝ):=by
        change (s.val+(t.val-s.val)*((min (i+1) n:ℕ):ℝ)/(n:ℝ))-
          (s.val+(t.val-s.val)*((min i n:ℕ):ℝ)/(n:ℝ))=_
        rw [min_eq_left iN.le,min_eq_left (Nat.succ_le_of_lt iN),Nat.cast_succ]
        ring
      have ae:|(u i).val-(u (i+1)).val|=(t.val-s.val)/(n:ℝ):=by
        rw [abs_sub_comm, e,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) hn0.le)]
      have lim:d*|(u i).val-(u (i+1)).val|≤δ:=by
        rw [ae]
        have hdif:t.val-s.val≤1:=by linarith [s.property.1,t.property.2]
        have H1:=div_le_div_of_nonneg_right hdif hn0.le
        calc
          _≤(2*C)*((1:ℝ)/(n:ℝ)):=by
            exact mul_le_mul dhi H1 (div_nonneg (sub_nonneg.mpr hst) hn0.le) (by positivity)
          _≤δ:=by rw [mul_one_div];exact hstep
      have E:=small (u i) (u (i+1)) (uu i) (uu (i+1)) lim
      rwa [ae] at E
    have Hs:=dist_le_range_sum_dist (Q∘u) n
    change dist (Q (u 0)) (Q (u n))≤∑i∈Finset.range n,dist (Q (u i)) (Q (u (i+1))) at Hs
    rw [u0,un] at Hs
    calc
      _≤∑i∈Finset.range n,dist (Q (u i)) (Q (u (i+1))):=Hs
      _≤∑i∈Finset.range n,K*d*((t.val-s.val)/(n:ℝ)):=Finset.sum_le_sum step
      _=K*d*(t.val-s.val):=by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        field_simp [hn0.ne']
      _≤L*(t.val-s.val):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dhi hK.le) (sub_nonneg.mpr hst)
  have all(s t:AreaUnitInterval)(hs:s.val∈Icc τ (1-τ))(ht:t.val∈Icc τ (1-τ)):
      dist (Q s) (Q t)≤L*|s.val-t.val|:=by
    by_cases h:s.val≤t.val
    · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub];exact ordered s t hs ht h
    · rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      exact ordered t s ht hs (le_of_not_ge h)
  refine ⟨all,?_⟩
  intro s hs
  have hm:areaParameterMidpoint.val∈Icc τ (1-τ):=by
    change τ≤(1:ℝ)/2∧(1:ℝ)/2≤1-τ
    constructor <;> linarith
  have E:=all s areaParameterMidpoint hs hm
  have Qmid:‖Q areaParameterMidpoint‖≤Real.pi:=by
    unfold Q areaRecenteredPoint
    rw [Prod.norm_def]
    change max |(P areaParameterMidpoint).1-(P areaParameterMidpoint).1|
      |(P areaParameterMidpoint).2-0|≤Real.pi
    have hy:(P areaParameterMidpoint).2∈Icc 0 Real.pi:=(γ (areaScaledParameter hd areaParameterMidpoint)).property.2
    rw [sub_self,abs_zero,sub_zero,abs_of_nonneg hy.1]
    exact max_le Real.pi_pos.le hy.2
  have hab:|s.val-areaParameterMidpoint.val|≤1:=by
    change |s.val-1/2|≤1
    exact abs_le.mpr ⟨by linarith [s.property.1],by linarith [s.property.2]⟩
  calc
    ‖Q s‖≤dist (Q s) (Q areaParameterMidpoint)+‖Q areaParameterMidpoint‖:=by
      rw [dist_eq_norm]
      simpa only [sub_add_cancel] using norm_add_le (Q s-Q areaParameterMidpoint) (Q areaParameterMidpoint)
    _≤L+Real.pi:=add_le_add (E.trans ((mul_le_mul_of_nonneg_left hab hL).trans_eq (mul_one _))) Qmid
    _=M:=rfl

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
end
