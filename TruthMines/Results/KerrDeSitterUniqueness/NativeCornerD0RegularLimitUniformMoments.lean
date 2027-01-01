/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitFiniteEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDensityMoment
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedPInteriorHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularLimitFiniteEnergy
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0PSigmaC1Limit
import Mathlib.Tactic

/-! # Uniform regular moments on positive-density windows

The actual common late density ceiling and the positive-window hypothesis
bound the *difference* between a translated reference mean and the
central logarithmic density moment. Thus the existing interior matched
axial estimate bounds the uncentered limit at the common half-window
anchor, uniformly in the translated time. The sine comparison bounds
the other logarithmic field at the same anchor. The actual centered
half-window energy then yields uniformly bounded uncentered moments,
without asserting new regularity at a collapsed edge.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function MeasureTheory
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem log_abs_bounded_of_interval {a x b:ℝ}(ha:0<a)
    (hax:a≤x)(hxb:x≤b): |Real.log x|≤|Real.log a|+|Real.log b|:=by
  have h1:=Real.log_le_log ha hax
  have h2:=Real.log_le_log (ha.trans_le hax) hxb
  exact abs_le.mpr ⟨by linarith only [h1,neg_abs_le (Real.log a),abs_nonneg (Real.log b)],
    by linarith only [h2,le_abs_self (Real.log b),abs_nonneg (Real.log a)]⟩

/-- On expanding actual positive-density windows the gauge correction
between any fixed translated reference and the central normalizing
density moment has one bound, independent of the fixed translation. -/
theorem nativeCorner_positive_window_reference_gauge_bound
    {Λ r0 δ B d Mmax dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hwin:∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s)):
    ∃G≥0,∀s:ℝ,∀ᶠ n in atTop,
      |nativeCornerRetainedReference (S n) (T n) left north r0 (t n+s)-
        Real.log (nativeCornerDensityMoment (S n) (T n) left north r0 (t n))|≤G:=by
  obtain ⟨t0,_,G,hG,HG⟩:=nativeCorner_logD0_reference_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨t1,_,c,hc,C,hC,M,hM,HM⟩:=nativeCornerDensityMoment_uniform_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  let L:=|Real.log dstar|+|Real.log M|
  have hL:0≤L:=by positivity
  refine ⟨G+2*L,by positivity,?_⟩
  intro s
  filter_upwards [ht.eventually_ge_atTop (max t0 t1+|s|),hclass,hwin |s| (abs_nonneg s)] with n hn hcl hw
  let τ:=t n+s
  let D:=nativeCornerDensityMoment (S n) (T n) left north r0 (t n)
  let E:=nativeCornerDensityMoment (S n) (T n) left north r0 τ
  let m:=nativeCornerRetainedReference (S n) (T n) left north r0 τ
  have ht1:t1≤t n:=by linarith only [hn,le_max_right t0 t1,abs_nonneg s]
  have hτ0:t0≤τ:=by dsimp [τ];linarith only [hn,le_max_left t0 t1,neg_abs_le s]
  have hτ1:t1≤τ:=by dsimp [τ];linarith only [hn,le_max_right t0 t1,neg_abs_le s]
  have hd0:dstar≤D:=by
    simpa only [D,add_zero] using hw 0 ⟨by linarith [abs_nonneg s],abs_nonneg s⟩
  have hd1:dstar≤E:=hw s ⟨neg_abs_le s,le_abs_self s⟩
  have hD:D≤M:=(HM (S n) (T n) (t n) ht1 hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2).2.2
  have hE:E≤M:=(HM (S n) (T n) τ hτ1 hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2).2.2
  have hlogD:|Real.log D|≤L:=log_abs_bounded_of_interval hdstar hd0 hD
  have hlogE:|Real.log E|≤L:=log_abs_bounded_of_interval hdstar hd1 hE
  have hm:|m-Real.log E|≤G:=(HG (S n) (T n) τ hτ0 hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2).2
  change |m-Real.log D|≤G+2*L
  calc
    |m-Real.log D|=|(m-Real.log E)+(Real.log E-Real.log D)|:=by ring_nf
    _≤|m-Real.log E|+|Real.log E-Real.log D|:=abs_add_le _ _
    _≤G+2*L:=by
      have H:=abs_add_le (Real.log E) (-Real.log D)
      rw [abs_neg,←sub_eq_add_neg] at H
      linarith only [H,hm,hlogD,hlogE]

private theorem regularHalfWindow_volume (s:ℝ)(upper:Bool):
    (volume:Measure E₂).real (cornerRegularHalfWindow s upper)=Real.pi/4:=by
  let l:=if upper then Real.pi/4 else 0
  let u:=if upper then Real.pi/2 else Real.pi/4
  let K: Set OrbitPlane:=Icc s (s+1)×ˢ Icc l u
  have hm:MeasurableSet K:=measurableSet_Icc.prod measurableSet_Icc
  have hdu:u-l=Real.pi/4:=by
    cases upper <;> simp [l,u]; ring
  change volume.real (euclideanPlane ⁻¹' K)=Real.pi/4
  rw [measureReal_def,euclideanPlane_measurePreserving.measure_preimage hm.nullMeasurableSet]
  unfold K
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith:0≤s+1-s),hdu,
    ENNReal.toReal_ofReal (by positivity:0≤Real.pi/4)]
  ring

/-- On the positive-window class, true common local C¹ convergence and
the global sine comparison upgrade the centered half-window moments
to uniform uncentered L² and derivative L² moments. -/
theorem nativeCornerD0Normalized_regular_limit_uniform_moments
    {Λ r0 δ B d Mmax dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hwin:∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))
    (v pLim:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ 1 pLim (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)) v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n))) (fderiv ℝ v) atTop K∧
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)) pLim atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n))) (fderiv ℝ pLim) atTop K)
    {c C:ℝ}(hc:0<c)(_hC:0≤C)
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
      v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ)):
    ∃N≥0,∀(s:ℝ)(upper:Bool),
      let K:=cornerRegularHalfWindow s upper
      let f:=if upper then pLim else fun z=>Real.log (v z)-pLim z
      IntegrableOn (fun z=>(f z)^2) K∧(∫z in K,(f z)^2)≤N∧
      IntegrableOn (fun z=>‖fderiv ℝ f z‖^2) K∧(∫z in K,‖fderiv ℝ f z‖^2)≤N:=by
  obtain ⟨G,hG,HG⟩:=nativeCorner_positive_window_reference_gauge_bound hΛ hr hry hrδ hδ hδπ
    hB hd hMmax hdstar left north S T t ht hclass hwin
  obtain ⟨tP,_,rP,hrP,MP,hMP,HP,GP⟩:=nativeCorner_matchedP_interior_C1_Holder_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax (by norm_num:0≤(0:ℝ))
    (η:=Real.pi/8) (by positivity) (by linarith [Real.pi_pos]) left north
  obtain ⟨N,hN,HN⟩:=nativeCornerD0Normalized_regular_limit_centered_moments
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north S T t ht hclass v pLim hv hp hpos hlim
  let L:=MP+G/2
  have hL:0≤L:=by positivity
  let A:=L+|Real.log c|+|Real.log C|
  have hA:0≤A:=by positivity
  have hP(s:ℝ):|pLim (cornerRegularWindowAnchor s)|≤L:=by
    let z0:=microscopicEuclidean (0,Real.pi/4)
    let z:=cornerRegularWindowAnchor s
    let a:=s+1/2
    let p:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
    have h0:z0∈cornerPackedRect 0 0 (Real.pi/8) (Real.pi/2-Real.pi/8):=by
      change (0:ℝ)∈Icc 0 0∧Real.pi/4∈Icc (Real.pi/8) (Real.pi/2-Real.pi/8)
      exact ⟨⟨le_rfl,le_rfl⟩,by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    have he:∀ᶠ n in atTop,|p n z|≤L:=by
      filter_upwards [ht.eventually_ge_atTop (tP-a),hclass,HG a] with n hn hcl hg
      let τ:=t n+a
      let m:=nativeCornerRetainedReference (S n) (T n) left north r0 τ
      let D:=nativeCornerDensityMoment (S n) (T n) left north r0 (t n)
      let w:=fun y=>cornerNormalizedPull 1 τ (logCornerP (S n) (T n) left north r0) y-m/2
      have hτ:tP≤τ:=by dsimp [τ];linarith
      have hw:|w z0|≤MP:=(GP (S n) (T n) τ hτ hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2 z0
        (by simpa using h0)).2.1 z0 (mem_closedBall_self hrP.le) |>.1
      have hshift:cornerShiftEquiv (t n) z=cornerShiftEquiv τ z0:=by
        rw [cornerShiftEquiv_apply,cornerShiftEquiv_apply]
        change (t n+(s+1/2),Real.pi/4)=(τ+0,Real.pi/4)
        simp [τ,a]
      have hgw:|m-Real.log D|≤G:=hg
      have hEq:p n z=w z0+(m-Real.log D)/2:=by
        dsimp only [p,nativeCornerD0NormalizedP,nativeCornerShiftedRawP,w,cornerNormalizedPull,D]
        rw [hshift]
        ring
      rw [hEq]
      have H:=abs_add_le (w z0) ((m-Real.log D)/2)
      rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at H
      dsimp [L]
      linarith only [H,hw,hgw]
    have hz:z∈nativeCornerStrip 0 (Real.pi/2):=by
      change 0<Real.pi/4∧Real.pi/4<Real.pi/2
      exact ⟨by positivity,by linarith [Real.pi_pos]⟩
    have J: Tendsto (fun n=>p n z) atTop (𝓝 (pLim z)):=
      ((hlim {z} isCompact_singleton (singleton_subset_iff.mpr hz)).2.2.1).tendsto_at (by simp)
    exact le_of_tendsto J.abs he
  have hAnchor(s:ℝ)(upper:Bool):
      |(if upper then pLim else fun z=>Real.log (v z)-pLim z) (cornerRegularWindowAnchor s)|≤A:=by
    have hsin:Real.sin (2*(Real.pi/4))=1:=by
      rw [show 2*(Real.pi/4)=Real.pi/2 by ring,Real.sin_pi_div_two]
    have H:=hsine (s+1/2) (Real.pi/4) ⟨by positivity,by linarith [Real.pi_pos]⟩
    rw [hsin,mul_one,mul_one] at H
    have hlog:|Real.log (v (cornerRegularWindowAnchor s))|≤|Real.log c|+|Real.log C|:=
      log_abs_bounded_of_interval hc H.1 H.2
    cases upper
    · simp only [Bool.false_eq_true,ite_false]
      have J:=abs_add_le (Real.log (v (cornerRegularWindowAnchor s))) (-pLim (cornerRegularWindowAnchor s))
      rw [abs_neg,←sub_eq_add_neg] at J
      dsimp [A]
      linarith only [J,hlog,hP s]
    · simp only [ite_true]
      exact (hP s).trans (by dsimp [A];linarith only [abs_nonneg (Real.log c),abs_nonneg (Real.log C)])
  refine ⟨2*(N+A^2*(Real.pi/4))+N,by positivity,?_⟩
  intro s upper K f
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let z:=cornerRegularWindowAnchor s
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hf:ContDiffOn ℝ 1 f U:=by
    cases upper
    · intro x hx
      exact (((hv.contDiffAt (hU.mem_nhds hx)).log (hpos x hx).ne').sub
        (hp.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt
    · exact hp
  have hK:IsCompact K:=cornerPackedRect_compact _ _ _ _
  have H:=HN s upper
  have hcent:IntegrableOn (fun x=>(f x-f z)^2) K:=H.1
  have hgrad:IntegrableOn (fun x=>‖fderiv ℝ f x‖^2) K:=H.2.2.1
  have hfi:IntegrableOn (fun x=>(f x)^2) K:=(unit_uncentered_integrabilities f hf s upper hcent hgrad).1
  have hcst:IntegrableOn (fun _:E₂=>A^2) K:=integrableOn_const hK.measure_lt_top.ne
  have hA2:(f z)^2≤A^2:=by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hAnchor s upper) 2
  have hBnd:=setIntegral_mono_on hfi ((hcent.add hcst).const_mul 2) hK.measurableSet
    (fun x _=>by
      change (f x)^2≤2*((f x-f z)^2+A^2)
      nlinarith only [sq_nonneg (f x-2*f z),hA2])
  change (∫x in K,(f x)^2)≤∫x in K,2*((f x-f z)^2+A^2) at hBnd
  rw [integral_const_mul,integral_add hcent hcst,setIntegral_const,smul_eq_mul,
    show volume.real K=Real.pi/4 from regularHalfWindow_volume s upper] at hBnd
  refine ⟨hfi,?_,hgrad,?_⟩
  · linarith only [hBnd,H.2.1,hN]
  · exact H.2.2.2.trans (le_add_of_nonneg_left (by positivity))

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
