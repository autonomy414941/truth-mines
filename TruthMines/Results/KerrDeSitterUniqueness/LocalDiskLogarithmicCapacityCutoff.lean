/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGreenBounds
public import TruthMines.Core.Analysis.EllipticRegularity.Sobolev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Smooth planar logarithmic cutoffs of vanishing Dirichlet energy

The smooth transition has constant values on the inner and outer
radial regions. Its actual Euclidean derivative costs at most
a constant times the inverse logarithmic width, by the genuine
polar integration formula on the annulus.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency (unitSphere_norm)
open TruthMines.Core.MeasureTheory.SphereMeasure

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private def logCutoffInner (R k:ℝ):ℝ:=R*Real.exp (-k)

private def logCutoffArg (R k s:ℝ):ℝ:=(Real.log R-Real.log s)/k

private def logCutoffOrigin (R k:ℝ)(x:Plane):ℝ:=
  if x=0 then 1 else Real.smoothTransition (logCutoffArg R k ‖x‖)

private theorem logCutoffOrigin_nonneg_le (R k:ℝ)(x:Plane):
    0≤logCutoffOrigin R k x∧logCutoffOrigin R k x≤1:=by
  by_cases hx:x=0
  · simp [logCutoffOrigin,hx]
  · simp only [logCutoffOrigin,hx,ite_false]
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private theorem logCutoffOrigin_inner {R k:ℝ}(hR:0<R)(hk:0<k){x:Plane}
    (hx:‖x‖≤logCutoffInner R k):logCutoffOrigin R k x=1:=by
  by_cases hz:x=0
  · simp [logCutoffOrigin,hz]
  · have hn:0<‖x‖:=norm_pos_iff.mpr hz
    have H:=Real.log_le_log hn hx
    dsimp [logCutoffInner] at H
    rw [Real.log_mul hR.ne' (Real.exp_pos _).ne',Real.log_exp] at H
    have harg:1≤logCutoffArg R k ‖x‖:=(le_div_iff₀ hk).mpr (by linarith)
    rw [logCutoffOrigin,ite_eq_right hz,Real.smoothTransition.one_of_one_le harg]

private theorem logCutoffOrigin_outer {R k:ℝ}(hR:0<R)(hk:0<k){x:Plane}
    (hx:R≤‖x‖):logCutoffOrigin R k x=0:=by
  have hn:0<‖x‖:=hR.trans_le hx
  have hz:x≠0:=norm_pos_iff.mp hn
  have harg:logCutoffArg R k ‖x‖≤0:=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.log_le_log hR hx)) hk.le
  rw [logCutoffOrigin,ite_eq_right hz,Real.smoothTransition.zero_of_nonpos harg]

private theorem logCutoffOrigin_inner_germ {R k:ℝ}(hR:0<R)(hk:0<k){x:Plane}
    (hx:‖x‖<logCutoffInner R k):
    logCutoffOrigin R k=ᶠ[𝓝 x] fun _=>1:=by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
  exact logCutoffOrigin_inner hR hk (mem_ball_zero_iff.mp hy).le

private theorem logCutoffOrigin_outer_germ {R k:ℝ}(hR:0<R)(hk:0<k){x:Plane}
    (hx:R<‖x‖):
    logCutoffOrigin R k=ᶠ[𝓝 x] fun _=>0:=by
  have hO:IsOpen {y:Plane|R<‖y‖}:=isOpen_lt continuous_const continuous_norm
  filter_upwards [hO.mem_nhds hx] with y hy
  exact logCutoffOrigin_outer hR hk hy.le

private theorem logCutoffOrigin_away_germ (R k:ℝ){x:Plane}(hx:x≠0):
    logCutoffOrigin R k=ᶠ[𝓝 x] fun y=>Real.smoothTransition (logCutoffArg R k ‖y‖):=by
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp [logCutoffOrigin,hy]

private theorem logCutoffOrigin_smooth {R k:ℝ}(hR:0<R)(hk:0<k):
    ContDiff ℝ ∞ (logCutoffOrigin R k):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x=0
  · subst x
    apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    apply logCutoffOrigin_inner_germ hR hk
    rw [norm_zero]
    exact mul_pos hR (Real.exp_pos _)
  · have hn:ContDiffAt ℝ ∞ (fun y:Plane=>‖y‖) x:=contDiffAt_norm ℝ hx
    have hlog:=hn.log (norm_ne_zero_iff.mpr hx)
    have harg:ContDiffAt ℝ ∞ (fun y:Plane=>logCutoffArg R k ‖y‖) x:=
      (contDiffAt_const.sub hlog).div_const k
    have hs:ContDiff ℝ ∞ Real.smoothTransition:=Real.smoothTransition.contDiff
    exact (hs.contDiffAt.comp x harg).congr_of_eventuallyEq
      (logCutoffOrigin_away_germ R k hx)

private theorem logCutoffOrigin_fderiv_inner {R k:ℝ}(hR:0<R)(hk:0<k){x:Plane}
    (hx:‖x‖<logCutoffInner R k):fderiv ℝ (logCutoffOrigin R k) x=0:=by
  rw [(logCutoffOrigin_inner_germ hR hk hx).fderiv_eq]
  simp

private theorem logCutoffOrigin_fderiv_outer {R k:ℝ}(hR:0<R)(hk:0<k){x:Plane}
    (hx:R<‖x‖):fderiv ℝ (logCutoffOrigin R k) x=0:=by
  rw [(logCutoffOrigin_outer_germ hR hk hx).fderiv_eq]
  simp

private theorem logCutoffOrigin_fderiv_bound {R k M:ℝ}(hk:0<k)(hM:0≤M)
    (hder:∀s:ℝ,|deriv Real.smoothTransition s|≤M){x:Plane}(hx:x≠0):
    ‖fderiv ℝ (logCutoffOrigin R k) x‖≤M/(k*‖x‖):=by
  let r:=‖x‖
  have hr:0<r:=norm_pos_iff.mpr hx
  have hNorm:ContDiffAt ℝ ∞ (fun y:Plane=>‖y‖) x:=contDiffAt_norm ℝ hx
  let N:=fderiv ℝ (fun y:Plane=>‖y‖) x
  have hN:‖N‖≤1:=NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E:=Plane))
  have harg:HasDerivAt (logCutoffArg R k) (-r⁻¹/k) r:=
    ((Real.hasDerivAt_log hr.ne').const_sub (Real.log R)).div_const k
  have hstep:HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (logCutoffArg R k r))
      (logCutoffArg R k r):=
    ((Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num) _).hasDerivAt
  have hd:HasDerivAt (fun s=>Real.smoothTransition (logCutoffArg R k s))
      (deriv Real.smoothTransition (logCutoffArg R k r)*(-r⁻¹/k)) r:=hstep.comp r harg
  have D:HasFDerivAt (fun y:Plane=>Real.smoothTransition (logCutoffArg R k ‖y‖))
      ((deriv Real.smoothTransition (logCutoffArg R k r)*(-r⁻¹/k)) • N) x:=by
    exact hd.comp_hasFDerivAt x (hNorm.differentiableAt (by simp)).hasFDerivAt
  rw [(logCutoffOrigin_away_germ R k hx).fderiv_eq,D.fderiv,norm_smul,Real.norm_eq_abs,
    abs_mul,abs_div,abs_neg,abs_of_nonneg (inv_nonneg.mpr hr.le),abs_of_pos hk]
  calc
    _≤M*(r⁻¹/k)*1:=mul_le_mul
      (mul_le_mul_of_nonneg_right (hder _) (div_nonneg (inv_nonneg.mpr hr.le) hk.le)) hN
      (norm_nonneg _) (mul_nonneg hM (div_nonneg (inv_nonneg.mpr hr.le) hk.le))
    _=M/(k*‖x‖):=by dsimp [r];ring

/-- Exact decay of the actual Dirichlet energy of the centered radial
cutoff, using the native Euclidean polar measure and the ordinary
integral of the reciprocal radius. -/
private theorem logCutoffOrigin_energy {R k M:ℝ}(hR:0<R)(hk:0<k)(hM:0≤M)
    (hder:∀s:ℝ,|deriv Real.smoothTransition s|≤M):
    (∫x:Plane,‖fderiv ℝ (logCutoffOrigin R k) x‖^2)≤surfaceMass*M^2/k:=by
  let a:=logCutoffInner R k
  let f:Plane→ℝ:=fun x=>‖fderiv ℝ (logCutoffOrigin R k) x‖^2
  let g:ℝ→ℝ:=fun r=>r*sphereIntegral f r
  have ha:0<a:=mul_pos hR (Real.exp_pos _)
  have haR:a≤R:=by
    dsimp [a,logCutoffInner]
    simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk.le)) hR.le
  have hf:Continuous f:=((logCutoffOrigin_smooth hR hk).continuous_fderiv (by simp)).norm.pow 2
  have hg:Continuous g:=continuous_id.mul (continuous_sphereIntegral hf)
  have hglobal:(∫x:Plane,f x)=∫x in ball (0:Plane) (R+1),f x:=by
    rw [←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈ball (0:Plane) (R+1)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hs:R<‖x‖:=by
        have h:=not_lt.mp (fun hlt=>hx (mem_ball_zero_iff.mpr hlt))
        linarith
      simp [f,logCutoffOrigin_fderiv_outer hR hk hs]
  have hball:(∫x in ball (0:Plane) (R+1),f x)=∫r in 0..R+1,g r:=by
    rw [integral_ball_eq_interval (n:=2) (by decide) hf (show 0≤R+1 by linarith)]
    simp only [sphereSurfaceIntegral,Nat.reduceSubDiff,pow_one,g]
  have hsmall:∀r∈Ioo 0 a,g r=0:=by
    intro r hr
    have H:sphereIntegral f r=0:=by
      unfold sphereIntegral
      have hzero:(fun w:UnitSphere 2=>f (r • (w:Plane)))=fun _=>0:=by
        funext w
        have Hnorm:‖r • (w:Plane)‖=r:=by rw [norm_smul,unitSphere_norm,Real.norm_eq_abs,abs_of_pos hr.1,mul_one]
        have hz:fderiv ℝ (logCutoffOrigin R k) (r • (w:Plane))=0:=
          logCutoffOrigin_fderiv_inner hR hk (by rw [Hnorm];exact hr.2)
        simp [f,hz]
      rw [hzero]
      simp
    simp [g,H]
  have hlarge:∀r∈Ioo R (R+1),g r=0:=by
    intro r hr
    have hr0:0<r:=hR.trans hr.1
    have H:sphereIntegral f r=0:=by
      unfold sphereIntegral
      have hzero:(fun w:UnitSphere 2=>f (r • (w:Plane)))=fun _=>0:=by
        funext w
        have Hnorm:‖r • (w:Plane)‖=r:=by rw [norm_smul,unitSphere_norm,Real.norm_eq_abs,abs_of_pos hr0,mul_one]
        have hz:fderiv ℝ (logCutoffOrigin R k) (r • (w:Plane))=0:=
          logCutoffOrigin_fderiv_outer hR hk (by rw [Hnorm];exact hr.1)
        simp [f,hz]
      rw [hzero]
      simp
    simp [g,H]
  have hI0:(∫r in 0..a,g r)=0:=by
    rw [intervalIntegral.integral_of_le ha.le,←setIntegral_congr_set Ioo_ae_eq_Ioc]
    calc _=∫r in Ioo 0 a,(0:ℝ):=setIntegral_congr_fun measurableSet_Ioo hsmall
         _=0:=by simp
  have hI2:(∫r in R..R+1,g r)=0:=by
    rw [intervalIntegral.integral_of_le (by linarith:R≤R+1),←setIntegral_congr_set Ioo_ae_eq_Ioc]
    calc _=∫r in Ioo R (R+1),(0:ℝ):=setIntegral_congr_fun measurableSet_Ioo hlarge
         _=0:=by simp
  have hsplit:=intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ:=volume) (0:ℝ) a) (hg.intervalIntegrable (μ:=volume) a R)
  rw [hI0,zero_add] at hsplit
  have hsplit':=intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ:=volume) (0:ℝ) R) (hg.intervalIntegrable (μ:=volume) R (R+1))
  rw [hI2,add_zero] at hsplit'
  have hpoint (r:ℝ)(hr:r∈Icc a R):g r≤(surfaceMass*M^2/k^2)*r⁻¹:=by
    have hr0:0<r:=ha.trans_le hr.1
    have hSphere:sphereIntegral f r≤surfaceMass*(M/(k*r))^2:=by
      unfold sphereIntegral
      have hsc:Continuous (fun w:UnitSphere 2=>r • (w:Plane)):=
        (continuous_const : Continuous (fun _:UnitSphere 2=>r)).smul continuous_subtype_val
      have hcont:Continuous (fun w:UnitSphere 2=>f (r • (w:Plane))) :=hf.comp hsc
      calc
        _≤∫ _w:UnitSphere 2,(M/(k*r))^2 ∂surfaceMeasure 2:=by
          apply integral_mono (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _)
          intro w
          have hn:‖r • (w:Plane)‖=r:=by rw [norm_smul,unitSphere_norm,Real.norm_eq_abs,abs_of_pos hr0,mul_one]
          have hz:r • (w:Plane)≠0:=norm_pos_iff.mp (by rwa [hn])
          have H:=logCutoffOrigin_fderiv_bound (R:=R) hk hM hder hz
          rw [hn] at H
          exact pow_le_pow_left₀ (norm_nonneg _) H 2
        _=_:=by rw [integral_const,surfaceMass,smul_eq_mul]
    calc
      _≤r*(surfaceMass*(M/(k*r))^2):=mul_le_mul_of_nonneg_left hSphere hr0.le
      _=_:=by field_simp [hr0.ne',hk.ne']
  have hInv:ContinuousOn (fun r:ℝ=>(surfaceMass*M^2/k^2)*r⁻¹) (Icc a R):=
    continuousOn_const.mul (continuousOn_inv₀.mono (fun r hr=>by
      have h:=ha.trans_le hr.1
      exact h.ne'))
  have hBound:=intervalIntegral.integral_mono_on (μ:=volume) haR (hg.intervalIntegrable (μ:=volume) a R)
    (hInv.intervalIntegrable_of_Icc haR) hpoint
  rw [hglobal,hball,←hsplit',←hsplit]
  calc
    _≤∫r in a..R,(surfaceMass*M^2/k^2)*r⁻¹:=hBound
    _=(surfaceMass*M^2/k^2)*Real.log (R/a):=by
      rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ha hR]
    _=surfaceMass*M^2/k:=by
      have he:R/a=Real.exp k:=by
        dsimp [a,logCutoffInner]
        rw [Real.exp_neg]
        field_simp [hR.ne',(Real.exp_pos k).ne']
      rw [he,Real.log_exp]
      field_simp [hk.ne']

/-- Smooth compactly supported real cutoffs around a point of the
actual Euclidean plane, equal to one on successively smaller disks.
Their Dirichlet energies are bounded by C/(n+1). -/
theorem exists_logarithmic_capacity_cutoffs {R:ℝ}(hR:0<R)(c:Plane):
    ∃C≥0,∃φ:ℕ→Plane→ℝ,∀n,
      ContDiff ℝ ∞ (φ n)∧HasCompactSupport (φ n)∧tsupport (φ n)⊆closedBall c R∧
      (∀z,0≤φ n z∧φ n z≤1)∧
      EqOn (φ n) (fun _=>1) (closedBall c (R*Real.exp (-((n:ℝ)+1))))∧
      (∫z,‖fderiv ℝ (φ n) z‖^2)≤C/((n:ℝ)+1):=by
  obtain ⟨M,hM,hder⟩:=exists_bound_deriv_smoothTransition
  let φ:ℕ→Plane→ℝ:=fun n z=>logCutoffOrigin R ((n:ℝ)+1) (z-c)
  refine ⟨surfaceMass*M^2,mul_nonneg surfaceMass_pos.le (sq_nonneg _),φ,?_⟩
  intro n
  let k:ℝ:=(n:ℝ)+1
  have hk:0<k:=by dsimp [k];positivity
  have hs:ContDiff ℝ ∞ (φ n):=(logCutoffOrigin_smooth hR hk).comp (contDiff_id.sub contDiff_const)
  have hSupp:tsupport (φ n)⊆closedBall c R:=by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    by_contra h
    have hnorm:R<‖z-c‖:=by
      change ¬dist z c≤R at h
      rw [dist_eq_norm] at h
      exact not_le.mp h
    exact hz (logCutoffOrigin_outer hR hk hnorm.le)
  have hc:HasCompactSupport (φ n):=(isCompact_closedBall c R).of_isClosed_subset isClosed_closure hSupp
  have he:(∫z,‖fderiv ℝ (φ n) z‖^2)=
      ∫z,‖fderiv ℝ (logCutoffOrigin R k) z‖^2:=by
    have H(z:Plane):fderiv ℝ (φ n) z=fderiv ℝ (logCutoffOrigin R k) (z+(-c)):=by
      change fderiv ℝ (fun w:Plane=>logCutoffOrigin R k (w-c)) z=_
      simp_rw [sub_eq_add_neg]
      exact fderiv_comp_add_right (f:=logCutoffOrigin R k) (x:=z) (-c)
    simp_rw [H]
    exact (measurePreserving_add_right (volume:Measure Plane) (-c)).integral_comp
      (Homeomorph.addRight (-c)).measurableEmbedding (fun z:Plane=>‖fderiv ℝ (logCutoffOrigin R k) z‖^2)
  refine ⟨hs,hc,hSupp,fun z=>logCutoffOrigin_nonneg_le _ _ _,?_,?_⟩
  · intro z hz
    exact logCutoffOrigin_inner hR hk (by simpa only [mem_closedBall,dist_eq_norm,logCutoffInner,k] using hz)
  · rw [he]
    exact logCutoffOrigin_energy hR hk hM.le hder

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
