/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMiddleDifferenceH1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorLogDensityH1
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMiddleDifferenceH1
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import Mathlib.Tactic

/-! # The true difference on arbitrary compact interior subwindows

The interior logarithmic density has a fixed-reference H1 bound.
On the axis patch the difference is f−2a, and on the horizon patch
it is 2p−f. The same reference level cancels in either formula.
This supplies actual local H1 bounds away from either physical edge,
not just on the common middle rectangle. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeCorner_interior_difference_H1_on_subset {Λ r0 δ B d Mmax l u:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hl:0<l)(hlu:l<u)(hu:u<Real.pi/2)
    (hlD:l≤Real.pi/8-Real.pi/512)(huD:Real.pi/8+Real.pi/512≤u):
    ∃tmin≥2,∃N≥0,∀(S:Space)(T:GlobalTwist S)(left north upper:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀K:Set E₂,MeasurableSet K→K⊆cornerPackedRect (-1) 1 l u→
      K⊆cornerPackedRect (-1) 1 (cornerAnchorLower upper)
        (cornerAnchorLower upper+cornerAnchorWidth upper) →
      let h:=cornerNormalizedPull 1 t (logCornerDifference S T left north r0)
      IntegrableOn (fun z=>(h z)^2) K∧IntegrableOn (fun z=>‖planarGradient h z‖^2) K∧
      (∫z in K,(h z)^2)+(∫z in K,‖planarGradient h z‖^2)≤N:=by
  obtain ⟨t0,ht0,N0,hN0,H0⟩:=nativeCorner_normalized_window_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax
  obtain ⟨t1,_ht1,N1,hN1,H1⟩:=nativeCorner_interior_logDensity_H1_bound
    (show (-1:ℝ)<1 by norm_num) hl hlu hu
    (show (-1:ℝ)≤ -(Real.pi/512) by linarith [Real.pi_lt_four])
    (show Real.pi/512≤(1:ℝ) by linarith [Real.pi_lt_four]) hlD huD
  refine ⟨max t0 t1,ht0.trans (le_max_left _ _),16*N0+4*N1,by positivity,?_⟩
  intro S T left north upper t ht hS hrx hb hM K hK hKF hKA h
  let F:=cornerNormalizedPull 1 t (fun v=>Real.log (logCornerR S T left north r0 v))
  let A:=cornerNormalizedPull 1 t (cornerRetainedOrbitA S T left north upper r0)
  let P:=cornerNormalizedPull 1 t (logCornerP S T left north r0)
  let a:=cornerNormalizedPull 1 t (logCornerA S left north r0)
  let m:=nativeCornerRetainedReference S T left north r0 t
  let KF:=cornerPackedRect (-1) 1 l u
  let KA:=cornerPackedRect (-1) 1 (cornerAnchorLower upper)
    (cornerAnchorLower upper+cornerAnchorWidth upper)
  have H0':=H0 S T left north upper t ((le_max_left _ _).trans ht) hS hrx hb hM
  have H1':=H1 S T left north r0 t hr hrx hry ((le_max_right _ _).trans ht)
  have hAv:=restrict_nonnegative_moment hKA (fun _=>sq_nonneg _) H0'.2.2.1
  have hAg:=restrict_nonnegative_moment hKA (fun _=>sq_nonneg _) H0'.2.2.2.1
  have hFv:=restrict_nonnegative_moment hKF (fun _=>sq_nonneg _) ⟨H1'.2.2.1,H1'.2.2.2⟩
  have hFg:=restrict_nonnegative_moment hKF (fun _=>sq_nonneg _) ⟨H1'.1,H1'.2.1⟩
  have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have ht2:2≤t:=ht0.trans ((le_max_left _ _).trans ht)
  let U: Set E₂:={z|0<t+z 0∧z 1∈Ioo 0 (Real.pi/2)}
  have hU:IsOpen U:=by
    have h0:Continuous (fun z:E₂=>t+z 0):=
      continuous_const.add ((EuclideanSpace.proj (𝕜:=ℝ) 0).continuous)
    have h1:Continuous (fun z:E₂=>z 1):=(EuclideanSpace.proj (𝕜:=ℝ) 1).continuous
    exact (isOpen_lt continuous_const h0).inter (isOpen_Ioo.preimage h1)
  have hFU:KF⊆U:=by
    intro z hz
    exact ⟨by linarith [hz.1.1],⟨hl.trans_le hz.2.1,hz.2.2.trans_lt hu⟩⟩
  have hgeom(z:E₂)(hz:z∈U):logCornerMap S.μ left north r0 (cornerShiftEquiv t z)∈Exterior:=by
    rw [cornerShiftEquiv_apply]
    exact logCornerMap_interior S.μ_pos hr hx hy left north hz.1.le hz.2
  have hFa(z:E₂)(hz:z∈U):F z=a z+P z:=by
    simpa [F,a,P,cornerNormalizedPull] using logCorner_density_log_eq S T left north r0 (hgeom z hz)
  have hEq(z:E₂)(hz:z∈U):h z=(if upper then 2*A z-F z else F z-2*A z):=by
    have H:=hFa z hz
    have hh:h z=P z-a z:=by simp [h,P,a,cornerNormalizedPull,logCornerDifference]
    cases upper
    · change h z=F z-2*a z;linarith
    · change h z=2*P z-F z;linarith
  have has(z:E₂)(hz:z∈U):ContDiffAt ℝ ∞ a z:=by
    apply cornerNormalizedPull_smoothAt 1 t
    rw [cornerShiftEquiv_apply]
    exact logCornerA_reflected_smoothAt S T left north hr hx hy hz.1.le
      ⟨by linarith [hz.2.1,Real.pi_pos],hz.2.2⟩
  have hps(z:E₂)(hz:z∈U):ContDiffAt ℝ ∞ P z:=by
    apply cornerNormalizedPull_smoothAt 1 t
    rw [cornerShiftEquiv_apply]
    exact logCornerP_reflected_smoothAt S T left north hr hx hy hz.1.le
      ⟨hz.2.1,hz.2.2.trans (by linarith [Real.pi_pos])⟩
  have hfs(z:E₂)(hz:z∈U):ContDiffAt ℝ ∞ F z:=by
    apply ((has z hz).add (hps z hz)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with v hv
    exact hFa v hv
  have hAs(z:E₂)(hz:z∈U):ContDiffAt ℝ ∞ A z:=by
    cases upper
    · exact has z hz
    · exact hps z hz
  have hhs(z:E₂)(hz:z∈U):ContDiffAt ℝ ∞ h z:=by
    have eq:h=fun v=>P v-a v:=by funext v;simp [h,P,a,cornerNormalizedPull,logCornerDifference]
    rw [eq]
    exact (hps z hz).sub (has z hz)
  have hV(z:E₂)(hz:z∈K):(h z)^2≤2*(F z-m)^2+8*(A z-m/2)^2:=by
    rw [hEq z (hFU (hKF hz))]
    cases upper <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      nlinarith [sq_nonneg ((F z-m)+2*(A z-m/2))]
  have hG(z:E₂)(hz:z∈K):‖planarGradient h z‖^2≤
      2*‖planarGradient F z‖^2+8*‖planarGradient A z‖^2:=by
    have hzU:=hFU (hKF hz)
    have E:h=ᶠ[𝓝 z] fun v=>if upper then 2*A v-F v else F v-2*A v:=by
      filter_upwards [hU.mem_nhds hzU] with v hv
      exact hEq v hv
    have hFd: DifferentiableAt ℝ F z:=(hfs z hzU).differentiableAt (by simp)
    have hAd: DifferentiableAt ℝ A z:=(hAs z hzU).differentiableAt (by simp)
    have hFd2:DifferentiableAt ℝ (fun v=>2*A v) z:=hAd.const_mul 2
    have hnorm:‖fderiv ℝ h z‖≤‖fderiv ℝ F z‖+2*‖fderiv ℝ A z‖:=by
      rw [E.fderiv_eq]
      cases upper
      · simp only [Bool.false_eq_true,ite_false]
        change ‖fderiv ℝ (F-(fun v=>2*A v)) z‖≤_
        rw [fderiv_sub hFd hFd2,fderiv_const_mul hAd]
        calc
          _≤‖fderiv ℝ F z‖+‖(2:ℝ)•fderiv ℝ A z‖:=norm_sub_le _ _
          _=_:=by rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(2:ℝ))]
      · simp only [ite_true]
        change ‖fderiv ℝ ((fun v=>2*A v)-F) z‖≤_
        rw [fderiv_sub hFd2 hFd,fderiv_const_mul hAd]
        calc
          _≤‖(2:ℝ)•fderiv ℝ A z‖+‖fderiv ℝ F z‖:=norm_sub_le _ _
          _=_:=by rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(2:ℝ))];ring
    simp_rw [planarGradient_norm_fderiv]
    calc
      _≤(‖fderiv ℝ F z‖+2*‖fderiv ℝ A z‖)^2:=pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _≤_:=by nlinarith [sq_nonneg (‖fderiv ℝ F z‖-2*‖fderiv ℝ A z‖)]
  have hKc:IsCompact KF:=cornerPackedRect_compact _ _ _ _
  have hiV:IntegrableOn (fun z=>(h z)^2) K:=
    ((show ContinuousOn (fun z=>(h z)^2) KF from fun z hz=>
      ((hhs z (hFU hz)).continuousAt.pow 2).continuousWithinAt).integrableOn_compact hKc).mono_set hKF
  have hiG:IntegrableOn (fun z=>‖planarGradient h z‖^2) K:=
    ((show ContinuousOn (fun z=>‖planarGradient h z‖^2) KF from fun z hz=>
      ((planarGradient_continuousAt' (hhs z (hFU hz))).norm.pow 2).continuousWithinAt).integrableOn_compact hKc).mono_set hKF
  have hvb:(∫z in K,(h z)^2)≤2*N1+8*N0:=by
    have J:=setIntegral_mono_on hiV ((hFv.1.const_mul 2).add (hAv.1.const_mul 8)) hK hV
    change (∫z in K,(h z)^2)≤∫z in K,2*(F z-m)^2+8*(A z-m/2)^2 at J
    rw [integral_add (hFv.1.const_mul 2) (hAv.1.const_mul 8),integral_const_mul,integral_const_mul] at J
    linarith [J,hFv.2,hAv.2]
  have hgb:(∫z in K,‖planarGradient h z‖^2)≤2*N1+8*N0:=by
    have J:=setIntegral_mono_on hiG ((hFg.1.const_mul 2).add (hAg.1.const_mul 8)) hK hG
    change (∫z in K,‖planarGradient h z‖^2)≤∫z in K,2*‖planarGradient F z‖^2+8*‖planarGradient A z‖^2 at J
    rw [integral_add (hFg.1.const_mul 2) (hAg.1.const_mul 8),integral_const_mul,integral_const_mul] at J
    linarith [J,hFg.2,hAg.2]
  exact ⟨hiV,hiG,by linarith⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
