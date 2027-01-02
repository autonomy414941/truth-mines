/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0SigmaEquation
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPositiveDensityStaticBootstrap
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0StaticPLimit
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupC1Limit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDifferencePointwise
import Mathlib.Tactic

/-! # Actual positive-density static interior limit

Compact C1 convergence of all three stipulated normalized fields
retains the cosmological potential, rather than discarding it.
Only the true twist source tends to zero. The native weak L1 passage
and static semilinear regularity identify the genuine pointwise limit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private def compactError (K:Set E₂)(f:ℕ→E₂→ℝ) : Prop :=
  (∀ᶠ n in atTop,IntegrableOn (f n) K)∧
    Tendsto (fun n=>∫z in K,|f n z|) atTop (𝓝 0)

private theorem compactError_add {K:Set E₂}(hK:MeasurableSet K)
    {f g:ℕ→E₂→ℝ}(hf:compactError K f)(hg:compactError K g) :
    compactError K (fun n z=>f n z+g n z) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.1,hg.1] with n hn hm
    exact hn.add hm
  · have H:Tendsto (fun n=>(∫z in K,|f n z|)+(∫z in K,|g n z|)) atTop (𝓝 0):=by
      simpa using hf.2.add hg.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
      (Eventually.of_forall fun n=>setIntegral_nonneg hK (fun _ _=>abs_nonneg _)) ?_
    filter_upwards [hf.1,hg.1] with n hn hm
    calc
      _≤∫z in K,|f n z|+|g n z|:=
        setIntegral_mono_on (hn.add hm).abs (hn.abs.add hm.abs) hK
          (fun z _=>abs_add_le _ _)
      _=_:=integral_add hn.abs hm.abs

private theorem compactError_scale {K:Set E₂}{f:ℕ→E₂→ℝ}
    (hf:compactError K f)(a:ℝ) : compactError K (fun n z=>a*f n z) := by
  refine ⟨hf.1.mono fun n hn=>hn.const_mul a,?_⟩
  simp_rw [abs_mul,integral_const_mul]
  simpa using hf.2.const_mul |a|

private theorem compactError_congr {K:Set E₂}(hK:MeasurableSet K)
    {f g:ℕ→E₂→ℝ}(hf:compactError K f)(he:∀ᶠ n in atTop,EqOn (f n) (g n) K) :
    compactError K g := by
  refine ⟨?_,hf.2.congr' ?_⟩
  · filter_upwards [hf.1,he] with n hn h
    exact hn.congr_fun h hK
  · filter_upwards [he] with n hn
    exact setIntegral_congr_fun hK (fun z hz=>congrArg abs (hn hz))

private theorem compactError_uniform {K:Set E₂}(hK:IsCompact K)
    {f:ℕ→E₂→ℝ}{v:E₂→ℝ}
    (hc:∀ᶠ n in atTop,ContinuousOn (f n) K)(hv:ContinuousOn v K)
    (hlim:TendstoUniformlyOn f v atTop K) :
    compactError K (fun n z=>f n z-v z) :=
  ⟨hc.mono fun _ hn=>(hn.sub hv).integrableOn_compact hK,
    compact_uniform_l1 hK f v hc hv hlim⟩

/-- Conditional genuine interior static limit in the positive-density
regime. All six compact C1 convergences, local Holder derivatives,
positive limit density and positive limiting first moment are explicit
hypotheses. The actual three weak equations are derived from the
native sources. No extraction or boundary equation is asserted. -/
theorem nativeCornerD0Normalized_positive_static_limit
    {Λ r0 δ B d Mmax Dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hDstar:0<Dstar)(left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))
    (t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 Dstar))
    (v w τ:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip 0 (Real.pi/2)))
    (hw:ContDiffOn ℝ 1 w (nativeCornerStrip 0 (Real.pi/2)))
    (hτ:ContDiffOn ℝ 1 τ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hHolder:∀z∈nativeCornerStrip 0 (Real.pi/2),∃r>0,closedBall z r⊆nativeCornerStrip 0 (Real.pi/2)∧
      ∃Cv Cw Cτ:ℝ≥0,HolderOnWith Cv (1/3:ℝ≥0) (fderiv ℝ v) (closedBall z r)∧
        HolderOnWith Cw (1/3:ℝ≥0) (fderiv ℝ w) (closedBall z r)∧
        HolderOnWith Cτ (1/3:ℝ≥0) (fderiv ℝ τ) (closedBall z r))
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
      let p:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
      let σ:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
      TendstoUniformlyOn q v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ v) atTop K∧
      TendstoUniformlyOn p w atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (p n)) (fderiv ℝ w) atTop K∧
      TendstoUniformlyOn σ τ atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (σ n)) (fderiv ℝ τ) atTop K):
    let U:=nativeCornerStrip 0 (Real.pi/2)
    let Q:=fun z=>2*Λ*Dstar*Real.exp (2*τ z)
    ContDiffOn ℝ ∞ v U∧ContDiffOn ℝ ∞ w U∧ContDiffOn ℝ ∞ τ U∧
      (∀z∈U,Δ v z= -Q z*v z)∧
      (∀z∈U,Δ w z=cornerStaticDrift v w z-Q z/2)∧
      (∀z∈U,Δ τ z= -cornerStaticDrift v w z-‖planarGradient w z‖^2):=by
  intro U Q
  let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
  let p:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
  let σ:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
  let D:=fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)
  let Qn:=fun n z=>2*Λ*D n*Real.exp (2*σ n z)
  let F:=cornerStaticDrift v w
  let Gn:=fun n z=>‖planarGradient (p n) z‖^2
  let G:=fun z=>‖planarGradient w z‖^2
  let V:=fun n z=>logCornerTwistSource (S n) (T n) left north r0 (cornerShiftEquiv (t n) z)
  let fq:=fun z=> -Q z*v z
  let fp:=fun z=>F z-Q z/2
  let fs:=fun z=> -F z-G z
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hvc:=hv.continuousOn
  have hwc:=hw.continuousOn
  have hτc:=hτ.continuousOn
  have hvd:=hv.continuousOn_fderiv_of_isOpen hU le_rfl
  have hwd:=hw.continuousOn_fderiv_of_isOpen hU le_rfl
  have hFc:ContinuousOn F U:=staticDrift_continuousOn hvc hvd hwd hpos
  have hQc:ContinuousOn Q U:=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hτc))
  have hGc:ContinuousOn G U:=by
    simp only [G,planarGradient_norm_fderiv]
    exact hwd.norm.pow 2
  have hfqc:ContinuousOn fq U:=hQc.neg.mul hvc
  have hfpc:ContinuousOn fp U:=hFc.sub (hQc.div_const 2)
  have hfsc:ContinuousOn fs U:=hFc.neg.sub hGc
  have qs(n:ℕ):ContDiff ℝ ∞ (q n):=nativeCornerD0NormalizedDensity_smooth _ _ _ _ _ _
  have ss(n:ℕ):ContDiff ℝ ∞ (σ n):=by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (cornerNormalizedPull_smoothAt 1 (t n)
      (logCornerSigma_smooth_reflected (S n) left north hr).contDiffAt).sub contDiffAt_const
  have hDpos:∀ᶠ n in atTop,0<D n:=(tendsto_order.1 hD).1 0 hDstar
  have hgeom:∀K:Set E₂,IsCompact K→K⊆U→∀ᶠ n in atTop,∀z∈K,
      logCornerMap (S n).μ left north r0 (cornerShiftEquiv (t n) z)∈Exterior:=by
    intro K hK hKU
    obtain ⟨L,hL,η,hη,hη',hsub⟩:=nativeCorner_compact_principal_rect hK hKU
    filter_upwards [ht.eventually_ge_atTop (L+1),hclass] with n hn hc z hz
    have hrx:r0<(S n).μ*Real.pi:=by linarith [hc.2.1,mul_pos (S n).μ_pos Real.pi_pos]
    have hθ:0<z 1∧z 1<Real.pi/2:=hKU hz
    have hx:z 0∈Icc (-L) L:=(hsub hz).1
    apply logCornerMap_interior (S n).μ_pos hr hrx (by linarith [Real.pi_pos]) left north
    · rw [cornerShiftEquiv_apply]
      change 0≤t n+z 0
      linarith [hx.1]
    · rwa [cornerShiftEquiv_apply]
  have hps:∀K:Set E₂,IsCompact K→K⊆U→∀ᶠ n in atTop,∀z∈K,ContDiffAt ℝ ∞ (p n) z:=by
    intro K hK hKU
    filter_upwards [hgeom K hK hKU] with n hn z hz
    exact nativeCornerD0NormalizedP_smoothAt _ _ _ _ _ _ (hn z hz)
  have hqL1:∀K:Set E₂,IsCompact K→K⊆U→Tendsto (fun n=>∫z in K,|q n z-v z|) atTop (𝓝 0):=by
    intro K hK hKU
    exact compact_uniform_l1 hK q v (Eventually.of_forall fun n=>(qs n).continuous.continuousOn)
      (hvc.mono hKU) (hlim K hK hKU).1
  have hpL1:∀K:Set E₂,IsCompact K→K⊆U→Tendsto (fun n=>∫z in K,|p n z-w z|) atTop (𝓝 0):=by
    intro K hK hKU
    exact compact_uniform_l1 hK p w ((hps K hK hKU).mono fun n hn z hz=>(hn z hz).continuousAt.continuousWithinAt)
      (hwc.mono hKU) (hlim K hK hKU).2.2.1
  have hsL1:∀K:Set E₂,IsCompact K→K⊆U→Tendsto (fun n=>∫z in K,|σ n z-τ z|) atTop (𝓝 0):=by
    intro K hK hKU
    exact compact_uniform_l1 hK σ τ (Eventually.of_forall fun n=>(ss n).continuous.continuousOn)
      (hτc.mono hKU) (hlim K hK hKU).2.2.2.2.1
  have hsrc:∀K:Set E₂,IsCompact K→K⊆U→
      compactError K (fun n z=>Δ (q n) z-fq z)∧
      compactError K (fun n z=>Δ (p n) z-fp z)∧
      compactError K (fun n z=>Δ (σ n) z-fs z):=by
    intro K hK hKU
    have hKm:=hK.measurableSet
    have hlimK:=hlim K hK hKU
    have hpsK:=hps K hK hKU
    have hqn:∀ᶠ n in atTop,ContinuousOn (q n) K∧ContinuousOn (fderiv ℝ (q n)) K∧
        ContinuousOn (fderiv ℝ (p n)) K:=by
      filter_upwards [hpsK] with n hn
      exact ⟨(qs n).continuous.continuousOn,(qs n).continuous_fderiv (by simp) |>.continuousOn,
        fun z hz=>((hn z hz).fderiv_right (m:=∞) (by simp)).continuousAt.continuousWithinAt⟩
    have hdr:compactError K (fun n z=>cornerStaticDrift (q n) (p n) z-F z):=by
      refine ⟨?_,compact_static_drift_l1 hK q p v w hqn (hvc.mono hKU) (hvd.mono hKU)
        (hwd.mono hKU) (fun z hz=>hpos z (hKU hz)) hlimK.1 hlimK.2.1 hlimK.2.2.2.1⟩
      filter_upwards [hqn,hgeom K hK hKU,hDpos] with n hn hg hdn
      have hpq(z:E₂)(hz:z∈K):0<q n z:=div_pos (logCornerR_pos _ _ _ _ _ (hg z hz)) hdn
      exact ((staticDrift_continuousOn hn.1 hn.2.1 hn.2.2 hpq).sub
        (hFc.mono hKU)).integrableOn_compact hK
    have hDL:TendstoUniformlyOn (fun n (_:E₂)=>D n) (fun _=>Dstar) atTop K:=by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hD ε hε] with n hn z hz
      exact dist_comm (Dstar) (D n) ▸ hn
    have hQL:TendstoUniformlyOn Qn Q atTop K:=
      compact_uniform_comp hK (continuousOn_const.prodMk (hτc.mono hKU))
        (SecondHalfPlaneC1Limit.uniform_pair hDL hlimK.2.2.2.2.1)
        (g:=fun a:ℝ×ℝ=>2*Λ*a.1*Real.exp (2*a.2))
        ((continuous_const.mul continuous_fst).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_snd)))
    have hQnc(n:ℕ):Continuous (Qn n):=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (ss n).continuous))
    have hQE:=compactError_uniform hK (Eventually.of_forall fun n=>(hQnc n).continuousOn)
      (hQc.mono hKU) hQL
    have hqQL:TendstoUniformlyOn (fun n z=> -Qn n z*q n z) fq atTop K:=
      compact_uniform_comp hK ((hQc.mono hKU).prodMk (hvc.mono hKU))
        (SecondHalfPlaneC1Limit.uniform_pair hQL hlimK.1)
        (g:=fun a:ℝ×ℝ=> -a.1*a.2) (continuous_fst.neg.mul continuous_snd)
    have hqE:=compactError_uniform hK
      (Eventually.of_forall fun n=>((hQnc n).neg.mul (qs n).continuous).continuousOn)
      (hfqc.mono hKU) hqQL
    let : FiniteDimensional ℝ (E₂→L[ℝ]ℝ) := ContinuousLinearMap.finiteDimensional
    let : ProperSpace (E₂→L[ℝ]ℝ) := FiniteDimensional.proper_real _
    have hGL:TendstoUniformlyOn Gn G atTop K:=by
      simp only [Gn,G,planarGradient_norm_fderiv]
      exact compact_uniform_comp hK (hwd.mono hKU) hlimK.2.2.2.1
        (g:=fun a:E₂→L[ℝ]ℝ=>‖a‖^2) (continuous_norm.pow 2)
    have hGcN:∀ᶠ n in atTop,ContinuousOn (Gn n) K:=by
      filter_upwards [hqn] with n hn
      simp only [Gn,planarGradient_norm_fderiv]
      exact (hn.2.2.norm.pow 2).congr (fun z _=>by simp only [Pi.pow_apply])
    have hGE:=compactError_uniform hK hGcN (hGc.mono hKU) hGL
    obtain ⟨L,hL,η,hη,hη',hsub⟩:=nativeCorner_compact_principal_rect hK hKU
    let E:=cornerPackedRect (-L) L η (Real.pi/2-η)
    have hVi(n:ℕ)(z:E₂):0≤V n z:=logCornerTwistSource_nonneg _ _ _ _ _ _
    have hVest {ε:ℝ}(hε:0<ε):∀ᶠ n in atTop,IntegrableOn (V n) K∧(∫z in K,V n z)≤ε:=by
      obtain ⟨b,_,H⟩:=nativeCorner_interior_twist_energy_uniform_decay
        hΛ hr hry hrδ hδ hδπ hB hd hMmax left north hL hη hη' hε
      filter_upwards [ht.eventually_ge_atTop b,hclass] with n hn hc
      have E0:IntegrableOn (fun z=>‖planarGradient
          (logCornerTwistPlane (S n) (T n) left north r0∘horizonAffine (t n) 0 false) z‖^2) E∧
          IntegrableOn (V n) E∧
          (∫z in E,‖planarGradient (logCornerTwistPlane (S n) (T n) left north r0∘horizonAffine (t n) 0 false) z‖^2+V n z)≤ε:=
        H (S n) (T n) (t n) hn hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      refine ⟨E0.2.1.mono_set hsub,?_⟩
      refine (setIntegral_mono_set E0.2.1 (Eventually.of_forall (hVi n)) (Eventually.of_forall hsub)).trans ?_
      refine (setIntegral_mono_on E0.2.1 (E0.1.add E0.2.1) (cornerPackedRect_compact _ _ _ _).measurableSet ?_).trans E0.2.2
      intro z hz
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hV:compactError K V:=by
      refine ⟨(hVest (ε:=1) (by norm_num)).mono fun n hn=>hn.1,?_⟩
      simp_rw [abs_of_nonneg (hVi _ _)]
      apply tendsto_order.2
      refine ⟨?_,?_⟩
      · intro a ha
        exact Eventually.of_forall fun n=>ha.trans_le (setIntegral_nonneg hKm (fun z _=>hVi n z))
      · intro a ha
        exact (hVest (show 0<a/2 by positivity)).mono fun n hn=>hn.2.trans_lt (by linarith)
    have hRawQ:∀ᶠ n in atTop,∀z:E₂,logCornerQ (S n) left north r0 (cornerShiftEquiv (t n) z)=Qn n z:=by
      filter_upwards [hDpos,hclass] with n hn hc z
      have H:=nativeCornerD0Normalized_potential_eq (S n) (T n) left north r0 (t n) hn z
      rw [hc.1] at H
      exact H
    refine ⟨compactError_congr hKm hqE ?_,?_ ,?_⟩
    · filter_upwards [hRawQ] with n hn z hz
      have H:=nativeCornerD0NormalizedDensity_equation_all (S n) (T n) left north hr (t n) z
      change Δ (q n) z= -cornerNormalizedPull 1 (t n) (logCornerQ (S n) left north r0) z*q n z at H
      have he:cornerNormalizedPull 1 (t n) (logCornerQ (S n) left north r0) z=Qn n z:=by
        simp [cornerNormalizedPull,hn z]
      rw [he] at H
      change -Qn n z*q n z-fq z=Δ (q n) z-fq z
      rw [H]
    · apply compactError_congr hKm
        (compactError_add hKm (compactError_add hKm hdr (compactError_scale hV (-2))) (compactError_scale hQE (-(1/2))))
      filter_upwards [hgeom K hK hKU,hDpos,hRawQ] with n hg hdn hQ z hz
      have H:=nativeCornerD0NormalizedP_equation (S n) (T n) left north hr (t n) hdn (hg z hz)
      change Δ (p n) z=cornerStaticDrift (q n) (p n) z-2*V n z-
        logCornerQ (S n) left north r0 (cornerShiftEquiv (t n) z)/2 at H
      rw [hQ z] at H
      change cornerStaticDrift (q n) (p n) z-F z+(-2)*V n z+
        (-(1/2))*(Qn n z-Q z)=Δ (p n) z-fp z
      rw [H]
      dsimp [fp]
      ring
    · apply compactError_congr hKm
        (compactError_add hKm (compactError_add hKm (compactError_scale hdr (-1)) (compactError_scale hGE (-1))) hV)
      filter_upwards [hgeom K hK hKU,hDpos] with n hg hdn z hz
      have H:=nativeCornerD0NormalizedSigma_equation (S n) (T n) left north hr (t n) hdn (hg z hz)
      change Δ (σ n) z= -cornerStaticDrift (q n) (p n) z-Gn n z+V n z at H
      change (-1)*(cornerStaticDrift (q n) (p n) z-F z)+(-1)*(Gn n z-G z)+V n z=
        Δ (σ n) z-fs z
      rw [H]
      dsimp [fs]
      ring
  have hqw:=weak_poisson_of_compact_L1_source_limit hU q v fq
    (fun K hK hKU=>Eventually.of_forall fun n z hz=>(qs n).contDiffAt)
    (fun K hK hKU=>(hvc.mono hKU).integrableOn_compact hK)
    (fun K hK hKU=>(hfqc.mono hKU).integrableOn_compact hK) hqL1
    (fun K hK hKU=>(hsrc K hK hKU).1.2)
  have hpw:=weak_poisson_of_compact_L1_source_limit hU p w fp hps
    (fun K hK hKU=>(hwc.mono hKU).integrableOn_compact hK)
    (fun K hK hKU=>(hfpc.mono hKU).integrableOn_compact hK) hpL1
    (fun K hK hKU=>(hsrc K hK hKU).2.1.2)
  have hsw:=weak_poisson_of_compact_L1_source_limit hU σ τ fs
    (fun K hK hKU=>Eventually.of_forall fun n z hz=>(ss n).contDiffAt)
    (fun K hK hKU=>(hτc.mono hKU).integrableOn_compact hK)
    (fun K hK hKU=>(hfsc.mono hKU).integrableOn_compact hK) hsL1
    (fun K hK hKU=>(hsrc K hK hKU).2.2.2)
  have gEq(z:E₂):G z=∑i:Fin 2,(partialDeriv i w z)^2:=planarGradient_sq_eq_gradSq _ _
  have H:=positive_density_static_weak_smooth hU hΛ hDstar v w τ hv hw hτ hpos hHolder
    hqw hpw (fun φ hφ=>by simpa only [fs,F,cornerStaticDrift,neg_neg,gEq] using hsw φ hφ)
  obtain ⟨hvs,hws,hτs,hve,hwe,hτe⟩:=H
  refine ⟨hvs,hws,hτs,hve,hwe,?_⟩
  intro z hz
  simpa only [F,cornerStaticDrift,neg_neg,←gEq] using hτe z hz

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
