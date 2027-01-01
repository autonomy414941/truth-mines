/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularCenteredMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0RegularCenteredMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0PSigmaC1Limit
import Mathlib.Tactic

/-! # Actual half-window moments of the limiting regular fields

The first-moment density and axial field have a given common C¹
limit on the positive strip. The exact density logarithm identity
identifies the other regular field there. Fatou transfers both
centered value and derivative squared-integral bounds. Angular
boundary lines are null, not assumed smooth in the limit.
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

private theorem ae_corner_angle_ne (θ:ℝ):∀ᵐ z:E₂ ∂volume,z 1≠θ:=by
  have hK:MeasurableSet {z:E₂|z 1=θ}:=
    measurableSet_eq_fun (PiLp.continuous_apply 2 (fun _ : Fin 2=>ℝ) 1).measurable measurable_const
  rw [ae_iff]
  simp only [not_not]
  rw [←microscopicMeasureEquiv_preserving.measure_preimage hK.nullMeasurableSet]
  have E:microscopicMeasureEquiv ⁻¹' {z:E₂|z 1=θ}=(univ:Set ℝ)×ˢ ({θ}:Set ℝ):=by
    ext p
    simp [microscopicMeasureEquiv_apply,microscopicEuclidean]
  rw [E,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,mul_zero]

private theorem cornerHalfWindow_restrict_interior (s:ℝ)(upper:Bool):
    (volume:Measure E₂).restrict (cornerRegularHalfWindow s upper)=
      volume.restrict (cornerRegularHalfWindow s upper∩nativeCornerStrip 0 (Real.pi/2)):=by
  apply Measure.restrict_congr_set
  filter_upwards [ae_corner_angle_ne 0,ae_corner_angle_ne (Real.pi/2)] with z h0 h1
  apply propext
  constructor
  · intro hz
    refine ⟨hz,?_⟩
    change 0<z 1∧z 1<Real.pi/2
    change z 0∈Icc s (s+1)∧z 1∈Icc (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4) at hz
    cases upper
    · simp at hz
      exact ⟨lt_of_le_of_ne hz.2.1 h0.symm,by linarith [hz.2.2,Real.pi_pos]⟩
    · simp at hz
      exact ⟨by linarith [hz.2.1,Real.pi_pos],lt_of_le_of_ne hz.2.2 h1⟩
  · exact fun hz=>hz.1

set_option maxHeartbeats 600000 in
/-- Given actual common local C¹ convergence of density and axial
logarithm, their logarithmic regular-field limits have true uniformly
bounded centered moments on each closed half window. -/
theorem nativeCornerD0Normalized_regular_limit_centered_moments
    {Λ r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (v pLim:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ 1 pLim (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)) v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n))) (fderiv ℝ v) atTop K∧
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)) pLim atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n))) (fderiv ℝ pLim) atTop K):
    ∃N≥0,∀(s:ℝ)(upper:Bool),
      let K:=cornerRegularHalfWindow s upper
      let c:=cornerRegularWindowAnchor s
      let f:=if upper then pLim else fun z=>Real.log (v z)-pLim z
      IntegrableOn (fun z=>(f z-f c)^2) K∧(∫z in K,(f z-f c)^2)≤N∧
      IntegrableOn (fun z=>‖fderiv ℝ f z‖^2) K∧(∫z in K,‖fderiv ℝ f z‖^2)≤N:=by
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
  let p:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
  let a:=fun n=>nativeCornerD0NormalizedA (S n) (T n) left north r0 (t n)
  let aLim:=fun z=>Real.log (v z)-pLim z
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have haLim:ContDiffOn ℝ 1 aLim U:=fun z hz=>
    (((hv.contDiffAt (hU.mem_nhds hz)).log (hpos z hz).ne').sub (hp.contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  obtain ⟨tmin,_,N0,_,HD⟩:=nativeCorner_logD0_reference_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  have point(z:E₂)(hz:z∈U):
      Tendsto (fun n=>q n z) atTop (𝓝 (v z))∧
      Tendsto (fun n=>fderiv ℝ (q n) z) atTop (𝓝 (fderiv ℝ v z))∧
      Tendsto (fun n=>p n z) atTop (𝓝 (pLim z))∧
      Tendsto (fun n=>fderiv ℝ (p n) z) atTop (𝓝 (fderiv ℝ pLim z)):=by
    have H:=hlim {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    exact ⟨H.1.tendsto_at (by simp),H.2.1.tendsto_at (by simp),H.2.2.1.tendsto_at (by simp),H.2.2.2.tendsto_at (by simp)⟩
  have pointA(z:E₂)(hz:z∈U):
      Tendsto (fun n=>a n z) atTop (𝓝 (aLim z))∧
      Tendsto (fun n=>fderiv ℝ (a n) z) atTop (𝓝 (fderiv ℝ aLim z)):=by
    have hP:=point z hz
    have hev:∀ᶠ n in atTop,a n z=Real.log (q n z)-p n z∧
      fderiv ℝ (a n) z=(q n z)⁻¹•fderiv ℝ (q n) z-fderiv ℝ (p n) z:=by
      filter_upwards [ht.eventually_ge_atTop (max tmin (-z 0)),hclass] with n hn hcl
      have hD:0<nativeCornerDensityMoment (S n) (T n) left north r0 (t n):=
        (HD (S n) (T n) (t n) ((le_max_left _ _).trans hn) hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2).1
      have hx:r0<(S n).μ*Real.pi:=by linarith [hcl.2.1,mul_pos (S n).μ_pos Real.pi_pos]
      have hy:r0<Real.pi:=by linarith [Real.pi_pos]
      have htime:0≤t n+z 0:=by linarith [(le_max_right tmin (-z 0)).trans hn]
      have hphys:logCornerMap (S n).μ left north r0 (cornerShiftEquiv (t n) z)∈Exterior:=by
        rw [cornerShiftEquiv_apply]
        exact logCornerMap_interior (S n).μ_pos hr hx hy left north htime hz
      let F:=fun y=>logCornerMap (S n).μ left north r0 (cornerShiftEquiv (t n) y)
      have hFc:Continuous F:=(logCornerMap_smooth (S n).μ left north r0).continuous.comp
        (euclideanPlane.contDiff.comp (horizonAffine_smooth (t n) 0 false)).continuous
      have hOpen:IsOpen (F ⁻¹' Exterior):=(isOpen_Ioo.prod isOpen_Ioo).preimage hFc
      have hEq:a n=ᶠ[𝓝 z] (fun y=>Real.log (q n y)-p n y):=by
        filter_upwards [hOpen.mem_nhds hphys] with y hy'
        have E:=nativeCornerD0Normalized_log_eq (S n) (T n) left north r0 (t n) hD hy'
        change Real.log (q n y)=a n y+p n y at E
        linarith only [E]
      have hqpos:0<q n z:=div_pos (logCornerR_pos (S n) (T n) left north r0 hphys) hD
      have hqD:DifferentiableAt ℝ (q n) z:=((nativeCornerD0NormalizedDensity_smooth (S n) (T n) left north r0 (t n)).differentiable (by simp) z)
      have hpD:DifferentiableAt ℝ (p n) z:=by
        have H:=logCornerP_reflected_smoothAt (S n) (T n) left north hr hx hy
          (z:=cornerShiftEquiv (t n) z) (by rw [cornerShiftEquiv_apply];exact htime)
          (by rw [cornerShiftEquiv_apply];exact ⟨hz.1,by linarith [hz.2,Real.pi_pos]⟩)
        exact ((cornerNormalizedPull_smoothAt 1 (t n) H).sub contDiffAt_const).differentiableAt (by simp)
      exact ⟨hEq.eq_of_nhds,by rw [hEq.fderiv_eq];exact ((hqD.hasFDerivAt.log hqpos.ne').sub hpD.hasFDerivAt).fderiv⟩
    have hVd:HasFDerivAt v (fderiv ℝ v z) z:=
      ((hv.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    have hPd:HasFDerivAt pLim (fderiv ℝ pLim z) z:=
      ((hp.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    have hAd:fderiv ℝ aLim z=(v z)⁻¹•fderiv ℝ v z-fderiv ℝ pLim z:=
      ((hVd.log (hpos z hz).ne').sub hPd).fderiv
    refine ⟨?_,?_⟩
    · exact (((Real.continuousAt_log (hpos z hz).ne').tendsto.comp hP.1).sub hP.2.2.1).congr' (hev.mono fun _ hn=>hn.1.symm)
    · rw [hAd]
      exact (((tendsto_inv₀ (hpos z hz).ne').comp hP.1).smul hP.2.1 |>.sub hP.2.2.2).congr' (hev.mono fun _ hn=>hn.2.symm)
  obtain ⟨N,hN,HN⟩:=nativeCornerD0Normalized_regular_centered_moments
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north S T t ht hclass
  refine ⟨N,hN,?_⟩
  intro s upper K c f
  let F:=fun n=>if upper then p n else a n
  have hf:ContDiffOn ℝ 1 f U:=by
    cases upper
    · exact haLim
    · exact hp
  have hF(z:E₂)(hz:z∈U):Tendsto (fun n=>F n z) atTop (𝓝 (f z))∧
      Tendsto (fun n=>fderiv ℝ (F n) z) atTop (𝓝 (fderiv ℝ f z)):=by
    cases upper
    · exact pointA z hz
    · exact ⟨(point z hz).2.2.1,(point z hz).2.2.2⟩
  have hc:c∈U:=by change 0<Real.pi/4∧Real.pi/4<Real.pi/2;exact ⟨by positivity,by linarith [Real.pi_pos]⟩
  have hK:MeasurableSet K:=(cornerPackedRect_compact _ _ _ _).measurableSet
  have hμ:(volume:Measure E₂).restrict K=volume.restrict (K∩U):=cornerHalfWindow_restrict_interior s upper
  have Kmeas:MeasurableSet (K∩U):=hK.inter hU.measurableSet
  have hH:=HN s upper
  have hvmeas:AEStronglyMeasurable (fun z=>(f z-f c)^2) (volume.restrict K):=by
    rw [hμ]
    exact (((hf.continuousOn.sub continuousOn_const).pow 2).mono inter_subset_right).aestronglyMeasurable Kmeas
  have hdmeas:AEStronglyMeasurable (fun z=>‖fderiv ℝ f z‖^2) (volume.restrict K):=by
    rw [hμ]
    exact (((hf.continuousOn_fderiv_of_isOpen hU le_rfl).norm.pow 2).mono inter_subset_right).aestronglyMeasurable Kmeas
  have haev:∀ᵐ z∂volume.restrict K,z∈U:=by
    rw [hμ]
    exact (ae_restrict_mem Kmeas).mono fun z hz=>hz.2
  have hvconv:∀ᵐ z∂volume.restrict K,Tendsto (fun n=>(F n z-F n c)^2) atTop (𝓝 ((f z-f c)^2)):=by
    filter_upwards [haev] with z hz
    exact ((hF z hz).1.sub (hF c hc).1).pow 2
  have hdconv:∀ᵐ z∂volume.restrict K,Tendsto (fun n=>‖fderiv ℝ (F n) z‖^2) atTop (𝓝 (‖fderiv ℝ f z‖^2)):=by
    filter_upwards [haev] with z hz
    exact (hF z hz).2.norm.pow 2
  have hvbound:=centered_fatou_bound (μ:=volume.restrict K) hN
    (fun n z=>sq_nonneg (F n z-F n c)) (fun z=>sq_nonneg (f z-f c)) hvmeas
    (hH.mono fun n hn=>⟨hn.1,hn.2.1⟩) hvconv
  have hdbound:=centered_fatou_bound (μ:=volume.restrict K) hN
    (fun n z=>sq_nonneg ‖fderiv ℝ (F n) z‖) (fun z=>sq_nonneg ‖fderiv ℝ f z‖) hdmeas
    (hH.mono fun n hn=>⟨hn.2.2.1,hn.2.2.2⟩) hdconv
  exact ⟨hvbound.1,hvbound.2,hdbound.1,hdbound.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
