/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCompactTestIntegrals
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicBandSourceIntegrals
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLocalizedWaveEstimate

/-!
# Local mass estimates from the coupled compact tests

The cubic curvature mass controls its squared-angular-partition
mass with two or three inverse powers of the slope. The radial
transport mass controls the transported components with two
inverse powers. The full differentiated field is recovered
from the exact cutoff derivative identity with only the
undifferentiated curvature cutoff error left over.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open PreparedRadialFrame

def curvatureTestDensity (a:E→ℝ) (us:CurvatureIndex→E→ℝ) (z:E):ℝ:=
  a z*(∑ q:CurvatureIndex,((∑ j:I,(cylScaledPartial j (us q) z)^2)+(a z)^2*(us q z)^2))

def transportTestDensity (a:E→ℝ) (ws:TransportedIndex→E→ℝ) (z:E):ℝ:=
  ∑ q:TransportedIndex,(D 1 (ws q) z-a z*ws q z)^2

lemma curvatureTestDensity_nonneg {a:E→ℝ} (ha:∀ z,0≤a z) (us:CurvatureIndex→E→ℝ) (z:E):
    0≤curvatureTestDensity a us z:=mul_nonneg (ha _) (Finset.sum_nonneg fun _ _=>
      add_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

lemma curvatureTestDensity_smooth {a:E→ℝ} (ha:ContDiff ℝ (↑(⊤ : ℕ∞)) a) {us:CurvatureIndex→E→ℝ}
    (hu:∀ q,ContDiff ℝ (↑(⊤ : ℕ∞)) (us q)):
    ContDiff ℝ (↑(⊤ : ℕ∞)) (curvatureTestDensity a us):=by
  unfold curvatureTestDensity cylScaledPartial
  exact ha.mul (ContDiff.sum fun q _=>(ContDiff.sum fun j _=>
    ((cylScale_smooth j).mul (contDiffOn_univ.mp (D_smooth isOpen_univ (hu q).contDiffOn j))).pow 2).add
      ((ha.pow 2).mul ((hu q).pow 2)))

lemma transportTestDensity_smooth {a:E→ℝ} (ha:ContDiff ℝ (↑(⊤ : ℕ∞)) a) {ws:TransportedIndex→E→ℝ}
    (hw:∀ q,ContDiff ℝ (↑(⊤ : ℕ∞)) (ws q)):
    ContDiff ℝ (↑(⊤ : ℕ∞)) (transportTestDensity a ws):=by
  unfold transportTestDensity
  exact ContDiff.sum fun q _=>((contDiffOn_univ.mp (D_smooth isOpen_univ (hw q).contDiffOn 1)).sub
    (ha.mul (hw q))).pow 2

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

theorem transportTest_band_mass {α β ε T:ℝ} {N:ℕ}
    (hP:0<HorizonShell4.period Ω) (hα:0≤α) (hβ:0<β) (hε:0<ε)
    (ws:TransportedIndex→CylTestFn (HorizonShell4.period Ω))
    (hw:∀ q z,proj4 z∉A.spatialBand T N→ws q z=0):
    let a:=fun z:E=>subsonicLogSlope α β ε (z 1)
    (∫ z in A.bandRegion T N,∑ q:TransportedIndex,(a z)^2*(ws q z)^2)≤
      ∫ z in A.bandRegion T N,transportTestDensity a (fun q=>ws q) z:=by
  intro a
  let P:=HorizonShell4.period Ω
  have ha:ContDiff ℝ (↑(⊤ : ℕ∞)) a:=(cylLogSlope_coeff (P:=P) (α:=α) (β:=β) hε.le).smooth
  let F:=fun q:TransportedIndex=>fun z:E=>(a z)^2*(ws q z)^2
  let G:=fun q:TransportedIndex=>fun z:E=>(D 1 (ws q) z-a z*ws q z)^2
  have hF(q:TransportedIndex):ContinuousOn (F q) (A.bandRegion T N):=
    ((ha.pow 2).mul ((cylTestFn_property (ws q)).smooth.pow 2)).continuous.continuousOn
  have hG(q:TransportedIndex):ContinuousOn (G q) (A.bandRegion T N):=
    (((contDiffOn_univ.mp (D_smooth isOpen_univ (cylTestFn_property (ws q)).smooth.contDiffOn 1)).sub
      (ha.mul (cylTestFn_property (ws q)).smooth)).pow 2).continuous.continuousOn
  have hFz(q:TransportedIndex)(z:E)(hz:z∈cylStrip P)(hB:z∉A.bandRegion T N):F q z=0:=by
    unfold F
    rw [hw q z (A.compactTest_outside_band hz hB)];ring
  have hGz(q:TransportedIndex)(z:E)(hz:z∈cylStrip P)(hB:z∉A.bandRegion T N):G q z=0:=by
    have hout:=A.compactTest_outside_band hz hB
    unfold G
    rw [hw q z hout,cylTest_D_zero_outside (A.spatialBand_compact T N).isClosed (hw q) hout 1]
    ring
  rw [←A.cylIntegral_sum_band F hF hFz]
  change _≤∫ z in A.bandRegion T N,∑ q:TransportedIndex,G q z
  rw [←A.cylIntegral_sum_band G hG hGz]
  exact Finset.sum_le_sum fun q _=>radialTransport_unweighted hP hα hβ hε.le (ws q)

theorem local_cutoff_mass_estimates {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {α β ε T:ℝ} {N:ℕ}
    (hα:0≤α) (hβ:0<β) (hε:0<ε)
    (hN:T+1≤(N:ℝ)-1) {L B:ℝ} (hL:1≤L) (hB:0≤B)
    (hdom:A.bandRegion T N⊆A.P.logDomain Γ)
    (hfloor:∀ z∈A.bandRegion T N,L≤subsonicLogSlope α β ε (z 1))
    (us:CurvatureIndex→CylTestFn (HorizonShell4.period Ω))
    (ws:TransportedIndex→CylTestFn (HorizonShell4.period Ω))
    (hu:∀ q,EqOn (us q:E→ℝ) (A.localizedVariation Γ sgn T N (subsonicLogPhase α β ε) (.curv q.1 q.2)) (A.P.logDomain Γ))
    (hw:∀ q,EqOn (ws q:E→ℝ) (A.localizedVariation Γ sgn T N (subsonicLogPhase α β ε) q.toVariation) (A.P.logDomain Γ))
    (hwz:∀ q z,proj4 z∉A.spatialBand T N→ws q z=0)
    (hcut:∀ z∈A.bandRegion T N,∀ a:I,
      (NormalChart4.logBasisScale z a*D a (A.localCutoff T N) z)^2≤
        B*((tailCutoff T N (z 1))^2+boundaryIndicator T N z)):
    let w:=cutoffPhaseWeight α β ε T N
    let a:=fun z:E=>subsonicLogSlope α β ε (z 1)
    let P:=∫ z in A.bandRegion T N,curvatureTestDensity a (fun q=>us q) z
    let Q:=∫ z in A.bandRegion T N,transportTestDensity a (fun q=>ws q) z
    A.weightedFullTailMass Γ sgn T w≤16*P/L+Q/L^2+
        15*B*(A.curvatureTailMass Γ sgn T w+A.tailBoundaryEnergy Γ sgn α β ε T N) ∧
      A.weightedCurvatureTailMass Γ sgn T w≤P/L^3 ∧
      A.weightedCurvatureTailMass Γ sgn T (fun t=>subsonicLogSlope α β ε t*w t)≤P/L^2:=by
  intro w a P Q
  let K:=A.bandRegion T N
  let M0:=fun z:E=>∑ q:CurvatureIndex,(us q z)^2
  let W0:=fun z:E=>∑ q:TransportedIndex,(ws q z)^2
  let U0:=fun z:E=>∑ q:CurvatureIndex,((∑ j:I,(cylScaledPartial j (us q) z)^2)+(a z)^2*(us q z)^2)
  let PD:=curvatureTestDensity a (fun q=>us q)
  let WD:=fun z:E=>(a z)^2*W0 z
  let Eχ:=fun z:E=>w (z 1)*((A.angularWeight z)^2*A.P.logFieldEnergy Γ sgn z)
  let U:=A.P.logCurvatureEnergy Γ sgn
  let Ssrc:=fun z:E=>A.sourceBandWeight α β ε T N z*U z
  have hL0:0<L:=by linarith
  have ha:ContDiff ℝ (↑(⊤ : ℕ∞)) a:=(cylLogSlope_coeff (P:=HorizonShell4.period Ω) (α:=α) (β:=β) hε.le).smooth
  have ha0(z:E):0≤a z:=(subsonicLogSlope_bounds (t:=z 1) hα hβ hε.le).1.le
  have haL(z:E)(hz:z∈K):L≤a z:=hfloor z hz
  have hwc:Continuous w:=(cutoffPhaseWeight_smooth α β ε T N hε).continuous
  have hkc:IsCompact K:=A.bandRegion_compact T N
  have hkm:MeasurableSet K:=hkc.measurableSet
  have hUcont:ContinuousOn U K:=(A.P.logCurvatureEnergy_continuousOn hg hΩ A.periodic hs).mono hdom
  have hGcont:ContinuousOn (A.P.logFieldEnergy Γ sgn) K:=
    (A.logFieldEnergy_continuousOn hg hΩ hs).mono hdom
  have hχcont:ContinuousOn A.angularWeight K:=((A.angularWeight_smooth Γ).continuousOn.mono hdom)
  have hPD:Continuous PD:=(curvatureTestDensity_smooth ha (fun q=>(cylTestFn_property (us q)).smooth)).continuous
  have hM0:Continuous M0:=continuous_finsetSum _ fun q _=>(cylTestFn_property (us q)).smooth.continuous.pow 2
  have hW0:Continuous W0:=continuous_finsetSum _ fun q _=>(cylTestFn_property (ws q)).smooth.continuous.pow 2
  have hU0:Continuous U0:=continuous_finsetSum _ fun q _=>
    (continuous_finsetSum _ fun j _=>((cylScale_smooth j).mul
      (contDiffOn_univ.mp (D_smooth isOpen_univ (cylTestFn_property (us q)).smooth.contDiffOn j))).continuous.pow 2).add
        ((ha.continuous.pow 2).mul ((cylTestFn_property (us q)).smooth.continuous.pow 2))
  have hWD:Continuous WD:=(ha.continuous.pow 2).mul hW0
  have hPDint:IntegrableOn PD K volume:=hPD.continuousOn.integrableOn_compact hkc
  have hWDint:IntegrableOn WD K volume:=hWD.continuousOn.integrableOn_compact hkc
  have hU0int:IntegrableOn U0 K volume:=hU0.continuousOn.integrableOn_compact hkc
  have hW0int:IntegrableOn W0 K volume:=hW0.continuousOn.integrableOn_compact hkc
  have hM0int:IntegrableOn M0 K volume:=hM0.continuousOn.integrableOn_compact hkc
  have hEχint:IntegrableOn Eχ K volume:=
    (((hwc.comp ((ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)).continuousOn).mul ((hχcont.pow 2).mul hGcont)).integrableOn_compact hkc
  have hSsrcint:IntegrableOn Ssrc K volume:=A.sourceBand_integrable hε hUcont
  have hPnonneg:∀ z,0≤PD z:=curvatureTestDensity_nonneg ha0 _
  have hU0n(z:E):0≤U0 z:=Finset.sum_nonneg fun _ _=>add_nonneg
    (Finset.sum_nonneg fun _ _=>sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hePD(z:E):PD z=a z*U0 z:=rfl
  have hmass:(∫ z in K,WD z)≤Q:=by
    have h:=A.transportTest_band_mass (HorizonShell4.period_pos hΩ) hα hβ hε ws hwz
    simpa only [WD,W0,Finset.mul_sum] using h
  have hU0bound:(∫ z in K,U0 z)≤P/L:=by
    apply (le_div_iff₀ hL0).2
    change (∫ z in K,U0 z)*L≤∫ z in K,PD z
    rw [mul_comm,←integral_const_mul]
    refine integral_mono_ae (hU0int.const_mul _) hPDint ?_
    filter_upwards [ae_restrict_mem (μ:=volume) hkm] with z hz
    rw [hePD]
    exact mul_le_mul_of_nonneg_right (haL z hz) (hU0n z)
  have hW0bound:(∫ z in K,W0 z)≤Q/L^2:=by
    have h0:(∫ z in K,W0 z)≤(∫ z in K,WD z)/L^2:=by
      apply (le_div_iff₀ (sq_pos_of_pos hL0)).2
      rw [mul_comm,←integral_const_mul]
      apply integral_mono_ae (hW0int.const_mul _) hWDint
      filter_upwards [ae_restrict_mem (μ:=volume) hkm] with z hz
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0.le (haL z hz) 2)
        (Finset.sum_nonneg fun _ _=>sq_nonneg _)
    exact h0.trans (div_le_div_of_nonneg_right hmass (sq_nonneg L))
  have hSsrc:(∫ z in K,Ssrc z)≤A.curvatureTailMass Γ sgn T w+A.tailBoundaryEnergy Γ sgn α β ε T N:=
    A.sourceBand_integral_bound hg hΩ hs hε hN hdom hUcont
      (fun z _=>A.P.logCurvatureEnergy_le Γ sgn z)
  have hpoint(z:E)(hz:z∈K):Eχ z≤16*U0 z+W0 z+15*B*Ssrc z:=by
    have h:=A.localized_full_energy_bound hg hΩ hs α β ε hε T N
      (fun q=>us q) (fun q=>ws q) hu hw (hdom hz) hB
      (add_nonneg (sq_nonneg _) (boundaryIndicator_nonneg _ _ _))
      (hL.trans (haL z hz)) (hcut z hz)
    unfold Eχ w cutoffPhaseWeight U0 W0 Ssrc sourceBandWeight at *
    unfold localCutoff at h
    convert h using 1 <;> ring
  have hXint:(∫ z in K,Eχ z)≤16*P/L+Q/L^2+
      15*B*(A.curvatureTailMass Γ sgn T w+A.tailBoundaryEnergy Γ sgn α β ε T N):=by
    have h:=integral_mono_ae hEχint ((hU0int.const_mul 16).add hW0int |>.add (hSsrcint.const_mul (15*B)))
      ((ae_restrict_mem (μ:=volume) hkm).mono (fun z hz=>hpoint z hz))
    change (∫ z in K,Eχ z)≤∫ z in K,(16*U0 z+W0 z)+15*B*Ssrc z at h
    have hsplit:(∫ z in K,(16*U0 z+W0 z)+15*B*Ssrc z)=
        (∫ z in K,16*U0 z+W0 z)+(∫ z in K,15*B*Ssrc z):=
      integral_add ((hU0int.const_mul 16).add hW0int) (hSsrcint.const_mul (15*B))
    have hsplit':(∫ z in K,16*U0 z+W0 z)=
        (∫ z in K,16*U0 z)+(∫ z in K,W0 z):=integral_add (hU0int.const_mul 16) hW0int
    rw [hsplit,hsplit',integral_const_mul,integral_const_mul] at h
    exact h.trans (by
      have h₁:=mul_le_mul_of_nonneg_left hU0bound (by norm_num:0≤(16:ℝ))
      have h₂:=mul_le_mul_of_nonneg_left hSsrc (show 0≤15*B by positivity)
      rw [show (16*P)/L=16*(P/L) by ring]
      exact add_le_add (add_le_add h₁ hW0bound) h₂)
  have hmass0(z:E)(hz:z∈K):
      M0 z=w (z 1)*(A.angularWeight z)^2*U z:=by
    have he(q:CurvatureIndex):(us q z)^2=
      w (z 1)*(A.angularWeight z)^2*(A.P.logVariation Γ sgn (.curv q.1 q.2) z)^2:=by
      rw [hu q (hdom hz),A.localizedVariation_phase_eq]
      unfold w cutoffPhaseWeight localCutoff;ring
    unfold M0 U PreparedRadialFrame.logCurvatureEnergy
    simp_rw [he,Finset.mul_sum]
  have hM0bound:(∫ z in K,M0 z)≤P/L^3:=by
    apply (le_div_iff₀ (pow_pos hL0 3)).2
    change (∫ z in K,M0 z)*L^3≤∫ z in K,PD z
    rw [mul_comm,←integral_const_mul]
    refine integral_mono_ae (hM0int.const_mul _) hPDint ?_
    filter_upwards [ae_restrict_mem (μ:=volume) hkm] with z hz
    have hm: a z^2*M0 z≤U0 z:=by
      unfold U0 M0;rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q _=>le_add_of_nonneg_left (Finset.sum_nonneg fun _ _=>sq_nonneg _)
    have h₁: L^3*M0 z≤a z*(a z^2*M0 z):=by
      rw [←mul_assoc,←pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0.le (haL z hz) 3)
        (Finset.sum_nonneg fun _ _=>sq_nonneg _)
    exact h₁.trans (mul_le_mul_of_nonneg_left hm (ha0 z))
  have hMa: (∫ z in K,a z*M0 z)≤P/L^2:=by
    apply (le_div_iff₀ (sq_pos_of_pos hL0)).2
    change (∫ z in K,a z*M0 z)*L^2≤∫ z in K,PD z
    rw [mul_comm,←integral_const_mul]
    refine integral_mono_ae (((ha.continuous.mul hM0).continuousOn.integrableOn_compact hkc).const_mul _) hPDint ?_
    filter_upwards [ae_restrict_mem (μ:=volume) hkm] with z hz
    have hm: a z^2*M0 z≤U0 z:=by
      unfold U0 M0;rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q _=>le_add_of_nonneg_left (Finset.sum_nonneg fun _ _=>sq_nonneg _)
    have h₁:L^2*(a z*M0 z)≤a z*(a z^2*M0 z):=by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hL0.le (haL z hz) 2)
        (Finset.sum_nonneg fun _ _=>sq_nonneg _)) (ha0 z)
    exact h₁.trans (mul_le_mul_of_nonneg_left hm (ha0 z))
  refine ⟨?_,?_,?_⟩
  · unfold weightedFullTailMass
    simp only [mul_assoc]
    rw [A.cutoff_tail_integral_band (fun t ht=>cutoffPhaseWeight_zero_upper α β ε T N ht)]
    simpa only [Eχ,w,K,mul_assoc] using hXint
  · unfold weightedCurvatureTailMass
    simp only [mul_assoc]
    rw [A.cutoff_tail_integral_band (fun t ht=>cutoffPhaseWeight_zero_upper α β ε T N ht)]
    refine (setIntegral_congr_fun hkm (fun z hz=>?_)).trans_le hM0bound
    rw [hmass0 z hz];ring
  · unfold weightedCurvatureTailMass
    have hz'(t:ℝ)(ht:(N:ℝ)<t):subsonicLogSlope α β ε t*w t=0:=by
      unfold w
      rw [cutoffPhaseWeight_zero_upper α β ε T N ht,mul_zero]
    have hre:(fun z:E=>(subsonicLogSlope α β ε (z 1)*w (z 1))*(A.angularWeight z)^2*U z)=
        (fun z:E=>(subsonicLogSlope α β ε (z 1)*w (z 1))*((A.angularWeight z)^2*U z)):=by
      funext z;ring
    change (∫ z in A.tailRegion T,(subsonicLogSlope α β ε (z 1)*w (z 1))*(A.angularWeight z)^2*U z)≤_
    rw [hre,A.cutoff_tail_integral_band (w:=fun t=>subsonicLogSlope α β ε t*w t) hz']
    refine (setIntegral_congr_fun hkm (fun z hz=>?_)).trans_le hMa
    rw [hmass0 z hz];ring

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
