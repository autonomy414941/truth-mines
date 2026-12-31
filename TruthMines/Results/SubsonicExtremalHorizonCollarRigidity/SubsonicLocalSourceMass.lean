/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLocalTestMass

/-!
# Integrated physical wave and transport source bounds

The actual local signed Carleman estimate and the upper bounds for
the true normalized wave, finite helical defect and radial
transport source are integrated over the same compact angular
support band. The density is bounded above and below by fixed
positive constants from the actual compact section.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset MeasureTheory Matrix
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open PreparedRadialFrame

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

theorem local_source_mass_estimates {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {α β ε T:ℝ} {N:ℕ}
    (hα:0≤α) (hβ:0<β) (hε:0<ε) (hN:T+1≤(N:ℝ)-1)
    (hdom:A.bandRegion T N⊆A.P.logDomain Γ)
    (us:CurvatureIndex→CylTestFn (HorizonShell4.period Ω))
    (ws:TransportedIndex→CylTestFn (HorizonShell4.period Ω))
    {m mμ Mμ C:ℝ} (hm:0<m) (hmμ:0<mμ) (hMμ:0≤Mμ) (hC:0≤C)
    (hμ:∀ z∈A.bandRegion T N,mμ≤(p.chart i).chartSectionDensity g z ∧
      (p.chart i).chartSectionDensity g z≤Mμ)
    (Wave Def:E→ℝ)
    (hWave:ContinuousOn Wave (A.bandRegion T N))
    (hDef:ContinuousOn Def (A.bandRegion T N))
    (hwave:∀ z∈A.bandRegion T N,
      Wave z≤(p.chart i).chartSectionDensity g z*C*
        (A.sourceBandWeight α β ε T N z*A.P.logFieldEnergy Γ sgn z))
    (hdef:∀ z∈A.bandRegion T N,
      Def z≤(p.chart i).chartSectionDensity g z*C*
        (subsonicLogSlope α β ε (z 1)*cutoffPhaseWeight α β ε T N (z 1)*
          A.P.logCurvatureEnergy Γ sgn z))
    (htrans:∀ z∈A.bandRegion T N,
      transportTestDensity (fun y=>subsonicLogSlope α β ε (y 1)) (fun q=>ws q) z≤
        C*(A.sourceBandWeight α β ε T N z*A.P.logFieldEnergy Γ sgn z))
    (hcarleman:let a:=fun z:E=>subsonicLogSlope α β ε (z 1)
      m*(∫ z in A.bandRegion T N,(p.chart i).chartSectionDensity g z*
        curvatureTestDensity a (fun q=>us q) z)≤
          2*(∫ z in A.bandRegion T N,Wave z)+(∫ z in A.bandRegion T N,Def z)):
    let w:=cutoffPhaseWeight α β ε T N
    let a:=fun z:E=>subsonicLogSlope α β ε (z 1)
    let P:=∫ z in A.bandRegion T N,curvatureTestDensity a (fun q=>us q) z
    let Q:=∫ z in A.bandRegion T N,transportTestDensity a (fun q=>ws q) z
    let X:=A.fullTailMass Γ sgn T w
    let R:=A.tailBoundaryEnergy Γ sgn α β ε T N
    let Z:=A.curvatureTailMass Γ sgn T (fun t=>subsonicLogSlope α β ε t*w t)
    P≤(2*Mμ*C/(m*mμ))*(X+R)+(Mμ*C/(m*mμ))*Z ∧ Q≤C*(X+R):=by
  intro w a P Q X R Z
  let K:=A.bandRegion T N
  let μ:= (p.chart i).chartSectionDensity g
  let PD:=curvatureTestDensity a (fun q=>us q)
  let QD:=transportTestDensity a (fun q=>ws q)
  let G:=A.P.logFieldEnergy Γ sgn
  let U:=A.P.logCurvatureEnergy Γ sgn
  let Src:=fun z:E=>A.sourceBandWeight α β ε T N z*G z
  let Zden:=fun z:E=>a z*w (z 1)*U z
  have hk:=A.bandRegion_compact T N
  have hkm:=hk.measurableSet
  have ha:ContDiff ℝ (↑(⊤ : ℕ∞)) a:=(cylLogSlope_coeff (P:=HorizonShell4.period Ω) (α:=α) (β:=β) hε.le).smooth
  have hμcont:ContinuousOn μ K:=by
    apply ((p.chart i).chartSectionDensity_smooth hg.toGaussianNullVacuumData4).continuousOn.mono
    intro z hz
    exact (p.chart i).chartLogDomain_horizonDomain A.P.pos_R A.P.W_sub (hdom hz)
  have hwc:Continuous w:=(cutoffPhaseWeight_smooth α β ε T N hε).continuous
  have hgcont:ContinuousOn G K:=(A.logFieldEnergy_continuousOn hg hΩ hs).mono hdom
  have hucont:ContinuousOn U K:=(A.P.logCurvatureEnergy_continuousOn hg hΩ A.periodic hs).mono hdom
  have hPDcont:Continuous PD:=(curvatureTestDensity_smooth ha (fun q=>(cylTestFn_property (us q)).smooth)).continuous
  have hQDcont:Continuous QD:=(transportTestDensity_smooth ha (fun q=>(cylTestFn_property (ws q)).smooth)).continuous
  have hPDint:IntegrableOn PD K volume:=hPDcont.continuousOn.integrableOn_compact hk
  have hQDint:IntegrableOn QD K volume:=hQDcont.continuousOn.integrableOn_compact hk
  have hμPDint:IntegrableOn (fun z=>μ z*PD z) K volume:=
    (hμcont.mul hPDcont.continuousOn).integrableOn_compact hk
  have hWint:IntegrableOn Wave K volume:=hWave.integrableOn_compact hk
  have hDint:IntegrableOn Def K volume:=hDef.integrableOn_compact hk
  have hSint:IntegrableOn Src K volume:=A.sourceBand_integrable hε hgcont
  have hZint:IntegrableOn Zden K volume:=
    ((ha.continuous.mul (hwc.comp ((ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous))).continuousOn.mul hucont).integrableOn_compact hk
  have ha0(z:E):0≤a z:=(subsonicLogSlope_bounds (t:=z 1) hα hβ hε.le).1.le
  have hPD0(z:E):0≤PD z:=curvatureTestDensity_nonneg ha0 _ _
  have hSrc0(z:E):0≤Src z:=mul_nonneg (A.sourceBandWeight_nonneg _ _ _ _ _ _)
    (A.P.logFieldEnergy_nonneg Γ sgn z)
  have hZ0(z:E):0≤Zden z:=mul_nonneg (mul_nonneg (ha0 z)
    (cutoffPhaseWeight_nonneg _ _ _ _ _ _)) (A.P.logCurvatureEnergy_nonneg Γ sgn z)
  have hsint:(∫ z in K,Src z)≤X+R:=
    A.sourceBand_integral_bound hg hΩ hs hε hN hdom hgcont (fun _ _=>le_rfl)
  have hzint:(∫ z in K,Zden z)=Z:=by
    unfold Z curvatureTailMass
    have hz0(t:ℝ)(ht:(N:ℝ)<t):subsonicLogSlope α β ε t*w t=0:=by
      unfold w
      rw [cutoffPhaseWeight_zero_upper α β ε T N ht,mul_zero]
    rw [A.cutoff_tail_integral_band hz0]
  have hleft:mμ*P≤∫ z in K,μ z*PD z:=by
    rw [←integral_const_mul]
    apply integral_mono_ae (hPDint.const_mul mμ) hμPDint
    filter_upwards [ae_restrict_mem (μ:=volume) hkm] with z hz
    exact mul_le_mul_of_nonneg_right (hμ z hz).1 (hPD0 z)
  have hwint:(∫ z in K,Wave z)≤Mμ*C*(X+R):=by
    have hh:(∫ z in K,Wave z)≤∫ z in K,(Mμ*C)*Src z:=by
      refine integral_mono_ae hWint (hSint.const_mul _) ?_
      filter_upwards [ae_restrict_mem (μ:=volume) hkm] with z hz
      exact (hwave z hz).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hμ z hz).2 hC) (hSrc0 z))
    rw [integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hsint (mul_nonneg hMμ hC))
  have hdint:(∫ z in K,Def z)≤Mμ*C*Z:=by
    have hh:(∫ z in K,Def z)≤∫ z in K,(Mμ*C)*Zden z:=by
      refine integral_mono_ae hDint (hZint.const_mul _) ?_
      filter_upwards [ae_restrict_mem (μ:=volume) hkm] with z hz
      exact (hdef z hz).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hμ z hz).2 hC) (hZ0 z))
    rwa [integral_const_mul,hzint] at hh
  have hqint:Q≤C*(X+R):=by
    have hh:Q≤∫ z in K,C*Src z:=by
      apply integral_mono_ae hQDint (hSint.const_mul _)
      filter_upwards [ae_restrict_mem (μ:=volume) hkm] with z hz
      exact htrans z hz
    rw [integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hsint hC)
  have hmain:(m*mμ)*P≤2*(Mμ*C*(X+R))+Mμ*C*Z:=by
    rw [mul_assoc]
    exact ((mul_le_mul_of_nonneg_left hleft hm.le).trans hcarleman).trans
      (add_le_add (mul_le_mul_of_nonneg_left hwint (by norm_num)) hdint)
  refine ⟨?_,hqint⟩
  have hpositive:0<m*mμ:=mul_pos hm hmμ
  calc
    _≤(2*(Mμ*C*(X+R))+Mμ*C*Z)/(m*mμ):=
      (le_div_iff₀ hpositive).2 (by simpa only [mul_comm P] using hmain)
    _=_:=by ring

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
