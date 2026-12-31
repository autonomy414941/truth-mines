/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedLocalAssembly
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedPositiveCylinder
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLocalizedHelicalDefect
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualCutoffCoefficientsCommutator

/-!
# Actual local estimates on the positive prepared cylinders

The coefficient, cutoff and helical hypotheses of the local
analytic assembly are supplied by the genuine geometry. The
signed twist defect is bounded by the true angular cutoff times
the undifferentiated curvature energy; no global rotational
invariance of the partition is imposed.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4 HorizonShell4.AngularPartition.PreparedPiece

lemma boundaryIndicator_actual (T:ℝ) (N:ℕ) (z:E):
    boundaryIndicator T N z=actualCutoffBand T N (z 1):=by
  have hm:z∈radialBoundarySet T N↔z 1∈Icc T (T+1)∪Icc ((N:ℝ)-1) N:=Iff.rfl
  by_cases h:z 1∈Icc T (T+1)∪Icc ((N:ℝ)-1) N
  · rw [boundaryIndicator,actualCutoffBand,Set.indicator_of_mem (hm.mpr h),Set.indicator_of_mem h]
  · rw [boundaryIndicator,actualCutoffBand,Set.indicator_of_notMem (fun hz=>h (hm.mp hz)),Set.indicator_of_notMem h]

namespace HorizonShell4.AngularPartition.PreparedPiece.PositiveCylinder
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    {A:p.PreparedPiece (g:=g) Ω i} {Γ:E4→ℝ}
    (B:A.PositiveCylinder Γ)

theorem positive_local_coupled_estimates {δ η:ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    (hη:0<η) (hηδ:η≤δ/8) (hη8:η≤1/8):
    ∃ T₀≥0,∃ L₀≥1,∃ C₀≥1,∀ T≥T₀,∀ L≥L₀,
      ∀ α β ε:ℝ,0≤α→0<β→0<ε→4*β^2*(HorizonShell4.period Ω)^2≤1/2→
      (∀ t≥T,L≤subsonicLogSlope α β ε t)→∀ N:ℕ,T+1≤(N:ℝ)-1→
      ∀ sgn:ℝ,sgn=1∨sgn= -1→
      let w:=cutoffPhaseWeight α β ε T N
      let a:=subsonicLogSlope α β ε
      let X:=B.asPreparedPiece.fullTailMass Γ sgn T w
      let Xχ:=B.asPreparedPiece.weightedFullTailMass Γ sgn T w
      let R:=B.asPreparedPiece.tailBoundaryEnergy Γ sgn α β ε T N
      let U:=B.asPreparedPiece.curvatureTailMass Γ sgn T w
      let Uχ:=B.asPreparedPiece.weightedCurvatureTailMass Γ sgn T w
      let Z:=B.asPreparedPiece.curvatureTailMass Γ sgn T (fun t=>a t*w t)
      let Zχ:=B.asPreparedPiece.weightedCurvatureTailMass Γ sgn T (fun t=>a t*w t)
      ∃ P≥0,∃ Q≥0,
        P≤C₀*(X+R+Z)∧Q≤C₀*(X+R)∧
        Xχ≤C₀*(P/L+Q/L^2+U+R)∧Uχ≤P/L^3∧Zχ≤P/L^2:=by
  let c:=p.chart i
  let A':=B.asPreparedPiece
  have hdomsub:c.chartLogDomain Γ B.U B.R⊆A.P.logDomain Γ:=by
    intro z hz
    have hzero:radialScale 0 z∈radialCylinder B.U B.R:=
      ⟨by simpa only [radialScale_zero_scale] using hz.1,by simpa using B.R_pos⟩
    exact ⟨by simpa only [A',PositiveCylinder.asPreparedPiece,radialScale_zero_scale] using (A'.sub hzero).1,hz.2.trans_le A'.R_le⟩
  obtain ⟨T₁,hT₁,hready⟩:=B.exists_logTail hg
  obtain ⟨Cj,hCj,hjets⟩:=p.calibration_tailCutoff_jets i
  obtain ⟨Cc,hCc,hcomm⟩:=p.calibration_tailCutoff_commutator_uniform i hg hΩ
    B.R_pos B.open_U B.spacetime_sub B.time_flow B.positive B.compactTube_compact B.compactTube_sub
  obtain ⟨Th,hTh,Lh,hLh,Ch,hCh,hhel⟩:=c.localizedHelicalDefect_bound hg hΩ hη
    B.R_pos B.open_U B.spacetime_sub (radialCylinder_open B.open_U B.R)
    (fun z hz=>c.radialCylinder_is_helicalStrip B.R_pos B.spacetime_sub hz)
    B.compactTube_compact B.compactTube_sub
  apply A'.prepared_local_coupled_estimates hg hΩ hη hηδ hη8 B.positive
  · refine ⟨T₁,hT₁,?_⟩
    intro z hz sgn hs
    have hv:z 0∈Icc (-HorizonShell4.period Ω) (HorizonShell4.period Ω):=
      ⟨by linarith [(show z 0∈Icc (0:ℝ) (HorizonShell4.period Ω) from hz.2.1).1,
        HorizonShell4.period_pos hΩ],hz.2.1.2⟩
    have h:=hready (A'.logBase z) hz.1 (z 0) hv (z 1) hz.2.2 sgn hs
    rw [A'.logBase_reconstruct z] at h
    exact ⟨h.1,hdomsub h.1,h.2⟩
  · refine ⟨2*Cj^2,by positivity,?_⟩
    intro T N z hz j
    have hD:z∈c.chartHorizonDomain:=c.chartLogDomain_horizonDomain A.P.pos_R A.P.W_sub hz
    have hh:|logBasisScale z j*D j (A'.localCutoff T N) z|≤
        Cj*(|tailCutoff T N (z 1)|+actualCutoffBand T N (z 1)):=(hjets T N z hD).1 j
    rw [←boundaryIndicator_actual T N z] at hh
    have hsq:=pow_le_pow_left₀ (abs_nonneg _) hh 2
    simp only [sq_abs,mul_pow] at hsq
    have he:=cutoff_two_term_square |tailCutoff T N (z 1)| (boundaryIndicator T N z)
    rw [sq_abs,boundaryIndicator_square] at he
    rw [mul_pow]
    exact hsq.trans (by
      calc
        _≤Cj^2*(2*((tailCutoff T N (z 1))^2+boundaryIndicator T N z)):=
          mul_le_mul_of_nonneg_left he (sq_nonneg _)
        _=2*Cj^2*((tailCutoff T N (z 1))^2+boundaryIndicator T N z):=by ring)
  · refine ⟨Cc,by linarith,?_⟩
    intro sgn hs T N z hz hzP hy q
    have h:=hcomm sgn hs T N z hz hy (A.P.logVariation Γ sgn (.curv q.1 q.2))
      ((A.P.logVariation_smooth hg hΩ A.periodic hs _).mono hdomsub)
    simpa only [A',PositiveCylinder.asPreparedPiece,←boundaryIndicator_actual T N z,localCutoff,angularWeight,cylScaledPartial] using h
  · refine ⟨Th,hTh,Lh,hLh,Ch*Ω^2*Cj^2,by positivity,?_⟩
    intro α β ε hα hβ hε T N sgn hs us hu z hz hzP hy ht ha
    let slope:=subsonicLogSlope α β ε (z 1)
    let μ:=c.chartSectionDensity g
    let er:=Real.exp (subsonicLogPhase α β ε (z 1))
    let b:=tailCutoff T N (z 1)
    let rot:=∑ j:Fin 3,c.chartRotGenerator z j*D (angularIndex j) (A'.localCutoff T N) z
    have hD:=c.chartLogDomain_horizonDomain B.R_pos B.spacetime_sub hz
    have hrot:|rot|≤Cj*|b|:=(hjets T N z hD).2.2
    have hre:rot=b*∑ j:Fin 3,c.chartRotGenerator z j*D (angularIndex j) A'.angularWeight z:=
      p.calibration_tailCutoff_rotation i T N hD
    have hsource(q:CurvatureIndex):
        c.localizedHelicalSource Ω Γ sgn z (fun a i=>us (a,i)) q.1 q.2=
          er*Ω*rot*A'.P.logVariation Γ sgn (.curv q.1 q.2) z:=by
      have he:=A'.localizedCurvature_helical_eq hg hΩ hs α β ε hε T N us hu hzP
        (B.compactTube_sub hy) q.1 q.2
      unfold localizedHelicalSource
      rw [he,hre]
      unfold er b
      ring
    have hrot2:rot^2≤Cj^2*b^2:=by
      have h:=pow_le_pow_left₀ (abs_nonneg _) hrot 2
      simpa only [sq_abs,mul_pow] using h
    have hsum:(∑ q:CurvatureIndex,(c.localizedHelicalSource Ω Γ sgn z
        (fun a i=>us (a,i)) q.1 q.2)^2)≤
        Ω^2*Cj^2*cutoffPhaseWeight α β ε T N (z 1)*A'.P.logCurvatureEnergy Γ sgn z:=by
      calc
        _≤∑ q:CurvatureIndex,(Ω^2*Cj^2*cutoffPhaseWeight α β ε T N (z 1))*
            (A'.P.logVariation Γ sgn (.curv q.1 q.2) z)^2:=
          Finset.sum_le_sum fun q _=>by
            rw [hsource]
            unfold cutoffPhaseWeight
            change (er*Ω*rot*A'.P.logVariation Γ sgn (.curv q.1 q.2) z)^2≤_
            calc
              _=(er^2*Ω^2*(A'.P.logVariation Γ sgn (.curv q.1 q.2) z)^2)*rot^2:=by ring
              _≤(er^2*Ω^2*(A'.P.logVariation Γ sgn (.curv q.1 q.2) z)^2)*(Cj^2*b^2):=
                mul_le_mul_of_nonneg_left hrot2 (by positivity)
              _=_:=by unfold er b;ring
        _=_:=by rw [←Finset.mul_sum];rfl
    have hm:0≤μ z:=(c.chartSectionDensity_pos hg.toGaussianNullVacuumData4 hD).le
    have hsl:0≤slope:=by linarith [hLh]
    have hh:=hhel sgn hs z hz hy ht slope ha (fun a i=>us (a,i))
    refine hh.trans ?_
    calc
      _≤Ch*μ z*slope*(Ω^2*Cj^2*cutoffPhaseWeight α β ε T N (z 1)*A'.P.logCurvatureEnergy Γ sgn z):=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _=_:=by ring

end HorizonShell4.AngularPartition.PreparedPiece.PositiveCylinder
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
