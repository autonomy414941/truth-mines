/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLocalSourceMass
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTailDensityBounds

/-!
# The local compact-cutoff estimates on one actual prepared piece

The local hypotheses below are the quantitative cutoff jet and
commutator estimates and the finite-system signed-defect estimate.
They are supplied by the genuine geometric calculation in the
adjacent modules. This theorem combines their exact coefficients
with the actual normalized scalar wave, radial transport, and
compact test integrals and keeps all constants independent of
the phase parameters and upper cutoff.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open PreparedRadialFrame
open TruthMines.Core.Geometry.Lorentzian NormalChart4

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

theorem prepared_local_coupled_estimates {δ η:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    (hη:0<η) (hηδ:η≤δ/8) (hη8:η≤1/8)
    (hp:∀ z∈radialCylinder A.U A.R,0<((p.chart i).chartScaledBlock g Γ z)⁻¹ 1 1)
    (hready:∃ T≥0,∀ z∈A.tailRegion T,∀ sgn:ℝ,sgn=1∨sgn= -1→
      z∈(p.chart i).chartLogDomain Γ A.U A.R ∧ z∈A.P.logDomain Γ ∧
        (p.chart i).chartAffineFromLog Γ sgn z∈A.compactTube)
    (hcut:∃ B≥0,∀ T:ℝ,∀ N:ℕ,∀ z∈A.P.logDomain Γ,∀ j:I,
      (logBasisScale z j*D j (A.localCutoff T N) z)^2≤
        B*((tailCutoff T N (z 1))^2+boundaryIndicator T N z))
    (hcomm:∃ B≥0,∀ sgn:ℝ,sgn=1∨sgn= -1→∀ T:ℝ,∀ N:ℕ,
      ∀ z∈(p.chart i).chartLogDomain Γ A.U A.R,z∈A.P.logDomain Γ→
      (p.chart i).chartAffineFromLog Γ sgn z∈A.compactTube→∀ q:CurvatureIndex,
      let M:=(p.chart i).chartLogMetric g Γ sgn
      let U:=A.P.logVariation Γ sgn (.curv q.1 q.2)
      |coordinateScalarWave M (fun y=>A.localCutoff T N y*U y) z/(M z)⁻¹ 1 1-
        A.localCutoff T N z*(coordinateScalarWave M U z/(M z)⁻¹ 1 1)|≤
          B*(|tailCutoff T N (z 1)|+boundaryIndicator T N z)*
            (|U z|+∑ a:I,|logBasisScale z a*D a U z|))
    (hdef:∃ Tₕ≥0,∃ Lₕ≥1,∃ C≥0,
      ∀ α β ε:ℝ,0≤α→0<β→0<ε→∀ T:ℝ,∀ N:ℕ,
      ∀ sgn:ℝ,sgn=1∨sgn= -1→∀ (us:CurvatureIndex→E→ℝ),
      (∀ q,EqOn (us q) (A.localizedVariation Γ sgn T N (subsonicLogPhase α β ε) (.curv q.1 q.2)) (A.P.logDomain Γ))→
      ∀ z∈(p.chart i).chartLogDomain Γ A.U A.R,z∈A.P.logDomain Γ→
      (p.chart i).chartAffineFromLog Γ sgn z∈A.compactTube→Tₕ≤z 1→Lₕ≤subsonicLogSlope α β ε (z 1)→
      let c:=p.chart i
      let μ:=c.chartSectionDensity g
      let a:=fun z:E=>subsonicLogSlope α β ε (z 1)
      (∑ q:CurvatureIndex,cylTwistDefect μ a (c.chartLeadingAngularPrincipal g Γ) (c.chartLeadingDrift k) δ η (us q) z)≤
        μ z*C*(a z*cutoffPhaseWeight α β ε T N (z 1)*A.P.logCurvatureEnergy Γ sgn z)):
    ∃ T₀≥0,∃ L₀≥1,∃ C₀≥1,∀ T≥T₀,∀ L≥L₀,
      ∀ α β ε:ℝ,0≤α→0<β→0<ε→4*β^2*(HorizonShell4.period Ω)^2≤1/2→
      (∀ t≥T,L≤subsonicLogSlope α β ε t)→∀ N:ℕ,T+1≤(N:ℝ)-1→
      ∀ sgn:ℝ,sgn=1∨sgn= -1→
      let w:=cutoffPhaseWeight α β ε T N
      let a:=subsonicLogSlope α β ε
      let X:=A.fullTailMass Γ sgn T w
      let Xχ:=A.weightedFullTailMass Γ sgn T w
      let R:=A.tailBoundaryEnergy Γ sgn α β ε T N
      let U:=A.curvatureTailMass Γ sgn T w
      let Uχ:=A.weightedCurvatureTailMass Γ sgn T w
      let Z:=A.curvatureTailMass Γ sgn T (fun t=>a t*w t)
      let Zχ:=A.weightedCurvatureTailMass Γ sgn T (fun t=>a t*w t)
      ∃ P≥0,∃ Q≥0,
        P≤C₀*(X+R+Z)∧Q≤C₀*(X+R)∧
        Xχ≤C₀*(P/L+Q/L^2+U+R)∧Uχ≤P/L^3∧Zχ≤P/L^2:=by
  let c:=p.chart i
  let V:=radialCylinder A.U A.R
  have hsub:V⊆c.spacetimeDomain:=A.sub.trans A.P.W_sub
  have htrans:∀ s:ℝ,∀ x:E,x∈A.U↔HorizonShell4.vTranslationFlow s x∈A.U:=by
    intro s x;rw [congrFun (HorizonShell4.vTranslationFlow_eq_add s) x]
    exact A.time_invariant x s
  obtain ⟨Tᵣ,hTᵣ,hready'⟩:=hready
  obtain ⟨Tₕ,hTₕ,Lₕ,hLₕ,Cₕ,hCₕ,hdef'⟩:=hdef
  obtain ⟨B₀,hB₀,hcut'⟩:=hcut
  obtain ⟨B₁,hB₁,hcomm'⟩:=hcomm
  obtain ⟨Tc₀,hTc₀,Lc₀,hLc₀,m,hm,hCar⟩:=c.chartLogCarleman_local_signed (ι:=CurvatureIndex)
    hg hΩ hg.margin_pos hη hηδ hη8 A.R_pos A.open_U hsub htrans hp A.compactTube_compact A.compactTube_sub_piece
  obtain ⟨Cw,hCw,hrawWave⟩:=A.normalizedSourceEnergy_bound hg hΩ hp
  obtain ⟨Ct,hCt,hrawTrans⟩:=A.P.logSourceEnergy_bound hg hΩ A.periodic A.compactTube_compact A.compactTube_sub
  obtain ⟨Cη,hCη,hcutη⟩:=tailCutoff_deriv_bound
  obtain ⟨mμ,hmμ,Mμ,hMμ,hdens⟩:=A.sectionDensity_tail_bound hg hΩ
  let T₀:=max Tᵣ (max Tₕ Tc₀)
  let L₀:=max Lₕ Lc₀
  let Csrc:=2*(Cw+12*(Fintype.card CurvatureIndex:ℝ)*B₁^2)+2*(Ct+Cη^2)+Cₕ
  let C₀:=1+Csrc+2*Mμ*Csrc/(m*mμ)+Mμ*Csrc/(m*mμ)+16+15*B₀
  have hCsrc:0≤Csrc:=by positivity
  have hM0:0≤Mμ:=by linarith
  have hmden:0<m*mμ:=mul_pos hm hmμ
  have hterm1:0≤2*Mμ*Csrc/(m*mμ):=div_nonneg (by positivity) hmden.le
  have hterm2:0≤Mμ*Csrc/(m*mμ):=div_nonneg (mul_nonneg hM0 hCsrc) hmden.le
  have hC₀:1≤C₀:=by unfold C₀;linarith
  refine ⟨T₀,hTᵣ.trans (le_max_left _ _),L₀,hLₕ.trans (le_max_left _ _),C₀,hC₀,?_⟩
  intro T hT L hL α β ε hα hβ hε hβP hfloor N hN sgn hs w a X Xχ R U Uχ Z Zχ
  let Ksp:=A.spatialBand T N
  let K:=A.bandRegion T N
  have hTready:Tᵣ≤T:=(le_max_left _ _).trans hT
  have hThel:Tₕ≤T:=((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTcar:Tc₀≤T:=((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hLhel:Lₕ≤L:=(le_max_left _ _).trans hL
  have hLcar:Lc₀≤L:=(le_max_right _ _).trans hL
  have hL1:1≤L:=hLₕ.trans hLhel
  have hKready(z:E)(hz:z∈K):z∈c.chartLogDomain Γ A.U A.R∧z∈A.P.logDomain Γ∧
        c.chartAffineFromLog Γ sgn z∈A.compactTube:=
    hready' z ⟨hz.1.1,hz.1.2.1,hTready.trans hz.1.2.2⟩ sgn hs
  have hKspBand(z:E)(hz:proj4 z∈Ksp)(hv:z 0∈Icc (0:ℝ) (HorizonShell4.period Ω)):
      z∈K:=by
    change z∈A.bandRegion T N
    rw [A.bandRegion_strip];exact ⟨hv,hz⟩
  have hKsp₁:Ksp⊆c.chartLogSpatialDomain Γ A.U A.R:=by
    intro y hy
    exact (hKready (embed4 0 y) (hKspBand (embed4 0 y) (by rwa [proj4_embed4])
      (by simpa using (show (0:ℝ)∈Icc (0:ℝ) (HorizonShell4.period Ω) from
        ⟨le_rfl,(HorizonShell4.period_pos hΩ).le⟩)))).1
  have hKsp₂:Ksp⊆A.P.logSpatialDomain Γ:=by
    intro y hy
    exact (hKready (embed4 0 y) (hKspBand (embed4 0 y) (by rwa [proj4_embed4])
      (by simpa using (show (0:ℝ)∈Icc (0:ℝ) (HorizonShell4.period Ω) from
        ⟨le_rfl,(HorizonShell4.period_pos hΩ).le⟩)))).2.1
  have hphase:ContDiff ℝ (↑(⊤ : ℕ∞)) (subsonicLogPhase α β ε):=by
    unfold subsonicLogPhase
    exact (contDiff_const.mul Real.contDiff_exp).add (contDiff_const.mul
      ((contDiff_const.add (contDiff_const.mul Real.contDiff_exp)).log
        (fun _=>(subsonicLog_den_pos hε.le).ne')))
  obtain ⟨us,hu,huz,humean⟩:=A.localizedCurvatureTests hg hΩ hs hphase T N hKsp₂
  obtain ⟨ws,hw,hwz⟩:=A.localizedTransportTests hg hΩ hs hphase T N hKsp₂
  have hcar:=hCar α β ε hα hβ hε hβP sgn hs Ksp (A.spatialBand_compact T N) hKsp₁
    (fun z hz hv=>by
      have hzK:=hKspBand z hz hv
      have h:=hKready z hzK
      exact ⟨hTcar.trans hzK.1.2.2,h.1,h.2.2,hLcar.trans (hfloor _ hzK.1.2.2)⟩)
    us huz humean
  have hbCar:=A.compact_curvature_carleman_to_band hg hs hε T N hp (fun z hz=>(hKready z hz).1)
    us huz m hcar
  let al:=fun z:E=>subsonicLogSlope α β ε (z 1)
  let f:=fun z:E=>subsonicLogPhase α β ε (z 1)
  let ephase:=fun z:E=>Real.exp (f z)
  let M:=c.chartLogMetric g Γ sgn
  let μ:=c.chartSectionDensity g
  let Wave:=fun z:E=>∑ q:CurvatureIndex,μ z*(ephase z*
    (coordinateScalarWave M (fun y=>Real.exp (-f y)*us q y) z/(M z)⁻¹ 1 1))^2
  let Def:=fun z:E=>∑ q:CurvatureIndex,cylTwistDefect μ al (c.chartLeadingAngularPrincipal g Γ)
    (c.chartLeadingDrift k) δ η (us q) z
  let P:=∫ z in K,curvatureTestDensity al (fun q=>us q) z
  let Q:=∫ z in K,transportTestDensity al (fun q=>ws q) z
  have hCam:m*(∫ z in K,μ z*curvatureTestDensity al (fun q=>us q) z)≤
      2*(∫ z in K,Wave z)+∫ z in K,Def z:=by
    have he:(fun z:E=>μ z*curvatureTestDensity al (fun q=>us q) z)=
      fun z=>∑ q:CurvatureIndex,cylLogFullEnergy μ al (us q) z:=by
      funext z;unfold curvatureTestDensity cylLogFullEnergy
      simp only [Finset.mul_sum,mul_assoc]
    rw [he];exact hbCar
  -- Smoothness of the two genuine physical integrands on the compact band.
  let W:=c.chartLogDomain Γ A.U A.R
  have ho:=c.chartLogDomain_open hg.smooth_Γ A.R_pos A.open_U hsub
  have hM:=c.chartLogMetric_smooth hg A.R_pos A.open_U hsub htrans hs
  have hdet(z:E)(hz:z∈W):(M z).det≠0:=(c.chartLogMetric_det_neg hg A.R_pos hsub htrans hs hz).ne
  have hμsm:ContDiffOn ℝ (↑(⊤ : ℕ∞)) μ W:=(c.chartSectionDensity_smooth hg.toGaussianNullVacuumData4).mono
    (fun z hz=>c.chartLogDomain_horizonDomain A.R_pos hsub hz)
  have hWh:W⊆c.chartHorizonDomain:=fun z hz=>c.chartLogDomain_horizonDomain A.R_pos hsub hz
  have hQsm:=fun i j=>(c.chartLeadingAngularPrincipal_smooth hg i j).mono hWh
  have hKsm:=fun j=>(c.chartLeadingDrift_smooth (contDiffOn_pi.mpr hg.smooth_k) j).mono hWh
  have hal:ContDiff ℝ (↑(⊤ : ℕ∞)) al:=(cylLogSlope_coeff (P:=HorizonShell4.period Ω) (α:=α) (β:=β) hε.le).smooth
  have hf:ContDiff ℝ (↑(⊤ : ℕ∞)) f:=(cylLogPhase_coeff (P:=HorizonShell4.period Ω) (α:=α) (β:=β) hε).smooth
  have hWave:ContinuousOn Wave K:=by
    refine continuousOn_finsetSum _ fun q _=>?_
    have hws:ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun y=>Real.exp (-f y)*us q y) W:=
      ((hf.neg.exp).mul (cylTestFn_property (us q)).smooth).contDiffOn
    have hi:=Coordinate.smooth_inv hM hdet 1 1
    have hpos(z:E)(hz:z∈W):0<(M z)⁻¹ 1 1:=
      c.chartLogMetric_radialInverse_pos hg A.R_pos hsub htrans hp hs hz
    exact ((hμsm.mul ((((hf.exp).contDiffOn).mul
      ((coordinateScalarWave_smooth ho hM hdet hws).div hi (fun z hz=>(hpos z hz).ne'))).pow 2)).continuousOn.mono
        (fun z hz=>(hKready z hz).1))
  have hDef:ContinuousOn Def K:=continuousOn_finsetSum _ fun q _=>
    (cylTwistDefect_smooth_local ho hμsm hal.contDiffOn hQsm hKsm
      (cylTestFn_property (us q)).smooth.contDiffOn).continuousOn.mono (fun z hz=>(hKready z hz).1)
  have hμb(z:E)(hz:z∈K):mμ≤μ z∧μ z≤Mμ:=hdens T z hz.1
  have hμn(z:E)(hz:z∈K):0≤μ z:=hmμ.le.trans (hμb z hz).1
  have hWavePt(z:E)(hz:z∈K):Wave z≤μ z*Csrc*(A.sourceBandWeight α β ε T N z*A.P.logFieldEnergy Γ sgn z):=by
    obtain ⟨hz₁,hz₂,hz₃⟩:=hKready z hz
    have hh:=A.localizedWave_pointwise hg hΩ hs α β ε T N (fun q=>us q) hu hz₂ hz.1
      hCw hB₁ (boundaryIndicator_nonneg _ _ _) (boundaryIndicator_square _ _ _)
      (hrawWave sgn hs z hz₁ hz₂ hz₃) (hcomm' sgn hs T N z hz₁ hz₂ hz₃)
    unfold Wave
    rw [←Finset.mul_sum]
    have hCw':2*(Cw+12*(Fintype.card CurvatureIndex:ℝ)*B₁^2)≤Csrc:=by
      unfold Csrc;nlinarith only [hCt,hCₕ,sq_nonneg Cη]
    have hnon:0≤A.sourceBandWeight α β ε T N z*A.P.logFieldEnergy Γ sgn z:=
      mul_nonneg (A.sourceBandWeight_nonneg _ _ _ _ _ _) (A.P.logFieldEnergy_nonneg Γ sgn z)
    refine (mul_le_mul_of_nonneg_left hh (hμn z hz)).trans ?_
    convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCw' hnon) (hμn z hz) using 1 <;> unfold sourceBandWeight <;> ring
  have hDefPt(z:E)(hz:z∈K):Def z≤μ z*Csrc*(al z*w (z 1)*A.P.logCurvatureEnergy Γ sgn z):=by
    obtain ⟨hz₁,hz₂,hz₃⟩:=hKready z hz
    have hh:=hdef' α β ε hα hβ hε T N sgn hs (fun q=>us q) hu z hz₁ hz₂ hz₃
      (hThel.trans hz.1.2.2) (hLhel.trans (hfloor _ hz.1.2.2))
    have hCdef:Cₕ≤Csrc:=by
      have h₁:0≤2*(Cw+12*(Fintype.card CurvatureIndex:ℝ)*B₁^2):=by positivity
      have h₂:0≤2*(Ct+Cη^2):=by positivity
      unfold Csrc;linarith
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hCdef (hμn z hz))
      (mul_nonneg (mul_nonneg
        (subsonicLogSlope_bounds (t:=z 1) hα hβ hε.le).1.le (cutoffPhaseWeight_nonneg _ _ _ _ _ _))
        (A.P.logCurvatureEnergy_nonneg Γ sgn z)))
  have hTransPt(z:E)(hz:z∈K):
      transportTestDensity al (fun q=>ws q) z≤Csrc*(A.sourceBandWeight α β ε T N z*A.P.logFieldEnergy Γ sgn z):=by
    obtain ⟨hz₁,hz₂,hz₃⟩:=hKready z hz
    have ht0:0≤A.P.logWaveSourceEnergy Γ sgn z:=Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _
    have ht':A.P.logTransportSourceEnergy Γ sgn z≤Ct*A.P.logFieldEnergy Γ sgn z:=
      (le_add_of_nonneg_left ht0).trans (hrawTrans sgn hs z hz₂ hz₃)
    have hh:=A.localizedTransport_pointwise hg hΩ hs α β ε hε T N (fun q=>ws q) hw hz₂ hz.1
      (show 0≤Ct by linarith) ht'
    have hη2:(deriv (tailCutoff T N) (z 1))^2≤Cη^2*boundaryIndicator T N z:=by
      by_cases h:z∈radialBoundarySet T N
      · rw [boundaryIndicator,Set.indicator_of_mem h,mul_one]
        simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) (hcutη T N (z 1)).1 2)
      · rw [boundaryIndicator,Set.indicator_of_notMem h,mul_zero,
          (tailCutoff_deriv_support T N (z 1) h).1];norm_num
    have hCtras:2*(Ct+Cη^2)≤Csrc:=by
      have h₁:0≤2*(Cw+12*(Fintype.card CurvatureIndex:ℝ)*B₁^2):=by positivity
      unfold Csrc;linarith
    have hcoef:Ct*(tailCutoff T N (z 1))^2+(deriv (tailCutoff T N) (z 1))^2≤
        (Ct+Cη^2)*((tailCutoff T N (z 1))^2+boundaryIndicator T N z):=by
      have h₁:=mul_nonneg (show 0≤Ct by linarith) (boundaryIndicator_nonneg T N z)
      have h₂:=mul_nonneg (sq_nonneg Cη) (sq_nonneg (tailCutoff T N (z 1)))
      nlinarith only [hη2,h₁,h₂]
    refine hh.trans ?_
    calc
      _≤2*Real.exp (f z)^2*((Ct+Cη^2)*((tailCutoff T N (z 1))^2+boundaryIndicator T N z))*
          A.P.logFieldEnergy Γ sgn z:=mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcoef (by positivity)) (A.P.logFieldEnergy_nonneg Γ sgn z)
      _=2*(Ct+Cη^2)*(A.sourceBandWeight α β ε T N z*A.P.logFieldEnergy Γ sgn z):=by
        unfold sourceBandWeight f;ring
      _≤_:=mul_le_mul_of_nonneg_right hCtras (mul_nonneg
        (A.sourceBandWeight_nonneg _ _ _ _ _ _) (A.P.logFieldEnergy_nonneg Γ sgn z))
  have ⟨hPsrc,hQsrc⟩:=A.local_source_mass_estimates hg hΩ hs hα hβ hε hN
    (fun z hz=>(hKready z hz).2.1) us ws hm hmμ hM0 hCsrc hμb Wave Def hWave hDef
      hWavePt hDefPt hTransPt hCam
  have ⟨hMass,hU,hZ⟩:=A.local_cutoff_mass_estimates hg hΩ hs hα hβ hε hN hL1 hB₀
    (fun z hz=>(hKready z hz).2.1) (fun z hz=>hfloor _ hz.1.2.2) us ws hu hw hwz
    (fun z hz=>hcut' T N z (hKready z hz).2.1)
  have hP0:0≤P:=integral_nonneg (curvatureTestDensity_nonneg (fun z=>(subsonicLogSlope_bounds
    (t:=z 1) hα hβ hε.le).1.le) _)
  have hQ0:0≤Q:=integral_nonneg (fun _=>Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have hX0:0≤X:=integral_nonneg (fun z=>mul_nonneg (cutoffPhaseWeight_nonneg _ _ _ _ _ _)
    (A.P.logFieldEnergy_nonneg Γ sgn z))
  have hR0:0≤R:=A.tailBoundaryEnergy_nonneg Γ sgn α β ε T N
  have hU0:0≤U:=integral_nonneg (fun z=>mul_nonneg (cutoffPhaseWeight_nonneg _ _ _ _ _ _)
    (A.P.logCurvatureEnergy_nonneg Γ sgn z))
  have hZ0:0≤Z:=integral_nonneg (fun z=>mul_nonneg (mul_nonneg (subsonicLogSlope_bounds
    (t:=z 1) hα hβ hε.le).1.le (cutoffPhaseWeight_nonneg _ _ _ _ _ _))
      (A.P.logCurvatureEnergy_nonneg Γ sgn z))
  have hC0a:2*Mμ*Csrc/(m*mμ)≤C₀:=by unfold C₀;nlinarith only [hCsrc,div_nonneg (mul_nonneg hM0 hCsrc) hmden.le,hB₀]
  have hC0b:Mμ*Csrc/(m*mμ)≤C₀:=by unfold C₀;nlinarith only [hCsrc,div_nonneg (mul_nonneg (by positivity:0≤2*Mμ) hCsrc) hmden.le,hB₀]
  have hC0c:Csrc≤C₀:=by unfold C₀;linarith
  have hC0d:16≤C₀:=by unfold C₀;linarith
  have hC0e:15*B₀≤C₀:=by unfold C₀;linarith
  refine ⟨P,hP0,Q,hQ0,?_,?_,?_,hU,hZ⟩
  · exact hPsrc.trans (by
      have h₁:=mul_le_mul_of_nonneg_right hC0a (add_nonneg hX0 hR0)
      have h₂:=mul_le_mul_of_nonneg_right hC0b hZ0
      linarith only [h₁,h₂])
  · exact hQsrc.trans (mul_le_mul_of_nonneg_right hC0c (add_nonneg hX0 hR0))
  · change Xχ≤16*P/L+Q/L^2+15*B₀*(U+R) at hMass
    refine hMass.trans ?_
    have h₁:=mul_le_mul_of_nonneg_right hC0d (div_nonneg hP0 (by linarith:0≤L))
    have h₂:=mul_le_mul_of_nonneg_right hC₀ (div_nonneg hQ0 (sq_nonneg L))
    have h₃:=mul_le_mul_of_nonneg_right hC0e (add_nonneg hU0 hR0)
    calc
      _=16*(P/L)+1*(Q/L^2)+15*B₀*(U+R):=by ring
      _≤C₀*(P/L)+C₀*(Q/L^2)+C₀*(U+R):=add_le_add (add_le_add h₁ h₂) h₃
      _=_:=by ring

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
