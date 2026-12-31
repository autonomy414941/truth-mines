/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanFinish

/-!
# Quantitative local logarithmic Carleman inequality for the true wave

Both signs of the collar use one compact actual affine tube and
one set of constants. The angular/helical defect is retained
exactly. No upper bound on the regularized phase radius is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

/-- The actual local finite-component inequality on the logarithmic
tail, with the signed drift defect still explicit on the right. -/
theorem chartLogCarleman_local_signed {ι:Type*} [Fintype ι] {Ω δ η:ℝ}
    {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hδ:0<δ)
    (hη:0<η) (hηδ:η≤δ/8) (hη8:η≤1/8)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R) :
    ∃ T≥0,∃ A≥1,∃ m>0,∀ α β ε:ℝ,0≤α→0<β→0<ε→
      4*β^2*(HorizonShell4.period Ω)^2≤1/2→∀ sgn,(sgn=1∨sgn= -1)→
      ∀ Ksp:Set E4,IsCompact Ksp→Ksp⊆c.chartLogSpatialDomain Γ U R→
      (∀ z:E,proj4 z∈Ksp→z 0∈Icc (0:ℝ) (HorizonShell4.period Ω)→
        T≤z 1 ∧ z∈c.chartLogDomain Γ U R ∧ c.chartAffineFromLog Γ sgn z∈K ∧
        A≤subsonicLogSlope α β ε (z 1))→
      ∀ us:ι→CylTestFn (HorizonShell4.period Ω),
      (∀ i z,proj4 z∉Ksp→us i z=0)→
      (∀ i:ι,∀ y:E4,∫ v in (0:ℝ)..HorizonShell4.period Ω,us i (embed4 v y)=0)→
      let P:=HorizonShell4.period Ω
      let μ:=c.chartSectionDensity g
      let M:=c.chartLogMetric g Γ sgn
      let Q:=c.chartLeadingAngularPrincipal g Γ
      let Kd:=c.chartLeadingDrift k
      let a:=fun z:E=>subsonicLogSlope α β ε (z 1)
      let f:=fun z:E=>subsonicLogPhase α β ε (z 1)
      let w:=fun i:ι=>fun z:E=>Real.exp (-f z)*us i z
      m*(∑ i:ι,cylIntegral P (cylLogFullEnergy μ a (us i)))≤
        2*(∑ i:ι,cylIntegral P (fun z=>μ z*(Real.exp (f z)*
          (coordinateScalarWave M (w i) z/(M z)⁻¹ 1 1))^2))+
          ∑ i:ι,cylIntegral P (cylTwistDefect μ a Q Kd δ η (us i)) := by
  let P:=HorizonShell4.period Ω
  have hP:0<P:=HorizonShell4.period_pos hΩ
  obtain ⟨c₀,hc,Ce,hCe,hE⟩:=c.chartLogPrincipal_tangential_energy_bound hg hΩ hR hU hsub htrans hp hK hKW
  obtain ⟨C,hC,hCbound⟩:=c.chartLogLowerCoefficients_uniform hg hΩ hR hU hsub htrans hp hK hKW
  let B:ℝ:=(2+3+15*C^2+3*C^2)*max 1 c₀⁻¹
  let Lb:ℝ:=22*(5*C^2)^2
  let m₀:=min (δ/2) (1/2)
  let A:=max 1 (max ((2+2*C+η⁻¹)/η) (4*B*Lb/m₀))
  have hB:0<B:=by positivity
  have hm₀:0<m₀:=lt_min (by linarith) (by norm_num)
  have htend:Tendsto (fun t:ℝ=>Ce*Real.exp (-t)) atTop (𝓝 0):=by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul Ce
  obtain ⟨T,hT⟩:=eventually_atTop.mp (htend.eventually (gt_mem_nhds hη))
  refine ⟨max 0 T,le_max_left _ _,A,le_max_left _ _,m₀/(2*B),by positivity,?_⟩
  intro α β ε hα hβ hε hβP sgn hs Ksp hKsp hKspW hTail us hSupport hmean P₁ μ M Q Kd a f w
  let X:=cylRadialColumn (c.chartLogPrincipal g Γ sgn)
  let J:=cylTangentialPrincipal (c.chartLogPrincipal g Γ sgn)
  let L:=c.chartLogDensityRatio g Γ sgn
  let ha:=cylLogSlope_coeff (P:=P) (α:=α) (β:=β) hε.le
  let hf:=cylLogAmplitude_coeff (P:=P) (α:=α) (β:=β) hε 1
  have hap(z:E):0<a z:=(subsonicLogSlope_bounds (t:=z 1) hα hβ hε.le).1
  obtain ⟨V,μ',X',Kd',J',Q',L',hV,hKV,hVW,hμ',hpos,hstat,hX',hx',hKd',hJ',hsJ',hj',hQ',hL',hμeq,hXeq,hKdeq,hJeq,hQeq,hLeq⟩:=
    c.exists_chartLogWaveCoefficients hg hΩ hR hU hsub htrans hp hs hKsp hKspW
  let W:=proj4 ⁻¹' V
  have ho:IsOpen W:=hV.preimage contDiff_proj4.continuous
  have hW(y:E)(hy:y∈W):y∈c.chartLogDomain Γ U R := by
    rw [c.chartLogDomain_eq_proj4 htrans]
    exact hVW hy
  let M':MetricField:=fun y=>J' y+cylOuter X' y
  have hM'(i j:I):CylCoeff P (fun z=>M' z i j):=(hJ' i j).add ((hX' i).mul (hX' j))
  have hMeq:EqOn M' (c.chartLogPrincipal g Γ sgn) W := by
    intro z hz
    unfold M'
    rw [hJeq hz,show cylOuter X' z=cylOuter X z by unfold cylOuter;rw [hXeq hz]]
    unfold X cylTangentialPrincipal
    exact sub_add_cancel _ _
  have hw(i:ι):CylTest P (w i):=by
    simpa only [neg_one_mul] using (cylTestFn_property (us i)).coeff_mul
      (cylLogAmplitude_coeff (P:=P) (α:=α) (β:=β) hε (-1))
  let Efull:=fun i:ι=>cylLogFullEnergy μ' a (us i)
  let Ebase:=fun i:ι=>cylLogSkewEnergy μ' a X' Q' (us i)
  let Fphys:=fun i:ι=>fun z:E=>Real.exp (f z)*cylNormalizedPhysicalWave μ' M' L' (w i) z
  let Fskew:=fun i:ι=>fun z:E=>Real.exp (f z)*(cylSkewDerivative μ' X' (cylSkewDerivative μ' X' (w i)) z+
    cylDivergenceOperator μ' J' (w i) z)
  let Wphys:=fun i:ι=>fun z:E=>μ' z*(Fphys i z)^2
  let Wskew:=fun i:ι=>fun z:E=>μ' z*(Fskew i z)^2
  let Defect:=fun i:ι=>cylTwistDefect μ' a Q' Kd' δ η (us i)
  have hfu(i:ι):CylTest P (Efull i):=cylLogFullEnergy_test hμ' ha (cylTestFn_property (us i))
  have hba(i:ι):CylTest P (Ebase i):=cylLogSkewEnergy_test hμ' hpos ha hX' hQ' (cylTestFn_property (us i))
  have hfp(i:ι):CylTest P (Fphys i):=by
    simpa only [one_mul] using (cylNormalizedPhysicalWave_test hμ' hpos hM' hL' (hw i)).coeff_mul hf
  have hfs(i:ι):CylTest P (Fskew i):=by
    simpa only [one_mul] using ((((hw i).skew hμ' hpos hX').skew hμ' hpos hX').add
      ((hw i).divOp hμ' hpos hJ')).coeff_mul hf
  have hpw(i:ι):CylTest P (Wphys i):=(hfp i).square.coeff_mul hμ'
  have hsw(i:ι):CylTest P (Wskew i):=(hfs i).square.coeff_mul hμ'
  have hLie'(i j:I):CylCoeff P (fun z=>cylPrincipalLie X' J' z i j):=cylPrincipalLie_coeff hX' hJ' i j
  have hComm:=cylCommPotential_coeff hμ' hpos hX' hJ'
  have hOuter:IsOpen (proj4 ⁻¹' Kspᶜ):=hKsp.isClosed.isOpen_compl.preimage contDiff_proj4.continuous
  have hout(i:ι)(z:E)(hz:z∈proj4 ⁻¹' Kspᶜ):us i z=0:=hSupport i z hz
  have hwout(i:ι)(z:E)(hz:z∈proj4 ⁻¹' Kspᶜ):w i z=0:=by simp [w,hout i z hz]
  have hDout(i:ι)(z:E)(hz:z∈proj4 ⁻¹' Kspᶜ)(j:I):D j (us i) z=0:=D_const_on_open hOuter (hout i) hz j
  have hWz(z:E)(hz:proj4 z∈Ksp):z∈W:=hKV hz
  have hhalf:EqOn (cylHalfDiv μ' X') (cylHalfDiv μ X) W:=by
    intro z hz
    unfold cylHalfDiv
    rw [cylDiv_congr ho (fun y hy=>hXeq hy) hz,cylDiv_density_congr ho hμeq hz]
  have hcommEq(z:E)(hz:z∈W):cylDivergenceOperator μ' J' (cylHalfDiv μ' X') z=
      cylDivergenceOperator μ J (cylHalfDiv μ X) z:=
    cylDivergence_local_congr ho hμeq hJeq hhalf hz
  have hskewEq(i:ι)(z:E)(hz:z∈W):cylSkewDerivative μ' X' (us i) z=cylSkewDerivative μ X (us i) z:=
    cylSkew_local_congr ho hμeq hXeq (fun _ _=>rfl) hz
  have hfullEq(i:ι)(z:E)(hz:z∈W):Efull i z=cylLogFullEnergy μ a (us i) z:=by
    unfold Efull cylLogFullEnergy;rw [hμeq hz]
  have hbaseEq(i:ι)(z:E)(hz:z∈W):Ebase i z=cylLogSkewEnergy μ a X Q (us i) z:=by
    unfold Ebase cylLogSkewEnergy
    rw [hμeq hz,hskewEq i z hz]
    have hq:=hQeq hz
    unfold cylQuadratic
    rw [hq]
  have hphysEq(i:ι)(z:E)(hz:z∈W):Fphys i z=Real.exp (f z)*(coordinateScalarWave M (w i) z/(M z)⁻¹ 1 1) := by
    have h:=normalizedCoordinateScalarWave (c.chartLogDomain_open hg.smooth_Γ hR hU hsub)
      (c.chartLogMetric_smooth hg hR hU hsub htrans hs)
      (fun _ hy=>c.chartLogMetric_symm hg hR hU hsub htrans hs hy)
      (fun _ hy=>(c.chartLogMetric_det_neg hg hR hsub htrans hs hy).ne)
      (fun _ hy=>c.chartLogMetric_radialInverse_pos hg hR hsub htrans hp hs hy)
      ((c.chartSectionDensity_smooth hg.toGaussianNullVacuumData4).mono
        (fun _ hy=>c.chartLogDomain_horizonDomain hR hsub hy))
      (fun _ hy=>c.chartSectionDensity_pos hg.toGaussianNullVacuumData4 (c.chartLogDomain_horizonDomain hR hsub hy))
      (hw i).smooth.contDiffOn (hW z hz)
    change _=cylNormalizedPhysicalWave μ (c.chartLogPrincipal g Γ sgn) L (w i) z at h
    unfold Fphys
    rw [cylNormalizedPhysicalWave_congr ho hμeq hMeq hLeq hz,←h]
  have hskewWaveEq(i:ι)(z:E)(hz:z∈W):Fskew i z=
      Real.exp (f z)*(cylSkewDerivative μ X (cylSkewDerivative μ X (w i)) z+cylDivergenceOperator μ J (w i) z) := by
    unfold Fskew
    rw [cylSkewSquare_local_congr ho hμeq hXeq (fun _ _=>rfl) hz,
      cylDivergence_local_congr ho hμeq hJeq (fun _ _=>rfl) hz]
  have hdefEq(i:ι)(z:E)(hz:z∈W):Defect i z=cylTwistDefect μ a Q Kd δ η (us i) z:=by
    unfold Defect cylTwistDefect cylQuadratic cylDirection
    rw [hμeq hz,hKdeq hz,hQeq hz]
  have hzeroFull(i:ι)(z:E)(hz:z∈proj4 ⁻¹' Kspᶜ):Efull i z=0:=by
    simp [Efull,cylLogFullEnergy,cylScaledPartial,hDout i z hz,hout i z hz]
  have hzeroBase(i:ι)(z:E)(hz:z∈proj4 ⁻¹' Kspᶜ):Ebase i z=0:=by
    simp [Ebase,cylLogSkewEnergy,cylQuadratic,hDout i z hz,hout i z hz,
      cylSkew_zero_jet_on hOuter (hout i) z hz]
  have hzphys(i:ι)(z:E)(hz:z∈proj4 ⁻¹' Kspᶜ):Fphys i z=0:=by
    unfold Fphys cylNormalizedPhysicalWave cylDirection cylFlux
    simp [cylDivergence_zero_jet_on hOuter (hwout i) z hz,fun j=>D_const_on_open hOuter (hwout i) hz j]
  have hzskew(i:ι)(z:E)(hz:z∈proj4 ⁻¹' Kspᶜ):Fskew i z=0:=by
    unfold Fskew
    simp [cylSkew_zero_jet_on hOuter (cylSkew_zero_jet_on hOuter (hwout i)) z hz,
      cylDivergence_zero_jet_on hOuter (hwout i) z hz]
  have hCoreStrip(i:ι)(z:E)(hzK:proj4 z∈Ksp)(hzP:z 0∈Icc (0:ℝ) P) :
      1≤a z ∧ (2+2*C+η⁻¹)/η≤a z ∧
      |cylDivergenceOperator μ' J' (cylHalfDiv μ' X') z|≤C ∧
      0≤cylQuadratic Q' (us i) z ∧
      2*cylQuadratic J' (us i) z-2*cylQuadratic (cylPrincipalLie X' J') (us i) z≥
        2*((Real.exp (z 1)*D 0 (us i) z)^2+cylQuadratic Q' (us i) z-(cylDirection Kd' (us i) z)^2)-
          η*((Real.exp (z 1)*D 0 (us i) z)^2+cylQuadratic Q' (us i) z) := by
    obtain ⟨ht,hz,hwK,haA⟩:=hTail z hzK hzP
    have hzW:=hWz z hzK
    obtain ⟨hhalf',hpot',hcomm',hP',hL⟩:=hCbound sgn hs z hz hwK
    obtain ⟨hG,herr⟩:=hE sgn hs z hz hwK (us i)
    have hGp:0≤cylQuadratic Q (us i) z:=le_trans
      (mul_nonneg hc.le (Finset.sum_nonneg fun _ _=>sq_nonneg _)) hG
    have hsmall:Ce*Real.exp (-z 1)≤η:=(hT (z 1) ((le_max_right _ _).trans ht)).le
    have hb:=mul_le_mul_of_nonneg_right hsmall
      (show 0≤(Real.exp (z 1)*D 0 (us i) z)^2+cylQuadratic Q (us i) z from add_nonneg (sq_nonneg _) hGp)
    have hErr:=abs_le.mp (herr.trans hb)
    refine ⟨(le_max_left _ _).trans haA,?_,?_,?_,?_⟩
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans haA
    · rw [hcommEq z hzW];exact hcomm'
    · have he:cylQuadratic Q' (us i) z=cylQuadratic Q (us i) z:=by unfold cylQuadratic;rw [hQeq hzW]
      rwa [he]
    · have hq:cylQuadratic Q' (us i) z=cylQuadratic Q (us i) z:=by unfold cylQuadratic;rw [hQeq hzW]
      have hj:cylQuadratic J' (us i) z=cylQuadratic J (us i) z:=by unfold cylQuadratic;rw [hJeq hzW]
      have hl:cylQuadratic (cylPrincipalLie X' J') (us i) z=cylQuadratic (cylPrincipalLie X J) (us i) z:=by
        unfold cylQuadratic
        rw [cylPrincipalLie_congr_local ho hXeq hJeq hzW]
      have hk:cylDirection Kd' (us i) z=cylDirection Kd (us i) z:=by unfold cylDirection;rw [hKdeq hzW]
      rw [hq,hj,hl,hk]
      linarith only [hErr.1]
  have hCore(i:ι)(z:E)(hact:us i z≠0∨∃ j:I,D j (us i) z≠0) :
      1≤a z ∧ (2+2*C+η⁻¹)/η≤a z ∧
      |cylDivergenceOperator μ' J' (cylHalfDiv μ' X') z|≤C ∧
      0≤cylQuadratic Q' (us i) z ∧
      2*cylQuadratic J' (us i) z-2*cylQuadratic (cylPrincipalLie X' J') (us i) z≥
        2*((Real.exp (z 1)*D 0 (us i) z)^2+cylQuadratic Q' (us i) z-(cylDirection Kd' (us i) z)^2)-
          η*((Real.exp (z 1)*D 0 (us i) z)^2+cylQuadratic Q' (us i) z) := by
    have hzK:proj4 z∈Ksp:=by
      by_contra hzK
      rcases hact with h|⟨j,h⟩
      · exact h (hout i z hzK)
      · exact h (hDout i z hzK j)
    obtain ⟨z',hzP,hproj,hper⟩:=cylCoeff_reduce_period hP z
    have h:=hCoreStrip i z' (hproj.symm ▸ hzK) hzP
    have hvcoeff:CylCoeff P (fun z:E=>Real.exp (z 1)):=⟨(ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.exp,fun _ _=>rfl⟩
    have hv:=hper _ (hvcoeff.mul ((cylTestFn_property (us i)).coordinateDerivative 0).coeff)
    have hq:=hper _ ((cylTestFn_property (us i)).quadratic hQ').coeff
    have hj:=hper _ ((cylTestFn_property (us i)).quadratic hJ').coeff
    have hl:=hper _ ((cylTestFn_property (us i)).quadratic hLie').coeff
    have hk:=hper _ ((cylTestFn_property (us i)).direction hKd').coeff
    simpa only [hper a ha,hper _ hComm,hv,hq,hj,hl,hk] using h
  have hcoer:=cylLogCarleman_system_defect hP hα hβ hε hδ hη hηδ hη8 (show 0≤C by linarith) hβP
    μ' hμ' hpos hstat X' hX' hx' J' Q' hJ' hQ' hsJ' hj' Kd' hKd' us hmean hCore
  have hEglob(i:ι)(z:E):Efull i z≤B*Ebase i z := by
    obtain ⟨z',hzP,hproj,hper⟩:=cylCoeff_reduce_period hP z
    rw [←hper _ (hfu i).coeff,←hper _ (hba i).coeff]
    by_cases hzK:proj4 z'∈Ksp
    · obtain ⟨ht,hz,hwK,haA⟩:=hTail z' hzK hzP
      have hzW:=hWz z' hzK
      obtain ⟨hhalf',hpot',hcomm',hP',hL⟩:=hCbound sgn hs z' hz hwK
      obtain ⟨hG,herr⟩:=hE sgn hs z' hz hwK (us i)
      have h:=c.chartLog_full_energy_bound hg hR hsub htrans hs hz
        ((le_max_left _ _).trans haA) hC hc (us i) hP' hhalf' hG
        (hp _ (c.chartAffineFromLog_maps hg hR hsub htrans hs hz))
      dsimp only at h
      have hμp:0<μ z':=c.chartSectionDensity_pos hg.toGaussianNullVacuumData4 (c.chartLogDomain_horizonDomain hR hsub hz)
      have hm:=mul_le_mul_of_nonneg_left h (mul_nonneg hμp.le (hap z').le)
      rw [hfullEq i z' hzW,hbaseEq i z' hzW]
      have hm' : cylLogFullEnergy μ a (us i) z'≤μ z'*a z'*(B*((cylSkewDerivative μ X (us i) z')^2+
        (Real.exp (z' 1)*D 0 (us i) z')^2+cylQuadratic Q (us i) z'+(a z')^2*(us i z')^2)):=hm
      exact hm'.trans_eq (by unfold cylLogSkewEnergy;ring)
    · rw [hzeroFull i z' hzK,hzeroBase i z' hzK,mul_zero]
  have hRglob(i:ι)(z:E):Wskew i z≤2*Wphys i z+(m₀/(2*B))*Efull i z := by
    obtain ⟨z',hzP,hproj,hper⟩:=cylCoeff_reduce_period hP z
    rw [←hper _ (hsw i).coeff,←hper _ (hpw i).coeff,←hper _ (hfu i).coeff]
    by_cases hzK:proj4 z'∈Ksp
    · obtain ⟨ht,hz,hwK,haA⟩:=hTail z' hzK hzP
      have hzW:=hWz z' hzK
      obtain ⟨hhalf',hpot',hcomm',hP',hL⟩:=hCbound sgn hs z' hz hwK
      have h:=c.chartLog_wave_conjugated_error hg hR hU hsub htrans hp hs hz
        (cylTestFn_property (us i)).smooth.contDiffOn hε hC ((le_max_left _ _).trans haA) hpot' hP' hL
      dsimp only at h
      let Eraw:ℝ:=(∑ j:I,(cylScaledPartial j (us i) z')^2)+(a z')^2*(us i z')^2
      have hraw:0≤Eraw:=by positivity
      have herr:(Fphys i z'-Fskew i z')^2≤Lb*Eraw := by
        rw [hphysEq i z' hzW,hskewWaveEq i z' hzW,←mul_sub]
        exact h
      have hcoef:2*Lb≤(m₀/(2*B))*a z' := by
        have hAA:4*B*Lb/m₀≤a z':=((le_max_right _ _).trans (le_max_right _ _)).trans haA
        have hAA':4*B*Lb≤a z'*m₀:=(div_le_iff₀ hm₀).mp hAA
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ (by positivity:0<2*B)).2 (by nlinarith only [hAA'])
      have hmul:=mul_le_mul_of_nonneg_right hcoef hraw
      have hh:(Fskew i z')^2≤2*(Fphys i z')^2+2*Lb*Eraw := by
        nlinarith only [herr,sq_nonneg (2*Fphys i z'-Fskew i z')]
      have hh':(Fskew i z')^2≤2*(Fphys i z')^2+(m₀/(2*B))*a z'*Eraw := by linarith only [hh,hmul]
      have hmul':=mul_le_mul_of_nonneg_left hh' (hpos z').le
      unfold Wskew Wphys Efull cylLogFullEnergy
      change μ' z'*(Fskew i z')^2≤2*(μ' z'*(Fphys i z')^2)+(m₀/(2*B))*(μ' z'*a z'*Eraw)
      exact hmul'.trans (by ring_nf;exact le_rfl)
    · simp [Wskew,Wphys,hzphys i z' hzK,hzskew i z' hzK,hzeroFull i z' hzK]
  have hfinal:=cylLog_integral_absorb (P:=P) hm₀ hB hfu hba hpw hsw (Defect:=Defect) hcoer hEglob hRglob
  have hF(i:ι):Efull i=cylLogFullEnergy μ a (us i) := by
    funext z
    by_cases hzK:proj4 z∈Ksp
    · exact hfullEq i z (hWz z hzK)
    · rw [hzeroFull i z hzK]
      simp [cylLogFullEnergy,cylScaledPartial,hDout i z hzK,hout i z hzK]
  have hPphys(i:ι):Wphys i=(fun z=>μ z*(Real.exp (f z)*(coordinateScalarWave M (w i) z/(M z)⁻¹ 1 1))^2) := by
    funext z
    by_cases hzK:proj4 z∈Ksp
    · unfold Wphys
      rw [hμeq (hWz z hzK),hphysEq i z (hWz z hzK)]
    · simp [Wphys,hzphys i z hzK,coordinateScalarWave_zero_on hOuter (hwout i) z hzK]
  have hDef(i:ι):Defect i=cylTwistDefect μ a Q Kd δ η (us i) := by
    funext z
    by_cases hzK:proj4 z∈Ksp
    · exact hdefEq i z (hWz z hzK)
    · simp [Defect,cylTwistDefect,cylQuadratic,cylDirection,hDout i z hzK,hout i z hzK]
  simp_rw [hF,hPphys,hDef] at hfinal
  exact hfinal

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
