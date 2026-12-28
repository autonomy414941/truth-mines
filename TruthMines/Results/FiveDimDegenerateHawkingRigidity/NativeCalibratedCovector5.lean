/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeCalibratedDrift5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

theorem FiveDimJetHorizonCollarData.unadapted5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂ :=
  ⟨D.vacuum,D.nonzero_angular_velocity,D.killing_T,D.gaussian_null_gauge,D.horizon_generator_null,
    D.horizon_null_normal,D.section_spacelike,D.non_expanding,D.zero_mean_surface_gravity⟩

def nativeTwistCLM5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : Grad4 :=
  -∑ μ : Fin 5, S.radialDir5 (embed4_5 0 q) μ •
    ∑ j : Fin 5, pderiv5 μ (fun z=>g z 0 j) (embed4_5 0 q) • (proj5CLM j).comp embed04CLM

lemma nativeTwistCLM_apply5
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {q : Vec4} (hq : q∈S.U_shell) (w : Vec4) :
    nativeTwistCLM5 S g q w=S.horizonTwistForm5 g (embed4_5 0 q) (embed4_5 0 w) := by
  rw [horizonTwistForm_coeff hg (embedSection_maps S hq)]
  unfold nativeTwistCLM5
  simp [_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,embed04CLM_apply,proj5CLM]

lemma nativeTwistCLM_smooth5 {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (nativeTwistCLM5 S g) S.U_shell := by
  unfold nativeTwistCLM5
  exact ContDiffOn.neg (ContDiffOn.sum fun μ _=>
    ((proj5CLM μ).contDiff.comp_contDiffOn ((radialDir5_smooth S).comp
      embedSection_smooth.contDiffOn (embedSection_maps S))).smul
      (ContDiffOn.sum fun j _=>((contDiffOn_pderiv5_of_isOpen hg.isOpen_domain (hg.smooth 0 j) μ).comp
        embedSection_smooth.contDiffOn (embedSection_maps S)).smul contDiffOn_const))

def nativeSectionPairCLM5 (g : Sym2Field5) (q v : Vec4) : Grad4 :=
  ∑ j : Fin 4,nativeSectionPair5 g q v (basisVec4 j) • proj4CLM j

lemma nativeSectionPairCLM_apply5 (g : Sym2Field5) (q v w : Vec4) :
    nativeSectionPairCLM5 g q v w=nativeSectionPair5 g q v w := by
  unfold nativeSectionPairCLM5 nativeSectionPair5
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  have hW : embed4_5 0 w=∑ i : Fin 4,w i • embed4_5 0 (basisVec4 i) := by
    rw [←embed04CLM_apply]
    conv_lhs => arg 2; rw [vec4_eq_sum_basis w]
    simp only [map_sum,map_smul,embed04CLM_apply]
  conv_rhs => arg 3; rw [hW]
  rw [bilinForm5_linear_sum_right]
  exact Finset.sum_congr rfl fun i _=>by simp [proj4CLM,mul_comm]

lemma nativeSectionPairCLM_smooth5 {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {v : Vec4→Vec4}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q=>nativeSectionPairCLM5 g q (v q)) S.U_shell :=
  ContDiffOn.sum fun i _=>
    (nativeSectionPair_smooth5 hg (u:=v) (v:=fun _=>basisVec4 i) hv contDiff_const).smul contDiffOn_const

/-- Tangential comparison covector. It is constructed from the
actual metric, native twist, and derivative of the calibrated factor. -/
def calibratedDriftDefect5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : Grad4 :=
  (nativeSectionPairCLM5 g q (calibratedDrift4 S g q)+
    collingFactor4 S g q • nativeTwistCLM5 S g q-
    fderiv ℝ (collingFactor4 S g) q).comp (tangentProj4CLM S q)

lemma calibratedDriftDefect_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (calibratedDriftDefect5 S g) S.U_shell :=
  (((nativeSectionPairCLM_smooth5 D.vacuum (calibratedDrift_smooth5 S g)).add
    ((contDiffOn_collingFactor4 D).smul (nativeTwistCLM_smooth5 D.vacuum))).sub
    ((contDiffOn_collingFactor4 D).fderiv_of_isOpen S.isOpen_shell (by simp))).clm_comp (tangentProj4CLM_smooth S)

lemma calibratedDriftDefect_eval5
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {q : Vec4} (hq : q∈S.U_shell)
    {w : Vec4} (hw : ⟪S.gradR4 q,w⟫_ℝ=0) :
    calibratedDriftDefect5 S g q w=
      nativeSectionPair5 g q (calibratedDrift4 S g q) w+
      collingFactor4 S g q*S.horizonTwistForm5 g (embed4_5 0 q) (embed4_5 0 w)-
      fderiv ℝ (collingFactor4 S g) q w := by
  unfold calibratedDriftDefect5
  rw [ContinuousLinearMap.comp_apply,tangentProj4CLM_fixed S hw,_root_.sub_apply,_root_.add_apply,
    _root_.smul_apply,smul_eq_mul,nativeSectionPairCLM_apply5,nativeTwistCLM_apply5 hg hq]

lemma sectionChartTangent_metric_pair5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {z : Vec3}
    (hz : z∈beltDomain3) (i j : Fin 3) :
    nativeSectionPair5 g (sectionChartPoint S z) (sectionChartTangent S z i) (sectionChartTangent S z j)=
      S.sectionChartMetric3 g z i j := by
  have h (a : Fin 3) : sectionChartTangent S z a=
      (WithLp.equiv 2 (Fin 4→ℝ)).symm fun i=>pderiv3 a (fun w=>S.chart (w 0) (w 1) (w 2) i) z := by
    ext i; exact sectionChartTangent_coord S hz a i
  rw [h i,h j]
  rfl

lemma sectionChartTangent_axis5 {S : CompactT2HorizonShell3} {z : Vec3}
    (hz : z∈beltDomain3) :
    sectionChartTangent S z 1=orbitGenerator4 0 (sectionChartPoint S z) ∧
    sectionChartTangent S z 2=orbitGenerator4 1 (sectionChartPoint S z) := by
  have hv (a : Fin 3) : sectionChartTangent S z a=
      (WithLp.equiv 2 (Fin 4→ℝ)).symm fun i=>pderiv3 a (fun w=>S.chart (w 0) (w 1) (w 2) i) z := by
    ext i; exact sectionChartTangent_coord S hz a i
  have h₁ := chartTorus_derivative_eq S (show z 0∈Ioo (-1:ℝ) 1 from hz) (z 1) (z 2) 0
  have h₂ := chartTorus_derivative_eq S (show z 0∈Ioo (-1:ℝ) 1 from hz) (z 1) (z 2) 1
  have he : mkVec3 (z 0) (z 1) (z 2)=z := by ext i; fin_cases i <;> rfl
  rw [he] at h₁ h₂
  rw [hv 1,hv 2]
  exact ⟨h₁,h₂⟩

lemma calibratedDrift_belt_explicit5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {z : Vec3} (hz : z∈beltDomain3) :
    calibratedDrift4 S g (sectionChartPoint S z)=
      (-collingFactor4 S g (sectionChartPoint S z)*horizonTwistUpper3 S g z 1) • sectionChartTangent S z 1+
      (-collingFactor4 S g (sectionChartPoint S z)*horizonTwistUpper3 S g z 2) • sectionChartTangent S z 2 := by
  have hy : z 0∈Ioo (-1:ℝ) 1 := hz
  have hΓ : collingFactor4 S g (sectionChartPoint S z)=collingBeltFactor5 S g (z 0) := by
    unfold collingFactor4 sectionChartPoint
    rw [S.chart_y_fn _ ⟨hy.1.le,hy.2.le⟩]
  obtain ⟨h₁,h₂⟩ := sectionChartTangent_axis5 hz
  unfold calibratedDrift4
  rw [←collingCalibratedTorusTwist5_const D 0 _ hy,←collingCalibratedTorusTwist5_const D 1 _ hy,hΓ,
    horizonTwistUpper3_eq_y5 D.toFiveDimJetHorizonCollarData hz 1,
    horizonTwistUpper3_eq_y5 D.toFiveDimJetHorizonCollarData hz 2,h₁,h₂]
  rw [orbitGenerator4_coord,orbitGenerator4_coord]
  ext i; fin_cases i <;> simp [stationaryTorusGen4,collingCalibratedTorusTwist5,mkVec4]

lemma nativeTwist_section_belt5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {z : Vec3} (hz : z∈beltDomain3) (i : Fin 3) :
    S.horizonTwistForm5 g (embed4_5 0 (sectionChartPoint S z)) (embed4_5 0 (sectionChartTangent S z i))=
      horizonTwist3 S g z i := by
  have D' := D.unadapted5
  obtain ⟨hw,hw1⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hz
  have hcol := colJ5_collarBeltChart5_ray_spatial S hw.1 i
  rw [projBelt5_3_embedBelt3_5,hw1] at hcol
  simp only [radialRayTangent,zero_smul,add_zero] at hcol
  have hb := beltBeta_eq_twist D' hz i
  rw [hcol] at hb
  unfold beltBeta at hb
  rw [pderiv5_one_collarBeltMetric5_spatial_zero_eq D hw.1 hw1 i,projBelt5_3_embedBelt3_5] at hb
  simpa [sectionChartPoint] using hb.symm

lemma collingFactor4_section_deriv5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {z : Vec3} (hz : z∈beltDomain3) (i : Fin 3) :
    fderiv ℝ (collingFactor4 S g) (sectionChartPoint S z) (sectionChartTangent S z i)=
      if i=0 then collingFactor4 S g (sectionChartPoint S z)*horizonTwist3 S g z 0 else 0 := by
  let Q := sectionChartPoint S
  have hy : z 0∈Ioo (-1:ℝ) 1 := hz
  have hQ := (((sectionChartPoint_smooth S).contDiffAt
    (isOpen_beltDomain3.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hΓ := (((contDiffOn_collingFactor4 D).contDiffAt
    (S.isOpen_shell.mem_nhds (sectionChartPoint_mem S hz).1)).differentiableAt (by simp)).hasFDerivAt
  have hc := hΓ.comp z hQ
  have he : ∀ w∈beltDomain3,collingFactor4 S g (Q w)=collingBeltFactor5 S g (w 0) := by
    intro w hw
    have hwy : w 0∈Ioo (-1:ℝ) 1 := hw
    unfold collingFactor4 Q sectionChartPoint
    rw [S.chart_y_fn _ ⟨hwy.1.le,hwy.2.le⟩]
  have hD := pderiv3_of_fn_y ((contDiffOn_collingBeltFactor5 D).mono Ioo_subset_Icc_self |>.differentiableOn (by simp))
    he hz
  have hd := hasDerivAt_collingBeltFactor5 D hy
  have hder : deriv (collingBeltFactor5 S g) (z 0)=
      collingFactor4 S g (Q z)*horizonTwist3 S g z 0 := by
    rw [hd.deriv,he z hz]
    simp [horizonTwist3,mul_comm]
  have hh := DFunLike.congr_fun hc.fderiv (basisVec3 i)
  change pderiv3 i (fun w=>collingFactor4 S g (Q w)) z=
      fderiv ℝ (collingFactor4 S g) (Q z) (sectionChartTangent S z i) at hh
  rw [←hh]
  fin_cases i
  · simpa [hder] using hD.1
  · exact hD.2.1
  · exact hD.2.2

lemma horizonTwistUpper_metric5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {z : Vec3} (hz : z∈beltDomain3)
    (i : Fin 3) :
    ∑ j : Fin 3,S.sectionChartMetric3 g z j i*horizonTwistUpper3 S g z j=
      horizonTwist3 S g z i := by
  let γ:=S.sectionChartMetric3 g z
  let β:=fun i=>horizonTwist3 S g z i
  have hsym := sectionChartMetric3_isSymm D hz
  have he : γ.mulVec (γ⁻¹.mulVec β)=β := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (sectionChartMetric3_det_ne_zero D hz)),Matrix.one_mulVec]
  have h := congrFun he i
  change ∑ j : Fin 3,γ i j*(∑ k : Fin 3,γ⁻¹ j k*β k)=β i at h
  change ∑ j : Fin 3,γ j i*(∑ k : Fin 3,γ⁻¹ j k*β k)=β i
  rw [←h]
  exact Finset.sum_congr rfl fun j _=>by rw [show γ j i=γ i j from congr_fun (congr_fun hsym i) j]

lemma calibratedDrift_belt_metric_tangent5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {z : Vec3} (hz : z∈beltDomain3)
    (i : Fin 3) :
    nativeSectionPair5 g (sectionChartPoint S z) (calibratedDrift4 S g (sectionChartPoint S z)) (sectionChartTangent S z i)=
      if i=0 then 0 else -collingFactor4 S g (sectionChartPoint S z)*horizonTwist3 S g z i := by
  let q:=sectionChartPoint S z
  let Γ:=collingFactor4 S g q
  let γ:=S.sectionChartMetric3 g z
  let β:=horizonTwist3 S g z
  let up:=horizonTwistUpper3 S g z
  have hmetric := horizonTwistUpper_metric5 D.toFiveDimJetHorizonCollarData hz i
  obtain ⟨_,h01,h02,h10,h20⟩ := sectionChartMetric3_symm_and_block_orth D hz
  rw [calibratedDrift_belt_explicit5 D hz]
  have hlin (a b : ℝ) (u v w : Vec4) :
      nativeSectionPair5 g q (a • u+b • v) w=
        a*nativeSectionPair5 g q u w+b*nativeSectionPair5 g q v w := by
    unfold nativeSectionPair5
    simp_rw [←embed04CLM_apply]
    rw [map_add,map_smul,map_smul,bilinForm5_add_left,bilinForm5_smul_left,bilinForm5_smul_left]
  rw [hlin,sectionChartTangent_metric_pair5 hz,sectionChartTangent_metric_pair5 hz]
  change (-Γ*up 1)*γ 1 i+(-Γ*up 2)*γ 2 i=if i=0 then 0 else -Γ*β i
  change ∑ j : Fin 3,γ j i*up j=β i at hmetric
  rw [Fin.sum_univ_three] at hmetric
  change γ 0 1=0 at h01
  change γ 0 2=0 at h02
  change γ 1 0=0 at h10
  change γ 2 0=0 at h20
  fin_cases i
  · simp [h10,h20]
  · change γ 0 1*up 0+γ 1 1*up 1+γ 2 1*up 2=β 1 at hmetric
    change (-Γ*up 1)*γ 1 1+(-Γ*up 2)*γ 2 1= -Γ*β 1
    rw [h01,zero_mul,zero_add] at hmetric
    linear_combination -Γ*hmetric
  · change γ 0 2*up 0+γ 1 2*up 1+γ 2 2*up 2=β 2 at hmetric
    change (-Γ*up 1)*γ 1 2+(-Γ*up 2)*γ 2 2= -Γ*β 2
    rw [h02,zero_mul,zero_add] at hmetric
    linear_combination -Γ*hmetric

/-- The actual Colling drift is the metric dual of dΓ−Γβ.
The identity is global on the native compact horizon section, not
merely an inverse-Gram calculation on the principal orbit. -/
theorem calibratedDrift_metric_dual5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {w : Vec4}
    (hw : ⟪S.gradR4 q,w⟫_ℝ=0) :
    nativeSectionPair5 g q (calibratedDrift4 S g q) w=
      -(collingFactor4 S g q)*S.horizonTwistForm5 g (embed4_5 0 q) (embed4_5 0 w)+
      fderiv ℝ (collingFactor4 S g) q w := by
  have hB (z : Vec3) (hz : z∈beltDomain3) :
      calibratedDriftDefect5 S g (sectionChartPoint S z)=0 := by
    have hq' := sectionChartPoint_mem S hz
    apply tangentCovector_ext_belt D.toFiveDimJetHorizonCollarData.unadapted5 hz
    · unfold calibratedDriftDefect5
      rw [ContinuousLinearMap.comp_apply,tangentProj4CLM_normal S hq'.1,map_zero]
    · simp
    · intro i
      rw [calibratedDriftDefect_eval5 D.vacuum hq'.1 (sectionChartTangent_orth S hz i),
        calibratedDrift_belt_metric_tangent5 D hz i,nativeTwist_section_belt5 D.toFiveDimJetHorizonCollarData hz i,
        collingFactor4_section_deriv5 D hz i]
      by_cases hi : i=0 <;> simp [hi]
  have he := eqOn_section_of_belt (calibratedDriftDefect_smooth5 D).continuousOn continuousOn_const
    (fun z hz=>hB z hz) q hq
  have hEval := DFunLike.congr_fun he w
  rw [calibratedDriftDefect_eval5 D.vacuum hq.1 hw] at hEval
  change nativeSectionPair5 g q (calibratedDrift4 S g q) w+
    collingFactor4 S g q*S.horizonTwistForm5 g (embed4_5 0 q) (embed4_5 0 w)-
    fderiv ℝ (collingFactor4 S g) q w=0 at hEval
  linarith

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
