/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeRotationNonzero5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeSubcriticalCalibration5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostHorizonCoefficients5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma horizonTwistUpper3_eq_y5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {z : Vec3} (hz : z∈beltDomain3)
    (c : Fin 3) :
    horizonTwistUpper3 S g z c=horizonTwistUpper3 S g (mkVec3 (z 0) 0 0) c := by
  unfold horizonTwistUpper3
  have he : S.sectionChartMetric3 g z=S.sectionChartMetric3 g (mkVec3 (z 0) 0 0) := by
    ext i j; exact sectionChartMetric3_eq_y D hz i j
  rw [he]
  exact Finset.sum_congr rfl fun d _=>by simp [horizonTwist3]

lemma horizonTwistDivergence_eq_y5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {z : Vec3} (hz : z∈beltDomain3) :
    divVec3 (S.sectionChartMetric3 g) (horizonTwistUpper3 S g) z=
      divVec3 (S.sectionChartMetric3 g) (horizonTwistUpper3 S g) (mkVec3 (z 0) 0 0) := by
  let D' := D.toFiveDimJetHorizonCollarData
  have hz0 : mkVec3 (z 0) 0 0∈beltDomain3 := hz
  have hchr (c a b : Fin 3) :
      christoffel3 (S.sectionChartMetric3 g) z c a b=
        christoffel3 (S.sectionChartMetric3 g) (mkVec3 (z 0) 0 0) c a b := by
    rw [christoffel3_sectionChartMetric3_eq_chrBlock02 D hz c a b,
      christoffel3_sectionChartMetric3_eq_chrBlock02 D hz0 c a b,mkVec3_apply_zero]
  have hsm (c : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞) (fun u=>horizonTwistUpper3 S g u c) beltDomain3 :=
    ContDiffOn.sum fun d _=>
      (Coordinate.smooth_inv (fun p q=>contDiffOn_sectionChartMetric3 D' p q)
        (fun _ hu=>sectionChartMetric3_det_ne_zero D' hu) c d).mul
        (contDiffOn_horizonTwist3 D' d)
  have hp (c : Fin 3) (w : Vec3) (hw : w∈beltDomain3) :
      pderiv3 c (fun u=>horizonTwistUpper3 S g u c) w=
        if c=0 then deriv (fun s=>horizonTwistUpper3 S g (mkVec3 s 0 0) 0) (w 0) else 0 := by
    have he := pderiv3_of_fn_y ((contDiffOn_Ioo_mkVec3 (hsm c)).differentiableOn (by simp))
      (fun u hu=>horizonTwistUpper3_eq_y5 D' hu c) hw
    fin_cases c
    · exact he.1
    · exact he.2.1
    · exact he.2.2
  unfold divVec3
  refine Finset.sum_congr rfl fun c _=>?_
  rw [hp c z hz,hp c _ hz0,mkVec3_apply_zero]
  congr 1
  refine Finset.sum_congr rfl fun e _=>?_
  rw [hchr c c e,horizonTwistUpper3_eq_y5 D' hz e]

lemma horizonLapseQuad_belt_eq_y5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1)
    (a b : ℝ) :
    S.horizonLapseQuad5 g (embed4_5 0 (S.chart y a b))=
      S.horizonLapseQuad5 g (embed4_5 0 (S.chart y 0 0)) := by
  rw [horizonLapseQuad_belt_at D.toFiveDimJetHorizonCollarData hy a b,
    horizonLapseQuad_belt D.toFiveDimJetHorizonCollarData hy]
  have hz : mkVec3 y a b∈beltDomain3 := hy
  rw [horizonTwistDivergence_eq_y5 D hz,mkVec3_apply_zero]
  congr 2
  refine Finset.sum_congr rfl fun c _=>?_
  rw [horizonTwistUpper3_eq_y5 D.toFiveDimJetHorizonCollarData hz c,mkVec3_apply_zero]
  rfl

/-- The exact unnormalized Colling horizontal drift; the positive
normalizing constant is divided out only in the reduced wave operator. -/
def calibratedDrift4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : Vec4 :=
  stationaryTorusGen4 (-collingCalibratedTorusTwist5 S g 0 0)
    (-collingCalibratedTorusTwist5 S g 0 1) q

def nativeSectionPair5 (g : Sym2Field5) (q u v : Vec4) : ℝ :=
  bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 u) (embed4_5 0 v)

lemma stationaryTorusGen4_rot5 (a b θ₁ θ₂ : ℝ) (q : Vec4) :
    stationaryTorusGen4 a b (rotT2_4 θ₁ θ₂ q)=rotT2_4 θ₁ θ₂ (stationaryTorusGen4 a b q) := by
  ext i; fin_cases i <;> simp [stationaryTorusGen4,rotT2_4,mkVec4] <;> ring

lemma stationaryTorusGen4_tangent5 (S : CompactT2HorizonShell3) {q : Vec4}
    (hq : q∈S.crossSectionSet3) (a b : ℝ) :
    ⟪S.gradR4 q,stationaryTorusGen4 a b q⟫_ℝ=0 := by
  have he : stationaryTorusGen4 a b q=a • orbitGenerator4 0 q+b • orbitGenerator4 1 q := by
    rw [orbitGenerator4_coord,orbitGenerator4_coord]
    ext i; fin_cases i <;> simp [stationaryTorusGen4,mkVec4]
  rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    orbitGenerator4_tangent S hq 0,orbitGenerator4_tangent S hq 1]
  ring

lemma nativeSectionPair_torus_rot5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {q : Vec4}
    (hq : q∈S.crossSectionSet3) (θ₁ θ₂ a b c d : ℝ) :
    nativeSectionPair5 g (rotT2_4 θ₁ θ₂ q)
      (stationaryTorusGen4 a b (rotT2_4 θ₁ θ₂ q)) (stationaryTorusGen4 c d (rotT2_4 θ₁ θ₂ q))=
    nativeSectionPair5 g q (stationaryTorusGen4 a b q) (stationaryTorusGen4 c d q) := by
  unfold nativeSectionPair5
  rw [stationaryTorusGen4_rot5,stationaryTorusGen4_rot5]
  exact D.section_metric_torus_invariant q hq θ₁ θ₂ _ _
    (stationaryTorusGen4_tangent5 S hq a b) (stationaryTorusGen4_tangent5 S hq c d)

lemma nativeSectionPair_torus_belt5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {y : ℝ}
    (hy : y∈Ioo (-1:ℝ) 1) (a b c d : ℝ) :
    let q:=S.chart y 0 0
    let γ:=S.sectionChartMetric3 g (mkVec3 y 0 0)
    nativeSectionPair5 g q (stationaryTorusGen4 a b q) (stationaryTorusGen4 c d q)=
      a*c*γ 1 1+a*d*γ 1 2+b*c*γ 2 1+b*d*γ 2 2 := by
  intro q γ
  have he (u v : ℝ) : torusLinGen5 u v (embed4_5 0 q)=embed4_5 0 (stationaryTorusGen4 u v q) := by
    rw [torusLinGen5_eq_embed,proj4_embed4_5]
  unfold nativeSectionPair5
  rw [←he a b,←he c d]
  exact torusPairing_belt hy a b c d

/-- The metric dual of the calibrated torus vector has exactly the
negative calibrated toroidal twist coefficients, at all principal
meridian values. The lapse identity follows from vacuum and the
constant Colling invariant, independently of any subcritical bound. -/
theorem calibratedDrift_belt5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {y : ℝ}
    (hy : y∈Ioo (-1:ℝ) 1) :
    let q:=S.chart y 0 0
    let x:=embed4_5 0 q
    let Γ:=collingBeltFactor5 S g y
    let k:=calibratedDrift4 S g q
    let s:=stationaryTorusGen4 Ω₁ Ω₂ q
    nativeSectionPair5 g q k k-Γ^2*S.horizonLapseQuad5 g x=collingPosConst5 S g*Γ ∧
    nativeSectionPair5 g q k s= -Γ*S.horizonTwistForm5 g x (embed4_5 0 s) := by
  intro q x Γ k s
  let z:=mkVec3 y 0 0
  let γ:=S.sectionChartMetric3 g z
  let p:=horizonTwist3 S g z 1
  let t:=horizonTwist3 S g z 2
  let u:=horizonTwistUpper3 S g z 1
  let v:=horizonTwistUpper3 S g z 2
  have hz : z∈beltDomain3 := hy
  have hk : k=stationaryTorusGen4 (-Γ*u) (-Γ*v) q := by
    unfold k calibratedDrift4
    rw [←collingCalibratedTorusTwist5_const D 0 y hy,←collingCalibratedTorusTwist5_const D 1 y hy]
    congr 1
    · change -(Γ*u)=-Γ*u; ring
    · change -(Γ*v)=-Γ*v; ring
  have hsym := (sectionChartMetric3_symm_and_block_orth D hz).1
  have h21 : γ 2 1=γ 1 2 := congr_fun (congr_fun hsym 1) 2
  obtain ⟨_,_,_,hden,_,hi⟩ := sectionChartMetric3_block_pos_and_inv D hz
  change γ⁻¹=blockInv02Mat3 γ at hi
  have hUV : u*γ 1 1+v*γ 2 1=p ∧ u*γ 1 2+v*γ 2 2=t := by
    unfold u v horizonTwistUpper3
    change (∑ j : Fin 3,γ⁻¹ 1 j*horizonTwist3 S g z j)*γ 1 1+
      (∑ j : Fin 3,γ⁻¹ 2 j*horizonTwist3 S g z j)*γ 2 1=p ∧ _
    rw [hi]
    simp only [Fin.sum_univ_three,blockInv02Mat3,Fin.isValue,Fin.reduceEq,true_and,false_and,ite_true,ite_false,zero_mul,zero_add]
    rw [h21]
    let den:=γ 1 1*γ 2 2-γ 1 2*γ 1 2
    have hd : den≠0 := by simpa [den,pow_two] using hden.ne'
    change (γ 2 2/den*p+(-γ 1 2)/den*t)*γ 1 1+
      ((-γ 1 2)/den*p+γ 1 1/den*t)*γ 1 2=p ∧
      (γ 2 2/den*p+(-γ 1 2)/den*t)*γ 1 2+
      ((-γ 1 2)/den*p+γ 1 1/den*t)*γ 2 2=t
    constructor <;> field_simp [hd] <;> dsimp [den] <;> ring
  have hs (a b : ℝ) : nativeSectionPair5 g q k (stationaryTorusGen4 a b q)= -Γ*(a*p+b*t) := by
    rw [hk,nativeSectionPair_torus_belt5 hy]
    change (-Γ*u)*a*γ 1 1+(-Γ*u)*b*γ 1 2+(-Γ*v)*a*γ 2 1+(-Γ*v)*b*γ 2 2=_
    linear_combination -Γ*a*hUV.1-Γ*b*hUV.2
  have hkk : nativeSectionPair5 g q k k=Γ^2*(p*u+t*v) := by
    conv_lhs => arg 4; rw [hk]
    rw [hs]
    ring
  have hF := horizonLapseQuad_belt D.toFiveDimJetHorizonCollarData hy
  have hC := collingInvariant5_const D y hy
  have hCF : collingPosConst5 S g=Γ*(p*u+t*v-S.horizonLapseQuad5 g x) := by
    unfold collingPosConst5
    rw [←hC]
    unfold collingInvariant5
    dsimp only
    rw [hF]
    simp only [Fin.sum_univ_three]
    change -(Γ/2*(divVec3 (S.sectionChartMetric3 g) (horizonTwistUpper3 S g) z+
      horizonTwist3 S g z 0*horizonTwistUpper3 S g z 0-(p*u+t*v)))=
      Γ*(p*u+t*v-1/2*(divVec3 (S.sectionChartMetric3 g) (horizonTwistUpper3 S g) z+
        (horizonTwist3 S g z 0*horizonTwistUpper3 S g z 0+p*u+t*v)))
    ring
  constructor
  · rw [hkk,hCF]; ring
  · have hT := horizonTwist_torus_belt D.toFiveDimJetHorizonCollarData hy
    rw [torusLinGen5_eq_embed,proj4_embed4_5] at hT
    change S.horizonTwistForm5 g x (embed4_5 0 s)=Ω₁*p+Ω₂*t at hT
    rw [show s=stationaryTorusGen4 Ω₁ Ω₂ q from rfl,hs,←hT]

lemma stationaryTorusGen4_smooth5 (a b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (stationaryTorusGen4 a b) := by
  have he : stationaryTorusGen4 a b=fun q=>a • orbitGenerator4 0 q+b • orbitGenerator4 1 q := by
    funext q
    rw [orbitGenerator4_coord,orbitGenerator4_coord]
    ext i; fin_cases i <;> simp [stationaryTorusGen4,mkVec4]
  rw [he]
  exact ((orbitGenerator4_smooth 0).const_smul a).add ((orbitGenerator4_smooth 1).const_smul b)

lemma nativeSectionPair_smooth5 {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {u v : Vec4→Vec4}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q=>nativeSectionPair5 g q (u q) (v q)) S.U_shell := by
  simp_rw [nativeSectionPair5,spatialG4_pair_eq]
  exact ContDiffOn.sum fun i _=>ContDiffOn.sum fun j _=>
    ((spatialG4_smooth hg i j).mul ((proj4CLM i).contDiff.comp hu).contDiffOn).mul
      ((proj4CLM j).contDiff.comp hv).contDiffOn

lemma calibratedDrift_smooth5 (S : CompactT2HorizonShell3) (g : Sym2Field5) :
    ContDiff ℝ (⊤ : ℕ∞) (calibratedDrift4 S g) :=
  stationaryTorusGen4_smooth5 _ _

lemma horizonLapseQuad_section_smooth5 {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q=>S.horizonLapseQuad5 g (embed4_5 0 q)) S.U_shell := by
  unfold CompactT2HorizonShell3.horizonLapseQuad5
  exact contDiffOn_const.mul ((contDiffOn_radialDeriv5 S
    (contDiffOn_radialDeriv5 S (hg.smooth 0 0))).comp
      embedSection_smooth.contDiffOn (embedSection_maps S))

/-- The two native identities extend through both singular axial orbits
by smooth ambient continuation. They use the original metric, rather
than extending an inverse torus Gram matrix through an axis. -/
theorem calibratedDrift_section5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) :
    let x:=embed4_5 0 q
    let Γ:=collingFactor4 S g q
    let k:=calibratedDrift4 S g q
    let s:=stationaryTorusGen4 Ω₁ Ω₂ q
    nativeSectionPair5 g q k k-Γ^2*S.horizonLapseQuad5 g x=collingPosConst5 S g*Γ ∧
    nativeSectionPair5 g q k s= -Γ*S.horizonTwistForm5 g x (embed4_5 0 s) := by
  have hΓ := contDiffOn_collingFactor4 D
  have hks := calibratedDrift_smooth5 S g
  have hss := stationaryTorusGen4_smooth5 Ω₁ Ω₂
  have htw := ambientTwist_smooth D.vacuum
       (V:=fun q=>embed4_5 0 (stationaryTorusGen4 Ω₁ Ω₂ q))
       (fun i=>((proj5CLM i).contDiff.comp (embedSection_smooth.comp hss)).contDiffOn)
  have hb (w : Vec3) (hw : w∈beltDomain3) :
      let q:=sectionChartPoint S w
      let x:=embed4_5 0 q
      let Γ:=collingFactor4 S g q
      let k:=calibratedDrift4 S g q
      let s:=stationaryTorusGen4 Ω₁ Ω₂ q
      nativeSectionPair5 g q k k-Γ^2*S.horizonLapseQuad5 g x=collingPosConst5 S g*Γ ∧
      nativeSectionPair5 g q k s= -Γ*S.horizonTwistForm5 g x (embed4_5 0 s) := by
    intro q x Γ k s
    let y:=w 0
    let q₀:=S.chart y 0 0
    have hy : y∈Ioo (-1:ℝ) 1 := hw
    have hyc : y∈Icc (-1:ℝ) 1 := ⟨hy.1.le,hy.2.le⟩
    have hq₀ := S.chart_mem_section y hyc 0 0
    have hqR : q=rotT2_4 (w 1) (w 2) q₀ := by
      unfold q q₀ sectionChartPoint y
      simpa only [zero_add] using (S.chart_equivariant (w 0) 0 0 (w 1) (w 2)).symm
    have hΓq : Γ=collingBeltFactor5 S g y := by
      unfold Γ collingFactor4 q sectionChartPoint
      rw [S.chart_y_fn _ hyc]
    have hb₀ := calibratedDrift_belt5 D hy
    have hkk : nativeSectionPair5 g q k k=
        nativeSectionPair5 g q₀ (calibratedDrift4 S g q₀) (calibratedDrift4 S g q₀) := by
      unfold k calibratedDrift4; rw [hqR]
      exact nativeSectionPair_torus_rot5 D.toFiveDimJetHorizonCollarData hq₀ _ _ _ _ _ _
    have hks' : nativeSectionPair5 g q k s=
        nativeSectionPair5 g q₀ (calibratedDrift4 S g q₀) (stationaryTorusGen4 Ω₁ Ω₂ q₀) := by
      unfold k s calibratedDrift4; rw [hqR]
      exact nativeSectionPair_torus_rot5 D.toFiveDimJetHorizonCollarData hq₀ _ _ _ _ _ _
    have hF : S.horizonLapseQuad5 g x=S.horizonLapseQuad5 g (embed4_5 0 q₀) :=
      horizonLapseQuad_belt_eq_y5 D hy (w 1) (w 2)
    have ht : S.horizonTwistForm5 g x (embed4_5 0 s)=
        S.horizonTwistForm5 g (embed4_5 0 q₀) (embed4_5 0 (stationaryTorusGen4 Ω₁ Ω₂ q₀)) := by
      unfold x s; rw [hqR,stationaryTorusGen4_rot5]
      exact D.horizon_twist_torus_invariant q₀ hq₀ _ _ _
        (stationaryTorusGen4_tangent5 S hq₀ _ _)
    rw [hkk,hks',hΓq,hF,ht]
    exact hb₀
  constructor
  · exact eqOn_section_of_belt
      (((nativeSectionPair_smooth5 D.vacuum hks hks).sub ((hΓ.pow 2).mul
        (horizonLapseQuad_section_smooth5 D.vacuum))).continuousOn)
      (contDiffOn_const.mul hΓ).continuousOn (fun w hw=>(hb w hw).1) q hq
  · exact eqOn_section_of_belt (nativeSectionPair_smooth5 D.vacuum hks hss).continuousOn
      (hΓ.neg.mul htw).continuousOn (fun w hw=>(hb w hw).2) q hq

/-- The genuine normalized drift's perpendicular ratio is uniformly
strictly below one on the whole compact section, including axes. -/
theorem calibratedDrift_uniform_subcritical5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (hΩ : Ω₁≠0)
    (hIrr : Irrational (Ω₂/Ω₁)) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂) :
    ∃ d : ℝ,d<1 ∧ ∀ q∈S.crossSectionSet3,
      let k:=calibratedDrift4 S g q
      let s:=stationaryTorusGen4 Ω₁ Ω₂ q
      (nativeSectionPair5 g q k k-(nativeSectionPair5 g q k s)^2/
        nativeSectionPair5 g q s s)/(collingPosConst5 S g*collingFactor4 S g q)≤d := by
  let K := calibratedDrift4 S g
  let T := stationaryTorusGen4 Ω₁ Ω₂
  let F : Vec4→ℝ := fun q=>(nativeSectionPair5 g q (K q) (K q)-
      (nativeSectionPair5 g q (K q) (T q))^2/nativeSectionPair5 g q (T q) (T q))/
        (collingPosConst5 S g*collingFactor4 S g q)
  have hC := collingPosConst5_pos_of_subcritical D hΩ hsub
  have hT (q : Vec4) (hq : q∈S.crossSectionSet3) :
      0<nativeSectionPair5 g q (T q) (T q) :=
    nativeStationaryTorus_spacelike5 D.toFiveDimJetHorizonCollarData hΩ hIrr hq
  have hKsm := calibratedDrift_smooth5 S g
  have hTsm := stationaryTorusGen4_smooth5 Ω₁ Ω₂
  have hF : ContinuousOn F S.crossSectionSet3 := by
    exact (((nativeSectionPair_smooth5 D.vacuum hKsm hKsm).continuousOn.mono (fun _ h=>h.1)).sub
      ((((nativeSectionPair_smooth5 D.vacuum hKsm hTsm).continuousOn.mono (fun _ h=>h.1)).pow 2).div
        ((nativeSectionPair_smooth5 D.vacuum hTsm hTsm).continuousOn.mono (fun _ h=>h.1))
        fun q hq=>(hT q hq).ne')).div
      ((continuousOn_const.mul (contDiffOn_collingFactor4 D).continuousOn).mono (fun _ h=>h.1))
      (fun q _=>(mul_pos hC (collingFactor4_pos S g q)).ne')
  have hlt (q : Vec4) (hq : q∈S.crossSectionSet3) : F q<1 := by
    obtain ⟨h₁,h₂⟩ := calibratedDrift_section5 D hq
    have hs := hsub q hq
    let G:=nativeSectionPair5 g q (T q) (T q)
    let Γ:=collingFactor4 S g q
    let β:=S.horizonTwistForm5 g (embed4_5 0 q) (embed4_5 0 (T q))
    change S.horizonLapseQuad5 g (embed4_5 0 q)*G<β^2 at hs
    have hG : 0<G := hT q hq
    have hΓ : 0<Γ := collingFactor4_pos S g q
    change (nativeSectionPair5 g q (K q) (K q)-(nativeSectionPair5 g q (K q) (T q))^2/G)/
      (collingPosConst5 S g*Γ)<1
    apply (div_lt_iff₀ (mul_pos hC hΓ)).mpr
    change nativeSectionPair5 g q (K q) (K q)-Γ^2*S.horizonLapseQuad5 g (embed4_5 0 q)=_ at h₁
    change nativeSectionPair5 g q (K q) (T q)= -Γ*β at h₂
    rw [h₂]
    have he : S.horizonLapseQuad5 g (embed4_5 0 q)<β^2/G := (lt_div_iff₀ hG).mpr hs
    have hm := mul_lt_mul_of_pos_left he (sq_pos_of_pos hΓ)
    rw [show (-Γ*β)^2/G=Γ^2*(β^2/G) by ring]
    linarith
  have hn : S.crossSectionSet3.Nonempty :=
    ⟨S.chart 0 0 0,S.chart_mem_section 0 (by norm_num) 0 0⟩
  obtain ⟨q,hq,hmax⟩ := (compact_crossSection S).exists_isMaxOn hn hF
  exact ⟨F q,hlt q hq,fun p hp=>hmax hp⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
