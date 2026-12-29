/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeCalibratedCovector5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeDilationReference5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeHorizonPair5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) (u v : Vec5) : ℝ :=
  let Γ:=collingFactor4 S g q
  let k:=calibratedDrift4 S g q
  let A:=Γ^2*S.horizonLapseQuad5 g (embed4_5 0 q)
  let U:=S.tangentProj4 q (proj4 u)
  let V:=S.tangentProj4 q (proj4 v)
  u 0*v 0*A+
    u 0*(Γ*⟪S.gradR4 q,proj4 v⟫_ℝ+nativeSectionPair5 g q k V)+
    v 0*(Γ*⟪S.gradR4 q,proj4 u⟫_ℝ+nativeSectionPair5 g q k U)+
    nativeSectionPair5 g q U V

lemma boostMixedCoeff_horizon5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {B : Fin 4→Vec5→ℝ} {q : Vec4} (hq : q∈S.crossSectionSet3)
    (hB : ∀ i,B i (embed4_5 0 q)=
      -collingFactor5 S g (embed4_5 0 q)*S.horizonTwistForm5 g (embed4_5 0 q)
        (boostTangentVec5 S i (embed4_5 0 q))) (w : Vec5) :
    boostMixedCoeff5 B (embed4_5 0 q) w= -collingFactor4 S g q*
      S.horizonTwistForm5 g (embed4_5 0 q) (embed4_5 0 (S.tangentProj4 q (proj4 w))) := by
  let x:=embed4_5 0 q
  have hx : x∈S.collarDomain5 := embedSection_maps S hq.1
  have he : collingFactor5 S g x=collingFactor4 S g q := by unfold collingFactor5 x; rw [proj4_embed4_5]
  have hsum : S.tangentProj4 q (proj4 w)=∑ i : Fin 4,proj4 w i • S.tangentProj4 q (basisVec4 i) := by
    simp_rw [←tangentProj4CLM_apply]
    conv_lhs=>rw [vec4_eq_sum_basis (proj4 w)]
    simp [map_sum,map_smul]
  unfold boostMixedCoeff5
  simp_rw [hB,show collingFactor5 S g (embed4_5 0 q)=collingFactor4 S g q from he]
  have hb (i : Fin 4) : boostTangentVec5 S i (embed4_5 0 q)=embed4_5 0 (S.tangentProj4 q (basisVec4 i)) := by
    unfold boostTangentVec5; rw [proj4_embed4_5]
  simp_rw [hb,←nativeTwistCLM_apply5 D.vacuum hq.1]
  rw [hsum,map_sum]
  simp_rw [map_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>by ring

/-- The horizon limit is the exact calibrated near-horizon principal
metric, expressed on the global normal/tangent split, with the
actual Colling drift as the mixed tangent one-form. -/
theorem boostMetricExtension_horizon_pair5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ (⊤ : ℕ∞) A S.collarDomain5)
    (hBs : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {q : Vec4} (hq : q∈S.crossSectionSet3) (u v : Vec5) :
    boostMetricExtensionPair5 S g A B (embed4_5 0 q) u v=nativeHorizonPair5 S g q u v := by
  let x:=embed4_5 0 q
  have hx : x∈S.horizonSet5 := by
    unfold x CompactT2HorizonShell3.horizonSet5
    change proj4 (embed4_5 0 q)∈S.U_shell ∧ S.r_fn (proj4 (embed4_5 0 q))=0
    rw [proj4_embed4_5]
    exact hq
  obtain ⟨hA',hB'⟩ := boost_horizon_coefficients5 D hAs hBs hA hB hx
  have he : collingFactor5 S g x=collingFactor4 S g q := by unfold collingFactor5 x; rw [proj4_embed4_5]
  have hmix (w : Vec5) : boostMixedCoeff5 B x w+boostNormalCoeff5 S g x w=
      collingFactor4 S g q*⟪S.gradR4 q,proj4 w⟫_ℝ+
        nativeSectionPair5 g q (calibratedDrift4 S g q) (S.tangentProj4 q (proj4 w)) := by
    rw [boostMixedCoeff_horizon5 D hq hB' w]
    unfold boostNormalCoeff5 boostTangent4
    rw [he]
    unfold x
    rw [proj4_embed4_5]
    rw [calibratedDrift_metric_dual5 D hq (S.inner_gradR4_tangentProj4 hq.1 (proj4 w))]
    ring
  unfold boostMetricExtensionPair5 nativeHorizonPair5
  dsimp only
  rw [show A (embed4_5 0 q)=(collingFactor5 S g x)^2*S.horizonLapseQuad5 g x from hA',he,show boostMixedCoeff5 B (embed4_5 0 q) v+boostNormalCoeff5 S g (embed4_5 0 q) v=_ from hmix v,show boostMixedCoeff5 B (embed4_5 0 q) u+boostNormalCoeff5 S g (embed4_5 0 q) u=_ from hmix u]
  unfold nativeSectionPair5 boostTangent4 x
  rw [proj4_embed4_5]

def nativeHorizonCovector5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (q : Vec4) (a b : ℝ) (η : Vec4) (u : Vec5) : ℝ :=
  a*u 0+b*⟪S.gradR4 q,proj4 u⟫_ℝ+nativeSectionPair5 g q η (S.tangentProj4 q (proj4 u))

/-- Exact solution of the inverse principal pairing. The tangent
covector is identified by the positive native section metric and a
genuine tangent vector η. -/
def nativeHorizonRaise5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (q : Vec4) (a b : ℝ) (η : Vec4) : Vec5 :=
  let Γ:=collingFactor4 S g q
  let k:=calibratedDrift4 S g q
  let A:=Γ^2*S.horizonLapseQuad5 g (embed4_5 0 q)
  let c:=b/Γ
  let V:=η-c • k
  let d:=(a-A*c-nativeSectionPair5 g q k V)/Γ
  embed4_5 c (V+d • S.gradR4 q)

lemma nativeSectionPair_add_left5 (g : Sym2Field5) (q u v w : Vec4) :
    nativeSectionPair5 g q (u+v) w=nativeSectionPair5 g q u w+nativeSectionPair5 g q v w := by
  unfold nativeSectionPair5
  simp_rw [←embed04CLM_apply]
  rw [map_add,bilinForm5_add_left]

lemma nativeSectionPair_smul_left5 (g : Sym2Field5) (q u v : Vec4) (c : ℝ) :
    nativeSectionPair5 g q (c • u) v=c*nativeSectionPair5 g q u v := by
  unfold nativeSectionPair5
  simp_rw [←embed04CLM_apply]
  rw [map_smul,bilinForm5_smul_left]

lemma nativeSectionPair_sub_left5 (g : Sym2Field5) (q u v w : Vec4) :
    nativeSectionPair5 g q (u-v) w=nativeSectionPair5 g q u w-nativeSectionPair5 g q v w := by
  rw [sub_eq_add_neg,←neg_one_smul ℝ v,nativeSectionPair_add_left5,nativeSectionPair_smul_left5]
  ring

lemma nativeSectionPair_symm5 {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    {q : Vec4} (hq : q∈S.U_shell) (u v : Vec4) :
    nativeSectionPair5 g q u v=nativeSectionPair5 g q v u :=
  bilinForm5_symm (hg.lorentzian _ (embedSection_maps S hq)).isSymm _ _

lemma nativeSectionPair_sub_right5 {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    {q : Vec4} (hq : q∈S.U_shell) (u v w : Vec4) :
    nativeSectionPair5 g q u (v-w)=nativeSectionPair5 g q u v-nativeSectionPair5 g q u w := by
  rw [nativeSectionPair_symm5 hg hq u (v-w),nativeSectionPair_sub_left5,
    nativeSectionPair_symm5 hg hq v u,nativeSectionPair_symm5 hg hq w u]

lemma nativeSectionPair_smul_right5 {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    {q : Vec4} (hq : q∈S.U_shell) (u v : Vec4) (c : ℝ) :
    nativeSectionPair5 g q u (c • v)=c*nativeSectionPair5 g q u v := by
  rw [nativeSectionPair_symm5 hg hq u (c • v),nativeSectionPair_smul_left5,nativeSectionPair_symm5 hg hq v u]

lemma nativeHorizonRaise_tangent_normal5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {q : Vec4} (hq : q∈S.crossSectionSet3) (a b : ℝ) {η : Vec4}
    (hη : ⟪S.gradR4 q,η⟫_ℝ=0) :
    let Γ:=collingFactor4 S g q
    let k:=calibratedDrift4 S g q
    let A:=Γ^2*S.horizonLapseQuad5 g (embed4_5 0 q)
    let c:=b/Γ
    let V:=η-c • k
    let d:=(a-A*c-nativeSectionPair5 g q k V)/Γ
    let Y:=nativeHorizonRaise5 S g q a b η
    Y 0=c ∧ S.tangentProj4 q (proj4 Y)=V ∧ ⟪S.gradR4 q,proj4 Y⟫_ℝ=d := by
  intro Γ k A c V d Y
  have hk : ⟪S.gradR4 q,k⟫_ℝ=0 :=
    stationaryTorusGen4_tangent5 S hq _ _
  have hV : ⟪S.gradR4 q,V⟫_ℝ=0 := by unfold V; rw [inner_sub_right,real_inner_smul_right,hη,hk,mul_zero,sub_zero]
  change embed4_5 c (V+d • S.gradR4 q) 0=c ∧
    S.tangentProj4 q (proj4 (embed4_5 c (V+d • S.gradR4 q)))=V ∧
      ⟪S.gradR4 q,proj4 (embed4_5 c (V+d • S.gradR4 q))⟫_ℝ=d
  rw [embed4_5_zero,proj4_embed4_5]
  constructor
  · rfl
  constructor
  · have hp : S.tangentProj4 q V=V := by simp [CompactT2HorizonShell3.tangentProj4,hV]
    exact (congrArg (fun z=>S.tangentProj4 q (z+d • S.gradR4 q)) hp.symm).trans (tangentProj4_add_normal S hq.1 V d |>.trans hp)
  · rw [inner_add_right,real_inner_smul_right,hV,S.inner_gradR4_self hq.1,mul_one,zero_add]

theorem nativeHorizonRaise_pair5
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {q : Vec4} (hq : q∈S.crossSectionSet3) (a b : ℝ) {η : Vec4}
    (hη : ⟪S.gradR4 q,η⟫_ℝ=0) (u : Vec5) :
    nativeHorizonPair5 S g q (nativeHorizonRaise5 S g q a b η) u=
      nativeHorizonCovector5 S g q a b η u := by
  obtain ⟨h₀,hT,hN⟩ := nativeHorizonRaise_tangent_normal5 S g hq a b hη
  unfold nativeHorizonPair5 nativeHorizonCovector5
  rw [h₀,hT,hN]
  dsimp only
  rw [nativeSectionPair_sub_left5,nativeSectionPair_smul_left5]
  let Γ:=collingFactor4 S g q
  let k:=calibratedDrift4 S g q
  let U:=S.tangentProj4 q (proj4 u)
  let A:=Γ^2*S.horizonLapseQuad5 g (embed4_5 0 q)
  let c:=b/Γ
  let V:=η-c • k
  change c*u 0*A+c*(Γ*⟪S.gradR4 q,proj4 u⟫_ℝ+nativeSectionPair5 g q k U)+
      u 0*(Γ*((a-A*c-nativeSectionPair5 g q k V)/Γ)+nativeSectionPair5 g q k V)+
      (nativeSectionPair5 g q η U-c*nativeSectionPair5 g q k U)=_
  have hΓ : Γ≠0 := (collingFactor4_pos S g q).ne'
  dsimp [c]
  field_simp [hΓ]
  ring

/-- Exact normalized inverse quadratic form: after division by the
positive Colling constant, the leading reduced wave principal part
is D²−2D(M+K)+Γ/C·γ^{-1}. The normalization is derived from the
native vacuum lapse identity. -/
theorem nativeHorizonRaise_normalized_quadratic5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (hΩ : Ω₁≠0)
    (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) (a b : ℝ) {η : Vec4}
    (hη : ⟪S.gradR4 q,η⟫_ℝ=0) :
    let Γ:=collingFactor4 S g q
    let C:=collingPosConst5 S g
    let k:=calibratedDrift4 S g q
    Γ/C*nativeHorizonCovector5 S g q a b η (nativeHorizonRaise5 S g q a b η)=
      b^2+2*a*b/C-2*b*nativeSectionPair5 g q k η/C+
        Γ/C*nativeSectionPair5 g q η η := by
  intro Γ C k
  have hC : 0<C := collingPosConst5_pos_of_subcritical D hΩ hsub
  have hΓ : 0<Γ := collingFactor4_pos S g q
  obtain ⟨hK,_⟩ := calibratedDrift_section5 D hq
  change nativeSectionPair5 g q k k-Γ^2*S.horizonLapseQuad5 g (embed4_5 0 q)=C*Γ at hK
  obtain ⟨h₀,hT,hN⟩ := nativeHorizonRaise_tangent_normal5 S g hq a b hη
  unfold nativeHorizonCovector5
  rw [h₀,hT,hN]
  simp_rw [nativeSectionPair_sub_right5 D.vacuum hq.1,nativeSectionPair_smul_right5 D.vacuum hq.1]
  rw [nativeSectionPair_symm5 D.vacuum hq.1 η (calibratedDrift4 S g q)]
  change Γ/C*(a*(b/Γ)+b*((a-Γ^2*S.horizonLapseQuad5 g (embed4_5 0 q)*(b/Γ)-
      (nativeSectionPair5 g q k η-(b/Γ)*nativeSectionPair5 g q k k))/Γ)+
      (nativeSectionPair5 g q η η-(b/Γ)*nativeSectionPair5 g q k η))=_
  rw [show nativeSectionPair5 g q k k=Γ^2*S.horizonLapseQuad5 g (embed4_5 0 q)+C*Γ by linarith]
  field_simp [hΓ.ne',hC.ne']
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
