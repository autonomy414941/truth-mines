/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceCarlemanWeight5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeHorizonPrincipalMatrix5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeNormalizedPrincipal_symm5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ) {x : Vec5} (hx : x∈S.collarDomain5) :
    (nativeNormalizedPrincipal5 S g A B x).IsSymm := by
  unfold nativeNormalizedPrincipal5
  have h: ((nativeBoostMetricExtension5 S g A B x)⁻¹).IsSymm :=
    (nativeBoostMetricExtension_symm5 D A B hx).inv
  ext i j
  simp only [Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul]
  rw [show ((nativeBoostMetricExtension5 S g A B x)⁻¹) j i=
      ((nativeBoostMetricExtension5 S g A B x)⁻¹) i j from congrFun (congrFun h i) j]

lemma nativeReferencePrincipal_symm5 {S : CompactT2HorizonShell3} {H : Sym2Field5} {x : Vec5}
    (h : (H x).IsSymm) : (nativeReferencePrincipal5 S H x).IsSymm := by
  unfold nativeReferencePrincipal5
  rw [Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,h,Matrix.mul_assoc]

lemma nativeSectionCovectorDual_normal5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {q : Vec4} (hq : q∈S.U_shell) :
    nativeSectionCovectorDual5 S g q (S.gradR4 q)=0 := by
  unfold nativeSectionCovectorDual5
  rw [←tangentProj4CLM_apply,tangentProj4CLM_normal S hq]
  change (WithLp.equiv 2 (Fin 4→ℝ)).symm ((S.sectionGramMat4 g (embed4_5 0 q))⁻¹ *ᵥ 0)=0
  rw [Matrix.mulVec_zero]
  rfl

lemma nativeSectionCovectorDual_zero5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) :
    nativeSectionCovectorDual5 S g q 0=0 := by
  unfold nativeSectionCovectorDual5
  rw [←tangentProj4CLM_apply,map_zero]
  change (WithLp.equiv 2 (Fin 4→ℝ)).symm ((S.sectionGramMat4 g (embed4_5 0 q))⁻¹ *ᵥ 0)=0
  rw [Matrix.mulVec_zero]
  rfl

lemma nativeHorizonRaise_normalized_radial5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) :
    (collingFactor4 S g q/collingPosConst5 S g) • nativeHorizonRaise5 S g q 0 1 0=
      embed4_5 (collingPosConst5 S g)⁻¹ (S.gradR4 q-(collingPosConst5 S g)⁻¹ • calibratedDrift4 S g q) := by
  let Γ:=collingFactor4 S g q
  let C:=collingPosConst5 S g
  let k:=calibratedDrift4 S g q
  have hC : C≠0:=(collingPosConst5_pos_of_subcritical D hΩ hsub).ne'
  have hΓ : Γ≠0:=(collingFactor4_pos S g q).ne'
  have hcal := (calibratedDrift_section5 D hq).1
  change nativeSectionPair5 g q k k-Γ^2*S.horizonLapseQuad5 g (embed4_5 0 q)=C*Γ at hcal
  unfold nativeHorizonRaise5
  change (Γ/C) • embed4_5 (1/Γ)
    (0-(1/Γ) • k+((0-Γ^2*S.horizonLapseQuad5 g (embed4_5 0 q)*(1/Γ)-
      nativeSectionPair5 g q k (0-(1/Γ) • k))/Γ) • S.gradR4 q)=_
  rw [zero_sub,zero_sub]
  have he : (-(Γ^2*S.horizonLapseQuad5 g (embed4_5 0 q)*(1/Γ))-
      nativeSectionPair5 g q k (-((1/Γ) • k)))/Γ=C/Γ := by
    rw [←neg_one_smul ℝ ((1/Γ) • k),nativeSectionPair_smul_right5 D.vacuum hq.1,
      nativeSectionPair_smul_right5 D.vacuum hq.1]
    field_simp [hΓ]
    linarith
  rw [he]
  have hs (a : ℝ) (v : Vec4) (i : Fin 4) : embed4_5 a v i.succ=v i := by fin_cases i <;> rfl
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · change (Γ/C)*(1/Γ)=C⁻¹
    field_simp [hC,hΓ]
  · rw [PiLp.smul_apply,hs,hs]
    simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.neg_apply,PiLp.smul_apply,smul_eq_mul]
    change (Γ/C)*(-((1/Γ)*k j)+(C/Γ)*(S.gradR4 q) j)=(S.gradR4 q) j-C⁻¹*k j
    field_simp [hC,hΓ]
    ring

/-- The native multiplier's horizon coefficient vector is the exact
radial direction plus the two actual torus drift contributions.
This is an equality of all five matrix entries, including the axes. -/
theorem nativeHorizonMultiplier_column5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {q : Vec4} (hq : q∈S.crossSectionSet3) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B) (embed4_5 0 q)
    H *ᵥ (fun i=>embed4_5 0 (S.gradR4 q) i)=
      fun i=>embed4_5 (collingPosConst5 S g)⁻¹ (S.gradR4 q-(collingPosConst5 S g)⁻¹ • calibratedDrift4 S g q) i := by
  intro H
  have hH : embed4_5 0 q∈S.horizonSet5 := by
    change proj4 (embed4_5 0 q)∈S.U_shell∧S.r_fn (proj4 (embed4_5 0 q))=0
    rw [proj4_embed4_5]; exact hq
  unfold H
  rw [nativeReferencePrincipal_horizon5 S _ hH]
  unfold nativeNormalizedPrincipal5
  rw [Matrix.smul_mulVec,nativeHorizonPrincipal_raise5 D hAs hBs hA hB hq]
  simp only [embed4_5_zero,proj4_embed4_5,S.inner_gradR4_self hq.1,nativeSectionCovectorDual_normal5 S g hq.1]
  have hΓ : collingFactor5 S g (embed4_5 0 q)=collingFactor4 S g q := by unfold collingFactor5; rw [proj4_embed4_5]
  rw [hΓ]
  exact funext fun i=>congrArg (fun z : Vec5=>z i) (nativeHorizonRaise_normalized_radial5 D hΩ hsub hq)

lemma nativeHorizonRaise_normalized_time5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {q : Vec4} :
    (collingFactor4 S g q/collingPosConst5 S g) • nativeHorizonRaise5 S g q 1 0 0=
      embed4_5 0 ((collingPosConst5 S g)⁻¹ • S.gradR4 q) := by
  let Γ:=collingFactor4 S g q
  let C:=collingPosConst5 S g
  have hC : C≠0:=(collingPosConst5_pos_of_subcritical D hΩ hsub).ne'
  have hΓ : Γ≠0:=(collingFactor4_pos S g q).ne'
  have hzero : nativeSectionPair5 g q (calibratedDrift4 S g q) 0=0 := by
    have h : embed4_5 0 (0:Vec4)=0 := by ext j; fin_cases j <;> rfl
    unfold nativeSectionPair5
    rw [h]
    simp [bilinForm5]
  unfold nativeHorizonRaise5
  change (Γ/C) • embed4_5 (0/Γ)
    (0-(0/Γ) • calibratedDrift4 S g q+
      ((1-Γ^2*S.horizonLapseQuad5 g (embed4_5 0 q)*(0/Γ)-
        nativeSectionPair5 g q (calibratedDrift4 S g q) (0-(0/Γ) • calibratedDrift4 S g q))/Γ) • S.gradR4 q)=_
  rw [zero_div,zero_smul,sub_zero,mul_zero,sub_zero,hzero,sub_zero,zero_add]
  have hs (a : ℝ) (v : Vec4) (i : Fin 4) : embed4_5 a v i.succ=v i := by fin_cases i <;> rfl
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · change (Γ/C)*0=0
    ring
  · rw [PiLp.smul_apply,hs,hs]
    change (Γ/C)*((1/Γ)*(S.gradR4 q) j)=C⁻¹*(S.gradR4 q) j
    field_simp [hC,hΓ]

theorem nativeHorizonMultiplier_time_column5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {q : Vec4} (hq : q∈S.crossSectionSet3) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B) (embed4_5 0 q)
    ∀ i,H i 0=embed4_5 0 ((collingPosConst5 S g)⁻¹ • S.gradR4 q) i := by
  intro H i
  have hH : embed4_5 0 q∈S.horizonSet5 := by
    change proj4 (embed4_5 0 q)∈S.U_shell∧S.r_fn (proj4 (embed4_5 0 q))=0
    rw [proj4_embed4_5]; exact hq
  have he : H *ᵥ (fun j=>basisVec5 0 j)=fun j=>H j 0 := by
    funext j
    unfold Matrix.mulVec dotProduct
    rw [Fin.sum_univ_succ]
    simp [basisVec5,EuclideanSpace.single]
  have hr : H *ᵥ (fun j=>basisVec5 0 j)=
      fun j=>embed4_5 0 ((collingPosConst5 S g)⁻¹ • S.gradR4 q) j := by
    unfold H
    rw [nativeReferencePrincipal_horizon5 S _ hH]
    unfold nativeNormalizedPrincipal5
    rw [Matrix.smul_mulVec,nativeHorizonPrincipal_raise5 D hAs hBs hA hB hq]
    have hp : proj4 (basisVec5 0)=0 := by ext j; fin_cases j <;> simp [proj4,mkVec4,basisVec5,EuclideanSpace.single]
    have h0 : basisVec5 0 0=1 := by simp [basisVec5,EuclideanSpace.single]
    rw [hp,h0,inner_zero_right,nativeSectionCovectorDual_zero5]
    have hΓ : collingFactor5 S g (embed4_5 0 q)=collingFactor4 S g q := by unfold collingFactor5; rw [proj4_embed4_5]
    rw [hΓ]
    exact funext fun j=>congrArg (fun z : Vec5=>z j) (nativeHorizonRaise_normalized_time5 D hΩ hsub)
  exact congrFun (he.symm.trans hr) i

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
