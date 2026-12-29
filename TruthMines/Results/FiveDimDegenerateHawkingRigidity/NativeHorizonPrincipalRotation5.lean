/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeHorizonMultiplier5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing IKFive

lemma nativeHorizonPair_rotation5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (a b : ℝ) {q : Vec4} (hq : q∈S.crossSectionSet3) (u v : Vec5) :
    nativeHorizonPair5 S g (rotT2_4 a b q) (rotT2_5 a b u) (rotT2_5 a b v)=
      nativeHorizonPair5 S g q u v := by
  let q':=rotT2_4 a b q
  let k:=calibratedDrift4 S g q
  let k':=calibratedDrift4 S g q'
  have hq' : q'∈S.crossSectionSet3 := ⟨S.rot_invariant_shell a b hq.1,(S.rot_invariant_r a b q hq.1).trans hq.2⟩
  have hΓ : collingFactor4 S g q'=collingFactor4 S g q:=collingFactor4_rotation5 S g a b hq.1
  have hk : k'=rotT2_4 a b k:=stationaryTorusGen4_rot5 _ _ _ _ _
  have hktan : ⟪S.gradR4 q,k⟫_ℝ=0:=stationaryTorusGen4_tangent5 S hq _ _
  have hpair (x y : Vec4) (hx : ⟪S.gradR4 q,x⟫_ℝ=0) (hy : ⟪S.gradR4 q,y⟫_ℝ=0) :
      nativeSectionPair5 g q' (rotT2_4 a b x) (rotT2_4 a b y)=nativeSectionPair5 g q x y :=
    D.section_metric_torus_invariant q hq a b x y hx hy
  have hA : collingFactor4 S g q'^2*S.horizonLapseQuad5 g (embed4_5 0 q')=
      collingFactor4 S g q^2*S.horizonLapseQuad5 g (embed4_5 0 q) := by
    have h₁: nativeSectionPair5 g q k k-collingFactor4 S g q^2*S.horizonLapseQuad5 g (embed4_5 0 q)=
        collingPosConst5 S g*collingFactor4 S g q:=(calibratedDrift_section5 D hq).1
    have h₂: nativeSectionPair5 g q' k' k'-collingFactor4 S g q'^2*S.horizonLapseQuad5 g (embed4_5 0 q')=
        collingPosConst5 S g*collingFactor4 S g q':=(calibratedDrift_section5 D hq').1
    rw [hk,hpair k k hktan hktan] at h₂
    rw [hΓ] at h₂ ⊢
    linarith only [h₁,h₂]
  unfold nativeHorizonPair5
  change (rotT2_5 a b u) 0*(rotT2_5 a b v) 0*(collingFactor4 S g q'^2*S.horizonLapseQuad5 g (embed4_5 0 q'))+
    (rotT2_5 a b u) 0*(collingFactor4 S g q'*⟪S.gradR4 q',proj4 (rotT2_5 a b v)⟫_ℝ+
      nativeSectionPair5 g q' k' (S.tangentProj4 q' (proj4 (rotT2_5 a b v))))+
    (rotT2_5 a b v) 0*(collingFactor4 S g q'*⟪S.gradR4 q',proj4 (rotT2_5 a b u)⟫_ℝ+
      nativeSectionPair5 g q' k' (S.tangentProj4 q' (proj4 (rotT2_5 a b u))))+
      nativeSectionPair5 g q' (S.tangentProj4 q' (proj4 (rotT2_5 a b u))) (S.tangentProj4 q' (proj4 (rotT2_5 a b v)))=_
  rw [hA,hΓ,hk]
  simp only [rotT2_5,proj4_embed4_5,embed4_5_zero,q',S.gradR4_rotT2_4 a b hq.1,rotT2_4_inner,
    nativeTangentProj_rotation5 S a b hq.1]
  rw [hpair k _ hktan (S.inner_gradR4_tangentProj4 hq.1 _),
    hpair k _ hktan (S.inner_gradR4_tangentProj4 hq.1 _),
    hpair _ _ (S.inner_gradR4_tangentProj4 hq.1 _) (S.inner_gradR4_tangentProj4 hq.1 _)]

lemma nativeRotationMatrix_eq5 (a b : ℝ) :
    nativeFrameMatrix5 (nativeRotationCLM5 a b)=rotT2Matrix5 a b := by
  rw [←nativeRotation_jacobian5 a b (0:Vec5)]
  have h:=jacobianMat5_rotT2_5_eq a b 1 0
  simpa [rotT2Matrix5] using h

lemma nativeRotationMatrix_action5 (a b : ℝ) (v : Vec5) :
    rotT2Matrix5 a b *ᵥ (fun i=>v i)=fun i=>rotT2_5 a b v i := by
  rw [←nativeRotationMatrix_eq5,nativeFrameMatrix_mulVec5]
  simp only [nativeRotationCLM_apply5]

/-- The actual normalized inverse principal matrix on the complete
horizon is equivariant under both angular circles, not just the
stationary irrational flow. -/
theorem nativeHorizonPrincipal_rotation5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {q : Vec4} (hq : q∈S.crossSectionSet3) (a b : ℝ) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    H (embed4_5 0 (rotT2_4 a b q))*rotT2Matrix5 a b=
      rotT2Matrix5 a b*H (embed4_5 0 q) := by
  intro H
  let q':=rotT2_4 a b q
  let x:=embed4_5 0 q
  let y:=embed4_5 0 q'
  let R:=rotT2Matrix5 a b
  let M:=nativeBoostMetricExtension5 S g A B
  have hq' : q'∈S.crossSectionSet3 := ⟨S.rot_invariant_shell a b hq.1,(S.rot_invariant_r a b q hq.1).trans hq.2⟩
  have hx : x∈S.horizonSet5 := by change proj4 (embed4_5 0 q)∈S.U_shell∧S.r_fn (proj4 (embed4_5 0 q))=0; rw [proj4_embed4_5]; exact hq
  have hy : y∈S.horizonSet5 := by change proj4 (embed4_5 0 q')∈S.U_shell∧S.r_fn (proj4 (embed4_5 0 q'))=0; rw [proj4_embed4_5]; exact hq'
  have horth : R.transpose*R=1 := by
    unfold R
    rw [rotT2Matrix5_transpose_neg5,←rotT2Matrix5_add,neg_add_cancel,neg_add_cancel,rotT2Matrix5_zero]
  have hMrot : R.transpose*M y*R=M x := by
    ext i j
    have h:=nativeHorizonPair_rotation5 D a b hq (basisVec5 i) (basisVec5 j)
    rw [←boostMetricExtension_horizon_pair5 D hAs hBs hA hB hq',
      ←boostMetricExtension_horizon_pair5 D hAs hBs hA hB hq,
      ←nativeBoostMetricExtensionPair_matrix5 D hAs hBs hA hB hy.1,
      ←nativeBoostMetricExtensionPair_matrix5 D hAs hBs hA hB hx.1] at h
    simp only [bilinForm5_dotProduct,←nativeRotationMatrix_action5] at h
    have hh : (fun k=>basisVec5 i k) ⬝ᵥ ((R.transpose*M y*R) *ᵥ (fun l=>basisVec5 j l))=
      (fun k=>basisVec5 i k) ⬝ᵥ (M x *ᵥ (fun l=>basisVec5 j l)) := by
      rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
      exact h
    simpa [dotProduct,Matrix.mulVec,basisVec5,EuclideanSpace.single,Pi.single_apply] using hh
  have hdet : (M y).det≠0 := by
    unfold M
    rw [nativeBoostMetricExtension_det5 D hAs hBs hA hB hy.1]
    exact mul_ne_zero (pow_ne_zero _ (collingFactor5_pos S g _).ne') (D.vacuum.lorentzian _ hy.1).det_neg.ne
  have he:=nativeFrameInverse_congruence5 (M y) R hdet (rotT2Matrix5_det_ne5 a b)
  rw [hMrot] at he
  have hInv : (M y)⁻¹*R=R*(M x)⁻¹ := by
    rw [←he,Matrix.mul_assoc (R*(M x)⁻¹),horth,Matrix.mul_one]
  have hΓ : collingFactor5 S g y=collingFactor5 S g x := by
    unfold collingFactor5 x y
    rw [proj4_embed4_5,proj4_embed4_5,collingFactor4_rotation5 S g a b hq.1]
  change H y*R=R*H x
  unfold H
  rw [nativeReferencePrincipal_horizon5 S _ hy,nativeReferencePrincipal_horizon5 S _ hx]
  unfold nativeNormalizedPrincipal5
  rw [hΓ,Matrix.smul_mul,Matrix.mul_smul,hInv]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
