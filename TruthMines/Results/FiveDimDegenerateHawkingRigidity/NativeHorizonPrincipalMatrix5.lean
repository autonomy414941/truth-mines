/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeHorizonCovectorDual5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePrincipalErrorBounds5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeFrameMatrix_mulVec5 (L : Vec5→L[ℝ] Vec5) (w : Vec5) :
    nativeFrameMatrix5 L *ᵥ (fun j=>w j)=fun i=>L w i := by
  funext i
  unfold nativeFrameMatrix5 Matrix.mulVec dotProduct
  conv_rhs=>rw [vec5_eq_sum_basis w,map_sum]
  simp only [map_smul,piLp_sum_apply,PiLp.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _=>mul_comm _ _

lemma nativeBoostMetricExtension_symm5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ) {x : Vec5} (hx : x∈S.collarDomain5) :
    (nativeBoostMetricExtension5 S g A B x).IsSymm := by
  ext i j
  change boostMetricExtensionPair5 S g A B x (basisVec5 j) (basisVec5 i)=
    boostMetricExtensionPair5 S g A B x (basisVec5 i) (basisVec5 j)
  unfold boostMetricExtensionPair5
  rw [bilinForm5_symm (D.vacuum.lorentzian x hx).isSymm]
  ring

lemma nativeBoostMetricExtensionPair_matrix5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {x : Vec5} (hx : x∈S.collarDomain5) (u v : Vec5) :
    bilinForm5 (nativeBoostMetricExtension5 S g A B x) u v=boostMetricExtensionPair5 S g A B x u v := by
  have hs : ContDiffOn ℝ ∞ (fun z=>bilinForm5 (nativeBoostMetricExtension5 S g A B z) u v) S.collarDomain5 := by
    unfold bilinForm5
    exact ContDiffOn.sum fun i _=>ContDiffOn.sum fun j _=>
      ((nativeBoostMetricExtension_smooth5 D hAs hBs i j).mul contDiffOn_const).mul contDiffOn_const
  apply native_eq_of_eq_nonzero5 D hs (nativeBoostMetricExtensionPair_smooth5 D hAs hBs u v) _ hx
  intro x hx hρ
  rw [nativeBoostMetricExtension_eq5 D hA hB hx hρ,←boostMetricExtensionPair5_eq D hA hB hx hρ]
  simp only [bilinForm5_dotProduct]
  unfold nativeBoostFrameMatrix5
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,
    nativeFrameMatrix_mulVec5,nativeFrameMatrix_mulVec5,nativeBoostFrameCLM_apply5,nativeBoostFrameCLM_apply5]

lemma nativeHorizonPrincipal_raise5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {q : Vec4} (hq : q∈S.crossSectionSet3) (ζ : Vec5) :
    let M:=nativeBoostMetricExtension5 S g A B (embed4_5 0 q)
    let a:=ζ 0
    let b:=⟪S.gradR4 q,proj4 ζ⟫_ℝ
    let η:=nativeSectionCovectorDual5 S g q (proj4 ζ)
    M⁻¹ *ᵥ (fun i=>ζ i)=fun i=>nativeHorizonRaise5 S g q a b η i := by
  intro M a b η
  let Y:=nativeHorizonRaise5 S g q a b η
  have hx:=embedSection_maps S hq.1
  have hη : ⟪S.gradR4 q,η⟫_ℝ=0 := (nativeSectionCovectorDual_tangent_pair5 D hq (proj4 ζ)).1
  have hs : M.IsSymm := nativeBoostMetricExtension_symm5 D A B hx
  have hd : M.det≠0 := by
    unfold M
    rw [nativeBoostMetricExtension_det5 D hAs hBs hA hB hx]
    exact mul_ne_zero (pow_ne_zero _ (collingFactor5_pos S g _).ne') (D.vacuum.lorentzian _ hx).det_neg.ne
  have hpair (w : Vec5) : bilinForm5 M Y w=(fun i=>ζ i) ⬝ᵥ (fun i=>w i) := by
    unfold M Y
    rw [nativeBoostMetricExtensionPair_matrix5 D hAs hBs hA hB hx,
      boostMetricExtension_horizon_pair5 D hAs hBs hA hB hq,
      nativeHorizonRaise_pair5 hq a b hη,nativeHorizonCovector_decompose5 D hq]
  have hmul : M *ᵥ (fun i=>Y i)=(fun i=>ζ i) := by
    funext i
    have h:=hpair (basisVec5 i)
    rw [bilinForm5_symm hs,bilinForm5_dotProduct] at h
    simpa [dotProduct,basisVec5,EuclideanSpace.single,Pi.single_apply] using h
  have he := congrArg M⁻¹.mulVec hmul
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec] at he
  exact he.symm

/-- The exact normalized inverse quadratic form for every native
boosted covector, not only covectors supplied in a selected tangent
coframe. The true section musical map is obtained from the positive
augmented native Gram matrix. -/
theorem nativeHorizonPrincipal_quadratic5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (hΩ : Ω₁≠0)
    (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {q : Vec4} (hq : q∈S.crossSectionSet3) (ζ : Vec5) :
    let a:=ζ 0
    let b:=⟪S.gradR4 q,proj4 ζ⟫_ℝ
    let η:=nativeSectionCovectorDual5 S g q (proj4 ζ)
    let Γ:=collingFactor4 S g q
    let C:=collingPosConst5 S g
    let k:=calibratedDrift4 S g q
    (fun i=>ζ i) ⬝ᵥ (nativeNormalizedPrincipal5 S g A B (embed4_5 0 q) *ᵥ (fun i=>ζ i))=
      b^2+2*a*b/C-2*b*nativeSectionPair5 g q k η/C+Γ/C*nativeSectionPair5 g q η η := by
  intro a b η Γ C k
  have hη : ⟪S.gradR4 q,η⟫_ℝ=0 := (nativeSectionCovectorDual_tangent_pair5 D hq (proj4 ζ)).1
  unfold nativeNormalizedPrincipal5
  rw [Matrix.smul_mulVec,dotProduct_smul,nativeHorizonPrincipal_raise5 D hAs hBs hA hB hq ζ]
  have hΓ : collingFactor5 S g (embed4_5 0 q)=Γ := by unfold collingFactor5 Γ; rw [proj4_embed4_5]
  rw [hΓ,←nativeHorizonCovector_decompose5 D hq ζ (nativeHorizonRaise5 S g q a b η)]
  exact nativeHorizonRaise_normalized_quadratic5 D hΩ hsub hq a b hη

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
