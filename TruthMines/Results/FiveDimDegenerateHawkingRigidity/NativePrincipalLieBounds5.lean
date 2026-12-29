/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeHorizonPrincipalRotation5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceCoefficientBounds5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing IKFive

lemma nativeTorusJacobian_eq_generator5 (a b : ℝ) (x : Vec5) :
    nativeVectorJacobian5 (nativeTorusVector5 a b) x=nativeRotationGenerator5 a b := by
  ext i j
  exact nativeRotationGenerator_entry5 a b x i j

/-- The section pullback of the entire true inverse principal matrix
has zero Lie derivative in every torus direction. Away from the
horizon the difference is controlled separately. -/
theorem nativeSectionPrincipal_torusLie_zero5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (a b : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    nativeLieContravariantMatrix5 (nativeTorusVector5 a b) (H ∘ nativeSectionProjection5 S) x=0 := by
  intro H
  let M:=H ∘ nativeSectionProjection5 S
  have hH := nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  have hM (i j : Fin 5) : ContDiffOn ℝ ∞ (fun z=>M z i j) S.collarDomain5 :=
    (hH i j).comp (nativeSectionProjection_smooth5 S) (nativeSectionProjection_maps5 S)
  have hrot (t : ℝ) (z : Vec5) (hz : z∈S.collarDomain5) :
      M (rotT2_5 (a*t) (b*t) z)*jacobianMat5 (rotT2_5 (a*t) (b*t)) z=
        jacobianMat5 (rotT2_5 (a*t) (b*t)) z*M z := by
    rw [nativeRotation_jacobian5,nativeRotationMatrix_eq5]
    unfold M
    simp only [Function.comp_apply,nativeSectionProjection5,rotT2_5,proj4_embed4_5,retractSection_rot S hz]
    exact nativeHorizonPrincipal_rotation5 D hAs hBs hA hB (retractSection_mem S hz) (a*t) (b*t)
  have h:=nativeEndomorphism_drift5 S hM a b hrot hx
  change nativeLieContravariantMatrix5 (nativeTorusVector5 a b) M x=0
  unfold nativeLieContravariantMatrix5
  rw [h,nativeTorusJacobian_eq_generator5,nativeRotationGenerator_skew5,Matrix.mul_neg]
  abel

lemma nativeSlicePrincipal_direction_torus5
    {S : CompactT2HorizonShell3} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5) (a b : ℝ)
    {X : Vec4} (hx : X∈S.U_shell) (i j : Fin 5) :
    fderiv ℝ (fun z=>H (embed4_5 0 z) i j) X (stationaryTorusGen4 a b X)=
      nativeDirectionalMatrix5 (nativeTorusVector5 a b) H (embed4_5 0 X) i j := by
  have hd := ((hH i j).contDiffAt (S.isOpen_collarDomain5.mem_nhds (embedSection_maps S hx))).differentiableAt (by simp)
  rw [nativeDirectionalMatrix_apply5,nativeTorusVector_eq5,proj4_embed4_5]
  have hd' : DifferentiableAt ℝ (fun z=>H z i j) (embed04CLM X) := by rw [embed04CLM_apply]; exact hd
  have he:(fun z=>H (embed4_5 0 z) i j)=(fun z=>H z i j) ∘ (embed04CLM : Vec4→Vec5) :=
    funext fun z=>by rw [Function.comp_apply,embed04CLM_apply]
  rw [he,fderiv_comp X hd' embed04CLM.differentiableAt,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.fderiv,embed04CLM_apply,embed04CLM_apply]

lemma nativeSlicePrincipal_torus_derivative5
    {S : CompactT2HorizonShell3} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5) (a b : ℝ)
    {X : Vec4} (hx : X∈S.U_shell) (i j : Fin 5) :
    fderiv ℝ (fun z=>H (embed4_5 0 z) i j) X (stationaryTorusGen4 a b X)=
      (nativeRotationGenerator5 a b*H (embed4_5 0 X)-H (embed4_5 0 X)*nativeRotationGenerator5 a b) i j+
        nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H (embed4_5 0 X) i j := by
  rw [nativeSlicePrincipal_direction_torus5 hH a b hx]
  unfold nativeLieContravariantMatrix5
  rw [nativeTorusJacobian_eq_generator5,nativeRotationGenerator_skew5,Matrix.mul_neg]
  simp only [Matrix.sub_apply,Matrix.neg_apply]
  ring

/-- Quantitative Lie-derivative bound for the real normalized
principal matrix in every torus direction. The singular stationary
direction also has arbitrary order vanishing, already proved in
the native frame. -/
theorem nativeReferencePrincipal_torusLie_small5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (a b : ℝ) (m : ℕ) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    ∃ C≥0,∀ X∈S.U_shell,|S.r_fn X|<S.r₀/2→∀ i j,
      |nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H (embed4_5 0 X) i j|≤C*|S.r_fn X|∧
      |nativeLieContravariantMatrix5 (nativeTorusVector5 Ω₁ Ω₂) H (embed4_5 0 X) i j|≤C*|S.r_fn X|^m := by
  intro H
  have hH:=nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  have hflat:=nativeReferencePrincipal_lie_flat5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB) Ω₁ Ω₂
    (nativeNormalizedPrincipal_torus_flat5 D hAs hBs hA hB)
  obtain ⟨C,hC,hb⟩:=nativePrincipalError_uniform5 hH Ω₁ Ω₂ a b hflat m
  refine ⟨C,hC,fun X hx hr i j=>?_⟩
  let x:=embed4_5 0 X
  have hx':x∈S.collarDomain5:=embedSection_maps S hx
  have ht : x 0=0:=embed4_5_zero 0 X
  have hs : x∈S.subcollarSet5 (S.r₀/2) := by
    change proj4 x∈S.U_shell∧|S.r_fn (proj4 x)|<_
    rw [show proj4 x=X from proj4_embed4_5 _ _]; exact ⟨hx,hr⟩
  have he (c d : ℝ) :
      nativeLieContravariantMatrix5 (nativeTorusVector5 c d) (nativePrincipalError5 S H) x=
        nativeLieContravariantMatrix5 (nativeTorusVector5 c d) H x := by
    rw [nativePrincipalError_lie5 hH c d hx',nativeZeroTimeProjection_eq5 ht]
    have h:=nativeSectionPrincipal_torusLie_zero5 D hAs hBs hA hB c d hx'
    change nativeLieContravariantMatrix5 (nativeTorusVector5 c d) (H ∘ nativeSectionProjection5 S) x=0 at h
    rw [nativeLieContravariant_comp5 S.isOpen_collarDomain5 S.isOpen_collarDomain5
      (nativeSectionProjection_smooth5 S) (nativeSectionProjection_maps5 S) hH c d hx'
      (nativeSectionProjection_drift5 S hx' c d)] at h
    rw [h,sub_zero]
  obtain ⟨_,_,h1,h2⟩:=hb x hs ht i j
  rw [he a b] at h1
  rw [he Ω₁ Ω₂] at h2
  simpa only [x,proj4_embed4_5] using And.intro h1 h2

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
