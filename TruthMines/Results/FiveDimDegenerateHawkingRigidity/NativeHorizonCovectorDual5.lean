/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostMetricSmooth5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeCalibratedPrincipal5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped BigOperators InnerProductSpace Real
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeVec4_inner_dot5 (u v : Vec4) : ⟪u,v⟫_ℝ=(fun i=>u i) ⬝ᵥ (fun i=>v i) := by
  simp [PiLp.inner_apply,dotProduct,mul_comm]

lemma nativeVec5_inner_dot5 (u v : Vec5) : ⟪u,v⟫_ℝ=(fun i=>u i) ⬝ᵥ (fun i=>v i) := by
  simp [PiLp.inner_apply,dotProduct,mul_comm]

lemma nativeSectionGram_pair5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (q u v : Vec4) :
    (fun i=>u i) ⬝ᵥ ((S.sectionGramMat4 g (embed4_5 0 q)) *ᵥ (fun j=>v j))=
      ⟪S.gradR4 q,u⟫_ℝ*⟪S.gradR4 q,v⟫_ℝ+
        nativeSectionPair5 g q (S.tangentProj4 q u) (S.tangentProj4 q v) := by
  have he (w : Vec4) : embed4_5 0 (S.tangentProj4 q w)=
      ∑ i : Fin 4,w i • embed4_5 0 (S.tangentProj4 q (basisVec4 i)) := by
    simp_rw [←embed04CLM_apply,←tangentProj4CLM_apply]
    conv_lhs=>arg 2; arg 2; rw [vec4_eq_sum_basis w]
    simp [map_sum,map_smul]
  unfold nativeSectionPair5
  rw [he u,he v,bilinForm5_linear_sum_left]
  simp_rw [bilinForm5_linear_sum_right,Finset.mul_sum]
  rw [nativeVec4_inner_dot5,nativeVec4_inner_dot5]
  unfold CompactT2HorizonShell3.sectionGramMat4 dotProduct Matrix.mulVec
  rw [proj4_embed4_5]
  simp only [dotProduct, Fin.sum_univ_four]
  ring

/-- The positive augmented section Gram matrix provides the actual
Riemannian musical inverse on every tangent covector, including
collapsed toroidal orbits. -/
def nativeSectionCovectorDual5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (q ζ : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4→ℝ)).symm
    ((S.sectionGramMat4 g (embed4_5 0 q))⁻¹ *ᵥ (fun i=>(S.tangentProj4 q ζ) i))

lemma nativeSectionCovectorDual_tangent_pair5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) (ζ : Vec4) :
    let η:=nativeSectionCovectorDual5 S g q ζ
    ⟪S.gradR4 q,η⟫_ℝ=0 ∧
      ∀ w : Vec4,nativeSectionPair5 g q η (S.tangentProj4 q w)=
        ⟪S.tangentProj4 q ζ,w⟫_ℝ := by
  intro η
  let G:=S.sectionGramMat4 g (embed4_5 0 q)
  have hd : G.det≠0 := (sectionGramMat4_posDef D.toFiveDimJetHorizonCollarData hq).det_pos.ne'
  have he : G *ᵥ (fun i=>η i)=(fun i=>(S.tangentProj4 q ζ) i) := by
    change G *ᵥ (G⁻¹ *ᵥ (fun i=>(S.tangentProj4 q ζ) i))=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]
  have hN:=nativeSectionGram_pair5 S g q (S.gradR4 q) η
  change (fun i=>S.gradR4 q i) ⬝ᵥ (G *ᵥ (fun i=>η i))=_ at hN
  rw [he,←nativeVec4_inner_dot5,S.inner_gradR4_tangentProj4 hq.1 ζ,S.inner_gradR4_self hq.1] at hN
  have hn : S.tangentProj4 q (S.gradR4 q)=0 := by
    rw [←tangentProj4CLM_apply,tangentProj4CLM_normal S hq.1]
  rw [hn] at hN
  have hzero : nativeSectionPair5 g q 0 (S.tangentProj4 q η)=0 := by
    unfold nativeSectionPair5 bilinForm5
    simp [embed4_5,mkVec5,Fin.sum_univ_five]
  rw [hzero,add_zero,one_mul] at hN
  have htan : ⟪S.gradR4 q,η⟫_ℝ=0 := hN.symm
  have hη : S.tangentProj4 q η=η := by simp [CompactT2HorizonShell3.tangentProj4,htan]
  refine ⟨htan,fun w=>?_⟩
  have hw := nativeSectionGram_pair5 S g q w η
  change (fun i=>w i) ⬝ᵥ (G *ᵥ (fun i=>η i))=_ at hw
  rw [he,←nativeVec4_inner_dot5,htan,mul_zero,zero_add,hη,real_inner_comm] at hw
  exact (nativeSectionPair_symm5 D.vacuum hq.1 η (S.tangentProj4 q w)).trans hw.symm

lemma nativeHorizonCovector_decompose5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) (ζ u : Vec5) :
    let a:=ζ 0
    let b:=⟪S.gradR4 q,proj4 ζ⟫_ℝ
    let η:=nativeSectionCovectorDual5 S g q (proj4 ζ)
    nativeHorizonCovector5 S g q a b η u=(fun i=>ζ i) ⬝ᵥ (fun i=>u i) := by
  intro a b η
  have h := (nativeSectionCovectorDual_tangent_pair5 D hq (proj4 ζ)).2 (proj4 u)
  unfold nativeHorizonCovector5
  rw [h]
  unfold CompactT2HorizonShell3.tangentProj4
  rw [inner_sub_left,real_inner_smul_left]
  have hin := real_inner_comm (S.gradR4 q) (proj4 ζ)
  change ζ 0*u 0+⟪S.gradR4 q,proj4 ζ⟫_ℝ*⟪S.gradR4 q,proj4 u⟫_ℝ+
    (⟪proj4 ζ,proj4 u⟫_ℝ-⟪S.gradR4 q,proj4 ζ⟫_ℝ*⟪S.gradR4 q,proj4 u⟫_ℝ)=_
  have he : (fun i=>ζ i) ⬝ᵥ (fun i=>u i)=ζ 0*u 0+⟪proj4 ζ,proj4 u⟫_ℝ := by
    rw [nativeVec4_inner_dot5]
    unfold dotProduct
    rw [Fin.sum_univ_succ]
    congr 1
  rw [he]
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
