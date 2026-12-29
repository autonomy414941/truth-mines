/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceBrackets5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeGradR4_hessian_pair (S : CompactT2HorizonShell3)
    {q : Vec4} (hq : q∈S.U_shell) (u v : Vec4) :
    ⟪fderiv ℝ S.gradR4 q u,v⟫_ℝ=
      fderiv ℝ (fderiv ℝ S.r_fn) q u v := by
  have hr:=S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hq)
  have hd:= (hr.fderiv_right (by simp : 1+1≤(∞:ℕ∞ω))).differentiableAt (by simp)
  have hν:=(S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp)
  have he (i : Fin 4) :
      fderiv ℝ S.gradR4 q u i=fderiv ℝ (fderiv ℝ S.r_fn) q u (basisVec4 i) := by
    have h₁ := ((proj4CLM i).hasFDerivAt.comp q hν.hasFDerivAt).fderiv
    have h₂ := ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 i)).hasFDerivAt.comp q hd.hasFDerivAt).fderiv
    have he : (proj4CLM i : Vec4→ℝ) ∘ S.gradR4=
      (ContinuousLinearMap.apply ℝ ℝ (basisVec4 i)) ∘ (fderiv ℝ S.r_fn) := rfl
    rw [he,h₂] at h₁
    exact DFunLike.congr_fun h₁ u |>.symm
  conv_rhs=>rw [vec4_eq_sum_basis v,map_sum]
  simp only [map_smul,smul_eq_mul,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,he]

lemma nativeGradR4_hessian_symm (S : CompactT2HorizonShell3)
    {q : Vec4} (hq : q∈S.U_shell) (u v : Vec4) :
    ⟪fderiv ℝ S.gradR4 q u,v⟫_ℝ=⟪fderiv ℝ S.gradR4 q v,u⟫_ℝ := by
  rw [nativeGradR4_hessian_pair S hq,nativeGradR4_hessian_pair S hq]
  exact ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hq)).isSymmSndFDerivAt (by simp)).eq u v

lemma nativeGradR4_derivative_tangent (S : CompactT2HorizonShell3)
    {q : Vec4} (hq : q∈S.U_shell) (v : Vec4) :
    ⟪S.gradR4 q,fderiv ℝ S.gradR4 q v⟫_ℝ=0 := by
  rw [real_inner_comm,nativeGradR4_hessian_symm S hq,gradR4_normal_deriv5 S hq,inner_zero_left]

lemma nativeTangentProj4_deriv (S : CompactT2HorizonShell3)
    {q : Vec4} (hq : q∈S.U_shell) (w v : Vec4) :
    fderiv ℝ (fun z=>S.tangentProj4 z w) q v=
      -(⟪S.gradR4 q,w⟫_ℝ • fderiv ℝ S.gradR4 q v+
        ⟪fderiv ℝ S.gradR4 q v,w⟫_ℝ • S.gradR4 q) := by
  have hν:=((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp))
  have he := (hasFDerivAt_const w q).sub ((hν.hasFDerivAt.inner ℝ (hasFDerivAt_const w q)).smul hν.hasFDerivAt)
  change HasFDerivAt (fun z=>S.tangentProj4 z w) _ q at he
  rw [he.fderiv,zero_sub]
  simp only [_root_.neg_apply,_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,
    _root_.zero_apply,inner_zero_right,zero_add]

lemma nativeProductDirection_deriv4 (S : CompactT2HorizonShell3) (w : Vec4)
    (p v : ℝ×Vec4) (hp : p.2∈S.U_shell) :
    fderiv ℝ (nativeReferenceProductDirection4 S w) p v=
      (v.1*⟪S.gradR4 p.2,w⟫_ℝ+p.1*⟪fderiv ℝ S.gradR4 p.2 v.2,w⟫_ℝ,
        -(⟪S.gradR4 p.2,w⟫_ℝ • fderiv ℝ S.gradR4 p.2 v.2+
          ⟪fderiv ℝ S.gradR4 p.2 v.2,w⟫_ℝ • S.gradR4 p.2)) := by
  let h:=fun q : Vec4=>⟪S.gradR4 q,w⟫_ℝ
  let P:=fun q : Vec4=>S.tangentProj4 q w
  have hν:=(((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds hp)).differentiableAt (by simp)))
  have hh : DifferentiableAt ℝ h p.2 := hν.inner ℝ (differentiableAt_const w)
  have hP : DifferentiableAt ℝ P p.2 := by
    have hP' := (((tangentProj4CLM_smooth S).clm_apply (contDiffOn_const (c:=w))).contDiffAt
      (S.isOpen_shell.mem_nhds hp)).differentiableAt (by simp)
    simpa only [P,tangentProj4CLM_apply] using hP'
  have hS : HasFDerivAt (fun z : ℝ×Vec4=>z.1*h z.2)
      (p.1 • ((fderiv ℝ h p.2).comp (ContinuousLinearMap.snd ℝ ℝ Vec4))+
        h p.2 • ContinuousLinearMap.fst ℝ ℝ Vec4) p :=
    (ContinuousLinearMap.fst ℝ ℝ Vec4).hasFDerivAt.fun_mul (hh.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ Vec4).hasFDerivAt)
  have hU : HasFDerivAt (nativeReferenceProductDirection4 S w) _ p :=
    hS.prodMk (hP.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ Vec4).hasFDerivAt)
  rw [hU.fderiv]
  simp only [ContinuousLinearMap.prod_apply,_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
    smul_eq_mul,P,nativeTangentProj4_deriv S hp]
  have he: fderiv ℝ h p.2 v.2=⟪fderiv ℝ S.gradR4 p.2 v.2,w⟫_ℝ := by
    unfold h
    rw [(hν.hasFDerivAt.inner ℝ (hasFDerivAt_const w p.2)).fderiv,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,_root_.zero_apply,inner_zero_right,zero_add]
  rw [he]
  change (_,_) = (_, _)
  congr 1
  unfold h
  ring

def nativeSpatialBracketCoefficient4 (S : CompactT2HorizonShell3) (w v q : Vec4) : Vec4 :=
  ⟪S.gradR4 q,w⟫_ℝ • fderiv ℝ S.gradR4 q (S.tangentProj4 q v)-
    ⟪S.gradR4 q,v⟫_ℝ • fderiv ℝ S.gradR4 q (S.tangentProj4 q w)

lemma nativeSpatialBracketCoefficient_smooth4 (S : CompactT2HorizonShell3) (w v : Vec4) :
    ContDiffOn ℝ ∞ (nativeSpatialBracketCoefficient4 S w v) S.U_shell := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ S.gradR4) S.U_shell := S.contDiffOn_gradR4.fderiv_of_isOpen S.isOpen_shell (by simp)
  have hP (u : Vec4) : ContDiffOn ℝ ∞ (fun q=>S.tangentProj4 q u) S.U_shell := by
    simpa only [tangentProj4CLM_apply] using (tangentProj4CLM_smooth S).clm_apply (contDiffOn_const (c:=u))
  unfold nativeSpatialBracketCoefficient4
  exact ((S.contDiffOn_gradR4.inner ℝ contDiffOn_const).smul (hD.clm_apply (hP v))).sub
    ((S.contDiffOn_gradR4.inner ℝ contDiffOn_const).smul (hD.clm_apply (hP w)))

lemma nativeProductDirection_bracket4 (S : CompactT2HorizonShell3) (w v : Vec4)
    (p : ℝ×Vec4) (hp : p.2∈S.U_shell) :
    VectorField.lieBracket ℝ (nativeReferenceProductDirection4 S w) (nativeReferenceProductDirection4 S v) p=
      nativeReferenceProductDirection4 S (nativeSpatialBracketCoefficient4 S w v p.2) p := by
  have he (u : Vec4) :
      fderiv ℝ S.gradR4 p.2 (S.tangentProj4 p.2 u)=fderiv ℝ S.gradR4 p.2 u := by
    unfold CompactT2HorizonShell3.tangentProj4
    rw [map_sub,map_smul,gradR4_normal_deriv5 S hp,smul_zero,sub_zero]
  have hs : ⟪fderiv ℝ S.gradR4 p.2 (S.tangentProj4 p.2 w),v⟫_ℝ=
      ⟪fderiv ℝ S.gradR4 p.2 (S.tangentProj4 p.2 v),w⟫_ℝ := by
    rw [he,he,nativeGradR4_hessian_symm S hp]
  have hn : ⟪S.gradR4 p.2,nativeSpatialBracketCoefficient4 S w v p.2⟫_ℝ=0 := by
    simp only [nativeSpatialBracketCoefficient4,inner_sub_right,real_inner_smul_right,
      nativeGradR4_derivative_tangent S hp,mul_zero,sub_self]
  unfold VectorField.lieBracket
  rw [nativeProductDirection_deriv4 S v p _ hp,nativeProductDirection_deriv4 S w p _ hp]
  simp only [nativeReferenceProductDirection4,Prod.mk_sub_mk,hs,hn,mul_zero]
  change (_,_)=(0,_)
  congr 1
  · ring
  · rw [show S.tangentProj4 p.2 (nativeSpatialBracketCoefficient4 S w v p.2)=
        nativeSpatialBracketCoefficient4 S w v p.2 from by
        unfold CompactT2HorizonShell3.tangentProj4; rw [hn,zero_smul,sub_zero]]
    unfold nativeSpatialBracketCoefficient4
    abel

/-- The spatial logarithmic differentiation frame has smooth
structure coefficients on the compact horizon, with no inverse
power of the signed radial coordinate. -/
theorem nativeReferenceSpatialDirection_bracket4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) (w v : Vec4) :
    VectorField.lieBracket ℝ (nativeReferenceSpatialDirection4 S g w) (nativeReferenceSpatialDirection4 S g v) X=
      nativeReferenceSpatialDirection4 S g (nativeSpatialBracketCoefficient4 S w v (retractSection S X)) X := by
  have hu:=S.isOpen_shell.mem_nhds hx
  have h1 (u : Vec4) := (((nativeReferenceSpatialDirection_smooth4 D u).contDiffAt hu).differentiableAt (by simp))
  have hp : nativeCollarCoordinates4 S g X∈((univ : Set ℝ)×ˢ S.U_shell) :=
    ⟨mem_univ _,(retractSection_mem S hx).1⟩
  have h2 (u : Vec4) := (((nativeReferenceProductDirection_smooth4 S u).contDiffAt
    ((isOpen_univ.prod S.isOpen_shell).mem_nhds hp)).differentiableAt (by simp))
  have he:=nativeRelatedLieBracket5 S.isOpen_shell (nativeCollarCoordinates_smooth5 D) hx
    (h1 w) (h1 v) (h2 w) (h2 v)
    (fun _ hz=>nativeReferenceSpatialDirection_push4 D hz w) (fun _ hz=>nativeReferenceSpatialDirection_push4 D hz v)
  rw [nativeProductDirection_bracket4 S w v _ hp.2,
    ←nativeReferenceSpatialDirection_push4 D hx] at he
  have h := DFunLike.congr_fun (nativeCalibratedRay_deriv_left_inverse4 D hx)
    (VectorField.lieBracket ℝ (nativeReferenceSpatialDirection4 S g w) (nativeReferenceSpatialDirection4 S g v) X)
  have h' := DFunLike.congr_fun (nativeCalibratedRay_deriv_left_inverse4 D hx)
    (nativeReferenceSpatialDirection4 S g (nativeSpatialBracketCoefficient4 S w v (retractSection S X)) X)
  rw [ContinuousLinearMap.comp_apply,he,ContinuousLinearMap.id_apply] at h
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at h'
  exact h.symm.trans h'

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
