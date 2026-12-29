/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceDirections5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeLogDensity5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- Brackets of smooth vector fields related by an immersion
are related by its actual derivative. This works for the
embedded angular section, without choosing a polar chart. -/
lemma nativeRelatedLieBracket5 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} (hu : IsOpen U) {Φ : E→F} {X Y : E→E} {X' Y' : F→F}
    (hΦ : ContDiffOn ℝ ∞ Φ U) {x : E} (hx : x∈U)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hX' : DifferentiableAt ℝ X' (Φ x)) (hY' : DifferentiableAt ℝ Y' (Φ x))
    (hrelX : ∀ z∈U,fderiv ℝ Φ z (X z)=X' (Φ z))
    (hrelY : ∀ z∈U,fderiv ℝ Φ z (Y z)=Y' (Φ z)) :
    fderiv ℝ Φ x (VectorField.lieBracket ℝ X Y x)=VectorField.lieBracket ℝ X' Y' (Φ x) := by
  have hφ := hΦ.contDiffAt (hu.mem_nhds hx)
  have hφ' := hφ.differentiableAt (by simp)
  have heX : (fun z=>fderiv ℝ Φ z (X z))=ᶠ[𝓝 x] X' ∘ Φ := by
    filter_upwards [hu.mem_nhds hx] with z hz using hrelX z hz
  have heY : (fun z=>fderiv ℝ Φ z (Y z))=ᶠ[𝓝 x] Y' ∘ Φ := by
    filter_upwards [hu.mem_nhds hx] with z hz using hrelY z hz
  rw [VectorField.fderiv_apply_lieBracket hφ (by simp) hY hX,heX.fderiv_eq,heY.fderiv_eq,
    fderiv_comp x hY' hφ',fderiv_comp x hX' hφ',ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    hrelX x hx,hrelY x hx]
  rfl

def nativeProductEuler4 (p : ℝ×Vec4) : ℝ×Vec4 := (p.1,0)

def nativeProductTorus4 (a b : ℝ) (p : ℝ×Vec4) : ℝ×Vec4 := (0,stationaryTorusGen4 a b p.2)

def nativeTorusGeneratorCLM4 (a b : ℝ) : Vec4→L[ℝ] Vec4 :=
  ((proj4CLM 1).smulRight ((-a) • basisVec4 0))+
    ((proj4CLM 0).smulRight (a • basisVec4 1))+
    ((proj4CLM 3).smulRight ((-b) • basisVec4 2))+
    ((proj4CLM 2).smulRight (b • basisVec4 3))

lemma nativeTorusGeneratorCLM_apply4 (a b : ℝ) (w : Vec4) :
    nativeTorusGeneratorCLM4 a b w=stationaryTorusGen4 a b w := by
  ext i; fin_cases i <;> simp [nativeTorusGeneratorCLM4,stationaryTorusGen4,ContinuousLinearMap.smulRight_apply,
    PiLp.add_apply,PiLp.smul_apply,proj4CLM,basisVec4,EuclideanSpace.single,mkVec4] <;> ring

lemma nativeTorusGeneratorCLM_skew4 (a b : ℝ) (u v : Vec4) :
    ⟪stationaryTorusGen4 a b u,v⟫_ℝ= -⟪u,stationaryTorusGen4 a b v⟫_ℝ := by
  simp [PiLp.inner_apply,Fin.sum_univ_four,stationaryTorusGen4,mkVec4]
  ring

lemma nativeProductEuler_deriv4 (p v : ℝ×Vec4) :
    fderiv ℝ nativeProductEuler4 p v=(v.1,0) := by
  have h : HasFDerivAt nativeProductEuler4
      ((ContinuousLinearMap.fst ℝ ℝ Vec4).prod (0:(ℝ×Vec4)→L[ℝ]Vec4)) p := by
    exact (ContinuousLinearMap.fst ℝ ℝ Vec4).hasFDerivAt.prodMk (hasFDerivAt_const (0:Vec4) p)
  rw [h.fderiv,ContinuousLinearMap.prod_apply,ContinuousLinearMap.coe_fst',_root_.zero_apply]

lemma nativeProductTorus_deriv4 (a b : ℝ) (p v : ℝ×Vec4) :
    fderiv ℝ (nativeProductTorus4 a b) p v=(0,stationaryTorusGen4 a b v.2) := by
  have h : HasFDerivAt (nativeProductTorus4 a b)
      ((0:(ℝ×Vec4)→L[ℝ]ℝ).prod ((nativeTorusGeneratorCLM4 a b).comp (ContinuousLinearMap.snd ℝ ℝ Vec4))) p := by
    have hK : HasFDerivAt (fun z : ℝ×Vec4=>stationaryTorusGen4 a b z.2)
        ((nativeTorusGeneratorCLM4 a b).comp (ContinuousLinearMap.snd ℝ ℝ Vec4)) p := by
      have he : (⇑((nativeTorusGeneratorCLM4 a b).comp (ContinuousLinearMap.snd ℝ ℝ Vec4)))=
          fun z : ℝ×Vec4=>stationaryTorusGen4 a b z.2 := by
        funext z
        rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_snd',nativeTorusGeneratorCLM_apply4]
      rw [←he]
      exact ContinuousLinearMap.hasFDerivAt _

    exact (hasFDerivAt_const (0:ℝ) p).prodMk hK
  rw [h.fderiv,ContinuousLinearMap.prod_apply,_root_.zero_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_snd',nativeTorusGeneratorCLM_apply4]

lemma nativeProductEuler_reference_bracket4 (S : CompactT2HorizonShell3) (w : Vec4)
    (p : ℝ×Vec4) (hp : p.2∈S.U_shell) :
    VectorField.lieBracket ℝ nativeProductEuler4 (nativeReferenceProductDirection4 S w) p=0 := by
  let h:=fun q : Vec4=>⟪S.gradR4 q,w⟫_ℝ
  let P:=fun q : Vec4=>S.tangentProj4 q w
  have hh : DifferentiableAt ℝ h p.2 :=
    (((S.contDiffOn_gradR4.inner ℝ (contDiffOn_const (c:=w))).contDiffAt (S.isOpen_shell.mem_nhds hp)).differentiableAt (by simp))
  have hP : DifferentiableAt ℝ P p.2 := by
    have hP' := (((tangentProj4CLM_smooth S).clm_apply (contDiffOn_const (c:=w))).contDiffAt (S.isOpen_shell.mem_nhds hp)).differentiableAt (by simp)
    simpa only [P,tangentProj4CLM_apply] using hP'
  have hS : HasFDerivAt (fun z : ℝ×Vec4=>z.1*h z.2)
      (p.1 • ((fderiv ℝ h p.2).comp (ContinuousLinearMap.snd ℝ ℝ Vec4))+
        h p.2 • ContinuousLinearMap.fst ℝ ℝ Vec4) p :=
    (ContinuousLinearMap.fst ℝ ℝ Vec4).hasFDerivAt.fun_mul (hh.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ Vec4).hasFDerivAt)
  have hU : HasFDerivAt (nativeReferenceProductDirection4 S w) _
      p := hS.prodMk (hP.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ Vec4).hasFDerivAt)
  unfold VectorField.lieBracket
  rw [hU.fderiv,nativeProductEuler_deriv4]
  simp only [ContinuousLinearMap.prod_apply,_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
    nativeProductEuler4,nativeReferenceProductDirection4,map_zero,smul_eq_mul,h]
  ext <;> simp [mul_comm]

lemma nativeNormal_torus_deriv4 (S : CompactT2HorizonShell3) (a b : ℝ) {q : Vec4} (hq : q∈S.U_shell) :
    fderiv ℝ S.gradR4 q (stationaryTorusGen4 a b q)=stationaryTorusGen4 a b (S.gradR4 q) := by
  have h0 : rotT2_4 ((0:ℝ)*a) ((0:ℝ)*b) q=q := by simp [rotT2_4_zero]
  have hd : DifferentiableAt ℝ S.gradR4 (rotT2_4 ((0:ℝ)*a) ((0:ℝ)*b) q) := by
    rw [h0]
    exact ((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp))
  have he := hd.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rotT2_4_at_zero a b q)
  change HasDerivAt (fun t=>S.gradR4 (rotT2_4 (t*a) (t*b) q)) _ 0 at he
  rw [h0] at he
  have hEq : (fun t=>S.gradR4 (rotT2_4 (t*a) (t*b) q))=fun t=>rotT2_4 (t*a) (t*b) (S.gradR4 q) :=
    funext fun t=>S.gradR4_rotT2_4 (t*a) (t*b) hq
  rw [hEq] at he
  exact he.unique (hasDerivAt_rotT2_4_at_zero a b (S.gradR4 q))

lemma nativeTangentProjection_torus_deriv4 (S : CompactT2HorizonShell3) (a b : ℝ)
    {q : Vec4} (hq : q∈S.U_shell) (w : Vec4) :
    fderiv ℝ (fun z=>S.tangentProj4 z w) q (stationaryTorusGen4 a b q)=
      stationaryTorusGen4 a b (S.tangentProj4 q w)-S.tangentProj4 q (stationaryTorusGen4 a b w) := by
  let ν:=S.gradR4
  let K:=nativeTorusGeneratorCLM4 a b
  have hν:=((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp))
  have hP := (hasFDerivAt_const w q).sub
    ((hν.hasFDerivAt.inner ℝ (hasFDerivAt_const w q)).smul hν.hasFDerivAt)
  change HasFDerivAt (fun z=>S.tangentProj4 z w) _ q at hP
  rw [hP.fderiv,zero_sub]
  simp only [_root_.neg_apply,_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply,nativeNormal_torus_deriv4 S a b hq,_root_.zero_apply,inner_zero_right,zero_add]
  simp_rw [←nativeTorusGeneratorCLM_apply4 a b]
  change - (⟪ν q,w⟫_ℝ • K (ν q)+⟪K (ν q),w⟫_ℝ • ν q)=
    K (S.tangentProj4 q w)-S.tangentProj4 q (K w)
  unfold CompactT2HorizonShell3.tangentProj4
  rw [map_sub,map_smul,show ⟪K (ν q),w⟫_ℝ= -⟪ν q,K w⟫_ℝ from by simp only [K,nativeTorusGeneratorCLM_apply4]; exact nativeTorusGeneratorCLM_skew4 a b _ _,neg_smul]
  abel

lemma nativeProductTorus_reference_bracket4 (S : CompactT2HorizonShell3) (a b : ℝ) (w : Vec4)
    (p : ℝ×Vec4) (hp : p.2∈S.U_shell) :
    VectorField.lieBracket ℝ (nativeProductTorus4 a b) (nativeReferenceProductDirection4 S w) p=
      -nativeReferenceProductDirection4 S (stationaryTorusGen4 a b w) p := by
  let h:=fun q : Vec4=>⟪S.gradR4 q,w⟫_ℝ
  let P:=fun q : Vec4=>S.tangentProj4 q w
  have hν := ((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds hp)).differentiableAt (by simp))
  have hh : DifferentiableAt ℝ h p.2 := hν.inner ℝ (differentiableAt_const w)
  have hP : DifferentiableAt ℝ P p.2 := by
    have hP' := (((tangentProj4CLM_smooth S).clm_apply (contDiffOn_const (c:=w))).contDiffAt (S.isOpen_shell.mem_nhds hp)).differentiableAt (by simp)
    simpa only [P,tangentProj4CLM_apply] using hP'
  have hS : HasFDerivAt (fun z : ℝ×Vec4=>z.1*h z.2)
      (p.1 • ((fderiv ℝ h p.2).comp (ContinuousLinearMap.snd ℝ ℝ Vec4))+
        h p.2 • ContinuousLinearMap.fst ℝ ℝ Vec4) p :=
    (ContinuousLinearMap.fst ℝ ℝ Vec4).hasFDerivAt.fun_mul (hh.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ Vec4).hasFDerivAt)
  have hU : HasFDerivAt (nativeReferenceProductDirection4 S w) _
      p := hS.prodMk (hP.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ Vec4).hasFDerivAt)
  have hh' : fderiv ℝ h p.2 (stationaryTorusGen4 a b p.2)= -⟪S.gradR4 p.2,stationaryTorusGen4 a b w⟫_ℝ := by
    unfold h
    rw [(hν.hasFDerivAt.inner ℝ (hasFDerivAt_const w p.2)).fderiv,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,_root_.zero_apply,inner_zero_right,zero_add,
      nativeNormal_torus_deriv4 S a b hp,nativeTorusGeneratorCLM_skew4]
  unfold VectorField.lieBracket
  rw [hU.fderiv,nativeProductTorus_deriv4]
  simp only [ContinuousLinearMap.prod_apply,_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',nativeProductTorus4,nativeReferenceProductDirection4,
    smul_eq_mul,hh',mul_zero,add_zero]
  change (p.1*(-⟪S.gradR4 p.2,stationaryTorusGen4 a b w⟫_ℝ),
    fderiv ℝ P p.2 (stationaryTorusGen4 a b p.2))-(0,stationaryTorusGen4 a b (P p.2))=_
  rw [nativeTangentProjection_torus_deriv4 S a b hp]
  ext <;> simp [P]

lemma nativeEulerRadial_push4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) :
    fderiv ℝ (nativeCollarCoordinates4 S g) X (nativeEulerRadial4 S X)=
      nativeProductEuler4 (nativeCollarCoordinates4 S g X) := by
  have h := nativeCollarCoordinates_boost_deriv5 D hx (S.gradR4 X)
  have he : calibratedBoostSpatial4 S X (collingFactor4 S g X) (calR4 S g X)
      (fderiv ℝ (collingFactor4 S g) X) (S.gradR4 X)=nativeEulerRadial4 S X := by
    unfold calibratedBoostSpatial4 nativeEulerRadial4
    rw [←tangentProj4CLM_apply,tangentProj4CLM_normal S hx,S.inner_gradR4_self hx,mul_one,map_zero,
      mul_zero,add_zero,zero_add]
    congr 1
    unfold calR4
    field_simp [(collingFactor4_pos S g X).ne']
  rw [he,S.inner_gradR4_self hx,mul_one,retractSection_normal_deriv5 S hx] at h
  exact h

lemma nativeReferenceSpatialDirection_euler_commute4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) (w : Vec4) :
    VectorField.lieBracket ℝ (nativeEulerRadial4 S) (nativeReferenceSpatialDirection4 S g w) X=0 := by
  have h0 := ((S.smooth_r.smul S.contDiffOn_gradR4).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  have h1 := (((nativeReferenceSpatialDirection_smooth4 D w).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp))
  have h2 : DifferentiableAt ℝ nativeProductEuler4 (nativeCollarCoordinates4 S g X) :=
    (differentiableAt_fst.prodMk (differentiableAt_const (0:Vec4)))
  have hp : nativeCollarCoordinates4 S g X∈((univ : Set ℝ)×ˢ S.U_shell) :=
    ⟨mem_univ _,(retractSection_mem S hx).1⟩
  have h3 := (((nativeReferenceProductDirection_smooth4 S w).contDiffAt ((isOpen_univ.prod S.isOpen_shell).mem_nhds hp)).differentiableAt (by simp))
  have he := nativeRelatedLieBracket5 (X:=nativeEulerRadial4 S) (Y:=nativeReferenceSpatialDirection4 S g w) S.isOpen_shell (nativeCollarCoordinates_smooth5 D) hx h0 h1 h2 h3
    (fun _ hz=>nativeEulerRadial_push4 D hz) (fun _ hz=>nativeReferenceSpatialDirection_push4 D hz w)
  rw [nativeProductEuler_reference_bracket4 S w _ hp.2] at he
  have h := DFunLike.congr_fun (nativeCalibratedRay_deriv_left_inverse4 D hx)
    (VectorField.lieBracket ℝ (nativeEulerRadial4 S) (nativeReferenceSpatialDirection4 S g w) X)
  rw [ContinuousLinearMap.comp_apply,he,map_zero,ContinuousLinearMap.id_apply] at h
  exact h.symm

lemma nativeReferenceSpatialDirection_torus_commutator4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell)
    (a b : ℝ) (w : Vec4) :
    VectorField.lieBracket ℝ (stationaryTorusGen4 a b) (nativeReferenceSpatialDirection4 S g w) X=
      -nativeReferenceSpatialDirection4 S g (stationaryTorusGen4 a b w) X := by
  have h0 := (stationaryTorusGen4_smooth5 a b).differentiable (by simp) X
  have h1 := (((nativeReferenceSpatialDirection_smooth4 D w).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp))
  have h2 : DifferentiableAt ℝ (nativeProductTorus4 a b) (nativeCollarCoordinates4 S g X) :=
    (differentiableAt_const (0:ℝ)).prodMk (((stationaryTorusGen4_smooth5 a b).differentiable (by simp) _).comp _
      differentiableAt_snd)
  have hp : nativeCollarCoordinates4 S g X∈((univ : Set ℝ)×ˢ S.U_shell) :=
    ⟨mem_univ _,(retractSection_mem S hx).1⟩
  have h3 := (((nativeReferenceProductDirection_smooth4 S w).contDiffAt ((isOpen_univ.prod S.isOpen_shell).mem_nhds hp)).differentiableAt (by simp))
  have he := nativeRelatedLieBracket5 S.isOpen_shell (nativeCollarCoordinates_smooth5 D) hx h0 h1 h2 h3
    (fun _ hz=>nativeCollarCoordinates_drift5 D hz a b) (fun _ hz=>nativeReferenceSpatialDirection_push4 D hz w)
  rw [nativeProductTorus_reference_bracket4 S a b w _ hp.2,
    ←nativeReferenceSpatialDirection_push4 D hx (stationaryTorusGen4 a b w),←map_neg] at he
  have h := DFunLike.congr_fun (nativeCalibratedRay_deriv_left_inverse4 D hx)
    (VectorField.lieBracket ℝ (stationaryTorusGen4 a b) (nativeReferenceSpatialDirection4 S g w) X)
  have h' := DFunLike.congr_fun (nativeCalibratedRay_deriv_left_inverse4 D hx)
    (-nativeReferenceSpatialDirection4 S g (stationaryTorusGen4 a b w) X)
  rw [ContinuousLinearMap.comp_apply,he,ContinuousLinearMap.id_apply] at h
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at h'
  exact h.symm.trans h'

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

