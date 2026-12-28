/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceSpatialBrackets5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceDensityChange5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleLieCommutator5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeReferenceSpatialDirection_zero4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (X : Vec4) :
    nativeReferenceSpatialDirection4 S g 0 X=0 := by
  unfold nativeReferenceSpatialDirection4 nativeReferenceProductDirection4
  simp [CompactT2HorizonShell3.tangentProj4,show ((0:ℝ),(0:Vec4))=0 from rfl]

lemma nativeReferenceBase_zero4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ) :
    nativeReferenceBase4 S g a b 0=fun X=>-(calR4 S g X)⁻¹ • stationaryTorusGen4 a b X := by
  funext X
  rw [nativeReferenceBase_eq4]
  have h:proj4 (basisVec5 0)=0 := by ext j; fin_cases j <;> simp [proj4,mkVec4,basisVec5,EuclideanSpace.single]
  rw [h,nativeReferenceSpatialDirection_zero4,zero_sub,←neg_smul]
  simp [basisVec5,EuclideanSpace.single,one_div]

lemma nativeReferenceBase_succ4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ) (j : Fin 4) :
    nativeReferenceBase4 S g a b j.succ=nativeReferenceSpatialDirection4 S g (basisVec4 j) := by
  funext X
  rw [nativeReferenceBase_eq4]
  have hp : proj4 (basisVec5 j.succ)=basisVec4 j := by
    ext i; fin_cases j <;> fin_cases i <;> simp [proj4,mkVec4,basisVec5,basisVec4,EuclideanSpace.single]
  have h0 : basisVec5 j.succ 0=0 := by fin_cases j <;> simp [basisVec5,EuclideanSpace.single]
  rw [hp,h0,zero_div,zero_smul,sub_zero]

lemma nativeReferenceSpin_zero4 {n : ℕ} (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ) :
    nativeReferenceSpin4 (n:=n) S g a b 0=fun X=>(calR4 S g X)⁻¹ •
      nativeTensorSlotCLM5 (nativeRotationGenerator5 a b) := by
  funext X
  unfold nativeReferenceSpin4
  rw [nativeReferenceDerivativeMatrix_time_entry5]
  simp [basisVec5,EuclideanSpace.single,one_div]

lemma nativeReferenceSpin_succ4 {n : ℕ} (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ) (j : Fin 4) :
    nativeReferenceSpin4 (n:=n) S g a b j.succ=0 := by
  funext X
  unfold nativeReferenceSpin4
  rw [nativeReferenceDerivativeMatrix_time_entry5]
  have h : basisVec5 j.succ 0=0 := by fin_cases j <;> simp [basisVec5,EuclideanSpace.single]
  change _=(0:NativeTensorFibre5 n→L[ℝ]NativeTensorFibre5 n)
  rw [h,zero_div]
  exact zero_smul ℝ (nativeTensorSlotCLM5 (n:=n) (nativeRotationGenerator5 a b))

lemma nativeInv_deriv_direction4 {ρ : Vec4→ℝ} {x v : Vec4}
    (hρ : DifferentiableAt ℝ ρ x) (hr : ρ x≠0) :
    fderiv ℝ (fun z=>(ρ z)⁻¹) x v=-((ρ x)⁻¹)^2*fderiv ℝ ρ x v := by
  have h: HasFDerivAt (fun z=>(ρ z)⁻¹) _ x:=(hasDerivAt_inv hr).comp_hasFDerivAt x hρ.hasFDerivAt
  rw [h.fderiv]
  simp only [_root_.smul_apply,smul_eq_mul]
  field_simp [hr]

lemma nativeCalR_euler_deriv4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) :
    fderiv ℝ (calR4 S g) X (nativeEulerRadial4 S X)=calR4 S g X := by
  have hρ:=(((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hR:=(((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (nativeCollarCoordinates4 S g) X=_ := (hρ.prodMk hR).fderiv
  have h:=nativeEulerRadial_push4 D hx
  rw [he,ContinuousLinearMap.prod_apply] at h
  exact congrArg Prod.fst h

lemma nativeEulerRadial_torus_commute4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) (a b : ℝ) :
    VectorField.lieBracket ℝ (nativeEulerRadial4 S) (stationaryTorusGen4 a b) X=0 := by
  have h0 : DifferentiableAt ℝ (nativeEulerRadial4 S) X := ((S.smooth_r.smul S.contDiffOn_gradR4).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  have h1 := (stationaryTorusGen4_smooth5 a b).differentiable (by simp) X
  have h2 : DifferentiableAt ℝ nativeProductEuler4 (nativeCollarCoordinates4 S g X) :=
    (differentiableAt_fst.prodMk (differentiableAt_const (0:Vec4)))
  have h3 : DifferentiableAt ℝ (nativeProductTorus4 a b) (nativeCollarCoordinates4 S g X) :=
    (differentiableAt_const (0:ℝ)).prodMk (((stationaryTorusGen4_smooth5 a b).differentiable (by simp) _).comp _ differentiableAt_snd)
  have hbr (p:ℝ×Vec4) : VectorField.lieBracket ℝ nativeProductEuler4 (nativeProductTorus4 a b) p=0 := by
    unfold VectorField.lieBracket
    rw [nativeProductEuler_deriv4,nativeProductTorus_deriv4]
    ext i <;> simp [nativeProductEuler4,nativeProductTorus4,stationaryTorusGen4,mkVec4]
    fin_cases i <;> rfl
  have he := nativeRelatedLieBracket5 S.isOpen_shell (nativeCollarCoordinates_smooth5 D) hx h0 h1 h2 h3
    (fun _ hz=>nativeEulerRadial_push4 D hz) (fun _ hz=>nativeCollarCoordinates_drift5 D hz a b)
  rw [hbr] at he
  have h := DFunLike.congr_fun (nativeCalibratedRay_deriv_left_inverse4 D hx)
    (VectorField.lieBracket ℝ (nativeEulerRadial4 S) (stationaryTorusGen4 a b) X)
  rw [ContinuousLinearMap.comp_apply,he,map_zero,ContinuousLinearMap.id_apply] at h
  exact h.symm

/-- The singular temporal reference direction and the angular frame
have exactly the rotation commutator plus the bounded normal
coefficient. The genuine stationary tensor spin action is part
of the identity. -/
theorem nativeReferenceTime_spatial_commutator4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {f : Vec4→NativeTensorFibre5 n} {X : Vec4} (hx : X∈nativeSignedShell4 S)
    (hf : ContDiffAt ℝ ∞ f X) (w : Vec4) :
    let V:=nativeReferenceBase4 S g Ω₁ Ω₂ 0
    let A:=nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂ 0
    let U:=nativeReferenceSpatialDirection4 S g w
    nativeBundleDirectional4 V A (nativeBundleDirectional4 U (fun _=>0) f) X-
      nativeBundleDirectional4 U (fun _=>0) (nativeBundleDirectional4 V A f) X=
      (calR4 S g X)⁻¹ • nativeBundleDirectional4
        (nativeReferenceSpatialDirection4 S g (stationaryTorusGen4 Ω₁ Ω₂ w)) (fun _=>0) f X+
      ⟪S.gradR4 (retractSection S X),w⟫_ℝ • nativeBundleDirectional4 V A f X := by
  intro V A U
  let ρ:=calR4 S g
  let h:=⟪S.gradR4 (retractSection S X),w⟫_ℝ
  let T:=stationaryTorusGen4 Ω₁ Ω₂
  let K:=nativeTensorSlotCLM5 (n:=n) (nativeRotationGenerator5 Ω₁ Ω₂)
  have hdρ : DifferentiableAt ℝ ρ X :=
    ((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp)
  have hρ : ρ X≠0:=div_ne_zero hx.2 (collingFactor4_pos S g X).ne'
  have hdV:=(((nativeReferenceBase_smooth4 D 0).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by simp))
  have hdA:=(((nativeReferenceSpin_smooth4 (n:=n) D 0).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by simp))
  have hdU:=(((nativeReferenceSpatialDirection_smooth4 D w).contDiffAt (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp))
  have hT: DifferentiableAt ℝ T X:=(stationaryTorusGen4_smooth5 Ω₁ Ω₂).differentiable (by simp) _
  have hV : V=fun z=>-(ρ z)⁻¹ • T z:=nativeReferenceBase_zero4 S g Ω₁ Ω₂
  have hA : A=fun z=>(ρ z)⁻¹ • K:=nativeReferenceSpin_zero4 S g Ω₁ Ω₂
  have hi : fderiv ℝ (fun z=>(ρ z)⁻¹) X (U X)= -h*(ρ X)⁻¹ := by
    rw [nativeInv_deriv_direction4 hdρ hρ,nativeCalR_referenceSpatial_deriv4 D hx.1]
    change -((ρ X)⁻¹)^2*(ρ X*h)=_
    field_simp [hρ]
  have hdi : DifferentiableAt ℝ (fun z=>(ρ z)⁻¹) X:=hdρ.inv hρ
  have hdn : DifferentiableAt ℝ (fun z=>-(ρ z)⁻¹) X:=hdi.neg
  have hbr : VectorField.lieBracket ℝ V U X=
      (ρ X)⁻¹ • nativeReferenceSpatialDirection4 S g (T w) X+h • V X := by
    rw [hV,VectorField.lieBracket_smul_left hdn hT,
      fderiv_fun_neg,_root_.neg_apply,hi,nativeReferenceSpatialDirection_torus_commutator4 D hx.1]
    simp only [neg_neg,neg_smul,smul_neg,smul_smul]
    module
  rw [nativeBundleDirectional_commutator4 hdV hdU hdA (differentiableAt_const _) hf,hbr]
  have hK : (fderiv ℝ A X (U X)) (f X)=(-h*(ρ X)⁻¹) • K (f X) := by
    rw [hA,fderiv_fun_smul hdi (differentiableAt_const K),
      (hasFDerivAt_const K X).fderiv]
    simp only [_root_.smul_apply,smul_zero,zero_add,ContinuousLinearMap.smulRight_apply,hi]
  rw [hK]
  simp only [(hasFDerivAt_const (0:NativeTensorFibre5 n→L[ℝ]NativeTensorFibre5 n) X).fderiv,
    _root_.zero_apply,map_zero,add_zero,sub_zero,
    nativeBundleDirectional4,hA,map_add,map_smul,_root_.smul_apply,smul_add,smul_smul]
  module

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
