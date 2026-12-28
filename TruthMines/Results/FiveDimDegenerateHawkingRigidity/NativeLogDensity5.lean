/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeRayJacobian5
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.LocalDivergence

@[expose] public noncomputable section

open Filter Finset Function Matrix Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeNormalJacobian4 (S : CompactT2HorizonShell3) (X : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  nativeFrameMatrix4 (fderiv ℝ S.gradR4 X)

lemma nativeNormalJacobian_reference4 (S : CompactT2HorizonShell3) {X : Vec4} (hX : X∈S.U_shell) :
    nativeNormalJacobian4 S (retractSection S X)*nativeSpatialReferenceMatrix4 S X=nativeNormalJacobian4 S X := by
  unfold nativeNormalJacobian4 nativeSpatialReferenceMatrix4
  rw [←nativeFrameMatrix_mul4]
  congr 1
  ext w i
  simp only [ContinuousLinearMap.comp_apply,nativeSpatialReferenceCLM_apply4,map_add,map_smul,
    gradR4_deriv_retract5 S hX]
  have hn : S.gradR4 X=S.gradR4 (retractSection S X) := gradR4_retract_eq S hX
  rw [hn,gradR4_normal_deriv5 S (retractSection_mem S hX).1,
    smul_zero,add_zero]

lemma nativeSpatialReference_inv4 (S : CompactT2HorizonShell3) {X : Vec4} (hX : X∈S.U_shell) :
    nativeSpatialReferenceMatrix4 S X=(nativeRayJacobianMatrix4 S X)⁻¹ := by
  have h:=congrArg (fun M=> (nativeRayJacobianMatrix4 S X)⁻¹*M) (nativeRayJacobian_matrix_inverse4 S hX)
  rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (nativeRayJacobian_det4 S hX).1),
    Matrix.one_mul,Matrix.mul_one] at h
  exact h

lemma nativeRayJacobian_normal_deriv4 (S : CompactT2HorizonShell3) {X : Vec4} (hX : X∈S.U_shell) (i j : Fin 4) :
    fderiv ℝ (fun z=>nativeRayJacobianMatrix4 S z i j) X (S.gradR4 X)=
      nativeNormalJacobian4 S (retractSection S X) i j := by
  let f:=fun q : Vec4=>nativeNormalJacobian4 S q i j
  have hs : ContDiffOn ℝ ∞ f S.U_shell :=
    (proj4CLM i).contDiff.comp_contDiffOn
      ((S.contDiffOn_gradR4.fderiv_of_isOpen S.isOpen_shell (by simp)).clm_apply contDiffOn_const)
  have hR := ((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)
  have hf := ((hs.contDiffAt (S.isOpen_shell.mem_nhds (retractSection_mem S hX).1)).differentiableAt (by simp))
  have hD : fderiv ℝ (f ∘ retractSection S) X (S.gradR4 X)=0 := by
    rw [fderiv_comp X hf hR,ContinuousLinearMap.comp_apply,retractSection_normal_deriv5 S hX,map_zero]
  have hr := ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp))
  have he : (fun z=>nativeRayJacobianMatrix4 S z i j)=(fun z=>basisVec4 j i+S.r_fn z*(f ∘ retractSection S) z) := by
    funext z
    change nativeRayJacobianCLM4 S z (basisVec4 j) i=_
    simp only [nativeRayJacobianCLM_apply4,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,f,Function.comp_apply,
      nativeNormalJacobian4,nativeFrameMatrix4]
  have hh := ((hr.hasFDerivAt.fun_mul (hf.comp X hR).hasFDerivAt).const_add (basisVec4 j i)).fderiv
  rw [he,hh,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
    hD,radialGradient_dot,S.inner_gradR4_self hX]
  simp [f]

lemma nativeRayJacobian_det_normal4 (S : CompactT2HorizonShell3) {X : Vec4} (hX : X∈S.U_shell) :
    fderiv ℝ (fun z=>(nativeRayJacobianMatrix4 S z).det) X (S.gradR4 X)=
      (nativeRayJacobianMatrix4 S X).det*∑ i : Fin 4,nativeNormalJacobian4 S X i i := by
  let J:=nativeRayJacobianMatrix4 S
  let A:=nativeSpatialReferenceMatrix4 S X
  let N:=nativeNormalJacobian4 S (retractSection S X)
  have hd (i j : Fin 4) := ((nativeRayJacobian_smooth4 S i j).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)
  have h := ManifoldDivergence.hasFDerivWithinAt_det (s:=Set.univ)
    (fun i j=>(hd i j).hasFDerivAt.hasFDerivWithinAt) (isUnit_iff_ne_zero.mpr (nativeRayJacobian_det4 S hX).1)
  have he := (hasFDerivWithinAt_univ.mp h).fderiv
  rw [he]
  simp only [_root_.smul_apply,_root_.sum_apply,smul_eq_mul,nativeRayJacobian_normal_deriv4 S hX,
    ←nativeSpatialReference_inv4 S hX]
  change (J X).det*(∑ i,∑ j,A i j*N j i)=_
  congr 1
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Fin 4,(N*A) j j := Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun i _=>mul_comm _ _
    _ = _ := by rw [nativeNormalJacobian_reference4 S hX]

def nativeSignedShell4 (S : CompactT2HorizonShell3) : Set Vec4 :=
  {X∈S.U_shell | S.r_fn X≠0}

lemma nativeSignedShell_open4 (S : CompactT2HorizonShell3) :
    IsOpen (nativeSignedShell4 S) :=
  S.smooth_r.continuousOn.isOpen_inter_preimage S.isOpen_shell isOpen_compl_singleton

/-- Logarithmic product density pulled back to the actual open
Euclidean shell. The reference angular measure is the ambient
Euclidean surface measure, not a polar-coordinate proxy. -/
def nativeLogDensity4 (S : CompactT2HorizonShell3) (X : Vec4) : ℝ :=
  |S.r_fn X*(nativeRayJacobianMatrix4 S X).det|⁻¹

lemma nativeLogDensity_pos4 (S : CompactT2HorizonShell3) {X : Vec4} (hX : X∈nativeSignedShell4 S) :
    0<nativeLogDensity4 S X :=
  inv_pos.mpr (abs_pos.mpr (mul_ne_zero hX.2 (nativeRayJacobian_det4 S hX.1).1))

lemma nativeLogDensity_smooth4 (S : CompactT2HorizonShell3) :
    ContDiffOn ℝ ∞ (nativeLogDensity4 S) (nativeSignedShell4 S) := by
  have hF := (S.smooth_r.mul (Coordinate.smooth_det (nativeRayJacobian_smooth4 S))).mono
    (show nativeSignedShell4 S⊆S.U_shell from fun _ h=>h.1)
  have hn (X : Vec4) (hX : X∈nativeSignedShell4 S) :
      S.r_fn X*(nativeRayJacobianMatrix4 S X).det≠0 :=
    mul_ne_zero hX.2 (nativeRayJacobian_det4 S hX.1).1
  exact (hF.abs hn).inv fun X hX=>abs_ne_zero.mpr (hn X hX)

lemma invAbs_directional4 {f : Vec4→ℝ} {X : Vec4} (hf : DifferentiableAt ℝ f X) (hn : f X≠0) (v : Vec4) :
    fderiv ℝ (fun z=>|f z|⁻¹) X v=-(|f X|⁻¹)*(fderiv ℝ f X v/f X) := by
  rcases hn.lt_or_gt with hneg | hpos
  · have ha := hf.hasFDerivAt.abs_of_neg hneg
    have hi := (hasDerivAt_inv (abs_ne_zero.mpr hn)).comp_hasFDerivAt X ha
    change HasFDerivAt (fun z=>|f z|⁻¹) _ X at hi
    rw [hi.fderiv,_root_.smul_apply,_root_.neg_apply,smul_eq_mul,abs_of_neg hneg]
    field_simp
  · have ha := hf.hasFDerivAt.abs_of_pos hpos
    have hi := (hasDerivAt_inv (abs_ne_zero.mpr hn)).comp_hasFDerivAt X ha
    change HasFDerivAt (fun z=>|f z|⁻¹) _ X at hi
    rw [hi.fderiv,_root_.smul_apply,smul_eq_mul,abs_of_pos hpos]
    field_simp

lemma nativeLogDensity_normal_deriv4 (S : CompactT2HorizonShell3) {X : Vec4} (hX : X∈nativeSignedShell4 S) :
    fderiv ℝ (nativeLogDensity4 S) X (S.gradR4 X)=
      -(nativeLogDensity4 S X)*(1/S.r_fn X+∑ i : Fin 4,nativeNormalJacobian4 S X i i) := by
  have hr := ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hX.1)).differentiableAt (by simp))
  have hd := (((Coordinate.smooth_det (nativeRayJacobian_smooth4 S)).contDiffAt
    (S.isOpen_shell.mem_nhds hX.1)).differentiableAt (by simp))
  have hn := (nativeRayJacobian_det4 S hX.1).1
  have hF : DifferentiableAt ℝ (fun z=>S.r_fn z*(nativeRayJacobianMatrix4 S z).det) X := hr.mul hd
  unfold nativeLogDensity4
  rw [invAbs_directional4 hF (mul_ne_zero hX.2 hn),fderiv_fun_mul hr hd,
    _root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,radialGradient_dot,
    S.inner_gradR4_self hX.1,nativeRayJacobian_det_normal4 S hX.1]
  congr 1
  field_simp [hX.2,hn]
  ring

def nativeEulerRadial4 (S : CompactT2HorizonShell3) (X : Vec4) : Vec4 :=
  S.r_fn X • S.gradR4 X

def nativeDivergence4 (Z : Vec4→Vec4) (X : Vec4) : ℝ :=
  ∑ i : Fin 4,fderiv ℝ (fun z=>Z z i) X (basisVec4 i)

lemma nativeDivergence_density_mul4 {f : Vec4→ℝ} {Z : Vec4→Vec4} {X : Vec4}
    (hf : DifferentiableAt ℝ f X) (hZ : ∀ i : Fin 4,DifferentiableAt ℝ (fun z=>Z z i) X) :
    nativeDivergence4 (fun z=>f z • Z z) X=
      fderiv ℝ f X (Z X)+f X*nativeDivergence4 Z X := by
  have h (i : Fin 4) : fderiv ℝ (fun z=>f z*Z z i) X (basisVec4 i)=
      Z X i*fderiv ℝ f X (basisVec4 i)+f X*fderiv ℝ (fun z=>Z z i) X (basisVec4 i) := by
    rw [fderiv_fun_mul hf (hZ i)]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring
  change (∑ i : Fin 4,fderiv ℝ (fun z=>f z*Z z i) X (basisVec4 i))=_
  simp_rw [h,Finset.sum_add_distrib,←Finset.mul_sum]
  have he : (∑ i,Z X i*fderiv ℝ f X (basisVec4 i))=fderiv ℝ f X (Z X) := by
    conv_rhs=>rw [vec4_eq_sum_basis (Z X),map_sum]
    simp [map_smul,smul_eq_mul]
  rw [he]
  rfl

lemma nativeEulerRadial_div4 (S : CompactT2HorizonShell3) {X : Vec4} (hX : X∈S.U_shell) :
    nativeDivergence4 (nativeEulerRadial4 S) X=1+S.r_fn X*∑ i : Fin 4,nativeNormalJacobian4 S X i i := by
  have hr := ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp))
  have hn (i : Fin 4) : DifferentiableAt ℝ (fun z=>S.gradR4 z i) X :=
    (((proj4CLM i).contDiff.comp_contDiffOn S.contDiffOn_gradR4).contDiffAt
      (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)
  have hP (i : Fin 4) : fderiv ℝ (fun z=>S.gradR4 z i) X (basisVec4 i)=nativeNormalJacobian4 S X i i := by
    change fderiv ℝ ((proj4CLM i : Vec4→ℝ) ∘ S.gradR4) X (basisVec4 i)=_
    rw [fderiv_comp X (proj4CLM i).differentiableAt
      ((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv]
    rfl
  unfold nativeEulerRadial4
  rw [nativeDivergence_density_mul4 hr hn,radialGradient_dot,S.inner_gradR4_self hX]
  unfold nativeDivergence4
  simp_rw [hP]

/-- The reference logarithmic density makes the exact Euler radial
field divergence-free. The cancellation uses the true normal-ray
Jacobian and the signed shell geometry, so neither a polar frame nor
a radial volume approximation is required. -/
theorem nativeLogDensity_radial_div_zero4 (S : CompactT2HorizonShell3) {X : Vec4}
    (hX : X∈nativeSignedShell4 S) :
    nativeDivergence4 (fun z=>nativeLogDensity4 S z • nativeEulerRadial4 S z) X=0 := by
  have hμ := ((nativeLogDensity_smooth4 S).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hX)).differentiableAt (by simp)
  have hD : ContDiffOn ℝ ∞ (nativeEulerRadial4 S) S.U_shell := S.smooth_r.smul S.contDiffOn_gradR4
  have hd (i : Fin 4) : DifferentiableAt ℝ (fun z=>nativeEulerRadial4 S z i) X :=
    (((proj4CLM i).contDiff.comp_contDiffOn hD).contDiffAt
      (S.isOpen_shell.mem_nhds hX.1)).differentiableAt (by simp)
  rw [nativeDivergence_density_mul4 hμ hd,nativeEulerRadial_div4 S hX.1,nativeEulerRadial4,map_smul,smul_eq_mul,
    nativeLogDensity_normal_deriv4 S hX]
  field_simp [hX.2]
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
