/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceCovector5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma gradR4_normal_deriv5 (S : CompactT2HorizonShell3) {X : Vec4} (hX : X∈S.U_shell) :
    fderiv ℝ S.gradR4 X (S.gradR4 X)=0 := by
  ext i
  have h := radialConstant_normal_deriv S ((proj4CLM i).contDiff.comp_contDiffOn S.contDiffOn_gradR4)
    (fun X hX=>congrArg (fun v : Vec4=>v i) (gradR4_retract_eq S hX).symm) hX
  change fderiv ℝ ((proj4CLM i : Vec4→ℝ) ∘ S.gradR4) X (S.gradR4 X)=0 at h
  rw [fderiv_comp X (proj4CLM i).differentiableAt
    ((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv] at h
  exact h

lemma gradR4_deriv_retract5 (S : CompactT2HorizonShell3) {X : Vec4} (hX : X∈S.U_shell) :
    fderiv ℝ S.gradR4 X=(fderiv ℝ S.gradR4 (retractSection S X)).comp (fderiv ℝ (retractSection S) X) := by
  have hR := (((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)).hasFDerivAt
  have hG := ((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds (retractSection_mem S hX).1)).differentiableAt (by simp)).hasFDerivAt
  have h:=hG.comp X hR
  have he : S.gradR4 ∘ retractSection S=ᶠ[𝓝 X] S.gradR4 := by
    filter_upwards [S.isOpen_shell.mem_nhds hX] with z hz
    exact (gradR4_retract_eq S hz).symm
  exact (h.congr_of_eventuallyEq he.symm).fderiv

def nativeSpatialReferenceCLM4 (S : CompactT2HorizonShell3) (X : Vec4) : Vec4→L[ℝ] Vec4 :=
  fderiv ℝ (retractSection S) X+(fderiv ℝ S.r_fn X).smulRight (S.gradR4 X)

def nativeRayJacobianCLM4 (S : CompactT2HorizonShell3) (X : Vec4) : Vec4→L[ℝ] Vec4 :=
  ContinuousLinearMap.id ℝ Vec4+S.r_fn X • fderiv ℝ S.gradR4 (retractSection S X)

lemma nativeSpatialReferenceCLM_apply4 (S : CompactT2HorizonShell3) (X w : Vec4) :
    nativeSpatialReferenceCLM4 S X w=fderiv ℝ (retractSection S) X w+
      ⟪S.gradR4 X,w⟫_ℝ • S.gradR4 X := by
  simp [nativeSpatialReferenceCLM4,radialGradient_dot]

lemma nativeRayJacobianCLM_apply4 (S : CompactT2HorizonShell3) (X w : Vec4) :
    nativeRayJacobianCLM4 S X w=w+S.r_fn X • fderiv ℝ S.gradR4 (retractSection S X) w := by
  simp [nativeRayJacobianCLM4]

/-- The reference retraction differential augmented by the true unit
normal is exactly inverse to the normal-ray Jacobi map. This holds
throughout the full signed shell, including both axes. -/
theorem nativeRayJacobian_inverse4 (S : CompactT2HorizonShell3) {X : Vec4}
    (hX : X∈S.U_shell) :
    (nativeRayJacobianCLM4 S X).comp (nativeSpatialReferenceCLM4 S X)=ContinuousLinearMap.id ℝ Vec4 := by
  let q:=retractSection S X
  have hq:=retractSection_mem S hX
  have hn : S.gradR4 X=S.gradR4 q := gradR4_retract_eq S hX
  have hr := ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)).hasFDerivAt
  have hR := ((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)
  have hG := ((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
  have h := hR.hasFDerivAt.add (hr.smul (hG.comp X hR.hasFDerivAt))
  have he : (fun z=>retractSection S z+S.r_fn z • S.gradR4 (retractSection S z))=ᶠ[𝓝 X] id := by
    filter_upwards [S.isOpen_shell.mem_nhds hX] with z hz
    exact S.retract_ray_eq z hz
  change HasFDerivAt (fun z=>retractSection S z+S.r_fn z • S.gradR4 (retractSection S z)) _ X at h
  ext w i
  have hh:=DFunLike.congr_fun ((h.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id X)) w
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply,ContinuousLinearMap.id_apply,radialGradient_dot] at hh
  simp only [ContinuousLinearMap.comp_apply,nativeRayJacobianCLM_apply4,nativeSpatialReferenceCLM_apply4,
    ContinuousLinearMap.id_apply,map_add,map_smul]
  rw [hn,gradR4_normal_deriv5 S hq.1,smul_zero,add_zero]
  rw [hn] at hh
  exact congrArg (fun v : Vec4=>v i) (by simpa [q,add_assoc] using hh)

def nativeFrameMatrix4 (L : Vec4→L[ℝ] Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j=>L (basisVec4 j) i

lemma nativeFrameMatrix_mul4 (L M : Vec4→L[ℝ] Vec4) :
    nativeFrameMatrix4 (L.comp M)=nativeFrameMatrix4 L*nativeFrameMatrix4 M := by
  ext i j
  rw [Matrix.mul_apply]
  change (L (M (basisVec4 j))) i=∑ s,(L (basisVec4 s)) i*(M (basisVec4 j)) s
  conv_lhs=>rw [vec4_eq_sum_basis (M (basisVec4 j)),map_sum]
  simp only [map_smul,piLp_sum_apply,PiLp.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun s _=>mul_comm _ _

lemma nativeFrameMatrix_id4 : nativeFrameMatrix4 (ContinuousLinearMap.id ℝ Vec4)=1 := by
  ext i j
  simp [nativeFrameMatrix4,basisVec4,EuclideanSpace.single,Matrix.one_apply]

def nativeRayJacobianMatrix4 (S : CompactT2HorizonShell3) (X : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  nativeFrameMatrix4 (nativeRayJacobianCLM4 S X)

def nativeSpatialReferenceMatrix4 (S : CompactT2HorizonShell3) (X : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  nativeFrameMatrix4 (nativeSpatialReferenceCLM4 S X)

lemma nativeRayJacobian_matrix_inverse4 (S : CompactT2HorizonShell3) {X : Vec4} (hX : X∈S.U_shell) :
    nativeRayJacobianMatrix4 S X*nativeSpatialReferenceMatrix4 S X=1 := by
  unfold nativeRayJacobianMatrix4 nativeSpatialReferenceMatrix4
  rw [←nativeFrameMatrix_mul4,nativeRayJacobian_inverse4 S hX,nativeFrameMatrix_id4]

lemma nativeRayJacobian_det4 (S : CompactT2HorizonShell3) {X : Vec4} (hX : X∈S.U_shell) :
    (nativeRayJacobianMatrix4 S X).det≠0 ∧ (nativeSpatialReferenceMatrix4 S X).det≠0 := by
  have h:=congrArg Matrix.det (nativeRayJacobian_matrix_inverse4 S hX)
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact mul_ne_zero_iff.mp (h.trans_ne one_ne_zero)

lemma nativeRayJacobian_smooth4 (S : CompactT2HorizonShell3) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun X=>nativeRayJacobianMatrix4 S X i j) S.U_shell := by
  change ContDiffOn ℝ ∞ (fun X=>nativeRayJacobianCLM4 S X (basisVec4 j) i) S.U_shell
  simp_rw [nativeRayJacobianCLM_apply4]
  exact (proj4CLM i).contDiff.comp_contDiffOn (contDiffOn_const.add
    (S.smooth_r.smul ((((S.contDiffOn_gradR4.fderiv_of_isOpen S.isOpen_shell (by simp)).comp
      (retractSection_smooth S) (fun _ h=>(retractSection_mem S h).1)).clm_apply contDiffOn_const))))

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
