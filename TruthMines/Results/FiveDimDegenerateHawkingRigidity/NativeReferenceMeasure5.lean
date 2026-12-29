/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeLogDensity5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.TorusCurvaturePullback5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set MeasureTheory
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing IKFive

lemma nativeReferenceChange_det_spatial5 (S : CompactT2HorizonShell3) (x : Vec5) :
    (nativeReferenceChangeMatrix5 S x).det=(nativeSpatialReferenceMatrix4 S (proj4 x)).det := by
  have h0 (j : Fin 4) : nativeReferenceChangeMatrix5 S x 0 j.succ=0 := by
    change nativeReferenceChangeCLM5 S x (basisVec5 j.succ) 0=0
    rw [nativeReferenceChange_apply5,embed4_5_zero]
    simp [basisVec5,EuclideanSpace.single]
  have h1 : nativeReferenceChangeMatrix5 S x 0 0=1 := by
    change nativeReferenceChangeCLM5 S x (basisVec5 0) 0=1
    rw [nativeReferenceChange_apply5,embed4_5_zero]
    simp [basisVec5,EuclideanSpace.single]
  have he : (nativeReferenceChangeMatrix5 S x).submatrix Fin.succ Fin.succ=nativeSpatialReferenceMatrix4 S (proj4 x) := by
    ext i j
    have hP : proj4 (basisVec5 j.succ)=basisVec4 j := by
      ext k; fin_cases k <;> fin_cases j <;> simp [proj4,mkVec4,basisVec5,basisVec4,EuclideanSpace.single]
    change nativeReferenceChangeCLM5 S x (basisVec5 j.succ) i.succ=
      nativeSpatialReferenceCLM4 S (proj4 x) (basisVec4 j) i
    rw [nativeReferenceChange_apply5,nativeSpatialReferenceCLM_apply4,hP]
    fin_cases i <;> rfl
  rw [ManifoldDivergence.det_blockLowerTriangular _ h0,h1,he,one_mul]

lemma nativeReferenceChange_det_rotation5 (S : CompactT2HorizonShell3) (a b : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    (nativeReferenceChangeMatrix5 S (rotT2_5 a b x)).det=(nativeReferenceChangeMatrix5 S x).det := by
  let R:=nativeFrameMatrix5 (nativeRotationCLM5 a b)
  have hR : R.det≠0 := by
    unfold R
    rw [←nativeRotation_jacobian5]
    have h : jacobianMat5 (rotT2_5 a b) x=rotT2Matrix5 a b := jacobianMat5_rotT2_5_eq_matrix a b x
    rw [h]
    have h1 : rotT2Matrix5 a b*rotT2Matrix5 (-a) (-b)=1 := by
      rw [←rotT2Matrix5_add,add_neg_cancel,add_neg_cancel,rotT2Matrix5_zero]
    have he:=congrArg Matrix.det h1
    rw [Matrix.det_mul,Matrix.det_one] at he
    exact (mul_ne_zero_iff.mp (he.trans_ne one_ne_zero)).1
  have he:=congrArg Matrix.det (nativeReferenceChange_matrix_rotation5 S a b hx)
  change (nativeReferenceChangeMatrix5 S (rotT2_5 a b x)*R).det=(R*nativeReferenceChangeMatrix5 S x).det at he
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm R.det] at he
  exact mul_right_cancel₀ hR he

lemma nativeRayJacobian_det_rotation4 (S : CompactT2HorizonShell3) (a b : ℝ)
    {X : Vec4} (hX : X∈S.U_shell) :
    (nativeRayJacobianMatrix4 S (rotT2_4 a b X)).det=(nativeRayJacobianMatrix4 S X).det := by
  have hx:=embedSection_maps S hX
  have h:=nativeReferenceChange_det_rotation5 S a b hx
  rw [nativeReferenceChange_det_spatial5,nativeReferenceChange_det_spatial5] at h
  simp only [rotT2_5,proj4_embed4_5] at h
  have h1:=congrArg Matrix.det (nativeRayJacobian_matrix_inverse4 S hX)
  have h2:=congrArg Matrix.det (nativeRayJacobian_matrix_inverse4 S (S.rot_invariant_shell a b hX))
  rw [Matrix.det_mul,Matrix.det_one] at h1 h2
  rw [h] at h2
  exact mul_right_cancel₀ (nativeRayJacobian_det4 S hX).2 (h2.trans h1.symm)

/-- The same true logarithmic reference density is invariant under
the full torus, not only the dense one-parameter subgroup. -/
lemma nativeLogDensity_rotation4 (S : CompactT2HorizonShell3) (a b : ℝ)
    {X : Vec4} (hX : X∈S.U_shell) :
    nativeLogDensity4 S (rotT2_4 a b X)=nativeLogDensity4 S X := by
  unfold nativeLogDensity4
  rw [S.rot_invariant_r a b X hX,nativeRayJacobian_det_rotation4 S a b hX]

lemma nativeLogDensity_drift_zero4 (S : CompactT2HorizonShell3) (a b : ℝ)
    {X : Vec4} (hX : X∈nativeSignedShell4 S) :
    fderiv ℝ (nativeLogDensity4 S) X (stationaryTorusGen4 a b X)=0 := by
  have hd : DifferentiableAt ℝ (nativeLogDensity4 S) (rotT2_4 ((0:ℝ)*a) ((0:ℝ)*b) X) := by
    simp only [zero_mul,rotT2_4_zero]
    exact ((nativeLogDensity_smooth4 S).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hX)).differentiableAt (by simp)
  have he:=hd.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rotT2_4_at_zero a b X)
  have h : HasDerivAt (fun t : ℝ=>nativeLogDensity4 S (rotT2_4 (t*a) (t*b) X))
      (fderiv ℝ (nativeLogDensity4 S) X (stationaryTorusGen4 a b X)) 0 := by
    change HasDerivAt (fun t : ℝ=>nativeLogDensity4 S (rotT2_4 (t*a) (t*b) X)) _ 0 at he
    simpa only [zero_mul,rotT2_4_zero] using he
  rw [show (fun t : ℝ=>nativeLogDensity4 S (rotT2_4 (t*a) (t*b) X))=fun _=>nativeLogDensity4 S X from
    funext fun t=>nativeLogDensity_rotation4 S (t*a) (t*b) hX.1] at h
  exact h.unique (hasDerivAt_const (0:ℝ) _)

lemma nativeTorusGen_div_zero4 (a b : ℝ) (X : Vec4) :
    nativeDivergence4 (stationaryTorusGen4 a b) X=0 := by
  unfold nativeDivergence4
  rw [Fin.sum_univ_four]
  have hh (c : ℝ) (j k : Fin 4) (hne : j≠k) :
      fderiv ℝ (fun z=>c*z j) X (basisVec4 k)=0 := by
    have he := ((proj4CLM j).hasFDerivAt (x:=X)).const_mul c
    change HasFDerivAt (fun z=>c*z j) _ X at he
    rw [he.fderiv,_root_.smul_apply,smul_eq_mul]
    simp [proj4CLM,basisVec4,EuclideanSpace.single,hne]
  have hd (i : Fin 4) : fderiv ℝ (fun z=>stationaryTorusGen4 a b z i) X (basisVec4 i)=0 := by
    fin_cases i
    · exact hh (-a) 1 0 (by decide)
    · exact hh a 0 1 (by decide)
    · exact hh (-b) 3 2 (by decide)
    · exact hh b 2 3 (by decide)
  simp only [hd,add_zero]

lemma nativeLogDensity_torus_div_zero4 (S : CompactT2HorizonShell3) (a b : ℝ)
    {X : Vec4} (hX : X∈nativeSignedShell4 S) :
    nativeDivergence4 (fun z=>nativeLogDensity4 S z • stationaryTorusGen4 a b z) X=0 := by
  have hμ := ((nativeLogDensity_smooth4 S).contDiffAt ((nativeSignedShell_open4 S).mem_nhds hX)).differentiableAt (by simp)
  have he (c : ℝ) (j : Fin 4) : DifferentiableAt ℝ (fun z=>c*z j) X :=
    (((proj4CLM j).hasFDerivAt (x:=X)).const_mul c).differentiableAt
  have hd (i : Fin 4) : DifferentiableAt ℝ (fun z=>stationaryTorusGen4 a b z i) X := by
    fin_cases i
    · exact he (-a) 1
    · exact he a 0
    · exact he (-b) 3
    · exact he b 2
  rw [nativeDivergence_density_mul4 hμ hd,nativeLogDensity_drift_zero4 S a b hX,nativeTorusGen_div_zero4,mul_zero,add_zero]

lemma nativeWeightedFlux_smooth4 (S : CompactT2HorizonShell3) (F : Vec4→Vec4)
    (hF : ContDiffOn ℝ 1 F (nativeSignedShell4 S)) (hs : tsupport F⊆nativeSignedShell4 S) :
    ContDiff ℝ 1 (fun z=>nativeLogDensity4 S z • F z) := by
  let G : Vec4→Vec4:=fun z=>nativeLogDensity4 S z • F z
  have hgOn : ContDiffOn ℝ 1 G (nativeSignedShell4 S) :=
    ((nativeLogDensity_smooth4 S).of_le (by simp : (1:ℕ∞)≤∞)).smul hF
  rw [contDiff_iff_contDiffAt]
  intro X
  by_cases hx : X∈nativeSignedShell4 S
  · exact hgOn.contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)
  · have ht : X∉tsupport G := fun ht=>hx (hs (tsupport_smul_subset_right (nativeLogDensity4 S) F ht))
    exact (contDiffAt_const (c:=(0:Vec4))).congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp ht)

lemma nativeDivergence_integral_zero4 (G : Vec4→Vec4) (hg : ContDiff ℝ 1 G)
    (hc : HasCompactSupport G) :
    (∫ X : EuclideanSpace ℝ (Fin 4),nativeDivergence4 G X ∂volume)=0 := by
  unfold nativeDivergence4 basisVec4
  exact ManifoldDivergence.integral_divergence_eq_zero_of_hasCompactSupport G hg hc

/-- Flux cancellation on the actual full regular shell. It uses the
ambient Euclidean divergence theorem and a support inside the
nonzero signed shell, so no boundary contribution from a coordinate
axis or from the horizon is tacitly discarded. -/
theorem nativeLogDensity_integrated_flux4 (S : CompactT2HorizonShell3) (F : Vec4→Vec4)
    (hF : ContDiffOn ℝ 1 F (nativeSignedShell4 S))
    (hc : HasCompactSupport F) (hs : tsupport F⊆nativeSignedShell4 S) :
    (∫ X : EuclideanSpace ℝ (Fin 4),nativeDivergence4 (fun z=>nativeLogDensity4 S z • F z) X ∂volume)=0 := by
  have hGc : HasCompactSupport (fun z=>nativeLogDensity4 S z • F z) :=
    HasCompactSupport.smul_left (f:=nativeLogDensity4 S) hc
  exact nativeDivergence_integral_zero4 _ (nativeWeightedFlux_smooth4 S F hF hs) hGc

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
