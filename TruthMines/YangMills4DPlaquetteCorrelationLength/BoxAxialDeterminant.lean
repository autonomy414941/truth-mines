module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.AxialHodgeDeterminant
public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxTreeIncidence

/-!
# Native open-box matrices in the rooted axial frame
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory
open Matrix
open scoped Matrix BigOperators

/-- The matrix of the actual vertex differential in delta coordinates. -/
noncomputable def boxNativeGradientMatrix (m : Fin 4 → ℕ) :
    Matrix (BoxLink m) (BoxSite m) ℝ := LinearMap.toMatrix' (boxVertexDifferential m)

theorem boxNativeGradientMatrix_apply {m : Fin 4 → ℕ} (e : BoxLink m) (v : BoxSite m) :
    boxNativeGradientMatrix m e v =
      (if v = boxShift e.1.1 e.1.2 e.2 then 1 else 0) - (if v = e.1.1 then 1 else 0) := by
  rw [boxNativeGradientMatrix, LinearMap.toMatrix'_apply]
  simp [boxVertexDifferential, Pi.single_apply, eq_comm]

/-- The matrix of the actual native plaquette differential in delta coordinates. -/
noncomputable def boxNativeCurlMatrix (m : Fin 4 → ℕ) :
    Matrix (BoxPlaquette m) (BoxLink m) ℝ := LinearMap.toMatrix' (boxPlaquetteDifferential m)

theorem boxNativeCurlMatrix_mul_gradient (m : Fin 4 → ℕ) :
    boxNativeCurlMatrix m * boxNativeGradientMatrix m = 0 := by
  rw [boxNativeCurlMatrix, boxNativeGradientMatrix, ← LinearMap.toMatrix'_comp,
    boxPlaquetteDifferential_comp_vertex]
  exact map_zero LinearMap.toMatrix'

private theorem boxNativeGradientMatrix_row_sum {m : Fin 4 → ℕ} (e : BoxLink m) :
    ∑ v : BoxSite m, boxNativeGradientMatrix m e v = 0 := by
  classical
  simp only [boxNativeGradientMatrix_apply, Finset.sum_sub_distrib]
  simp

/-- Place the root vertex after the coordinates of the non-root vertices. -/
def boxVertexFrameIndex {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    (BoxRootedVertex m hm ⊕ Unit) ≃ BoxSite m where
  toFun := Sum.elim Subtype.val fun _ => boxRoot m hm
  invFun x := if h : x = boxRoot m hm then Sum.inr () else Sum.inl ⟨x, h⟩
  left_inv x := by
    cases x with
    | inl v => simp [v.2]
    | inr u => cases u; simp
  right_inv x := by
    by_cases h : x = boxRoot m hm
    · simp [h]
    · simp [h]

/-- Full native gradient with the edges in frame order and root column last. -/
noncomputable def boxAxialNativeGradient {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    Matrix (BoxRootedVertex m hm ⊕ BoxNonTreeLink m) (BoxRootedVertex m hm ⊕ Unit) ℝ :=
  (boxNativeGradientMatrix m).submatrix (boxAxialFrameIndex hm) (boxVertexFrameIndex hm)

theorem boxAxialNativeGradient_eq {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    boxAxialNativeGradient hm = boxAxialGradient hm * rootedGradientColumns := by
  classical
  ext e v
  cases v with
  | inl v =>
    change boxNativeGradientMatrix m (boxAxialFrameIndex hm e) v.1 =
      (boxAxialGradient hm * (1 : Matrix (BoxRootedVertex m hm) (BoxRootedVertex m hm) ℝ)) e v
    rw [Matrix.mul_one, boxNativeGradientMatrix_apply]
    rfl
  | inr u =>
    cases u
    let l := boxAxialFrameIndex hm e
    have hs :
        (∑ z, boxNativeGradientMatrix m l (boxVertexFrameIndex hm z)) = 0 :=
      (Equiv.sum_comp (boxVertexFrameIndex hm) (boxNativeGradientMatrix m l)).trans
        (boxNativeGradientMatrix_row_sum l)
    rw [Fintype.sum_sum_type] at hs
    have hs' : (∑ w : BoxRootedVertex m hm, boxAxialGradient hm e w) +
        boxNativeGradientMatrix m l (boxRoot m hm) = 0 := by
      simpa only [boxVertexFrameIndex, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
        Fintype.sum_unique, boxAxialGradient, Matrix.submatrix_apply, id_eq,
        boxRootedGradient, boxNativeGradientMatrix_apply, l] using hs
    change boxNativeGradientMatrix m l (boxRoot m hm) =
      ∑ w : BoxRootedVertex m hm, (boxAxialGradient hm e w) * (-1 : ℝ)
    simp only [mul_neg, mul_one, Finset.sum_neg_distrib]
    linarith


/-- The native plaquette matrix with link coordinates ordered by the axial frame. -/
noncomputable def boxAxialCurlMatrix {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    Matrix (BoxPlaquette m) (BoxRootedVertex m hm ⊕ BoxNonTreeLink m) ℝ :=
  (boxNativeCurlMatrix m).submatrix id (boxAxialFrameIndex hm)

theorem boxAxialGradient_eq_submatrix {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    boxAxialGradient hm =
      (boxNativeGradientMatrix m).submatrix (boxAxialFrameIndex hm) Subtype.val := by
  ext e v
  change boxRootedGradient hm (boxAxialFrameIndex hm e) v =
    boxNativeGradientMatrix m (boxAxialFrameIndex hm e) v.1
  rw [boxNativeGradientMatrix_apply]
  rfl

theorem boxAxialCurl_mul_axialGradient {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    boxAxialCurlMatrix hm * boxAxialGradient hm = 0 := by
  rw [boxAxialCurlMatrix, boxAxialGradient_eq_submatrix, Matrix.submatrix_mul_equiv,
    boxNativeCurlMatrix_mul_gradient]
  rfl

theorem boxAxialCurl_mul_insertion {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    boxAxialCurlMatrix hm * boxAxialInsertion hm =
      LinearMap.toMatrix' (boxNonTreeCoboundaryLM m) := by
  classical
  ext p c
  have hext :
      (boxAxialInsertion hm *ᵥ Pi.single c (1 : ℝ)) ∘ (boxAxialFrameIndex hm).symm =
        extendNonTree m (Pi.single c (1 : ℝ)) := by
    funext e
    obtain ⟨v, rfl⟩ := (boxAxialFrameIndex hm).surjective e
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Matrix.mulVec_single_one]
    cases v with
    | inl v =>
      have h : isBoxTreeLink (boxAxialFrameIndex hm (.inl v)) :=
        ((boxTreeEndpointEquiv hm).symm v).2
      simp [boxAxialInsertion, extendNonTree, h]
    | inr v =>
      have hv : boxAxialFrameIndex hm (.inr v) = v.1 := rfl
      simp [hv, boxAxialInsertion, extendNonTree, v.2, Pi.single_apply, Matrix.one_apply, eq_comm]
  calc
    _ = ((boxAxialCurlMatrix hm * boxAxialInsertion hm) *ᵥ Pi.single c (1 : ℝ)) p :=
      (congrFun (Matrix.mulVec_single_one (boxAxialCurlMatrix hm * boxAxialInsertion hm) c) p).symm
    _ = (boxNativeCurlMatrix m *ᵥ extendNonTree m (Pi.single c (1 : ℝ))) p := by
      rw [← Matrix.mulVec_mulVec, boxAxialCurlMatrix, Matrix.submatrix_mulVec_equiv, hext]
      rfl
    _ = _ := by
      rw [LinearMap.toMatrix'_apply, ← Matrix.mulVecLin_apply, boxNativeCurlMatrix,
        ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      rfl


private theorem boxAxialGradient_gram_isUnit {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    IsUnit ((boxAxialGradient hm).transpose * boxAxialGradient hm).det := by
  classical
  have htree : Function.Injective (boxTreeGradient hm).mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_boxTreeGradient]; exact isUnit_one))
  have hB : Function.Injective (boxAxialGradient hm).mulVec := by
    intro x y h
    apply htree
    funext v
    exact congrFun h (Sum.inl v)
  have hG : Function.Injective ((boxAxialGradient hm).transpose * boxAxialGradient hm).mulVec := by
    change Function.Injective ((boxAxialGradient hm).transpose * boxAxialGradient hm).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
    exact hB
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hG)

/-- One-form Hodge Laplacian of the native open box. -/
noncomputable def boxNativeHodgeMatrix (m : Fin 4 → ℕ) :
    Matrix (BoxLink m) (BoxLink m) ℝ :=
  boxNativeGradientMatrix m * (boxNativeGradientMatrix m).transpose +
    (boxNativeCurlMatrix m).transpose * boxNativeCurlMatrix m

/-- Maxwell precision on the existing non-tree link coordinates. -/
noncomputable def boxNativeAxialMaxwellMatrix (m : Fin 4 → ℕ) :
    Matrix (BoxNonTreeLink m) (BoxNonTreeLink m) ℝ :=
  (LinearMap.toMatrix' (boxNonTreeCoboundaryLM m)).transpose *
    LinearMap.toMatrix' (boxNonTreeCoboundaryLM m)

private theorem det_boxNativeHodge_eq_frame {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    ((boxAxialNativeGradient hm) * (boxAxialNativeGradient hm).transpose +
      (boxAxialCurlMatrix hm).transpose * boxAxialCurlMatrix hm).det =
        (boxNativeHodgeMatrix m).det := by
  have hCurl :
      (boxNativeCurlMatrix m).transpose.submatrix (boxAxialFrameIndex hm) id *
        (boxNativeCurlMatrix m).submatrix id (boxAxialFrameIndex hm) =
      ((boxNativeCurlMatrix m).transpose * boxNativeCurlMatrix m).submatrix
        (boxAxialFrameIndex hm) (boxAxialFrameIndex hm) :=
    Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl (BoxPlaquette m)) _
  have h :
      (boxAxialNativeGradient hm) * (boxAxialNativeGradient hm).transpose +
        (boxAxialCurlMatrix hm).transpose * boxAxialCurlMatrix hm =
      (boxNativeHodgeMatrix m).submatrix (boxAxialFrameIndex hm) (boxAxialFrameIndex hm) := by
    rw [boxAxialNativeGradient, boxAxialCurlMatrix, Matrix.transpose_submatrix,
      Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ (boxVertexFrameIndex hm) _,
      hCurl]
    rfl
  rw [h, Matrix.det_submatrix_equiv_self]

/-- The native Hodge determinant splits into the axial Maxwell determinant
and the exact rooted scalar-incidence correction, with no gauge-volume
factor left unspecified. -/
theorem det_boxNativeHodge_eq_axial {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    (boxNativeHodgeMatrix m).det =
      ((boxAxialGradient hm).transpose * boxAxialGradient hm).det ^ 2 *
        (Fintype.card (BoxSite m) : ℝ) * (boxNativeAxialMaxwellMatrix m).det := by
  classical
  have hvolume : (Matrix.fromCols (boxAxialGradient hm) (boxAxialInsertion hm)).det ^ 2 = 1 := by
    rw [det_boxAxialFrame, one_pow]
  have h := det_hodge_axial_factorization (boxAxialCurlMatrix hm) (boxAxialGradient hm)
    rootedGradientColumns (boxAxialInsertion hm) (boxAxialCurl_mul_axialGradient hm)
    (boxAxialGradient_gram_isUnit hm) hvolume
  have hc : (Fintype.card (BoxRootedVertex m hm) : ℝ) + 1 = (Fintype.card (BoxSite m) : ℝ) := by
    have hcard := Fintype.card_congr (boxVertexFrameIndex hm)
    simp only [Fintype.card_sum, Fintype.card_unit] at hcard
    exact_mod_cast hcard
  rw [← boxAxialNativeGradient_eq, det_boxNativeHodge_eq_frame,
    rootedGradientColumns_gram_det, hc, boxAxialCurl_mul_insertion] at h
  exact h


/-- Scalar Laplacian of the actual open box, with all vertices retained. -/
noncomputable def boxNativeScalarLaplacian (m : Fin 4 → ℕ) :
    Matrix (BoxSite m) (BoxSite m) ℝ :=
  (boxNativeGradientMatrix m).transpose * boxNativeGradientMatrix m

/-- Removing the constant scalar mode gives precisely the rooted correction,
expressed by the determinant identity at every nonzero shift. -/
theorem det_shifted_boxNativeScalarLaplacian {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i)
    {t : ℝ} (ht : t ≠ 0) :
    let J : Matrix (BoxRootedVertex m hm) (BoxRootedVertex m hm ⊕ Unit) ℝ :=
      rootedGradientColumns
    (t • 1 + boxNativeScalarLaplacian m).det =
      t * (t • 1 + J * J.transpose * ((boxAxialGradient hm).transpose * boxAxialGradient hm)).det := by
  classical
  let e := boxVertexFrameIndex hm
  let J : Matrix (BoxRootedVertex m hm) (BoxRootedVertex m hm ⊕ Unit) ℝ :=
    rootedGradientColumns
  let G := (boxAxialGradient hm).transpose * boxAxialGradient hm
  have hSub : (boxAxialNativeGradient hm).transpose * boxAxialNativeGradient hm =
      (boxNativeScalarLaplacian m).submatrix e e := by
    rw [boxAxialNativeGradient, Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ (boxAxialFrameIndex hm) _]
    rfl
  have hBlock : (boxAxialNativeGradient hm).transpose * boxAxialNativeGradient hm =
      J.transpose * G * J := by
    rw [boxAxialNativeGradient_eq]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, G, J]
  have hShift : (t • 1 + boxNativeScalarLaplacian m).submatrix e e =
      t • 1 + (boxNativeScalarLaplacian m).submatrix e e := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      e.injective.eq_iff]
  change (t • 1 + boxNativeScalarLaplacian m).det =
    t * (t • 1 + J * J.transpose * G).det
  rw [← Matrix.det_submatrix_equiv_self e, hShift, ← hSub, hBlock]
  exact det_shifted_rooted_scalar G ht

end TruthMines.YangMills4DPlaquetteCorrelationLength
