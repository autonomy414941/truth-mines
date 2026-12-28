module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.BoxAxialDispersion
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.TileTreeGaugeAndEntropy

/-!
# Exact normalization of the Gaussian chart used for the Wilson box
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open Matrix
open scoped BigOperators Matrix

/-- The orthonormal basis in the established axial chart diagonalizes the
actual non-tree Maxwell precision to the identity, with its original Haar
coordinates retained on the other side. -/
theorem boxOrthonormalToNonTree_maxwell_gram {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i) :
    let U := LinearMap.toMatrix' (boxOrthonormalToNonTreeEquiv hm).toLinearMap
    U.transpose * boxNativeAxialMaxwellMatrix m * U = 1 := by
  classical
  let U := LinearMap.toMatrix' (boxOrthonormalToNonTreeEquiv hm).toLinearMap
  let C := LinearMap.toMatrix' (boxNonTreeCoboundaryLM m)
  have hE (p : BoxPlaquette m) (k : Fin (Fintype.card (BoxNonTreeLink m))) :
      (C * U) p k = boxImBasisVec hm k p := by
    rw [show C * U = LinearMap.toMatrix'
      ((boxNonTreeCoboundaryLM m).comp (boxOrthonormalToNonTreeEquiv hm).toLinearMap) from
      (LinearMap.toMatrix'_comp _ _).symm, LinearMap.toMatrix'_apply]
    change boxCoboundary m (extendNonTree m (boxOrthonormalToNonTreeEquiv hm (Pi.single k 1))) p = _
    rw [boxCoboundary_boxOrthonormalToNonTreeEquiv]
    simp [Pi.single_apply]
  have hGram : (C * U).transpose * (C * U) = 1 := by
    ext j k
    simp only [Matrix.mul_apply (M := (C * U).transpose) (N := C * U), Matrix.transpose_apply, hE]
    rw [boxImBasisVec_orthonormal, Matrix.one_apply]
  change U.transpose * (C.transpose * C) * U = _
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (U.transpose * C.transpose), ← Matrix.transpose_mul]
  exact hGram

/-- The log Jacobian of the single-colour axial orthonormal coordinates is
minus one half of the log determinant of the true Maxwell precision. -/
theorem log_abs_det_boxOrthonormalToNonTree {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i) :
    let U := LinearMap.toMatrix' (boxOrthonormalToNonTreeEquiv hm).toLinearMap
    let A := U.submatrix (Fintype.equivFin (BoxNonTreeLink m)).symm
      (id : Fin (Fintype.card (BoxNonTreeLink m)) → Fin (Fintype.card (BoxNonTreeLink m)))
    0 < |A.det| ∧ Real.log |A.det| = -(Real.log (boxNativeAxialMaxwellMatrix m).det) / 2 := by
  classical
  intro U A
  let e := (Fintype.equivFin (BoxNonTreeLink m)).symm
  let Q := boxNativeAxialMaxwellMatrix m
  have hQpos : 0 < Q.det := det_boxNativeAxialMaxwell_pos m hm
  have h : A.transpose * Q.submatrix e e * A = 1 := by
    dsimp only [A]
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    exact boxOrthonormalToNonTree_maxwell_gram hm
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_submatrix_equiv_self e,
    Matrix.det_one] at hd
  have hA : A.det ≠ 0 := by
    intro ha
    rw [ha, zero_mul, zero_mul] at hd
    norm_num at hd
  refine ⟨abs_pos.mpr hA, ?_⟩
  have he : A.det ^ 2 * Q.det = 1 := by calc
    _ = A.det * Q.det * A.det := by ring
    _ = 1 := hd
  have hl := congrArg Real.log he
  rw [Real.log_mul (pow_ne_zero _ hA) hQpos.ne', Real.log_pow, Nat.cast_ofNat, Real.log_one] at hl
  rw [Real.log_abs]
  linarith

/-- Full real logarithm of the constant in the native product-Haar bridge.
The factor of `N` is from the actual Wilson action convention. -/
theorem log_boxTileGaussianConstant {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i)
    {N : ℕ} (hN : 2 ≤ N) {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    let K : ℝ := Fintype.card (BoxNonTreeLink m)
    let D : ℝ := (N ^ 2 - 1 : ℕ)
    Real.log (tileHaarGaussianConstant (boxOrthonormalToNonTreeEquiv hm)
      (Real.sqrt ((N : ℝ) / β)) c (N ^ 2 - 1)) =
      K * Real.log c + (K * D / 2) * (Real.log (2 * Real.pi * (N : ℝ)) - Real.log β) -
        (D / 2) * Real.log (boxNativeAxialMaxwellMatrix m).det := by
  intro K D
  let d := N ^ 2 - 1
  let k := Fintype.card (BoxNonTreeLink m)
  let s := Real.sqrt ((N : ℝ) / β)
  let U := LinearMap.toMatrix' (boxOrthonormalToNonTreeEquiv hm).toLinearMap
  let A := U.submatrix (Fintype.equivFin (BoxNonTreeLink m)).symm (id : Fin k → Fin k)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hNpos hβ)
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hA : 0 < |A.det| := (log_abs_det_boxOrthonormalToNonTree hm).1
  have hLA : Real.log |A.det| = -(Real.log (boxNativeAxialMaxwellMatrix m).det) / 2 :=
    (log_abs_det_boxOrthonormalToNonTree hm).2
  have hLs : Real.log s = (Real.log (N : ℝ) - Real.log β) / 2 := by
    rw [show s = Real.sqrt ((N : ℝ) / β) from rfl, Real.log_sqrt (div_pos hNpos hβ).le,
      Real.log_div hNpos.ne' hβ.ne']
  have hp₁ := pow_pos hc k
  have hp₂ := pow_pos (mul_pos (pow_pos hs k) hA) d
  change Real.log (c ^ k * (s ^ k * |A.det|) ^ d * (Real.sqrt (2 * Real.pi)) ^
    (Fintype.card (Fin k × Fin d))) = _
  rw [Real.log_mul (mul_pos hp₁ hp₂).ne' (pow_pos hpi _).ne',
    Real.log_mul hp₁.ne' hp₂.ne', Real.log_pow, Real.log_pow,
    Real.log_mul (pow_pos hs k).ne' hA.ne', Real.log_pow, Real.log_pow, hLA, hLs,
    Real.log_sqrt (by positivity), Real.log_mul (by positivity : 2 * Real.pi ≠ 0) hNpos.ne',
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  change _ = (k : ℝ) * Real.log c + ((k : ℝ) * (d : ℝ) / 2) *
    (Real.log (2 * Real.pi) + Real.log (N : ℝ) - Real.log β) -
      ((d : ℝ) / 2) * Real.log (boxNativeAxialMaxwellMatrix m).det
  ring

end TruthMines.YangMills4DPlaquetteCorrelationLength
