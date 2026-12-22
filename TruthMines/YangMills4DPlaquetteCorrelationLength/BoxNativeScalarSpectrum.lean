module

public import Mathlib.Topology.Instances.Matrix
public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxAxialDeterminant
public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxModeSpectrum

/-!
# Native scalar Laplacian and open-box coordinate spectrum
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.LinearAlgebra.DiscreteHodge
open Matrix
open scoped Matrix BigOperators

/-- Reindex the empty cell coordinates as ordinary native box vertices. -/
def boxEmptyCellEquiv (m : Fin 4 → ℕ) :
    BoxSite (boxCellSide m ∅) ≃ BoxSite m :=
  Equiv.piCongrRight fun i => finCongr (by simp [boxCellSide])

theorem boxEmptyCellEquiv_apply {m : Fin 4 → ℕ} (x : BoxSite (boxCellSide m ∅)) :
    boxEmptyCellEquiv m x = boxEmptyCellSite x :=
  funext fun _ => Fin.ext rfl

/-- The exact entries of the native gradient in directional tensor coordinates. -/
theorem boxNativeGradientMatrix_tensor_entry {m : Fin 4 → ℕ}
    (z : Σ a : Fin 4, BoxSite (boxCellSide m {a})) (y : BoxSite (boxCellSide m ∅)) :
    boxNativeGradientMatrix m ((boxLinkCoordinates m).symm z) (boxEmptyCellEquiv m y) =
      rectangleTensor (boxDirectionalFactor m ∅ z.1) z.2 y := by
  classical
  let V := boxEmptyCellEquiv m
  let E := boxLinkCoordinates m
  let e := E.symm z
  let f : BoxSite m → ℝ := Pi.single (V y) 1
  have hfv : f ∘ boxEmptyCellSite = Pi.single y (1 : ℝ) := by
    funext x
    rw [Function.comp_apply, ← boxEmptyCellEquiv_apply]
    change (Pi.single (V y) (1 : ℝ) : BoxSite m → ℝ) (V x) = _
    simp [Pi.single_apply, V.injective.eq_iff]
  have h := boxVertexDifferential_eq_tensor f e
  simp only [hfv] at h
  rw [boxNativeGradientMatrix, LinearMap.toMatrix'_apply]
  change boxVertexDifferential m f e = _
  rw [h]
  exact congrFun (Matrix.mulVec_single_one (rectangleTensor (boxDirectionalFactor m ∅ z.1)) y) z.2

/-- The actual vertex Laplacian is the sum of the four tensor path
Laplacians, in the native box coordinates. -/
theorem boxNativeScalarLaplacian_submatrix {m : Fin 4 → ℕ} :
    (boxNativeScalarLaplacian m).submatrix (boxEmptyCellEquiv m) (boxEmptyCellEquiv m) =
      boxScalarCoordinateLap m := by
  classical
  let V := boxEmptyCellEquiv m
  let E := (boxLinkCoordinates m).symm
  let H := (boxNativeGradientMatrix m).submatrix E V
  let T (a : Fin 4) : Matrix (BoxSite (boxCellSide m {a})) (BoxSite (boxCellSide m ∅)) ℝ :=
    rectangleTensor (boxDirectionalFactor m ∅ a)
  have hH : H.transpose * H = (boxNativeScalarLaplacian m).submatrix V V := by
    dsimp only [H]
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
    rfl
  have hT (z : Σ a : Fin 4, BoxSite (boxCellSide m {a})) (y : BoxSite (boxCellSide m ∅)) :
      H z y = T z.1 z.2 y := boxNativeGradientMatrix_tensor_entry z y
  have hLap : boxScalarCoordinateLap m = ∑ a : Fin 4, (T a).transpose * T a := by
    unfold boxScalarCoordinateLap
    apply Finset.sum_congr rfl
    intro a _
    change rectangleTensor (fun i =>
      (boxDirectionalFactor m ∅ a i).transpose * boxDirectionalFactor m ∅ a i) =
      (rectangleTensor (boxDirectionalFactor m ∅ a)).transpose *
        rectangleTensor (boxDirectionalFactor m ∅ a)
    rw [rectangleTensor_transpose, rectangleTensor_mul]
  rw [← hH, hLap]
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, hT]
  exact Fintype.sum_sigma' (fun a j => T a j x * T a j y)


/-- The spectrum product for the shifted native open-box scalar Laplacian. -/
theorem det_shifted_boxNativeScalarLaplacian_modes
    (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) (t : ℝ) :
    (t • 1 + boxNativeScalarLaplacian m).det =
      ∏ k : BoxSite (boxCellSide m ∅), (t + boxCellModeTotal m hm ∅ k) := by
  let E := boxEmptyCellEquiv m
  have hE : (t • 1 + boxNativeScalarLaplacian m).submatrix E E =
    t • 1 + boxScalarCoordinateLap m := by
    have hSub : (boxNativeScalarLaplacian m).submatrix E E = boxScalarCoordinateLap m :=
      boxNativeScalarLaplacian_submatrix
    ext x y
    have hxy := congrFun (congrFun hSub x) y
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply] at hxy ⊢
    rw [hxy]
    simp [Matrix.one_apply, E.injective.eq_iff]
  rw [← Matrix.det_submatrix_equiv_self E, hE, det_shifted_boxScalarCoordinateLap m hm t]


/-- The constant scalar mode, indexed by the zero path frequency. -/
def boxScalarZeroMode (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) : BoxSite (boxCellSide m ∅) :=
  fun i => ⟨0, by simpa [boxCellSide] using hm i⟩

theorem boxCellModeTotal_zero (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) :
    boxCellModeTotal m hm ∅ (boxScalarZeroMode m hm) = 0 := by
  simp [boxCellModeTotal, boxCoordinateModeValue_formula, boxScalarZeroMode]

/-- The scalar dispersion product with its constant mode removed is exactly
the rooted gradient Gram determinant times the number of vertices. -/
theorem boxScalarDispersionProduct (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) :
    (Fintype.card (BoxSite m) : ℝ) *
        ((boxAxialGradient hm).transpose * boxAxialGradient hm).det =
      ∏ k ∈ Finset.univ.erase (boxScalarZeroMode m hm), boxCellModeTotal m hm ∅ k := by
  classical
  let G := (boxAxialGradient hm).transpose * boxAxialGradient hm
  let J : Matrix (BoxRootedVertex m hm) (BoxRootedVertex m hm ⊕ Unit) ℝ :=
    rootedGradientColumns
  let z := boxScalarZeroMode m hm
  let P (t : ℝ) := ∏ k ∈ Finset.univ.erase z, (t + boxCellModeTotal m hm ∅ k)
  let Q (t : ℝ) := (t • 1 + J * J.transpose * G).det
  have hP : Continuous P := by
    unfold P
    fun_prop
  have hQ : Continuous Q := by
    unfold Q
    fun_prop
  have hAgree (t : ℝ) (ht : t ≠ 0) : P t = Q t := by
    have hA := det_shifted_boxNativeScalarLaplacian_modes m hm t
    have hB : (t • 1 + boxNativeScalarLaplacian m).det = t * Q t :=
      det_shifted_boxNativeScalarLaplacian hm ht
    have hProd : (∏ k : BoxSite (boxCellSide m ∅), (t + boxCellModeTotal m hm ∅ k)) = t * P t := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => t + boxCellModeTotal m hm ∅ k)
        (Finset.mem_univ z)]
      change (t + boxCellModeTotal m hm ∅ (boxScalarZeroMode m hm)) * P t = _
      rw [boxCellModeTotal_zero, add_zero]
    rw [hProd] at hA
    exact mul_left_cancel₀ ht (hA.symm.trans hB)
  have hPQ : P = Q := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hP hQ
    (fun t ht => hAgree t ht)
  have hc : (Fintype.card (BoxRootedVertex m hm) : ℝ) + 1 = (Fintype.card (BoxSite m) : ℝ) := by
    have h := Fintype.card_congr (boxVertexFrameIndex hm)
    simp only [Fintype.card_sum, Fintype.card_unit] at h
    exact_mod_cast h
  have h0 := congrFun hPQ 0
  change (∏ k ∈ Finset.univ.erase z, ((0 : ℝ) + boxCellModeTotal m hm ∅ k)) =
    ((0 : ℝ) • 1 + J * J.transpose * G).det at h0
  simp only [zero_add, zero_smul] at h0
  rw [Matrix.det_mul, show (J * J.transpose).det = (Fintype.card (BoxRootedVertex m hm) : ℝ) + 1
    from rootedGradientColumns_gram_det, hc] at h0
  exact h0.symm

end TruthMines.YangMills4DPlaquetteCorrelationLength
