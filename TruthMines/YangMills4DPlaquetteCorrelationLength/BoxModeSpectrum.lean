module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxCoordinateModes

/-!
# Product modes for the diagonal coordinate blocks of the box Hodge Laplacians
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.LinearAlgebra.DiscreteHodge
open Matrix
open scoped Matrix BigOperators

/-- Product frame of path modes on a cell's coordinate rectangle. -/
noncomputable def boxCellModeFrame (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i)
    (s : Finset (Fin 4)) : Matrix (BoxSite (boxCellSide m s)) (BoxSite (boxCellSide m s)) ℝ :=
  rectangleTensor fun i x k => boxCoordinateModeBasis m hm s i k x

/-- Sum of the four path eigenvalues at a fixed product mode. -/
noncomputable def boxCellModeTotal (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i)
    (s : Finset (Fin 4)) (k : BoxSite (boxCellSide m s)) : ℝ :=
  ∑ i, boxCoordinateModeValue m hm s i (k i)

theorem boxCellModeFrame_isUnit (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i)
    (s : Finset (Fin 4)) : IsUnit (boxCellModeFrame m hm s) := by
  classical
  let B := boxCoordinateModeBasis m hm s
  have hP : (fun i => LinearMap.toMatrix' (B i).equivFun.symm.toLinearMap) =
      (fun i => (fun x k => B i k x : Matrix (Fin (boxCellSide m s i)) (Fin (boxCellSide m s i)) ℝ)) := by
    funext i
    ext x k
    rw [LinearMap.toMatrix'_apply]
    have hv : (B i).equivFun.symm (Pi.single k 1) = B i k := by
      apply (B i).equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext j
      simp [Pi.single_apply, eq_comm]
    exact congrFun hv x
  have hEquiv (f : BoxSite (boxCellSide m s) → ℝ) :
      boxCellModeFrame m hm s *ᵥ f = rectangleModeEquiv B f := by
    simp only [boxCellModeFrame, rectangleModeEquiv, LinearEquiv.coe_ofLinearMap,
      Matrix.mulVecLin_apply, hP, B]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  apply (rectangleModeEquiv B).injective
  simpa only [hEquiv x, hEquiv y] using h

theorem boxCellModeFrame_intertwine (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i)
    (s : Finset (Fin 4))
    (A : Fin 4 → ∀ i, Matrix (Fin (boxCellSide m s i)) (Fin (boxCellSide m s i)) ℝ)
    (h : ∀ j i k, A j i *ᵥ boxCoordinateModeBasis m hm s i k =
      (if i = j then boxCoordinateModeValue m hm s i k else 1) • boxCoordinateModeBasis m hm s i k) :
    (∑ j : Fin 4, rectangleTensor (A j)) * boxCellModeFrame m hm s =
      boxCellModeFrame m hm s * Matrix.diagonal (boxCellModeTotal m hm s) := by
  classical
  let P (i : Fin 4) : Matrix (Fin (boxCellSide m s i)) (Fin (boxCellSide m s i)) ℝ :=
    fun x k => boxCoordinateModeBasis m hm s i k x
  let d := fun (j i : Fin 4) k => if i = j then boxCoordinateModeValue m hm s i k else 1
  have hMatrix (j i : Fin 4) : A j i * P i = P i * Matrix.diagonal (d j i) := by
    ext x k
    rw [Matrix.mul_diagonal]
    change (A j i *ᵥ boxCoordinateModeBasis m hm s i k) x =
      boxCoordinateModeBasis m hm s i k x * d j i k
    rw [h j i k]
    simp [d, mul_comm]
  have hprod (j : Fin 4) (k : BoxSite (boxCellSide m s)) :
      (∏ i : Fin 4, d j i (k i)) = boxCoordinateModeValue m hm s j (k j) := by
    rw [Finset.prod_eq_single j]
    · simp [d]
    · intro i _ hi
      simp [d, hi]
    · simp
  have hIntertwine := rectangleModes_intertwine_sum A P d hMatrix
  simp_rw [hprod] at hIntertwine
  exact hIntertwine

/-- Coordinate tensor expression for the scalar Laplacian. -/
noncomputable def boxScalarCoordinateLap (m : Fin 4 → ℕ) :
    Matrix (BoxSite (boxCellSide m ∅)) (BoxSite (boxCellSide m ∅)) ℝ :=
  ∑ a : Fin 4, rectangleTensor fun i =>
    (boxDirectionalFactor m ∅ a i).transpose * boxDirectionalFactor m ∅ a i

/-- A coordinate factor in the one-form Laplacian's fixed-component block. -/
noncomputable def boxEdgeCoordinateGram (m : Fin 4 → ℕ) (a j i : Fin 4) :
    Matrix (Fin (boxCellSide m (insert a ∅) i)) (Fin (boxCellSide m (insert a ∅) i)) ℝ :=
  if j = a then boxDirectionalFactor m ∅ a i * (boxDirectionalFactor m ∅ a i).transpose
  else (boxDirectionalFactor m (insert a ∅) j i).transpose * boxDirectionalFactor m (insert a ∅) j i

/-- The tensor sum for a fixed orientation of the one-form Hodge Laplacian. -/
noncomputable def boxEdgeCoordinateLap (m : Fin 4 → ℕ) (a : Fin 4) :
    Matrix (BoxSite (boxCellSide m (insert a ∅))) (BoxSite (boxCellSide m (insert a ∅))) ℝ :=
  ∑ j : Fin 4, rectangleTensor (boxEdgeCoordinateGram m a j)

theorem boxScalarCoordinateLap_modes (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) :
    boxScalarCoordinateLap m * boxCellModeFrame m hm ∅ =
      boxCellModeFrame m hm ∅ * Matrix.diagonal (boxCellModeTotal m hm ∅) := by
  apply boxCellModeFrame_intertwine
  intro j i k
  by_cases hi : i = j
  · subst i
    simpa using boxDirectionalVertexGram_eigen hm (by simp : j ∉ (∅ : Finset (Fin 4))) k
  · rw [boxDirectionalFactor_vertexGram_ne hi]
    simp [hi]

theorem boxEdgeCoordinateLap_modes (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) (a : Fin 4) :
    boxEdgeCoordinateLap m a * boxCellModeFrame m hm (insert a ∅) =
      boxCellModeFrame m hm (insert a ∅) * Matrix.diagonal (boxCellModeTotal m hm (insert a ∅)) := by
  apply boxCellModeFrame_intertwine
  intro j i k
  by_cases hj : j = a
  · subst j
    by_cases hi : i = a
    · subst i
      simp only [boxEdgeCoordinateGram]
      exact boxDirectionalEdgeGram_eigen hm (by simp : a ∉ (∅ : Finset (Fin 4))) k
    · rw [boxEdgeCoordinateGram, ite_eq_left rfl, boxDirectionalFactor_edgeGram_ne hi,
        ite_eq_right hi, Matrix.one_mulVec, one_smul]
  · by_cases hi : i = j
    · subst i
      simpa [boxEdgeCoordinateGram, hj] using
        boxDirectionalVertexGram_eigen hm (by simpa using hj : j ∉ ((insert a ∅) : Finset (Fin 4))) k
    · rw [boxEdgeCoordinateGram, ite_eq_right hj, boxDirectionalFactor_vertexGram_ne hi,
        ite_eq_right hi, Matrix.one_mulVec, one_smul]


theorem det_shifted_of_boxCellModeFrame
    (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) (s : Finset (Fin 4))
    (L : Matrix (BoxSite (boxCellSide m s)) (BoxSite (boxCellSide m s)) ℝ)
    (h : L * boxCellModeFrame m hm s =
      boxCellModeFrame m hm s * Matrix.diagonal (boxCellModeTotal m hm s))
    (t : ℝ) :
    (t • 1 + L).det = ∏ k : BoxSite (boxCellSide m s), (t + boxCellModeTotal m hm s k) := by
  classical
  let P := boxCellModeFrame m hm s
  let eig := boxCellModeTotal m hm s
  have hShift : (t • 1 + L) * P = P * Matrix.diagonal (fun k => t + eig k) := by
    have h' : L * P = P * Matrix.diagonal eig := h
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, h']
    ext i k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    ring
  have hd := congrArg Matrix.det hShift
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hd
  have hP : P.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (boxCellModeFrame_isUnit m hm s)).ne_zero
  apply mul_right_cancel₀ hP
  simpa only [mul_comm] using hd

theorem det_shifted_boxScalarCoordinateLap (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) (t : ℝ) :
    (t • 1 + boxScalarCoordinateLap m).det =
      ∏ k : BoxSite (boxCellSide m ∅), (t + boxCellModeTotal m hm ∅ k) :=
  det_shifted_of_boxCellModeFrame m hm ∅ _ (boxScalarCoordinateLap_modes m hm) t

theorem det_shifted_boxEdgeCoordinateLap (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) (a : Fin 4) (t : ℝ) :
    (t • 1 + boxEdgeCoordinateLap m a).det =
      ∏ k : BoxSite (boxCellSide m (insert a ∅)),
        (t + boxCellModeTotal m hm (insert a ∅) k) :=
  det_shifted_of_boxCellModeFrame m hm (insert a ∅) _ (boxEdgeCoordinateLap_modes m hm a) t

end TruthMines.YangMills4DPlaquetteCorrelationLength
