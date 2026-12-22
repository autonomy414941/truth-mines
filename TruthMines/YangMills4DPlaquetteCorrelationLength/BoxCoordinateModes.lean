module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxCoordinateLaplacian

/-!
# The vertex and edge path modes in the native box cell indices
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.LinearAlgebra.DiscreteHodge
open Matrix
open scoped Matrix

/-- Transport a function basis along the coordinate reindexing, on both the
mode indices and the argument of each mode. -/
noncomputable def boxReindexFunctionBasis {s t : Type*} (e : s ≃ t)
    (B : Module.Basis s ℝ (s → ℝ)) : Module.Basis t ℝ (t → ℝ) :=
  (B.reindex e).map (LinearEquiv.funCongrLeft ℝ ℝ e.symm)

theorem boxReindexFunctionBasis_apply {s t : Type*} (e : s ≃ t)
    (B : Module.Basis s ℝ (s → ℝ)) (k : t) :
    boxReindexFunctionBasis e B k = B (e.symm k) ∘ e.symm := by
  simp [boxReindexFunctionBasis, LinearEquiv.funCongrLeft_apply, Function.comp_def]
  rfl

theorem boxReindexFunctionBasis_eigen {s t : Type*} [Fintype s] [Fintype t]
    (e : s ≃ t) (A : Matrix s s ℝ) (B : Module.Basis s ℝ (s → ℝ)) (eig : s → ℝ)
    (h : ∀ k, A *ᵥ B k = eig k • B k) (k : t) :
    (Matrix.reindex e e A) *ᵥ boxReindexFunctionBasis e B k =
      eig (e.symm k) • boxReindexFunctionBasis e B k := by
  rw [boxReindexFunctionBasis_apply, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  have hf : ((B (e.symm k) ∘ e.symm) ∘ e.symm.symm) = B (e.symm k) := by
    funext x
    simp [Function.comp_apply]
  rw [hf, h]
  rfl

/-- One-dimensional path basis on a cell coordinate: the sine edge modes
in active directions and the cosine vertex modes otherwise. -/
noncomputable def boxCoordinateModeBasis (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i)
    (s : Finset (Fin 4)) (i : Fin 4) :
    Module.Basis (Fin (boxCellSide m s i)) ℝ (Fin (boxCellSide m s i) → ℝ) :=
  if hs : i ∈ s then
    boxReindexFunctionBasis (finCongr (by simp [boxCellSide, hs])) (pathEdgeBasis (m i - 1))
  else
    boxReindexFunctionBasis (finCongr (by simp [boxCellSide, hs]; have := hm i; omega))
      (pathVertexBasis (m i - 1))

/-- The dispersion contribution of one coordinate. The edge spectrum omits
the zero vertex frequency. -/
noncomputable def boxCoordinateModeValue (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i)
    (s : Finset (Fin 4)) (i : Fin 4) (k : Fin (boxCellSide m s i)) : ℝ :=
  if hs : i ∈ s then
    pathModeEigenvalue (pathModeAngle (m i - 1)
      (((finCongr (show m i - 1 = boxCellSide m s i by simp [boxCellSide, hs])).symm k).succ))
  else
    pathModeEigenvalue (pathModeAngle (m i - 1)
      ((finCongr (show m i - 1 + 1 = boxCellSide m s i by
        simp [boxCellSide, hs]
        have := hm i
        omega)).symm k))

theorem boxCoordinateModeValue_formula (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i)
    (s : Finset (Fin 4)) (i : Fin 4) (k : Fin (boxCellSide m s i)) :
    boxCoordinateModeValue m hm s i k =
      4 * Real.sin (Real.pi * ((k.1 : ℝ) + (if i ∈ s then 1 else 0)) / (2 * (m i : ℝ))) ^ 2 := by
  have hc : ((m i - 1 : ℕ) : ℝ) + 1 = (m i : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ m i from hm i)
  have hmu : (m i : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hm i))
  by_cases h : i ∈ s
  · have ha : (((k.1 : ℝ) + 1) * Real.pi / (m i : ℝ) / 2) =
        Real.pi * ((k.1 : ℝ) + 1) / (2 * (m i : ℝ)) := by
      field_simp
    simpa [boxCoordinateModeValue, h, pathModeEigenvalue, pathModeAngle, hc] using
      congrArg (fun z : ℝ => Real.sin z ^ 2) ha
  · have ha : (k.1 : ℝ) * Real.pi / (m i : ℝ) / 2 =
        Real.pi * (k.1 : ℝ) / (2 * (m i : ℝ)) := by
      field_simp
    simpa [boxCoordinateModeValue, h, pathModeEigenvalue, pathModeAngle, hc] using
      congrArg (fun z : ℝ => Real.sin z ^ 2) ha

theorem boxDirectionalVertexGram_eigen {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i)
    {s : Finset (Fin 4)} {a : Fin 4} (ha : a ∉ s) (k : Fin (boxCellSide m s a)) :
    ((boxDirectionalFactor m s a a).transpose * boxDirectionalFactor m s a a) *ᵥ
        boxCoordinateModeBasis m hm s a k =
      boxCoordinateModeValue m hm s a k • boxCoordinateModeBasis m hm s a k := by
  rw [boxDirectionalFactor_vertexGram (hm a) ha]
  simp only [boxCoordinateModeBasis, boxCoordinateModeValue, dite_eq_right ha]
  refine boxReindexFunctionBasis_eigen _ _ _
    (fun j => pathModeEigenvalue (pathModeAngle (m a - 1) j)) ?_ k
  intro j
  rw [pathVertexBasis_apply]
  exact pathVertexLaplacian_eigen _ (pathModeAngle_end j)

theorem boxDirectionalEdgeGram_eigen {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i)
    {s : Finset (Fin 4)} {a : Fin 4} (ha : a ∉ s) (k : Fin (boxCellSide m (insert a s) a)) :
    (boxDirectionalFactor m s a a * (boxDirectionalFactor m s a a).transpose) *ᵥ
        boxCoordinateModeBasis m hm (insert a s) a k =
      boxCoordinateModeValue m hm (insert a s) a k •
        boxCoordinateModeBasis m hm (insert a s) a k := by
  let e : Fin (m a - 1) ≃ Fin (boxCellSide m (insert a s) a) :=
    finCongr (by simp [boxCellSide])
  let A := pathIncidence (m a - 1) * (pathIncidence (m a - 1)).transpose
  let B := pathEdgeBasis (m a - 1)
  let eig := fun j : Fin (m a - 1) => pathModeEigenvalue (pathModeAngle (m a - 1) j.succ)
  have hmem : a ∈ insert a s := Finset.mem_insert_self a s
  have hA : boxDirectionalFactor m s a a * (boxDirectionalFactor m s a a).transpose =
      Matrix.reindex e e A := boxDirectionalFactor_edgeGram (hm a) ha
  have hB : boxCoordinateModeBasis m hm (insert a s) a = boxReindexFunctionBasis e B := by
    simp only [boxCoordinateModeBasis, dite_eq_left hmem, e, B]
  have hValue : boxCoordinateModeValue m hm (insert a s) a k = eig (e.symm k) := by
    simp only [boxCoordinateModeValue, dite_eq_left hmem, eig, e]
  have heig (j : Fin (m a - 1)) : A *ᵥ B j = eig j • B j := by
    simpa only [A, B, eig, pathEdgeBasis_apply] using
      pathEdgeLaplacian_eigen (pathModeAngle (m a - 1) j.succ) (pathModeAngle_end j.succ)
  rw [hA, hB, hValue]
  exact boxReindexFunctionBasis_eigen e A B eig heig k

end TruthMines.YangMills4DPlaquetteCorrelationLength
