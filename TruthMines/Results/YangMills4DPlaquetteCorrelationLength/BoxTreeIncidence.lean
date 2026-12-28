module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.BoxHodgeCoordinates

/-!
# Unit-volume rooted incidence of the native axial tree
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open Matrix
open scoped Matrix BigOperators

/-- Open-box vertices other than the root of the existing axial tree. -/
abbrev BoxRootedVertex (m : Fin 4 → ℕ) (hm : ∀ i, 1 ≤ m i) :=
  {x : BoxSite m // x ≠ boxRoot m hm}

/-- The directed incidence matrix with the root column deleted. -/
def boxRootedGradient {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    Matrix (BoxLink m) (BoxRootedVertex m hm) ℝ :=
  fun e v => (if v.1 = boxShift e.1.1 e.1.2 e.2 then 1 else 0) -
    (if v.1 = e.1.1 then 1 else 0)

/-- Reindex the tree rows of the rooted gradient by their far endpoints. -/
def boxTreeGradient {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    Matrix (BoxRootedVertex m hm) (BoxRootedVertex m hm) ℝ :=
  (boxRootedGradient hm).submatrix (fun v => ((boxTreeEndpointEquiv hm).symm v).1) id

/-- Lower endpoint of the tree edge into a non-root vertex. -/
def boxTreeParentSite {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) (v : BoxRootedVertex m hm) :
    BoxSite m :=
  ((boxTreeEndpointEquiv hm).symm v).1.1.1

private def boxVertexRank {m : Fin 4 → ℕ} (x : BoxSite m) : ℕ :=
  ∑ i : Fin 4, (x i).1

private theorem boxVertexRank_shift {m : Fin 4 → ℕ} (x : BoxSite m) (a : Fin 4)
    (h : (x a).1 + 1 < m a) : boxVertexRank (boxShift x a h) = boxVertexRank x + 1 := by
  have he :
      (∑ i ∈ Finset.univ.erase a, (boxShift x a h i).1) =
        ∑ i ∈ Finset.univ.erase a, (x i).1 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [boxShift_apply_ne x h (Finset.mem_erase.mp hi).1]
  unfold boxVertexRank
  rw [← Finset.sum_erase_add Finset.univ (fun i => (boxShift x a h i).1) (Finset.mem_univ a),
    ← Finset.sum_erase_add Finset.univ (fun i => (x i).1) (Finset.mem_univ a),
    he, boxShift_apply_eq]
  omega

private theorem boxTreeParentSite_rank {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i)
    (v : BoxRootedVertex m hm) :
    boxVertexRank (boxTreeParentSite hm v) + 1 = boxVertexRank v.1 := by
  let e := (boxTreeEndpointEquiv hm).symm v
  have hhead : boxShift e.1.1.1 e.1.1.2 e.1.2 = v.1 :=
    congrArg Subtype.val ((boxTreeEndpointEquiv hm).apply_symm_apply v)
  change boxVertexRank e.1.1.1 + 1 = boxVertexRank v.1
  rw [← boxVertexRank_shift _ _ e.1.2, hhead]

theorem boxTreeGradient_apply {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i)
    (v w : BoxRootedVertex m hm) : boxTreeGradient hm v w =
    (if w = v then 1 else 0) - (if w.1 = boxTreeParentSite hm v then 1 else 0) := by
  let e := (boxTreeEndpointEquiv hm).symm v
  have hhead : boxShift e.1.1.1 e.1.1.2 e.1.2 = v.1 :=
    congrArg Subtype.val ((boxTreeEndpointEquiv hm).apply_symm_apply v)
  simp only [boxTreeGradient, Matrix.submatrix_apply, id_eq, boxRootedGradient]
  change (if w.1 = boxShift e.1.1.1 e.1.1.2 e.1.2 then (1 : ℝ) else 0) -
    (if w.1 = e.1.1.1 then 1 else 0) = _
  rw [hhead]
  by_cases hp : w.1 = ((boxTreeEndpointEquiv hm).symm v).1.1.1
  · simp [Subtype.ext_iff, boxTreeParentSite, e, hp]
  · simp [Subtype.ext_iff, boxTreeParentSite, e, hp]

/-- In the endpoint indexing the tree-incidence block is lower unit-triangular,
even though the rank of a vertex need not determine it uniquely. -/
theorem det_boxTreeGradient {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    (boxTreeGradient hm).det = 1 := by
  classical
  let r : BoxRootedVertex m hm → ℕ := fun v => boxVertexRank v.1
  have htri : Matrix.BlockTriangular (boxTreeGradient hm).transpose r := by
    intro i j hij
    rw [Matrix.transpose_apply, boxTreeGradient_apply]
    have hne : i ≠ j := fun h => (ne_of_gt hij) (congrArg r h)
    have hp : i.1 ≠ boxTreeParentSite hm j := by
      intro h
      have hj := boxTreeParentSite_rank hm j
      rw [← h] at hj
      change boxVertexRank j.1 < boxVertexRank i.1 at hij
      omega
    simp [hne, hp]
  rw [← Matrix.det_transpose (boxTreeGradient hm), htri.det]
  apply Finset.prod_eq_one
  intro k _
  have hblock : (boxTreeGradient hm).transpose.toSquareBlock r k = 1 := by
    ext i j
    change boxTreeGradient hm j.1 i.1 = (1 : Matrix _ _ ℝ) i j
    rw [boxTreeGradient_apply, Matrix.one_apply]
    have hp : i.1.1 ≠ boxTreeParentSite hm j.1 := by
      intro h
      have hj := boxTreeParentSite_rank hm j.1
      rw [← h] at hj
      have hi : boxVertexRank i.1.1 = k := i.2
      have hk : boxVertexRank j.1.1 = k := j.2
      omega
    simp [hp, Subtype.ext_iff]
  simp [hblock]


/-- List the native edges as the rooted tree endpoints followed by the chords. -/
def boxAxialFrameIndex {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    (BoxRootedVertex m hm ⊕ BoxNonTreeLink m) ≃ BoxLink m :=
  (Equiv.sumCongr (boxTreeEndpointEquiv hm).symm (Equiv.refl _)).trans
    (Equiv.sumCompl fun e : BoxLink m => isBoxTreeLink e)

/-- Rooted gradient with rows in the native axial order. -/
def boxAxialGradient {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    Matrix (BoxRootedVertex m hm ⊕ BoxNonTreeLink m) (BoxRootedVertex m hm) ℝ :=
  (boxRootedGradient hm).submatrix (boxAxialFrameIndex hm) id

/-- Axial coordinate insertion: tree rows are pinned to zero. -/
def boxAxialInsertion {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    Matrix (BoxRootedVertex m hm ⊕ BoxNonTreeLink m) (BoxNonTreeLink m) ℝ :=
  Matrix.fromRows 0 1

/-- Rooted gradients and axial coordinate vectors form a unit-volume
frame on the actual open-box link space. -/
theorem det_boxAxialFrame {m : Fin 4 → ℕ} (hm : ∀ i, 1 ≤ m i) :
    (Matrix.fromCols (boxAxialGradient hm) (boxAxialInsertion hm)).det = 1 := by
  let C : Matrix (BoxNonTreeLink m) (BoxRootedVertex m hm) ℝ :=
    (boxRootedGradient hm).submatrix Subtype.val id
  have hF : Matrix.fromCols (boxAxialGradient hm) (boxAxialInsertion hm) =
      Matrix.fromBlocks (boxTreeGradient hm) 0 C (1 : Matrix (BoxNonTreeLink m) (BoxNonTreeLink m) ℝ) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [hF, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, det_boxTreeGradient]

end TruthMines.YangMills4DPlaquetteCorrelationLength
