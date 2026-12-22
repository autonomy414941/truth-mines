module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxNativeCurlBlocks

/-!
# Separation of the native open-box one-form Hodge matrix
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.LinearAlgebra.DiscreteHodge
open Matrix
open scoped Matrix BigOperators

/-- The physical one-form Hodge entries in directional coordinates,
with the plaquette sum separated into oriented planes. -/
theorem boxNativeHodge_coordinate_entry {m : Fin 4 → ℕ} (a b : Fin 4)
    (x : BoxSite (boxCellSide m {a})) (y : BoxSite (boxCellSide m {b})) :
    boxNativeHodgeMatrix m ((boxLinkCoordinates m).symm ⟨a, x⟩)
        ((boxLinkCoordinates m).symm ⟨b, y⟩) =
      (rectangleTensor (boxDirectionalFactor m ∅ a) *
        (rectangleTensor (boxDirectionalFactor m ∅ b)).transpose) x y +
      (∑ p : BoxCoordinatePlane,
        (boxNativeCurlBlock m p a).transpose * boxNativeCurlBlock m p b) x y := by
  classical
  let E := (boxLinkCoordinates m).symm
  let V := boxEmptyCellEquiv m
  let P := (boxPlaquetteCoordinates m).symm
  let G := boxNativeGradientMatrix m
  let C := boxNativeCurlMatrix m
  change (G * G.transpose + C.transpose * C) (E ⟨a, x⟩) (E ⟨b, y⟩) = _
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply]
  congr 1
  · calc
      _ = ∑ z, G (E ⟨a, x⟩) (V z) * G (E ⟨b, y⟩) (V z) :=
        (Equiv.sum_comp V (fun z => G (E ⟨a, x⟩) z * G (E ⟨b, y⟩) z)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        rw [show G (E ⟨a, x⟩) (V z) = _ from boxNativeGradientMatrix_tensor_entry ⟨a, x⟩ z,
          show G (E ⟨b, y⟩) (V z) = _ from boxNativeGradientMatrix_tensor_entry ⟨b, y⟩ z]
        rfl
  · calc
      _ = ∑ z, C (P z) (E ⟨a, x⟩) * C (P z) (E ⟨b, y⟩) :=
        (Equiv.sum_comp P (fun z => C z (E ⟨a, x⟩) * C z (E ⟨b, y⟩))).symm
      _ = _ := Fintype.sum_sigma' (fun p z => boxNativeCurlBlock m p a z x * boxNativeCurlBlock m p b z y)

private theorem boxNativeCurlBlock_mixed_sum {m : Fin 4 → ℕ} {a b : Fin 4} (hab : a < b) :
    (∑ p : BoxCoordinatePlane, (boxNativeCurlBlock m p a).transpose * boxNativeCurlBlock m p b) =
      -((boxPlaneFirst m a b).transpose * rectangleTensor (boxDirectionalFactor m {b} a)) := by
  classical
  let p : BoxCoordinatePlane := ⟨(a, b), hab⟩
  rw [Finset.sum_eq_single p]
  · have h₁ : boxNativeCurlBlock m p a = -(boxPlaneFirst m a b) :=
      boxNativeCurlBlock_first m p
    have h₂ : boxNativeCurlBlock m p b = rectangleTensor (boxDirectionalFactor m {b} a) :=
      boxNativeCurlBlock_second m p
    rw [h₁, h₂, Matrix.transpose_neg, Matrix.neg_mul]
  · intro q _ hq
    by_cases ha : q.1.1 = a ∨ q.1.2 = a
    · by_cases hb : q.1.1 = b ∨ q.1.2 = b
      · exfalso
        apply hq
        apply Subtype.ext
        rcases ha with h₁ | h₁ <;> rcases hb with h₂ | h₂
        · exact ((ne_of_lt hab) (h₁.symm.trans h₂)).elim
        · exact Prod.ext h₁ h₂
        · have h := q.2
          rw [h₁, h₂] at h
          exact (lt_asymm hab h).elim
        · exact ((ne_of_lt hab) (h₁.symm.trans h₂)).elim
      · push Not at hb
        rw [boxNativeCurlBlock_none m q hb.1 hb.2, Matrix.mul_zero]
    · push Not at ha
      rw [boxNativeCurlBlock_none m q ha.1 ha.2, Matrix.transpose_zero, Matrix.zero_mul]
  · simp

private theorem boxNativeHodge_cross_of_lt {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i)
    {a b : Fin 4} (hab : a < b)
    (x : BoxSite (boxCellSide m {a})) (y : BoxSite (boxCellSide m {b})) :
    boxNativeHodgeMatrix m ((boxLinkCoordinates m).symm ⟨a, x⟩)
      ((boxLinkCoordinates m).symm ⟨b, y⟩) = 0 := by
  rw [boxNativeHodge_coordinate_entry, boxNativeCurlBlock_mixed_sum hab,
    boxPlaneMixedGram m hm (ne_of_lt hab)]
  exact add_neg_cancel _

/-- The physical Hodge matrix has no mixed orientation entries. -/
theorem boxNativeHodge_cross {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i) {a b : Fin 4} (hab : a ≠ b)
    (x : BoxSite (boxCellSide m {a})) (y : BoxSite (boxCellSide m {b})) :
    boxNativeHodgeMatrix m ((boxLinkCoordinates m).symm ⟨a, x⟩)
      ((boxLinkCoordinates m).symm ⟨b, y⟩) = 0 := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact boxNativeHodge_cross_of_lt hm h x y
  · have hSym : (boxNativeHodgeMatrix m).transpose = boxNativeHodgeMatrix m := by
      simp only [boxNativeHodgeMatrix, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [← hSym, Matrix.transpose_apply]
    exact boxNativeHodge_cross_of_lt hm h y x

private def boxPlaneOfOther (a b : Fin 4) (h : b ≠ a) : BoxCoordinatePlane :=
  if h' : a < b then ⟨(a, b), h'⟩ else ⟨(b, a), lt_of_le_of_ne (le_of_not_gt h') h⟩

private def boxPlaneOther (a : Fin 4) (p : BoxCoordinatePlane) : Fin 4 :=
  if p.1.1 = a then p.1.2 else p.1.1

private theorem boxPlaneOfOther_lt {a b : Fin 4} (h : a < b) :
    boxPlaneOfOther a b (ne_of_gt h) = ⟨(a, b), h⟩ := by
  simp [boxPlaneOfOther, h]

private theorem boxPlaneOfOther_gt {a b : Fin 4} (h : b < a) :
    boxPlaneOfOther a b (ne_of_lt h) = ⟨(b, a), h⟩ := by
  simp [boxPlaneOfOther, lt_asymm h]

private theorem boxPlaneOther_inverse {a b : Fin 4} (h : b ≠ a) :
    boxPlaneOther a (boxPlaneOfOther a b h) = b := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [boxPlaneOfOther_gt h']
    simp [boxPlaneOther, h]
  · rw [boxPlaneOfOther_lt h']
    simp [boxPlaneOther]

private theorem boxPlaneOther_ne {a : Fin 4} (p : BoxCoordinatePlane) :
    boxPlaneOther a p ≠ a := by
  unfold boxPlaneOther
  split
  · rename_i h
    simpa only [h] using (ne_of_lt p.2).symm
  · assumption

private theorem boxPlaneOfOther_inverse {a : Fin 4} (p : BoxCoordinatePlane)
    (h : p.1.1 = a ∨ p.1.2 = a) :
    boxPlaneOfOther a (boxPlaneOther a p) (boxPlaneOther_ne p) = p := by
  obtain ⟨⟨b, c⟩, hp⟩ := p
  rcases h with h | h
  · change b = a at h
    subst b
    simpa [boxPlaneOther] using boxPlaneOfOther_lt hp
  · change c = a at h
    subst c
    have hne : b ≠ a := ne_of_lt hp
    simpa only [boxPlaneOther, ite_eq_right hne] using boxPlaneOfOther_gt hp

private theorem boxNativeCurlBlock_gram_of_other {m : Fin 4 → ℕ} {a j : Fin 4} (h : j ≠ a) :
    let p := boxPlaneOfOther a j h
    (boxNativeCurlBlock m p a).transpose * boxNativeCurlBlock m p a =
      (rectangleTensor (boxDirectionalFactor m {a} j)).transpose *
        rectangleTensor (boxDirectionalFactor m {a} j) := by
  dsimp only
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [boxPlaneOfOther_gt h']
    have h₂ : boxNativeCurlBlock m ⟨(j, a), h'⟩ a =
        rectangleTensor (boxDirectionalFactor m {a} j) := boxNativeCurlBlock_second m _
    rw [h₂]
  · rw [boxPlaneOfOther_lt h']
    have h₁ : boxNativeCurlBlock m ⟨(a, j), h'⟩ a = -(boxPlaneFirst m a j) :=
      boxNativeCurlBlock_first m _
    rw [h₁, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    simp only [boxPlaneFirst, rectangleTensor_transpose, rectangleTensor_mul, boxPlaneFirstFactor_gram]

private theorem boxNativeCurlBlock_diag_sum {m : Fin 4 → ℕ} (a : Fin 4) :
    (∑ p : BoxCoordinatePlane, (boxNativeCurlBlock m p a).transpose * boxNativeCurlBlock m p a) =
      ∑ j ∈ Finset.univ.erase a,
        (rectangleTensor (boxDirectionalFactor m {a} j)).transpose *
          rectangleTensor (boxDirectionalFactor m {a} j) := by
  classical
  let F (p : BoxCoordinatePlane) := (boxNativeCurlBlock m p a).transpose * boxNativeCurlBlock m p a
  let P : Finset BoxCoordinatePlane := Finset.univ.filter fun p => p.1.1 = a ∨ p.1.2 = a
  have hF : (∑ p, F p) = ∑ p ∈ P, F p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs with hp
    · rfl
    · push Not at hp
      simp only [F, boxNativeCurlBlock_none m p hp.1 hp.2, Matrix.mul_zero]
  change (∑ p, F p) = _
  rw [hF]
  symm
  refine Finset.sum_bij (fun j hj => boxPlaneOfOther a j (Finset.mem_erase.mp hj).1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hj' with h | h
    · rw [boxPlaneOfOther_gt h]
      simp [P]
    · rw [boxPlaneOfOther_lt h]
      simp [P]
  · intro i hi j hj h
    simpa only [boxPlaneOther_inverse] using congrArg (boxPlaneOther a) h
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    exact ⟨boxPlaneOther a p, Finset.mem_erase.mpr ⟨boxPlaneOther_ne p, Finset.mem_univ _⟩,
      boxPlaneOfOther_inverse p h⟩
  · intro j hj
    exact (boxNativeCurlBlock_gram_of_other (Finset.mem_erase.mp hj).1).symm

/-- On the diagonal orientation block, the true Hodge has the edge Gram
in that direction and vertex Grams in the transverse directions. -/
theorem boxNativeHodge_diag {m : Fin 4 → ℕ} (a : Fin 4)
    (x y : BoxSite (boxCellSide m {a})) :
    boxNativeHodgeMatrix m ((boxLinkCoordinates m).symm ⟨a, x⟩)
      ((boxLinkCoordinates m).symm ⟨a, y⟩) = boxEdgeCoordinateLap m a x y := by
  classical
  let B (j : Fin 4) : Matrix (BoxSite (boxCellSide m {a})) (BoxSite (boxCellSide m {a})) ℝ :=
    rectangleTensor (boxEdgeCoordinateGram m a j)
  let G : Matrix (BoxSite (boxCellSide m {a})) (BoxSite (boxCellSide m ∅)) ℝ :=
    rectangleTensor (boxDirectionalFactor m ∅ a)
  let F (j : Fin 4) :=
    (rectangleTensor (boxDirectionalFactor m {a} j)).transpose *
      rectangleTensor (boxDirectionalFactor m {a} j)
  have hA : B a = G * G.transpose := by
    change rectangleTensor (boxEdgeCoordinateGram m a a) =
      rectangleTensor (boxDirectionalFactor m ∅ a) *
        (rectangleTensor (boxDirectionalFactor m ∅ a)).transpose
    rw [rectangleTensor_transpose, rectangleTensor_mul]
    apply congrArg rectangleTensor
    funext i
    exact ite_eq_left rfl
  have hB {j : Fin 4} (h : j ≠ a) : B j = F j := by
    change rectangleTensor (boxEdgeCoordinateGram m a j) =
      (rectangleTensor (boxDirectionalFactor m (insert a ∅) j)).transpose *
        rectangleTensor (boxDirectionalFactor m (insert a ∅) j)
    rw [rectangleTensor_transpose, rectangleTensor_mul]
    apply congrArg rectangleTensor
    funext i
    exact ite_eq_right h
  have hLap : (boxEdgeCoordinateLap m a :
      Matrix (BoxSite (boxCellSide m {a})) (BoxSite (boxCellSide m {a})) ℝ) =
        G * G.transpose + ∑ j ∈ Finset.univ.erase a, F j := by
    change (∑ j, B j) = _
    rw [← Finset.add_sum_erase Finset.univ B (Finset.mem_univ a), hA]
    congr 1
    exact Finset.sum_congr rfl fun j hj => hB (Finset.mem_erase.mp hj).1
  rw [boxNativeHodge_coordinate_entry, boxNativeCurlBlock_diag_sum]
  exact (congrFun (congrFun hLap x) y).symm

/-- The actual open-box Hodge matrix separates into the four Wilson edge orientations. -/
theorem boxNativeHodge_submatrix {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i) :
    (boxNativeHodgeMatrix m).submatrix (boxLinkCoordinates m).symm (boxLinkCoordinates m).symm =
      Matrix.blockDiagonal' (m' := fun a : Fin 4 => BoxSite (boxCellSide m {a}))
        (boxEdgeCoordinateLap m) := by
  let B (a : Fin 4) : Matrix (BoxSite (boxCellSide m {a})) (BoxSite (boxCellSide m {a})) ℝ :=
    boxEdgeCoordinateLap m a
  change _ = Matrix.blockDiagonal' B
  ext i j
  obtain ⟨a, x⟩ := i
  obtain ⟨b, y⟩ := j
  by_cases h : a = b
  · subst b
    rw [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply_eq]
    exact boxNativeHodge_diag a x y
  · rw [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply_ne B x y h]
    exact boxNativeHodge_cross hm h x y

/-- Exact mode product of the true native one-form Hodge matrix. -/
theorem det_boxNativeHodge_modes (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) :
    (boxNativeHodgeMatrix m).det =
      ∏ a : Fin 4, ∏ k : BoxSite (boxCellSide m {a}), boxCellModeTotal m hm {a} k := by
  classical
  let B (a : Fin 4) : Matrix (BoxSite (boxCellSide m {a})) (BoxSite (boxCellSide m {a})) ℝ :=
    boxEdgeCoordinateLap m a
  let H := Matrix.blockDiagonal' B
  have hH := (Matrix.blockTriangular_blockDiagonal' B).det_fintype
  calc
    _ = H.det := by
      rw [← Matrix.det_submatrix_equiv_self (boxLinkCoordinates m).symm]
      exact congrArg Matrix.det (boxNativeHodge_submatrix hm)
    _ = ∏ a : Fin 4, (B a).det := by
      rw [hH]
      apply Finset.prod_congr rfl
      intro a _
      let e : BoxSite (boxCellSide m {a}) ≃
          {z : Σ b : Fin 4, BoxSite (boxCellSide m {b}) // z.1 = a} := {
        toFun x := ⟨⟨a, x⟩, rfl⟩
        invFun z := z.2 ▸ z.1.2
        left_inv _ := rfl
        right_inv := by rintro ⟨⟨b, x⟩, rfl⟩; rfl }
      rw [← Matrix.det_submatrix_equiv_self e]
      apply congrArg Matrix.det
      ext x y
      exact Matrix.blockDiagonal'_apply_eq B a x y
    _ = _ := by
      apply Finset.prod_congr rfl
      intro a _
      have ha := det_shifted_boxEdgeCoordinateLap m hm a 0
      simp only [zero_smul, zero_add] at ha
      exact ha

end TruthMines.YangMills4DPlaquetteCorrelationLength
