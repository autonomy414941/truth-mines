module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxCoordinateLaplacian

/-!
# Mixed derivative cancellation for the open-box Hodge Laplacian
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.LinearAlgebra.DiscreteHodge
open Matrix

/-- The two orders of the active plane directions give the same rectangle. -/
def boxPlaneSwap (m : Fin 4 → ℕ) (a b : Fin 4) :
    BoxSite (boxCellSide m {a, b}) ≃ BoxSite (boxCellSide m {b, a}) :=
  Equiv.piCongrRight fun i => finCongr (by simp [boxCellSide, or_comm])

/-- Factor of the derivative of the a-component in the b-direction,
with plane coordinates in the reversed order. -/
def boxPlaneFirstFactor (m : Fin 4 → ℕ) (a b i : Fin 4) :
    Matrix (Fin (boxCellSide m {a, b} i)) (Fin (boxCellSide m {a} i)) ℝ :=
  (boxDirectionalFactor m {a} b i).submatrix
    (finCongr (by simp [boxCellSide, or_comm])) id

/-- Orthogonal reindexing of the first directional plane Gram. -/
theorem boxPlaneFirstFactor_gram (m : Fin 4 → ℕ) (a b i : Fin 4) :
    (boxPlaneFirstFactor m a b i).transpose * boxPlaneFirstFactor m a b i =
      (boxDirectionalFactor m {a} b i).transpose * boxDirectionalFactor m {a} b i := by
  simp only [boxPlaneFirstFactor, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

private theorem mappedIdentity_apply {q r s : ℕ}
    (e : Fin r ≃ Fin q) (f : Fin s ≃ Fin q)
    (he : ∀ x, (e x).val = x.val) (hf : ∀ y, (f y).val = y.val) (x : Fin r) (y : Fin s) :
    ((1 : Matrix (Fin q) (Fin q) ℝ).submatrix e f) x y = if y.val = x.val then 1 else 0 := by
  simp only [Matrix.submatrix_apply, Matrix.one_apply, Fin.ext_iff, he, hf, eq_comm (a := x.val) (b := y.val)]

private theorem mappedPathIncidence_apply {q r s : ℕ}
    (e : Fin r ≃ Fin q) (f : Fin s ≃ Fin (q + 1))
    (he : ∀ x, (e x).val = x.val) (hf : ∀ y, (f y).val = y.val) (x : Fin r) (y : Fin s) :
    ((pathIncidence q).submatrix e f) x y =
      (if y.val = x.val + 1 then 1 else 0) - (if y.val = x.val then 1 else 0) := by
  simp only [Matrix.submatrix_apply, pathIncidence, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc,
    he, hf]

private theorem mixedSubmatrix_eq {A B U V a b u v : ℕ}
    (eA : Fin a ≃ Fin A) (eB : Fin b ≃ Fin B) (eU : Fin u ≃ Fin U) (eV : Fin v ≃ Fin V)
    (CA : Matrix (Fin U) (Fin A) ℝ) (CB : Matrix (Fin U) (Fin B) ℝ)
    (DA : Matrix (Fin A) (Fin V) ℝ) (DB : Matrix (Fin B) (Fin V) ℝ)
    (h : CA.transpose * CB = DA * DB.transpose) :
    (CA.submatrix eU eA).transpose * CB.submatrix eU eB =
      DA.submatrix eA eV * (DB.submatrix eB eV).transpose := by
  simp only [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, h]

/-- In each one-dimensional factor, the mixed term from curl is the
transpose-paired gradient term before the curl sign is inserted. -/
theorem boxPlaneMixedFactor (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i)
    {a b : Fin 4} (hab : a ≠ b) (i : Fin 4) :
    (boxPlaneFirstFactor m a b i).transpose * boxDirectionalFactor m {b} a i =
      boxDirectionalFactor m ∅ a i * (boxDirectionalFactor m ∅ b i).transpose := by
  by_cases hi : i = a
  · subst i
    let q := m a - 1
    have hq : q + 1 = m a := by have := hm a; dsimp [q]; omega
    let eA : Fin (boxCellSide m {a} a) ≃ Fin q := finCongr (by simp [boxCellSide, q])
    let eB : Fin (boxCellSide m {b} a) ≃ Fin (q + 1) := finCongr (by simp [boxCellSide, hab, hq])
    let eW : Fin (boxCellSide m {a, b} a) ≃ Fin q := finCongr (by simp [boxCellSide, q])
    let eV : Fin (boxCellSide m ∅ a) ≃ Fin (q + 1) := finCongr (by simp [boxCellSide, hq])
    have hA : boxPlaneFirstFactor m a b a =
        (1 : Matrix (Fin q) (Fin q) ℝ).submatrix eW eA := by
      ext x y
      rw [mappedIdentity_apply eW eA (fun _ => rfl) (fun _ => rfl)]
      simp only [boxPlaneFirstFactor, Matrix.submatrix_apply, boxDirectionalFactor, ite_eq_right hab]; rfl
    have hB : boxDirectionalFactor m {b} a a = (pathIncidence q).submatrix eW eB := by
      ext x y
      rw [mappedPathIncidence_apply eW eB (fun _ => rfl) (fun _ => rfl)]
      simp only [boxDirectionalFactor]; rfl
    have hGA : boxDirectionalFactor m ∅ a a = (pathIncidence q).submatrix eA eV := by
      ext x y
      erw [mappedPathIncidence_apply eA eV (fun _ => rfl) (fun _ => rfl)]
      simp only [boxDirectionalFactor]; rfl
    have hGB : boxDirectionalFactor m ∅ b a =
        (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).submatrix eB eV := by
      ext x y
      erw [mappedIdentity_apply eB eV (fun _ => rfl) (fun _ => rfl)]
      simp only [boxDirectionalFactor, ite_eq_right hab]
    rw [hA, hB, hGA, hGB]
    exact mixedSubmatrix_eq eA eB eW eV 1 (pathIncidence q) (pathIncidence q) 1 (by simp)
  · by_cases hj : i = b
    · subst i
      let q := m b - 1
      have hq : q + 1 = m b := by have := hm b; dsimp [q]; omega
      let eA : Fin (boxCellSide m {a} b) ≃ Fin (q + 1) := finCongr (by simp [boxCellSide, hi, hq])
      let eB : Fin (boxCellSide m {b} b) ≃ Fin q := finCongr (by simp [boxCellSide, q])
      let eW : Fin (boxCellSide m {a, b} b) ≃ Fin q := finCongr (by simp [boxCellSide, q])
      let eV : Fin (boxCellSide m ∅ b) ≃ Fin (q + 1) := finCongr (by simp [boxCellSide, hq])
      have hA : boxPlaneFirstFactor m a b b = (pathIncidence q).submatrix eW eA := by
        ext x y
        rw [mappedPathIncidence_apply eW eA (fun _ => rfl) (fun _ => rfl)]
        simp only [boxPlaneFirstFactor, Matrix.submatrix_apply, boxDirectionalFactor]; rfl
      have hB : boxDirectionalFactor m {b} a b =
          (1 : Matrix (Fin q) (Fin q) ℝ).submatrix eW eB := by
        ext x y
        rw [mappedIdentity_apply eW eB (fun _ => rfl) (fun _ => rfl)]
        simp only [boxDirectionalFactor, ite_eq_right hi]
      have hGA : boxDirectionalFactor m ∅ a b =
          (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).submatrix eA eV := by
        ext x y
        erw [mappedIdentity_apply eA eV (fun _ => rfl) (fun _ => rfl)]
        simp only [boxDirectionalFactor, ite_eq_right hi]
      have hGB : boxDirectionalFactor m ∅ b b = (pathIncidence q).submatrix eB eV := by
        ext x y
        erw [mappedPathIncidence_apply eB eV (fun _ => rfl) (fun _ => rfl)]
        simp only [boxDirectionalFactor]; rfl
      rw [hA, hB, hGA, hGB]
      exact mixedSubmatrix_eq eA eB eW eV (pathIncidence q) 1 1 (pathIncidence q) (by simp)
    · let eA : Fin (boxCellSide m {a} i) ≃ Fin (m i) := finCongr (by simp [boxCellSide, hi])
      let eB : Fin (boxCellSide m {b} i) ≃ Fin (m i) := finCongr (by simp [boxCellSide, hj])
      let eW : Fin (boxCellSide m {a, b} i) ≃ Fin (m i) := finCongr (by simp [boxCellSide, hi, hj])
      let eV : Fin (boxCellSide m ∅ i) ≃ Fin (m i) := finCongr (by simp [boxCellSide])
      have hA : boxPlaneFirstFactor m a b i = (1 : Matrix (Fin (m i)) (Fin (m i)) ℝ).submatrix eW eA := by
        ext x y
        rw [mappedIdentity_apply eW eA (fun _ => rfl) (fun _ => rfl)]
        simp only [boxPlaneFirstFactor, Matrix.submatrix_apply, boxDirectionalFactor, ite_eq_right hj]; rfl
      have hB : boxDirectionalFactor m {b} a i = (1 : Matrix (Fin (m i)) (Fin (m i)) ℝ).submatrix eW eB := by
        ext x y
        rw [mappedIdentity_apply eW eB (fun _ => rfl) (fun _ => rfl)]
        simp only [boxDirectionalFactor, ite_eq_right hi]
      have hGA : boxDirectionalFactor m ∅ a i = (1 : Matrix (Fin (m i)) (Fin (m i)) ℝ).submatrix eA eV := by
        ext x y
        erw [mappedIdentity_apply eA eV (fun _ => rfl) (fun _ => rfl)]
        simp only [boxDirectionalFactor, ite_eq_right hi]
      have hGB : boxDirectionalFactor m ∅ b i = (1 : Matrix (Fin (m i)) (Fin (m i)) ℝ).submatrix eB eV := by
        ext x y
        erw [mappedIdentity_apply eB eV (fun _ => rfl) (fun _ => rfl)]
        simp only [boxDirectionalFactor, ite_eq_right hj]
      rw [hA, hB, hGA, hGB]
      exact mixedSubmatrix_eq eA eB eW eV 1 1 1 1 (by simp)

/-- The first oriented plane derivative, using the shared plane index. -/
def boxPlaneFirst (m : Fin 4 → ℕ) (a b : Fin 4) :
    Matrix (BoxSite (boxCellSide m {a, b})) (BoxSite (boxCellSide m {a})) ℝ :=
  rectangleTensor (boxPlaneFirstFactor m a b)

/-- The first oriented plane derivative is just the usual tensor with its
plane axes listed oppositely. -/
theorem boxPlaneFirst_submatrix (m : Fin 4 → ℕ) (a b : Fin 4) :
    boxPlaneFirst m a b =
      (rectangleTensor (boxDirectionalFactor m {a} b)).submatrix (boxPlaneSwap m a b) id := rfl

/-- The curl's mixed Gram term cancels the gradient's mixed Gram term. -/
theorem boxPlaneMixedGram (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) {a b : Fin 4} (hab : a ≠ b) :
    (boxPlaneFirst m a b).transpose * rectangleTensor (boxDirectionalFactor m {b} a) =
      rectangleTensor (boxDirectionalFactor m ∅ a) *
        (rectangleTensor (boxDirectionalFactor m ∅ b)).transpose := by
  simp only [boxPlaneFirst, rectangleTensor_transpose, rectangleTensor_mul]
  exact congrArg rectangleTensor (funext (boxPlaneMixedFactor m hm hab))

end TruthMines.YangMills4DPlaquetteCorrelationLength
