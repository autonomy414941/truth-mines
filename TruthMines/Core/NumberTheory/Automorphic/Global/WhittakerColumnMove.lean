/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicColumnSymmetry
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicGeometry
public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicProjectiveDensity

/-!
# Motion of one adelic column under the actual leading general linear block

This is the matrix change of variables used to identify all nonzero rational
column frequencies with the fixed generic Whittaker character.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open Matrix NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

variable {m n r : ℕ} {R : Type*} [CommRing R]
variable {K : Type*} [Field K] [NumberField K]

/-- A single column written as the cross-block matrix for the previous rank. -/
def singleColumnCrossBlock (_hrn : r < n) (x : Fin r → R) :
    Matrix (Fin r) (Fin (n - r)) R :=
  fun i j => if j.val = 0 then x i else 0

theorem columnVector_matrix_eq_upperBlocks (hrn : r < n) (x : Fin r → R) :
    (columnVector hrn x).val.val = upperBlocks (Nat.le_of_lt hrn) 1 (singleColumnCrossBlock hrn x) 1 := by
  let h := Nat.le_of_lt hrn
  let u := (afterColumns_singleColumn_split n r).lift R (columnVector hrn x)
  change u.val.val = _
  rw [radical_matrix_eq_upperBlocks h u]
  have hx : radicalCrossBlock h u = singleColumnCrossBlock hrn x := by
    ext i j
    change (columnVector hrn x).val (Fin.castLE h i) (tailIndex h j) =
      if j.val = 0 then x i else 0
    by_cases hj : j.val = 0
    · have hh : tailIndex h j = (⟨r, hrn⟩ : Fin n) :=
        Fin.ext (by change r + j.val = r; simp [hj])
      simp only [hh, ite_eq_left hj, columnVector_entry]
    · have hh : ¬ (singleColumn n r).lt (Fin.castLE h i) (tailIndex h j) := by
        intro hh
        have hh' : r + j.val = r := ((singleColumn_lt r _ _).mp hh).2
        omega
      rw [(columnVector hrn x).property hh, Matrix.one_apply_ne (leading_head_ne_tail h i j),
        ite_eq_right hj]
  have hd : radicalTailBlock h u = 1 := by
    ext i j
    change (columnVector hrn x).val (tailIndex h i) (tailIndex h j) = (1 : Matrix _ _ R) i j
    have hnot : ¬ (singleColumn n r).lt (tailIndex h i) (tailIndex h j) := by
      intro ht
      obtain ⟨h₁, h₂⟩ := (singleColumn_lt r _ _).mp ht
      change r + i.val < r + j.val at h₁
      change r + j.val = r at h₂
      omega
    rw [(columnVector hrn x).property hnot]
    have he : tailIndex h i = tailIndex h j ↔ i = j := by
      constructor
      · intro ht
        have hh : r + i.val = r + j.val := congrArg (fun k : Fin n => k.val) ht
        exact Fin.ext (by omega)
      · rintro rfl
        rfl
    simp only [Matrix.one_apply, he]
  rw [hx, hd]

/-- The previous-rank block acts by usual matrix multiplication on the
genuine additive column. -/
theorem leadingBlockGL_conj_columnVector (hrn : r < n) (a : Gn r R) (x : Fin r → R) :
    leadingBlockGL (Nat.le_of_lt hrn) a * (columnVector hrn x).val *
      (leadingBlockGL (Nat.le_of_lt hrn) a)⁻¹ =
    (columnVector hrn (a.val *ᵥ x)).val := by
  apply Units.ext
  change (leadingBlockGL (Nat.le_of_lt hrn) a).val * (columnVector hrn x).val.val *
    ((leadingBlockGL (Nat.le_of_lt hrn) a)⁻¹).val = _
  rw [columnVector_matrix_eq_upperBlocks, leadingBlockGL_conj_upperBlocks,
    columnVector_matrix_eq_upperBlocks]
  congr 1
  ext i j
  by_cases hj : j.val = 0 <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, singleColumnCrossBlock, hj]

/-- Embedding the last-column root subgroup of a leading block gives the
same root subgroup and the same vector coordinates in the larger group. -/
theorem leadingBlockGL_columnVector (hrn : r < n) (x : Fin r → R) :
    leadingBlockGL (Nat.succ_le_of_lt hrn) (columnVector (Nat.lt_succ_self r) x).val =
      (columnVector hrn x).val := by
  apply GeneralLinearGroup.ext
  intro i j
  let h := Nat.succ_le_of_lt hrn
  rcases leadingBlockIndex_cases h i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases leadingBlockIndex_cases h j with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [leadingBlockGL_inl_inl]
    have he : (singleColumn (r + 1) r).lt i j ↔
        (singleColumn n r).lt (Fin.castLE h i) (Fin.castLE h j) := by
      simp only [singleColumn_lt, Fin.lt_def, Fin.val_castLE]
    by_cases hr : (singleColumn (r + 1) r).lt i j
    · let k := columnIndexEquiv (Nat.lt_succ_self r) ⟨(i,j), hr⟩
      have hi : i = Fin.castLE (Nat.le_of_lt (Nat.lt_succ_self r)) k := Fin.ext rfl
      have hj : j = (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) :=
        Fin.ext ((singleColumn_lt r i j).mp hr).2
      rw [hi, hj, columnVector_entry]
      change x k = (columnVector hrn x).val
        (Fin.castLE (Nat.le_of_lt hrn) k) ⟨r, hrn⟩
      rw [columnVector_entry]
    · rw [(columnVector (Nat.lt_succ_self r) x).property hr, (columnVector hrn x).property (hr ∘ he.mpr)]
      have hh : Fin.castLE h i = Fin.castLE h j ↔ i = j := by
        constructor
        · intro hij
          exact Fin.ext (congrArg (fun k : Fin n => k.val) hij)
        · rintro rfl
          rfl
      simp only [Matrix.one_apply, hh]
  · rw [leadingBlockGL_inl_inr]
    have hn : ¬ (singleColumn n r).lt (Fin.castLE h i) (tailIndex h j) := by
      intro hj
      have hh : r + 1 + j.val = r := ((singleColumn_lt r _ _).mp hj).2
      omega
    rw [(columnVector hrn x).property hn, Matrix.one_apply_ne (leading_head_ne_tail h i j)]
  · rw [leadingBlockGL_inr_inl]
    have hn : ¬ (singleColumn n r).lt (tailIndex h i) (Fin.castLE h j) := by
      intro hj
      obtain ⟨hh, hc⟩ := (singleColumn_lt r _ _).mp hj
      change r + 1 + i.val < j.val at hh
      change j.val = r at hc
      omega
    rw [(columnVector hrn x).property hn, Matrix.one_apply_ne (leading_head_ne_tail h j i).symm]
  · rw [leadingBlockGL_inr_inr]
    have hn : ¬ (singleColumn n r).lt (tailIndex h i) (tailIndex h j) := by
      intro hj
      have hh : r + 1 + j.val = r := ((singleColumn_lt r _ _).mp hj).2
      omega
    rw [(columnVector hrn x).property hn]
    have he : tailIndex h i = tailIndex h j ↔ i = j := by
      constructor
      · intro ht
        have hh : r + 1 + i.val = r + 1 + j.val := congrArg (fun k : Fin n => k.val) ht
        exact Fin.ext (by omega)
      · rintro rfl
        rfl
    simp only [Matrix.one_apply, he]

/-- The leading inclusion sends an actual mirabolic into the larger
actual mirabolic. -/
theorem leadingBlockGL_mem_mirabolic (h : m ≤ n) (a : mirabolicSubgroup m R) :
    leadingBlockGL h a.val ∈ mirabolicSubgroup n R := by
  intro i hi j
  rcases leadingBlockIndex_cases h i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases leadingBlockIndex_cases h j with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [leadingBlockGL_inl_inl]
    have hI : ∀ k : Fin m, k ≤ i := fun k =>
      show k.val ≤ i.val from hi (Fin.castLE h k)
    rw [a.property hI j]
    have hh : Fin.castLE h i = Fin.castLE h j ↔ i = j := by
      constructor
      · intro hij
        exact Fin.ext (congrArg (fun k : Fin n => k.val) hij)
      · rintro rfl
        rfl
    simp only [Matrix.one_apply, hh]
  · rw [leadingBlockGL_inl_inr, Matrix.one_apply_ne (leading_head_ne_tail h i j)]
  · rw [leadingBlockGL_inr_inl, Matrix.one_apply_ne (leading_head_ne_tail h j i).symm]
  · rw [leadingBlockGL_inr_inr]
    have he : tailIndex h i = tailIndex h j ↔ i = j := by
      constructor
      · intro ht
        have hh : m + i.val = m + j.val := congrArg (fun k : Fin n => k.val) ht
        exact Fin.ext (by omega)
      · rintro rfl
        rfl
    simp only [Matrix.one_apply, he]

end TruthMines.Core.NumberTheory.Automorphic.Global
