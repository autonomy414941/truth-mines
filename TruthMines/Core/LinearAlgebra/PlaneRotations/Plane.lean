module

public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate plane rotations in arbitrary finite dimensions

The usual real Givens rotations, with their exact multiplication,
inverse and determinant, acting on the actual matrix special orthogonal
group. They will be used for the classical rotation generation theorem.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TruthMines.Core.LinearAlgebra.PlaneRotations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The identity matrix outside the ordered coordinate plane `(i,j)`,
and the rotation block `[[c,-s],[s,c]]` in that plane. -/
def planeRotation {R : Type*} [Ring R] (i j : ι) (c s : R) : Matrix ι ι R :=
  fun r k ↦
    if r = i then
      if k = i then c else if k = j then -s else 0
    else if r = j then
      if k = i then s else if k = j then c else 0
    else if r = k then 1 else 0

omit [Fintype ι] in
theorem planeRotation_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (i j : ι) (c s : R) :
    (planeRotation i j c s).map f = planeRotation i j (f c) (f s) := by
  ext r k
  simp only [Matrix.map_apply, planeRotation]
  split_ifs <;> simp

variable {R : Type*} [CommRing R]

/-- Left multiplication by a plane rotation is exactly the two-row
Givens operation. -/
theorem planeRotation_mul_apply {i j : ι} (h : i ≠ j) (c s : R)
    (M : Matrix (ι) (ι) R) (r k : ι) :
    (planeRotation i j c s * M) r k =
      if r = i then c * M i k - s * M j k
      else if r = j then s * M i k + c * M j k else M r k := by
  classical
  rw [Matrix.mul_apply]
  by_cases hi : r = i
  · subst r
    have he : (∑ l, planeRotation i j c s i l * M l k) =
        (∑ l : ι, if l = i then c * M i k else 0) +
        (∑ l : ι, if l = j then -s * M j k else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hli : l = i
      · subst l
        simp [planeRotation, h]
      · by_cases hlj : l = j
        · subst l
          simp [planeRotation, h.symm]
        · simp [planeRotation, hli, hlj]
    rw [he]
    simp; ring
  · by_cases hj : r = j
    · subst r
      have he : (∑ l, planeRotation i j c s j l * M l k) =
          (∑ l : ι, if l = i then s * M i k else 0) +
          (∑ l : ι, if l = j then c * M j k else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        by_cases hli : l = i
        · subst l
          simp [planeRotation, h, h.symm]
        · by_cases hlj : l = j
          · subst l
            simp [planeRotation, h.symm]
          · simp [planeRotation, h.symm, hli, hlj]
      rw [he]
      simp [h.symm]
    · have he : (∑ l, planeRotation i j c s r l * M l k) =
          ∑ l : ι, if l = r then M r k else 0 := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases hl : l = r
        · subst l
          simp [planeRotation, hi, hj]
        · simp [planeRotation, hi, hj, hl, Ne.symm hl]
      rw [he]
      simp [hi, hj]

omit [Fintype ι] in
theorem planeRotation_one_zero {i j : ι} (h : i ≠ j) :
    planeRotation i j (1 : R) 0 = 1 := by
  ext r k
  by_cases hi : r = i
  · subst r
    by_cases hk : k = i
    · subst k
      simp [planeRotation]
    · simp [planeRotation, hk, Ne.symm hk]
  · by_cases hj : r = j
    · subst r
      by_cases hk : k = j
      · subst k
        simp [planeRotation, h.symm]
      · simp [planeRotation, h.symm, hk, Ne.symm hk]
    · simp [planeRotation, Matrix.one_apply, hi, hj]

theorem planeRotation_mul {i j : ι} (h : i ≠ j) (c s d t : R) :
    planeRotation i j c s * planeRotation i j d t =
      planeRotation i j (c*d-s*t) (s*d+c*t) := by
  ext r k
  rw [planeRotation_mul_apply h]
  by_cases hi : r = i
  · subst r
    by_cases hk : k = i
    · subst k
      simp [planeRotation, h.symm]
    · by_cases hj : k = j
      · subst k
        simp [planeRotation, h.symm]; ring
      · simp [planeRotation, h.symm, hk, hj]
  · by_cases hj : r = j
    · subst r
      by_cases hk : k = i
      · subst k
        simp [planeRotation, h.symm]
      · by_cases hkj : k = j
        · subst k
          simp [planeRotation, h.symm]; ring
        · simp [planeRotation, h.symm, hk, hkj]
    · simp [planeRotation, hi, hj]

omit [Fintype ι] in
theorem planeRotation_transpose {i j : ι} (h : i ≠ j) (c s : R) :
    (planeRotation i j c s)ᵀ = planeRotation i j c (-s) := by
  ext r k
  rw [Matrix.transpose_apply]
  by_cases hr : r = i
  · subst r
    by_cases hk : k = i
    · subst k
      simp [planeRotation]
    · by_cases hj : k = j
      · subst k
        simp [planeRotation, h.symm]
      · simp [planeRotation, hk, hj]
  · by_cases hj : r = j
    · subst r
      by_cases hk : k = i
      · subst k
        simp [planeRotation, h.symm]
      · by_cases hkj : k = j
        · subst k
          simp [planeRotation, h.symm]
        · simp [planeRotation, h.symm, hk, hkj]
    · by_cases hk : k = i
      · subst k
        simp [planeRotation, hr, hj]
      · by_cases hkj : k = j
        · subst k
          simp [planeRotation, h.symm, hr, hj]
        · simp [planeRotation, hr, hj, hk, hkj, eq_comm]

omit [Fintype ι] in
/-- Reversing the ordered plane reverses its rotation angle. -/
theorem planeRotation_swap {i j : ι} (h : i ≠ j) (c s : R) :
    planeRotation j i c s = planeRotation i j c (-s) := by
  ext r k
  by_cases hr : r=i <;> by_cases hrj : r=j <;>
    by_cases hk : k=i <;> by_cases hkj : k=j <;>
      simp_all [planeRotation]

/-- Decompose an arbitrary finite coordinate set into the ordered plane
and its complement. -/
private def planeIndexEquiv (i j : ι) (h : i ≠ j) :
    (Fin 2 ⊕ {k : ι // k ≠ i ∧ k ≠ j}) ≃ ι where
  toFun x := match x with
    | .inl a => if a = 0 then i else j
    | .inr a => a
  invFun k := if hi : k = i then Sum.inl 0 else
    if hj : k = j then Sum.inl 1 else Sum.inr ⟨k, hi, hj⟩
  left_inv x := by
    rcases x with a | a
    · fin_cases a <;> simp [h.symm]
    · simp [a.property.1, a.property.2]
  right_inv k := by
    by_cases hi : k = i
    · simp [hi]
    · by_cases hj : k = j
      · simp [hj, h.symm]
      · simp [hi, hj]

/-- The determinant of a coordinate plane rotation in any finite
dimension is the determinant of its actual two-by-two block. -/
theorem planeRotation_det {i j : ι} (h : i ≠ j) (c s : R) :
    (planeRotation i j c s).det = c^2+s^2 := by
  let e := planeIndexEquiv i j h
  rw [← Matrix.det_submatrix_equiv_self e]
  have hb : (planeRotation i j c s).submatrix e e =
      Matrix.fromBlocks (!![c,-s;s,c]) 0 0 1 := by
    ext r k
    rcases r with r | r <;> rcases k with k | k
    · fin_cases r <;> fin_cases k <;> simp [e, planeIndexEquiv, planeRotation, h.symm]
    · fin_cases r <;> simp [e, planeIndexEquiv, planeRotation, h.symm,
        k.property.1, k.property.2]
    · fin_cases k <;> simp [e, planeIndexEquiv, planeRotation, r.property.1, r.property.2]
    · simp [e, planeIndexEquiv, planeRotation, r.property.1, r.property.2, Matrix.one_apply,
        Subtype.ext_iff]
  rw [hb, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_fin_two]
  simp
  ring

theorem planeRotation_mem_SO {i j : ι} (h : i ≠ j) {c s : R}
    (hcs : c^2+s^2 = 1) :
    planeRotation i j c s ∈ Matrix.specialOrthogonalGroup (ι) R := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · rw [planeRotation_transpose h, planeRotation_mul h]
    have h1 : c*c-s*(-s)=1 := by
      calc
        c*c-s*(-s) = c^2+s^2 := by ring
        _ = 1 := hcs
    have h2 : s*c+c*(-s)=0 := by ring
    rw [h1, h2, planeRotation_one_zero h]
  · rw [planeRotation_det h, hcs]

theorem planeRotation_mul_inverse {i j : ι} (h : i ≠ j) {c s : R}
    (hcs : c^2+s^2 = 1) :
    planeRotation i j c (-s) * planeRotation i j c s = 1 := by
  rw [planeRotation_mul h]
  have h1 : c*c-(-s)*s=1 := by
    calc
      c*c-(-s)*s = c^2+s^2 := by ring
      _ = 1 := hcs
  have h2 : (-s)*c+c*s=0 := by ring
  rw [h1, h2, planeRotation_one_zero h]

end TruthMines.Core.LinearAlgebra.PlaneRotations

end
