module

public import TruthMines.Results.OddFuglede.Roots
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Orthogonality over a field and its dimension bound

Integer labels will be read modulo the current period. All primitive roots
are tested, including when the coefficient field has positive characteristic.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

def Sep (N : ℕ) {I : Type} (A : I → ℤ) : Prop :=
  ∀ ⦃i j⦄, (N : ℤ) ∣ A i - A j → i = j

def Ortho (K : Type) [Field K] (N : ℕ) {I J : Type} [Fintype J] (A : I → ℤ) (B : J → ℤ) : Prop :=
  ∀ z : K, IsPrimitiveRoot z N → ∀ i j, i ≠ j → ∑ t, z ^ ((A i - A j) * B t) = 0

structure Pair (K : Type) [Field K] (N : ℕ) {I J : Type} [Fintype I] [Fintype J]
    (A : I → ℤ) (B : J → ℤ) : Prop where
  modulus : (N : K) ≠ 0
  size : (Fintype.card J : K) ≠ 0
  card : Fintype.card I = Fintype.card J
  rows : Ortho K N A B

def mat (z : K) (A : I → ℤ) (B : J → ℤ) : Matrix I J K :=
  Matrix.of fun i t => z ^ (A i * B t)

def rev (z : K) (A : I → ℤ) (B : J → ℤ) : Matrix J I K :=
  Matrix.of fun t i => (Fintype.card J : K)⁻¹ * z ^ (-(A i * B t))

omit [Fintype I] in
lemma gram [DecidableEq I] {z : K} (hz : z ≠ 0) (hk : (Fintype.card J : K) ≠ 0)
    (h : ∀ i j, i ≠ j → ∑ t, z ^ ((A i - A j) * B t) = 0) :
    mat z A B * rev z A B = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have e : ∑ t, z ^ ((A i - A j) * B t) = if i = j then (Fintype.card J : K) else 0 := by
    split
    · subst j; simp
    · exact h _ _ ‹_›
  calc
    _ = (Fintype.card J : K)⁻¹ * ∑ t, z ^ ((A i - A j) * B t) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      simp only [mat, rev, Matrix.of_apply, sub_mul, zpow_sub₀ hz, zpow_neg, div_eq_mul_inv]
      ring
    _ = _ := by rw [e]; split <;> simp [hk]

lemma Ortho.le [IsAlgClosed K] (h : Ortho K N A B) (hn : (N : K) ≠ 0)
    (hk : (Fintype.card J : K) ≠ 0) : Fintype.card I ≤ Fintype.card J := by
  have : NeZero (N : K) := ⟨hn⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  have hr := Matrix.rank_mul_le_left (mat z A B) (rev z A B)
  rw [gram (hz.ne_zero (cast_ne hn)) hk (h z hz), Matrix.rank_one] at hr
  exact hr.trans (Matrix.rank_le_card_width _)

lemma Pair.flip (h : Pair K N A B) : Pair K N B A := by
  refine ⟨h.modulus, h.card.symm ▸ h.size, h.card.symm, ?_⟩
  intro z hz i j hij
  have nz := hz.ne_zero (cast_ne h.modulus)
  have he := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h.card)).mp
    (gram nz h.size (h.rows z hz))
  have hs := congrArg (fun M : Matrix J J K => M j i) he
  simp only [Matrix.mul_apply, Matrix.one_apply, ite_eq_right (Ne.symm hij),
    rev, mat, Matrix.of_apply] at hs
  apply (mul_eq_zero.mp (show (Fintype.card J : K)⁻¹ * ∑ t, z ^ ((B i - B j) * A t) = 0 from ?_)).resolve_left
    (inv_ne_zero h.size)
  rw [← hs, mul_sum]
  apply sum_congr rfl
  intro t _
  rw [show (B i - B j) * A t = -(A t * B j) + A t * B i by ring, zpow_add₀ nz, mul_assoc]

lemma Pair.sep [IsAlgClosed K] (h : Pair K N A B) : Sep N A := by
  have : NeZero (N : K) := ⟨h.modulus⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  intro i j hd
  by_contra ne
  have e := h.rows z hz i j ne
  have he : ∀ t, z ^ ((A i - A j) * B t) = 1 :=
    fun t => (root_eq hz _).mpr (dvd_mul_of_dvd_left hd _)
  exact h.size (by simpa [he] using e)

lemma Pair.pos (h : Pair K N A B) : 0 < N := Nat.pos_of_ne_zero (cast_ne h.modulus)

end TruthMines.Results.OddFuglede
