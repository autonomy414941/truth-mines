module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.CharP.Two

/-! Simultaneous changes to a sum of rectangular matrices by elementary shears. -/

@[expose] public section

open Matrix

namespace TruthMines.AlternatingRank

variable {K m n ι : Type*} [Field K] [CharP K 2] [Fintype m] [Fintype n]

omit [Fintype m] [Fintype n] in
theorem plus_self (A : Matrix m n K) : A + A = 0 := by
  ext
  exact CharTwo.add_self_eq_zero _

section
variable [DecidableEq m] [DecidableEq n]

omit [CharP K 2] in
private theorem shear_term (l : Matrix m m K) (r : Matrix n n K) (X Y : Matrix m n K)
    (hr : r * r = 0) (h : l * X + X * r = Y) (hz : Y * r = 0) :
    (1 + l) * X * (1 + r) = X + Y := by
  have he : l * X * r = 0 := by
    rw [← h, Matrix.add_mul, Matrix.mul_assoc X r r, hr, Matrix.mul_zero,
      add_zero] at hz
    exact hz
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.add_mul, he, add_zero, add_assoc, h]

/-- Independently add the corrections B i by intertwining left and right
operators. Only the changes in the displayed order of summation are needed. -/
theorem rank_shear [Fintype ι]
    (A B : ι → Matrix m n K) (L : ι → Matrix m m K) (R : ι → Matrix n n K)
    (hr : ∀ i, R i * R i = 0)
    (h : ∀ i, L i * A i + A i * R i = B i) (hz : ∀ i, B i * R i = 0)
    (ha : ∀ i j, i ≠ j → L i * A j = A j * R i)
    (hb : ∀ i j, i ≠ j → L i * B j = B j * R i) :
    ((∑ i, A i) + ∑ i, B i).rank ≤ (∑ i, A i).rank := by
  suffices hh : ∀ s : Finset ι, ((∑ i, A i) + ∑ i ∈ s, B i).rank ≤ (∑ i, A i).rank from
    hh Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let X := (∑ j, A j) + ∑ j ∈ s, B j
    have hh : L i * X + X * R i = B i := by
      dsimp only [X]
      rw [Matrix.mul_add, Matrix.add_mul, add_add_add_comm,
        Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib,
        Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
      have hB : ∑ j ∈ s, (L i * B j + B j * R i) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [hb i j (by rintro rfl; contradiction), plus_self]
      rw [hB, add_zero, Finset.sum_eq_single i]
      · exact h i
      · intro j _ hj
        rw [ha i j (Ne.symm hj), plus_self]
      · simp
    rw [Finset.sum_insert hi, add_comm (B i), ← add_assoc,
      ← shear_term _ _ X _ (hr i) hh (hz i)]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ih)

end

end TruthMines.AlternatingRank
