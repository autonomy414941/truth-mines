module

public import TruthMines.Results.AlternatingRank.CubeRank

/-! The second filtration extracts evaluations on square-zero operators. -/

@[expose] public section

open Matrix
open scoped Kronecker
open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox

namespace TruthMines.AlternatingRank

variable {ι m n p : Type*} [Fintype ι] [Fintype m] [Fintype n] [Fintype p]
variable {K : Type*} [Field K] [CharP K 2]

private theorem translate [DecidableEq ι] (A : ι → Matrix m n K)
    (L : ι → Matrix m m K) (R : ι → Matrix n n K)
    (hr : ∀ i, R i * R i = 0)
    (hc : ∀ i j, R i * R j = R j * R i)
    (ha : ∀ i j, L i * A j = A j * R i) :
    ((∑ i, up K i ⊗ₖ A i) +
      (1 : Matrix (Finset ι) (Finset ι) K) ⊗ₖ (∑ i, A i * R i)).rank ≤
      (∑ i, up K i ⊗ₖ A i).rank := by
  classical
  rw [tensor_sum]
  refine rank_shear _ _ (fun i => down K i ⊗ₖ L i) (fun i => down K i ⊗ₖ R i) ?_ ?_ ?_ ?_ ?_
  · intro i
    rw [← mul_kronecker_mul, down_sq, zero_kronecker]
  · intro i
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ha, ← add_kronecker, down_up]
  · intro i
    rw [← mul_kronecker_mul, Matrix.mul_assoc, hr, Matrix.mul_zero, kronecker_zero]
  · intro i j h
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ha, down_up_comm K h]
  · intro i j _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, ha, Matrix.mul_assoc, Matrix.mul_assoc, hc i j]

omit [CharP K 2] in
private theorem constant_part [DecidableEq ι] (A : ι → Matrix m n K) (B : Matrix m n K) :
    Fintype.card (Finset ι) * B.rank ≤
      ((∑ i, up K i ⊗ₖ A i) + (1 : Matrix (Finset ι) (Finset ι) K) ⊗ₖ B).rank := by
  let C := ∑ i, up K i ⊗ₖ A i
  let E := (1 : Matrix (Finset ι) (Finset ι) K) ⊗ₖ B
  have he (s t : Finset ι) (a : m) (b : n) (h : s ≠ t) :
      E (s,a) (t,b) = 0 := by
    simp [E, h]
  let w (s : Finset ι) := Fintype.card ι - s.card
  rw [← Matrix.rank_one (R := K) (n := Finset ι), ← rank_kronecker]
  apply rank_leading _ E (fun x => w x.1) (fun y => w y.1)
  · rintro ⟨s,a⟩ ⟨t,b⟩ hn
    change w s ≤ w t
    by_cases h : s = t
    · exact le_of_eq (congrArg w h)
    have hst : s.card = t.card + 1 := by
      by_contra ht
      exact hn (by rw [Matrix.add_apply, raising_entry _ _ _ _ _ ht, zero_add]
                   exact he _ _ _ _ h)
    unfold w
    omega
  · rintro ⟨s,a⟩ ⟨t,b⟩
    change E (s,a) (t,b) = if w s = w t then _ else _
    split
    · next h =>
        have hs := Finset.card_le_univ s
        have ht := Finset.card_le_univ t
        unfold w at h
        rw [Matrix.add_apply, raising_entry _ _ _ _ _ (by omega), zero_add]
    · next h => exact he _ _ _ _ (fun heq => h (congrArg w heq))

/-- Comparison with the binary mean rank, with the two operators on
each side of every coefficient allowed to have different sizes. -/
theorem intertwined_rank (A : ι → Matrix m n K)
    (L : ι → Matrix m m K) (R : ι → Matrix n n K)
    (hr : ∀ i, R i * R i = 0)
    (hc : ∀ i j, R i * R j = R j * R i)
    (ha : ∀ i j, L i * A j = A j * R i) :
    Fintype.card (Finset ι) * (∑ i, A i * R i).rank ≤
      ∑ s : Finset ι, (∑ i ∈ s, A i).rank := by
  classical
  exact (constant_part A _).trans ((translate A L R hr hc ha).trans (raising_bound A))

/-- Substitution by commuting square-zero matrices cannot exceed
the mean binary rank after normalization by the auxiliary dimension. -/
theorem square_zero_rank (A : ι → Matrix m n K) (X : ι → Matrix p p K)
    (hs : ∀ i, X i * X i = 0) (hc : ∀ i j, X i * X j = X j * X i) :
    Fintype.card (Finset ι) * (∑ i, X i ⊗ₖ A i).rank ≤
      Fintype.card p * ∑ s : Finset ι, (∑ i ∈ s, A i).rank := by
  classical
  have ht := intertwined_rank (fun i => (1 : Matrix p p K) ⊗ₖ A i)
    (fun i => X i ⊗ₖ (1 : Matrix m m K)) (fun i => X i ⊗ₖ (1 : Matrix n n K))
    (by intro i; rw [← mul_kronecker_mul, hs, zero_kronecker])
    (by intro i j; rw [← mul_kronecker_mul, ← mul_kronecker_mul, hc])
    (by intro i j; rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
                       Matrix.one_mul, Matrix.mul_one, Matrix.one_mul])
  simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at ht
  refine ht.trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : ∑ i ∈ s, (1 : Matrix p p K) ⊗ₖ A i =
      (1 : Matrix p p K) ⊗ₖ ∑ i ∈ s, A i := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [Matrix.sum_apply, Finset.mul_sum]
  rw [he, rank_kronecker, Matrix.rank_one]

end TruthMines.AlternatingRank
