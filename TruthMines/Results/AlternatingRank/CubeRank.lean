module

public import TruthMines.Results.AlternatingRank.Filtration
public import TruthMines.Results.AlternatingRank.Raising
public import TruthMines.Results.AlternatingRank.Shear
public import TruthMines.Core.NumberTheory.Transcendence.MatrixApprox.Factor
public import TruthMines.Core.NumberTheory.Transcendence.Shared.KroneckerRank

/-!
The binary mean rank controls the rank obtained by replacing a pencil's
coordinates by arbitrary commuting square-zero matrices. First pass from
the binary diagonal action to the raising operators. Then translate the
raising operators and extract the degree-preserving part.
-/

@[expose] public section

open Matrix
open scoped Kronecker
open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox

namespace TruthMines.AlternatingRank

variable {ι m n p : Type*} [Fintype ι] [Fintype m] [Fintype n] [Fintype p]
variable {K : Type*} [Field K]

omit [Fintype m] [Fintype n] [Fintype p] in
theorem tensor_sum (B : Matrix p p K) (A : ι → Matrix m n K) :
    B ⊗ₖ (∑ i, A i) = ∑ i, B ⊗ₖ A i := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

variable [DecidableEq ι]

theorem split_rank (A : ι → Matrix m n K) :
    (∑ i, occupied K i ⊗ₖ A i).rank =
      ∑ s : Finset ι, (∑ i ∈ s, A i).rank := by
  let D := blockDiagonal fun s : Finset ι => ∑ i ∈ s, A i
  have he : (∑ i, occupied K i ⊗ₖ A i) =
      Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) D := by
    ext ⟨s,a⟩ ⟨t,b⟩
    by_cases h : s = t
    · subst t
      simp [D, Matrix.sum_apply, occupied]
    · simp [D, Matrix.sum_apply, occupied,
        blockDiagonal_apply, h]
  rw [he, Matrix.rank_reindex, rank_blockDiagonal]

omit [Fintype m] [Fintype n] in
theorem raising_entry (A : ι → Matrix m n K) (s t : Finset ι) (a : m) (b : n)
    (h : s.card ≠ t.card + 1) :
    (∑ i, up K i ⊗ₖ A i) (s,a) (t,b) = 0 := by
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [kronecker_apply]
  by_cases hi : i ∈ s
  · have hs : s.erase i ≠ t := by
      rintro rfl
      exact h (Finset.card_erase_add_one hi).symm
    simp [up, hi, hs]
  · simp [up, hi]

variable [CharP K 2]

theorem raising_bound (A : ι → Matrix m n K) :
    (∑ i, up K i ⊗ₖ A i).rank ≤ ∑ s : Finset ι, (∑ i ∈ s, A i).rank := by
  classical
  rw [← split_rank]
  let P := ∑ i, occupied K i ⊗ₖ A i
  let C := ∑ i, up K i ⊗ₖ A i
  have hP (s t : Finset ι) (a : m) (b : n) (h : s ≠ t) :
      P (s,a) (t,b) = 0 := by
    simp [P, Matrix.sum_apply, occupied, h]
  refine le_trans (b := (P+C).rank) ?_ ?_
  · apply rank_leading _ _ (fun x => x.1.card) (fun y => y.1.card + 1)
    · rintro ⟨s,a⟩ ⟨t,b⟩ hn
      change s.card ≤ t.card + 1
      by_contra ht
      have h : s ≠ t := by rintro rfl; omega
      exact hn (by rw [Matrix.add_apply, hP _ _ _ _ h, zero_add]
                   exact raising_entry _ _ _ _ _ (by omega))
    · rintro ⟨s,a⟩ ⟨t,b⟩
      change C (s,a) (t,b) = if s.card = t.card + 1 then _ else _
      split
      · next h =>
          rw [Matrix.add_apply, hP _ _ _ _ (by rintro rfl; omega), zero_add]
      · next h => exact raising_entry _ _ _ _ _ h
  · refine rank_shear (fun i => occupied K i ⊗ₖ A i) (fun i => up K i ⊗ₖ A i)
      (fun i => up K i ⊗ₖ (1 : Matrix m m K)) (fun i => up K i ⊗ₖ (1 : Matrix n n K))
      ?_ ?_ ?_ ?_ ?_
    · intro i
      rw [← mul_kronecker_mul, up_sq, zero_kronecker]
    · intro i
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, up_occupied, zero_kronecker,
        zero_add, occupied_up, Matrix.mul_one]
    · intro i
      rw [← mul_kronecker_mul, up_sq, zero_kronecker]
    · intro i j h
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, up_occupied_comm K h,
        Matrix.one_mul, Matrix.mul_one]
    · intro i j _
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, up_comm K i j,
        Matrix.one_mul, Matrix.mul_one]

end TruthMines.AlternatingRank
