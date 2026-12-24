module

public import TruthMines.OddRadon.Residue

/-!
# Two sheets over a finite set of distinct values
-/

@[expose] public section


namespace TruthMines.OddRadon

noncomputable section

open Polynomial Finset

variable {K : Type*} [Field K] [DecidableEq K] {s : Finset K}
  {a b : ℕ} {w r : K → K} {z : K} {A B : K[X]}

/-- On the degree-two cover, the two summands in a polynomial of the
form A(T) + r B(T) with r²=T have disjoint degree parities. -/
theorem square_obstruction (h : A^2 = X * B^2) : A = 0 ∧ B = 0 := by
  by_cases hb : B = 0
  · simp [hb] at h
    exact ⟨h, hb⟩
  have hdeg := congrArg Polynomial.natDegree h
  rw [natDegree_pow, natDegree_mul (X_ne_zero) (pow_ne_zero 2 hb),
    natDegree_X, natDegree_pow] at hdeg
  omega

theorem square_on_nodes (hs : 2 * A.natDegree < #s)
    (ht : 2 * B.natDegree + 1 < #s)
    (h : ∀ t ∈ s, A.eval t ^ 2 = t * B.eval t ^ 2) : A = 0 ∧ B = 0 := by
  apply square_obstruction
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq (s := s)
  · apply degree_bound
    rw [natDegree_pow]
    exact hs
  · apply degree_bound
    refine lt_of_le_of_lt (natDegree_mul_le) ?_
    rw [natDegree_X, natDegree_pow]
    omega
  · simpa only [eval_pow, eval_mul, eval_X] using h

end

end TruthMines.OddRadon
