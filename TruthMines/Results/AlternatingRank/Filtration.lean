module

public import TruthMines.Core.NumberTheory.Transcendence.Shared.Rank

/-!
For a matrix respecting two filtrations, retain just the maps on matching
graded pieces. A minor surviving this operation has exactly the same determinant
in the original matrix. This works over finite fields as well.
-/

@[expose] public section

open Matrix

namespace TruthMines.AlternatingRank

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

private theorem det_leading [DecidableEq n] (A B : Matrix n n K) (u v : n → ℕ)
    (h : ∀ i j, A i j ≠ 0 → u i ≤ v j)
    (hb : ∀ i j, B i j = if u i = v j then A i j else 0)
    (hne : B.det ≠ 0) : A.det = B.det := by
  have hw : ∑ i, u i = ∑ j, v j := by
    rw [Matrix.det_apply'] at hne
    obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hprod := (mul_ne_zero_iff.mp hσ).2
    rw [← Equiv.sum_comp σ u]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hp := (Finset.prod_ne_zero_iff.mp hprod) i hi
    by_contra he
    exact hp ((hb _ _).trans (ite_eq_right he))
  rw [Matrix.det_apply', Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) ?_
  by_cases hh : ∀ i, u (σ i) = v i
  · exact Finset.prod_congr rfl fun i _ => ((hb _ _).trans (ite_eq_left (hh i))).symm
  obtain ⟨j, hj⟩ := not_forall.mp hh
  have bz : ∏ i, B (σ i) i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) ((hb _ _).trans (ite_eq_right hj))
  rw [bz]
  by_contra ha
  have hx : ∀ i, u (σ i) ≤ v i :=
    fun i => h _ _ ((Finset.prod_ne_zero_iff.mp ha) i (Finset.mem_univ _))
  have hs : ∑ i, u (σ i) < ∑ i, v i :=
    Finset.sum_lt_sum (fun i _ => hx i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hx j) hj⟩
  rw [Equiv.sum_comp σ u, hw] at hs
  exact lt_irrefl _ hs

theorem rank_leading (A B : Matrix m n K) (u : m → ℕ) (v : n → ℕ)
    (h : ∀ i j, A i j ≠ 0 → u i ≤ v j)
    (hb : ∀ i j, B i j = if u i = v j then A i j else 0) :
    B.rank ≤ A.rank := by
  obtain ⟨f, g, hne⟩ := (B.le_rank_iff_minor _).mp le_rfl
  refine (A.le_rank_iff_minor _).mpr ⟨f, g, ?_⟩
  rw [det_leading (A.submatrix f g) (B.submatrix f g) (u ∘ f) (v ∘ g)
    (fun i j => h (f i) (g j)) (fun i j => hb (f i) (g j)) hne]
  exact hne

end TruthMines.AlternatingRank
