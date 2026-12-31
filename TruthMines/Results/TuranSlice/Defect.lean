module

public import TruthMines.Results.TuranSlice.Greedy

@[expose] public section

noncomputable section

namespace TruthMines.Results.TuranSlice

open SimpleGraph Finset
open scoped Classical

variable {V I : Type} {S : Finset V} {G : SimpleGraph V} {f : V → I}

lemma row_identity (G : SimpleGraph V) (S : Finset V) (f : V → I) (x : V) :
    (S.filter (fun y => ¬G.Adj x y)).card + width G S f x =
      (cell S f (f x)).card + (holes G S f x).card := by
  simp only [width, cell, holes, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases eq : f x = f y <;> by_cases adj : G.Adj x y <;>
    simp [eq, adj, eq_comm]

lemma row_univ [Fintype V] (G : SimpleGraph V) (f : V → I) (x : V) :
    (closed G x).card + width G univ f x =
      (cell univ f (f x)).card + (holes G univ f x).card := row_identity _ _ _ _

lemma inside_sum (G : SimpleGraph V) (S : Finset V) (f : V → I) :
    inside G S f = ∑ v ∈ S, width G S f v := by
  unfold inside width
  rw [count_rows]

lemma across_sum (G : SimpleGraph V) (S : Finset V) (f : V → I) :
    across G S f = ∑ v ∈ S, (holes G S f v).card := by
  unfold across holes
  rw [count_rows]

lemma absent_sum (G : SimpleGraph V) (S T : Finset V) :
    absent G S T = ∑ v ∈ S, (T.filter (fun w => ¬G.Adj v w)).card := by
  unfold absent
  rw [count_rows]

@[simp] lemma in_cell {i : I} {v : V} :
    v ∈ cell S f i ↔ v ∈ S ∧ f v = i := by simp [cell]

@[simp] lemma in_holes {v w : V} :
    w ∈ holes G S f v ↔ w ∈ S ∧ f v ≠ f w ∧ ¬G.Adj v w := by simp [holes]

lemma cell_sum [DecidableEq I] {J : Finset I} (maps : ∀ v ∈ S, f v ∈ J)
    (w : I → ℕ) :
    (∑ v ∈ S, w (f v)) = ∑ i ∈ J, (cell S f i).card * w i := by
  rw [← sum_fiberwise_of_maps_to maps (fun v => w (f v))]
  apply sum_congr rfl
  intro i _
  have eq : S.filter (fun v => f v = i) = cell S f i := by ext; simp [cell]
  rw [eq]
  exact sum_const_nat (fun v hv => congrArg w (in_cell.mp hv).2)

lemma cell_count [DecidableEq I] {J : Finset I} (maps : ∀ v ∈ S, f v ∈ J) :
    ∑ i ∈ J, (cell S f i).card = S.card := by
  simpa using (cell_sum maps (fun _ => 1)).symm

/-- Twice the contribution of one part to the imbalance. -/
def pen (a n : ℕ) := n*n + a*(a+1) - (2*a+1)*n

lemma pen_exact (a n : ℕ) : n*n + a*(a+1) = (2*a+1)*n + pen a n :=
  (Nat.add_sub_of_le (balance a n)).symm

lemma pen_covers (a n : ℕ) : 2 * a ≤ pen a n + 2 * n := by
  have h := balance n a
  nlinarith [pen_exact a n]

lemma close_size {a n z : ℕ} (le : pen a n < z*z) :
    a ≤ n + z ∧ n ≤ a + z := by
  have small : n*n + a*(a+1) < (2*a+1)*n + z*z := by rw [pen_exact]; omega
  have small' : (n:ℤ)*n + a*((a:ℤ)+1) < (2*(a:ℤ)+1)*n + (z:ℤ)*z := by
    exact_mod_cast small
  constructor
  · by_contra! bad
    have lt : (n:ℤ) + z < a := by exact_mod_cast bad
    have zz := Nat.cast_nonneg (α := ℤ) z
    nlinarith [mul_self_le_mul_self zz (show (z:ℤ) ≤ (a:ℤ) - n by linarith)]
  · by_contra! bad
    have lt : (a:ℤ) + z < n := by exact_mod_cast bad
    have hh : (z:ℤ) + 1 ≤ (n:ℤ) - a := by omega
    have zz := Nat.cast_nonneg (α := ℤ) z
    nlinarith [mul_le_mul (show (z:ℤ) ≤ (n:ℤ)-a by linarith)
      (show (z:ℤ) ≤ (n:ℤ)-a-1 by linarith) zz (by linarith)]

lemma exact_budget [DecidableEq I] {J : Finset I} (maps : ∀ v ∈ S, f v ∈ J)
    (G : SimpleGraph V) (a : ℕ) :
    absent G S S + inside G S f + J.card * (a*(a+1)) =
      (2*a+1)*S.card + (∑ i ∈ J, pen a (cell S f i).card) + across G S f := by
  have row : absent G S S + inside G S f =
      (∑ i ∈ J, (cell S f i).card * (cell S f i).card) + across G S f := by
    rw [absent_sum, inside_sum, across_sum, ← cell_sum maps (fun i => (cell S f i).card),
        ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun v _ => row_identity G S f v)
  have sum := sum_congr (s₁ := J) rfl (fun i _ => pen_exact a (cell S f i).card)
  rw [sum_add_distrib, sum_add_distrib,
    sum_const_nat (fun _ _ => rfl : ∀ _i ∈ J, a*(a+1) = a*(a+1)),
    ← mul_sum, cell_count maps] at sum
  omega

end TruthMines.Results.TuranSlice
