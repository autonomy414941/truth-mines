module

public import TruthMines.Core.Complexity.ArithmeticCircuit.WallaceProduct.Target

/-!
# Number of independent Wallace carry-save rounds

One round replaces each disjoint triple of rows by two. Its work is
proportional to the number of rows removed, and two rounds halve the
excess over two. The final ordinary carry-propagating adder consumes
the last two rows.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.WallaceProduct

def nextCount (n : ℕ) : ℕ := n-n/3

theorem next_at_least_two {n : ℕ} (h : 2≤n) : 2≤nextCount n := by
  unfold nextCount
  omega

theorem next_le (n : ℕ) : nextCount n≤n := Nat.sub_le ..

theorem next_bound {n : ℕ} (h : 2≤n) : 3*(nextCount n-2)≤2*(n-2) := by
  unfold nextCount
  omega

theorem two_rounds {n : ℕ} (h : 2≤n) : 2*(nextCount (nextCount n)-2)≤n-2 := by
  have p := next_bound h
  have q := next_bound (next_at_least_two h)
  omega

def afterPairs (d n : ℕ) : ℕ :=
  match d with
  | 0 => n
  | d+1 => nextCount (nextCount (afterPairs d n))

theorem afterPairs_le (d n : ℕ) : afterPairs d n≤n := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (next_le _).trans ((next_le _).trans ih)

theorem afterPairs_bound (d n : ℕ) (h : 2≤n) :
    2≤afterPairs d n ∧ 2^d*(afterPairs d n-2)≤n-2 := by
  induction d with
  | zero => exact ⟨h,by simp [afterPairs]⟩
  | succ d ih =>
    refine ⟨next_at_least_two (next_at_least_two ih.1),?_⟩
    simp only [afterPairs,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left (2^d) (two_rounds ih.1)).trans ih.2

theorem enough_pairs (d n : ℕ) (h : 2≤n) (hp : n≤2^d) : afterPairs d n=2 := by
  obtain ⟨hn,hw⟩ := afterPairs_bound d n h
  by_contra never
  have m : 1≤afterPairs d n-2 := by omega
  have z := Nat.mul_le_mul_left (2^d) m
  rw [Nat.mul_one] at z
  omega

end TruthMines.Core.Complexity.DivisionFree.WallaceProduct
