module

public import TruthMines.TripleGap.Field
public import TruthMines.TripleGap.Rate

/-!
# An exponential separation of binary designs for two and three defectives
-/

@[expose] public section

noncomputable section

namespace TruthMines.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

/-- For every sufficiently large number n of count tests there is a design
for pairs supporting exponentially more items than *any* design for triples. -/
theorem strict_gap :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (B : Type) (_ : Fintype B) (g : B → Word n),
        Tests 2 g ∧ Fintype.card B = 2^(n/2) ∧
        ∀ (A : Type) [Fintype A] (f : A → Word n), Tests 3 f →
          (Fintype.card A : ℝ) * exp (n * (0.00048 * log 2)) ≤ Fintype.card B := by
  obtain ⟨N,hN⟩ := triple_rate
  refine ⟨max N 100000, ?_⟩
  intro n hn
  obtain ⟨B,hB,g,hg,hc⟩ := pair_construction n (by omega)
  refine ⟨B,hB,g,hg,hc,?_⟩
  intro A _ f hf
  have he : (n:ℝ) ≤ 2 * ↑(n/2) + 1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have hl : (100000:ℝ) ≤ n := by exact_mod_cast (show 100000 ≤ n by omega)
  refine (mul_le_mul_of_nonneg_right (hN n (by omega) A f hf) (exp_pos _).le).trans ?_
  rw [hc,Nat.cast_pow,Nat.cast_ofNat, ← exp_log (by norm_num : (0:ℝ) < 2), ← exp_nat_mul,
    ← exp_add,exp_le_exp]
  rw [log_exp]
  have hi : (n:ℝ) * 0.49950921 + n * 0.00048 ≤ ↑(n/2) := by linarith
  linarith [mul_le_mul_of_nonneg_right hi (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end TruthMines.TripleGap
