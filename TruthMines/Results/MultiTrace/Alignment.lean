module

public import TruthMines.Results.MultiTrace.Concat

/-!
# Effective convergence of alignment entropy per symbol
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

variable {t m n : ℕ}

namespace Parameter

variable (p : Parameter)

lemma many_blocks (t m n : ℕ) :
    n * (entropy (p.skeleton t m) - t * log ((m:ℝ)+1)) ≤ entropy (p.skeleton t (m*n)) ∧
    entropy (p.skeleton t (m*n)) ≤ n * entropy (p.skeleton t m) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero]
    exact ⟨entropy_nn _,by simpa using p.align_size t 0⟩
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (m*n) m,Nat.cast_succ]
    constructor
    · linarith only [ih.1,p.concat_lower t m (m*n)]
    linarith only [ih.2,p.concat_upper t m (m*n)]

/-- A block of m masks computes the loss constant to t log(m+1)/m nats. -/
theorem alignment_bounds (t : ℕ) (hm : 0 < m) :
    (entropy (p.skeleton t m) - t * log ((m:ℝ)+1)) / m ≤ p.alignmentRate t ∧
    p.alignmentRate t ≤ entropy (p.skeleton t m) / m := by
  constructor
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    dsimp only
    rw [← Nat.cast_succ n,div_le_div_iff₀ (by positivity) (by positivity),mul_comm,mul_comm _ (m:ℝ)]
    have he := (p.many_blocks t m (n+1)).1
    rw [Nat.mul_comm] at he
    exact he.trans (p.many_blocks t (n+1) m).2
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.cast_succ]
  exact p.alignment_le t m

end Parameter

end

end TruthMines.Results.MultiTrace
