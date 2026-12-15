module

public import TruthMines.MahlerPeriods.MarkedWords

/-!
# Reading a gap from one transition

The marked state and the next digit determine the entire word up to
the next marked state, including the length of this word.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits.Marking

open Set

variable {d : ℕ → ℤ} {m K i j p q : ℕ} {M : Marking d m K}

private theorem next_le (h : M.Gap i j) (h' : M.Gap p q)
    (hs : block d m (i + 1) = block d m (p + 1)) : q - p ≤ j - i := by
  have hi := h.1
  have hp := h'.1
  have he := M.propagate (l := j - (i + 1)) hs
    (fun k hk hk' => h.2.2.2 k (by omega) (by omega))
  rw [Nat.add_sub_of_le hi] at he
  by_contra! hlt
  exact h'.2.2.2 _ (by omega) (by omega) ((M.same he).mp h.2.2.1)

theorem gap_word (hm : 0 < m) (h : M.Gap i j) (h' : M.Gap p q)
    (ht : M.tag i = M.tag p) (he : d (i + m) = d (p + m)) :
    j - i = q - p ∧ block d (j - i) i = block d (j - i) p := by
  have h₀ := M.read h.2.1 h'.2.1 ht
  have hs := block_succ (append_digit h₀ he)
  refine ⟨le_antisymm (next_le h' h hs.symm) (next_le h h' hs), ?_⟩
  funext r
  have hh : block d m (i + r.val) = block d m (p + r.val) := by
    rcases Nat.eq_zero_or_pos r.val with hr | hr
    · simpa only [hr, add_zero] using h₀
    rw [show i + r.val = i + 1 + (r.val - 1) by omega,
      show p + r.val = p + 1 + (r.val - 1) by omega]
    exact M.propagate hs (fun k hk hk' => h.2.2.2 k (by omega) (by omega))
  simpa only [block, add_zero] using congrFun hh ⟨0, hm⟩

end TruthMines.MahlerPeriods.Digits.Marking
