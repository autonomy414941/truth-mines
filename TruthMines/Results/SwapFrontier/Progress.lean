module

public import TruthMines.Results.SwapFrontier.Sweep

/-!
# Solo termination after an arbitrary prefix

After the first pass and one more step the sum of the signed rank
gaps is positive. Each later pass must increase the private rank by
at least that fixed positive quantity divided by m.
-/

@[expose] public section

namespace TruthMines.Results.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

namespace Stream

variable (s : Stream n m)

theorem accumulated (j : ℕ) :
    (j : ℚ) * s.gap (m+1) ≤ (m : ℚ) * s.rank (m+1+j*m) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact mul_nonneg (Nat.cast_nonneg _) ((s.regular _).pc s.i).1
  | succ j ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.cast_succ]
    have h := (s.gaps.monotone (show m+1 ≤ m+1+j*m+m by omega)).trans
      (s.sweep_gain (m+1+j*m))
    linarith

theorem impossible (s : Stream n m) : False := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((m : ℚ) * limit n / s.gap (m+1))
  have pos : (0 : ℚ) < m := by exact_mod_cast s.pos
  exact ((div_lt_iff₀ s.positive).mp hj).not_ge
    ((s.accumulated j).trans (mul_le_mul_of_nonneg_left (s.rank_lt _).le pos.le))

end Stream

theorem progress (n : ℕ) (hm : 0 < m) : (algorithm n hm).ObstructionFree := by
  intro u w i
  by_contra! h
  let cfg := fun t => play hm u (w ++ List.replicate t i)
  have active (t : ℕ) : ((cfg t).pc i).tok.rank < limit n := by
    by_contra! ge
    exact h t ((cfg t).pc i).tok.val (result_iff.mpr ⟨ge,rfl⟩)
  have step (t : ℕ) : cfg (t+1) = (cfg t).fire hm i := by
    have e : cfg (t+1) = (cfg t).step hm i := by
      unfold cfg
      rw [List.replicate_add,List.replicate_one,← List.append_assoc,play_append]
    rw [e,Config.step,ite_eq_left (active t)]
  exact Stream.impossible ⟨hm,i,cfg,fun t => regular hm u _,active,step⟩

end TruthMines.Results.SwapFrontier
