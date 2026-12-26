module

public import TruthMines.Results.SwapFrontier.Gap

/-!
# Each full pass writes only ranks between its endpoints
-/

@[expose] public section

namespace TruthMines.Results.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

namespace Stream

variable (s : Stream n m)

theorem tick (t d : ℕ) : (s.proc (t+d)).tick = (s.proc t).tick + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,s.next,advance]
    split <;> simp [ih,Nat.add_assoc]

/-- Every address is visited within m consecutive steps. -/
theorem visit (t : ℕ) (a : Fin m) : ∃ j, t ≤ j ∧ j < t+m ∧ s.index j = a := by
  let b := (s.proc t).tick % m
  have hb : b < m := Nat.mod_lt _ s.pos
  have pick (d : ℕ) (hd : d < m) (hm : (b+d) % m = a.val) :
      ∃ j, t ≤ j ∧ j < t+m ∧ s.index j = a := by
    refine ⟨t+d,by omega,by omega,Fin.ext ?_⟩
    change (s.proc (t+d)).tick % m = a.val
    rw [s.tick,← Nat.mod_add_mod]
    exact hm
  by_cases le : b ≤ a.val
  · apply pick (a.val-b) (by omega)
    rw [Nat.add_sub_of_le le,Nat.mod_eq_of_lt a.isLt]
  apply pick (m+a.val-b) (by omega)
  rw [Nat.add_sub_of_le (by omega),Nat.add_mod_left,Nat.mod_eq_of_lt a.isLt]

theorem after_write {a : Fin m} {j : ℕ} (hit : s.index j = a)
    (u : ℕ) (hu : j < u) : s.rank j ≤ (s.bank u a).rank ∧ (s.bank u a).rank ≤ s.rank u := by
  induction u,hu using Nat.le_induction with
  | base =>
    rw [s.write,hit,update_self]
    exact ⟨le_rfl,(s.rise j).le⟩
  | succ u hu ih =>
    rw [s.write]
    by_cases h : s.index u = a
    · rw [h,update_self]
      exact ⟨(s.ranks (show j < u from hu)).le,(s.rise u).le⟩
    rw [update_of_ne (Ne.symm h)]
    exact ⟨ih.1,ih.2.trans (s.rise u).le⟩

theorem sweep (t : ℕ) (a : Fin m) :
    s.rank t ≤ (s.bank (t+m) a).rank ∧ (s.bank (t+m) a).rank ≤ s.rank (t+m) := by
  obtain ⟨j,hj,before,hit⟩ := s.visit t a
  obtain ⟨lo,hi⟩ := s.after_write hit _ before
  exact ⟨(s.ranks.monotone hj).trans lo,hi⟩

theorem positive : 0 < s.gap (m+1) := by
  have le := sum_le_card_nsmul univ (fun a => (s.bank (0+m) a).rank)
    (s.rank (0+m)) (fun a _ => (s.sweep 0 a).2)
  simp only [zero_add,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  exact lt_of_le_of_lt (sub_nonneg.mpr le) (s.grow m)

theorem sweep_gain (t : ℕ) : s.gap (t+m) ≤ (m : ℚ) * (s.rank (t+m) - s.rank t) := by
  have le := sum_le_sum (s := univ) (fun a _ => (s.sweep t a).1)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  rw [gap,mul_sub]
  exact sub_le_sub_left le _

end Stream
end TruthMines.Results.SwapFrontier
