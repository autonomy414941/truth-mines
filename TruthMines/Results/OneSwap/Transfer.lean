module

public import TruthMines.Results.OneSwap.Marking

/-!
# Pulling a selection back through a swap

If the private rank wins, the two new values coincide. Hence a choice
of distinct estimates can mark at most one of them. If the slot wins,
the estimate positions simply exchange places.
-/

@[expose] public section

namespace TruthMines.Results.OneSwap

variable {v a b : Ranks} {x y : Local} {m n : Word} {k : Bool}

theorem Distinct.flip {u w : ℕ} (h : Distinct (u ::ₘ w ::ₘ v)) :
    Distinct (w ::ₘ u ::ₘ v) := by rwa [Multiset.cons_swap]

theorem Distinct.ne {u w : ℕ} (h : Distinct (u ::ₘ w ::ₘ v)) : u ≠ w :=
  fun eq => (Multiset.nodup_cons.mp h.2).1 (Multiset.mem_cons.mpr (.inl eq))

namespace Focus

theorem neither (h : Focus v a b x m) (d : Distinct v) :
    Ranks.Good false m.token.rank a (x.token.rank ::ₘ b) := by
  simpa [Check,Pick,values,live,plain,d] using h false false

theorem actor (h : Focus v a b x m) (run : x.done = false)
    (d : Distinct (x.token.val ::ₘ v)) :
    Ranks.Good false m.token.rank (x.token.rank ::ₘ a) b := by
  simpa [Check,Pick,values,live,plain,run,d] using h true false

theorem slot (h : Focus v a b x m) (pos : 0 < m.token.rank)
    (d : Distinct (m.token.val ::ₘ v)) :
    Ranks.Good true m.token.rank a (x.token.rank ::ₘ b) := by
  simpa [Check,Pick,values,live,plain,pos,d] using h false true

theorem both (h : Focus v a b x m) (run : x.done = false) (pos : 0 < m.token.rank)
    (d : Distinct (m.token.val ::ₘ x.token.val ::ₘ v)) :
    Ranks.Good true m.token.rank (x.token.rank ::ₘ a) b := by
  simpa [Check,Pick,values,live,plain,run,pos,d] using h true true

/-- This covers even a return if the returning process is unmarked.
Its final rank remains available as an unmarked rank. -/
theorem ordinary (h : Focus v a b x m) (run : x.done = false) (pos : 0 < x.token.rank)
    (next : y.token = x.token.bump m.token) (sent : n.token = x.token)
    (j k : Bool) (unfinished : j = true → y.done = false) :
    Check v a b y n j k := by
  cases j <;> cases k
  · simp [Check,Pick,values,plain,live,sent,next,Token.bump]
    exact fun d => (h.neither d).plain
  · simp [Check,Pick,values,plain,live,sent,next,Token.bump,pos]
    exact fun d => (h.actor run d).send
  · simp [Check,Pick,values,plain,live,sent,next,Token.bump,unfinished rfl]
    intro d
    by_cases ge : x.token.rank ≤ m.token.rank
    · rw [ite_eq_left ge] at d
      rw [max_eq_right ge]
      exact (h.slot (pos.trans_le ge) d).receive ge
    rw [ite_eq_right ge] at d
    rw [max_eq_left (le_of_not_ge ge)]
    exact (h.actor run d).keep (lt_of_not_ge ge)
  simp [Check,Pick,values,plain,live,sent,next,Token.bump,unfinished rfl,pos]
  intro d
  by_cases ge : x.token.rank ≤ m.token.rank
  · rw [ite_eq_left ge] at d
    rw [max_eq_right ge]
    exact (h.both run (pos.trans_le ge) d.flip).exchange ge
  rw [ite_eq_right ge] at d
  exact (d.ne rfl).elim

/-- Pull a mark on a returning process all the way back to the start
of the three consecutive swaps. -/
theorem returning (h : Focus v a b x m) (run : x.done = false) (pos : 0 < x.token.rank)
    (done : y.done = true) (chosen : y.token.val = (x.token.bump m.token).val)
    (copied : n.token.val = y.token.val) (rank : n.token.rank = max x.token.rank m.token.rank + 2)
    (k : Bool) : Check v a b y n true k := by
  cases k
  · simp [Check,Pick,values,plain,live,done,chosen,rank,Token.bump]
    intro d
    by_cases ge : x.token.rank ≤ m.token.rank
    · rw [ite_eq_left ge] at d
      rw [max_eq_right ge]
      exact (h.slot (pos.trans_le ge) d).return_shared ge
    rw [ite_eq_right ge] at d
    rw [max_eq_left (le_of_not_ge ge)]
    exact (h.actor run d).return_private (lt_of_not_ge ge)
  intro p
  have d : Distinct (n.token.val ::ₘ y.token.val ::ₘ v) := by
    simpa [values] using p.2
  exact (d.ne copied).elim

end Focus
end TruthMines.Results.OneSwap
