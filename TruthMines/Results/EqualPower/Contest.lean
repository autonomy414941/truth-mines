module

public import TruthMines.Results.EqualPower.Forced

/-!
# All potentially critical pairs of enrollments
-/

@[expose] public section

namespace TruthMines.Results.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

namespace Joint

variable {I K V : Type}

variable {x y : C I K V} {p q : Bool} {i : I} {s t : Dor} {n : ℕ}
  {a b : Ticket} {f g : Letter → Code I K V}

/-- The noncommuting, non-overwriting pairs, up to reversing their order. -/
theorem classify : ∀ (s : Dor) (a b : Ticket),
    (s.add a).add b = (s.add b).add a ∨
    (s.add a).add b = s.add b ∨ (s.add b).add a = s.add a ∨
    (s = .n0 ∧ ((a = .t2 ∧ b = .t3) ∨ (b = .t2 ∧ a = .t3))) ∨
    (s = .fresh ∧ ((a = .t0 ∧ b = .t1) ∨ (b = .t0 ∧ a = .t1))) := by
  decide +kernel

variable {v : Bool}

theorem order (ne : p ≠ q) (hp : x.pc p = .ask (put i a) f)
    (hq : x.pc q = .ask (put i b) g) (l : Fixed (x.move p) v) :
    Fixed (setD (go (go x p f) q g) i (((atD x i).add a).add b)) v := by
  have h := l.next q
  rw [enroll hp,enroll_set ((go_other ne.symm).trans hq)] at h
  exact h

theorem no_wipe (ne : p ≠ q) (hp : x.pc p = .ask (put i a) f)
    (hq : x.pc q = .ask (put i b) g) (l : Fixed (x.move p) v)
    (r : Fixed (x.move q) (!v)) (hf : Fuel x n) :
    ((atD x i).add a).add b ≠ (atD x i).add b := by
  intro eq
  have h := order ne hp hq l
  rw [eq,go_comm ne] at h
  rw [enroll hq] at r
  obtain ⟨k,_,hk⟩ := go_fuel hf hq
  have he := go_other (x := go x q g) (f := f) ne.symm
  exact h.apart r rfl he (by rw [set_pc,he]; exact hk.bound q)

def Ready (x : C I K V) (i : I) (p q : Bool) :=
  ∃ u, Opp x i .n01 .dead ∧ Pending x i p .t2 ∧ Pending x i q u ∧ (u = .t3 ∨ u = .t4)

theorem fresh (ne : p ≠ q) (hp : x.pc p = .ask (put i .t0) f)
    (hq : x.pc q = .ask (put i .t1) g) (l : Fixed (x.move p) v)
    (r : Fixed (x.move q) (!v)) (hf : Fuel x n) (e : atD x i = .fresh) :
    ∃ (y : C I K V) (m : ℕ), m < n ∧ Fuel y m ∧ Ready y i p q := by
  have hl := order ne hp hq l
  have hr := order ne.symm hq hp r
  rw [e] at hl
  rw [e,go_comm ne.symm] at hr
  rw [enroll hp,e] at l
  have hq' := (go_other (x := x) (f := f) ne.symm).trans hq
  obtain ⟨k,hk,hf'⟩ := go_fuel hf hp
  obtain ⟨m,hm,hf''⟩ := go_fuel hf' hq'
  have old : Fixed (setD (setPC (go (go x p f) q g) q (.ask (put i .t1) g)) i .n0) v := by
    rw [reset_go _ _ _ _ hq']
    exact l
  obtain ⟨z,j,u,hj,hz,h,ha,hb,hc⟩ := prepared ne hl hr old hf''
  exact ⟨z,j,(hj.trans_lt hm).trans hk,hz,u,h,ha,hb,hc⟩

theorem contest (ne : p ≠ q) (hp : x.pc p = .ask (put i a) f)
    (hq : x.pc q = .ask (put i b) g) (l : Fixed (x.move p) v)
    (r : Fixed (x.move q) (!v)) (hf : Fuel x n) :
    ∃ (y : C I K V) (m : ℕ) (j k : Bool), j ≠ k ∧ m < n ∧ Fuel y m ∧ Ready y i j k := by
  have hl := order ne hp hq l
  have hr := order ne.symm hq hp r
  rw [go_comm ne.symm] at hr
  obtain ⟨k,_,hk⟩ := go_fuel hf hp
  obtain ⟨j,_,hj⟩ := go_fuel hk ((go_other ne.symm).trans hq)
  have pl : Fixed (x.move p) (!(!v)) := by simpa using l
  rcases classify (atD x i) a b with eq | w | w | ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ |
      ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · rw [eq] at hl
    exact (hl.apart hr rfl (p := true) rfl (hj.bound true)).elim
  · exact (no_wipe ne hp hq l r hf w).elim
  · exact (no_wipe ne.symm hq hp r pl hf w).elim
  · rw [e] at hl hr
    exact (exceptional ⟨v,hl,hr⟩ hj).elim
  · rw [e] at hl hr
    exact (exceptional ⟨!v,hr,by rw [Bool.not_not]; exact hl⟩ hj).elim
  · obtain ⟨y,m,hm,hf',he⟩ := fresh ne hp hq l r hf e
    exact ⟨y,m,p,q,ne,hm,hf',he⟩
  · obtain ⟨y,m,hm,hf',he⟩ := fresh ne.symm hq hp r pl hf e
    exact ⟨y,m,q,p,ne.symm,hm,hf',he⟩

end Joint

end TruthMines.Results.EqualPower
