module

public import TruthMines.Results.EqualPower.Sweep

/-!
# The forced enrollment pattern in the two-process lower bound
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

theorem exceptional_step (ne : p ≠ q) (h : Opp x i .n023 .n0123)
    (hf : Fuel x n) (hp : x.pc p = .ask (put i a) f) : a = .t5 := by
  obtain ⟨k,_,hk⟩ := go_fuel hf hp
  have he := (h.step hp).ne hk.bound
  cases a <;> try exact (he rfl).elim
  · obtain ⟨d,l,r⟩ := h
    have hu := l.next p
    rw [enroll_set hp] at hu
    exact (hu.apart r rfl (go_other ne.symm) (hk.bound q)).elim
  · rfl

theorem exceptional (h : Opp x i .n023 .n0123) (hf : Fuel x n) : False := by
  have a : Pale false .n023 := ⟨rfl,by simp⟩
  have b : Pale false .n0123 := ⟨rfl,by simp⟩
  obtain ⟨y,m,_,hy,ho,_,⟨u,⟨f,hf'⟩,_⟩,_⟩ := sweep Bool.false_ne_true h hf a b
  obtain ⟨z,k,_,hz,hw,eq,⟨v,⟨g,hg⟩,_⟩,_⟩ := sweep Bool.false_ne_true.symm ho hy a b
  have hu := eq.trans hf'
  obtain rfl := exceptional_step Bool.false_ne_true hw hz hu
  obtain rfl := exceptional_step Bool.false_ne_true.symm hw hz hg
  exact two_steps Bool.false_ne_true hw hz hu hg rfl

theorem first_ticket {v : Bool} (ne : p ≠ q)
    (hs : Fixed (setD (setPC x q (.ask (put i .t1) g)) i .n0) v)
    (ht : Fixed (setD x i .dead) (!v))
    (hf : Fuel x n) (hp : x.pc p = .ask (put i a) f)
    (ng : a ≠ .t5) : a = .t2 := by
  have delayed := hs.next p
  have he : (setPC x q (.ask (put i .t1) g)).pc p = .ask (put i a) f :=
    (pc_away _ ne _).trans hp
  rw [enroll_set he] at delayed
  have hq : (go (setPC x q (.ask (put i .t1) g)) p f).pc q = .ask (put i .t1) g :=
    (go_other ne.symm).trans (pc_at _ _ _)
  have both := delayed.next q
  rw [enroll_set hq,go_comm ne,set_go] at both
  have other := ht.next p
  rw [enroll_set hp] at other
  obtain ⟨k,_,hb⟩ := go_fuel hf hp
  -- In all cases except 2 and 5, the delayed 1 destroys the evidence.
  have keep : ((Dor.n0.add a).add .t1) ≠ Dor.dead.add a := by
    intro eq
    rw [eq] at both
    have same : (go (go x q g) p f).pc p = (go x p f).pc p := by
      rw [go_comm ne.symm]
      exact go_other ne
    exact both.apart other rfl same (by rw [set_pc,same]; exact hb.bound p)
  cases a <;> first | rfl | exact (keep rfl).elim | exact (ng rfl).elim

theorem prepared (ne : p ≠ q) {v : Bool}
    (l : Fixed (setD x i .n01) v) (r : Fixed (setD x i .dead) (!v))
    (h : Fixed (setD (setPC x q (.ask (put i .t1) g)) i .n0) v)
    (hf : Fuel x n) :
    ∃ (z : C I K V) (m : ℕ) (u : Ticket), m ≤ n ∧ Fuel z m ∧
      Opp z i .n01 .dead ∧ Pending z i p .t2 ∧ Pending z i q u ∧ (u = .t3 ∨ u = .t4) := by
  have a : Pale true .n01 := ⟨rfl,fun _ => rfl⟩
  have b : Pale true .dead := ⟨rfl,fun _ => rfl⟩
  obtain ⟨y,m,hm,hy,ho,hq,⟨u,⟨f,hu⟩,hne⟩,extra⟩ :=
    sweep ne (show Opp x i .n01 .dead from ⟨v,l,r⟩) hf a b
  have h₀ := extra _ _ _ (show Pale true .n0 from ⟨rfl,fun _ => rfl⟩) h
  have hs : Fixed (setD y i .dead) (!v) := by
    have hr := extra (x.pc q) _ _ b (by simpa [setPC] using r)
    -- Replace the other private state by itself.
    rw [← hq] at hr
    simpa [setPC] using hr
  obtain rfl := first_ticket ne h₀ hs hy hu (hne rfl)
  obtain ⟨z,k,hk,hz,hw,eq,⟨t,⟨g',hg⟩,ht⟩,_⟩ := sweep ne.symm ho hy a b
  have he := eq.trans hu
  refine ⟨z,k,t,hk.trans hm,hz,hw,⟨f,he⟩,⟨g',hg⟩,?_⟩
  have h' := two_steps ne hw hz he hg
  cases t <;> first | exact .inl rfl | exact .inr rfl | exact (h' rfl).elim | exact (ht rfl rfl).elim

end Joint

end TruthMines.Results.EqualPower
