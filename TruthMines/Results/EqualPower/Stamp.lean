module

public import TruthMines.Results.EqualPower.Quiet

/-!
# Flag updates and final probes in the shorter execution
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

open Plan

variable {u : Plan} {h : Flags}

namespace Mirror

theorem entry (m : Mirror i u n y x h)
    (e : x.pc p = .ask (put i a) f) (he : y.pc p = project i u p (x.pc p))
    (ha : a ≠ u.stop) (ha' : a ≠ .t5) :
    Mirror i u n (y.move p) (go x p f) (u.record h p) := by
  obtain ⟨prior,rfl⟩ := m.forced e ha ha'
  obtain ⟨hh,hg,_⟩ := accepted prior
  rw [e,project_stamp ha ha'] at he
  have hb := m.bound.next p
  rw [enroll e] at hb
  apply m.update (z := go x p f) hb
  · have ho := m.opp.step e
    rw [hh,show Dor.dead.add (u.first p) = .dead by cases u.first p <;> rfl] at ho
    exact ho
  · rw [enroll he,← hg]
    simp only [setD,go,setPC,atP,atD,m.mem,update_self,update_idem]
  · rw [enroll he,set_pc]
    simp only [go,pc_at]
  · exact seen_same ..
  · exact fun _ hj => go_other hj
  · exact fun _ hj => seen_other _ _ hj.symm

theorem wait_last (m : Mirror i u n y x h)
    (e : x.pc p = .ask (put i .t5) f) (he : y.pc p = project i u p (x.pc p))
    (hh : h ≠ full) :
    Mirror i u n (y.move p) (go x p f) h := by
  rw [e,project_last] at he
  obtain ⟨a,b⟩ := peek_reply m.mem he
  have hb := m.bound.next p
  rw [enroll e] at hb
  apply m.update (z := go x p f) hb
  · have ho := m.opp.step e
    rw [transparent u hh] at ho
    exact ho
  · exact a.trans m.mem
  · simp only [go,pc_at]
    exact b.trans (ite_eq_right (mt (mock_value h).mp hh))
  · exact m.prior e (.inr rfl)
  · exact fun _ hj => go_other hj
  · exact fun _ _ => rfl

theorem stop_last (m : Mirror i u n y x full)
    (e : x.pc p = .ask (put i .t5) f) (he : y.pc p = project i u p (x.pc p)) :
    Mirror i u n (y.move p) x full := by
  rw [e,project_last] at he
  obtain ⟨a,b⟩ := peek_reply m.mem he
  refine ⟨m.bound,m.opp,a.trans m.mem,?_,m.first⟩
  intro q
  by_cases eq : q = p
  · subst q
    exact .inr ⟨rfl,b.trans (ite_eq_left (by rfl)),f,e⟩
  · rw [Config.other eq]; exact m.pc q

/-- Only the scheduled process can enter. -/
theorem next (m : Mirror i u n y x h) (p : Bool) :
    ∃ z h', Mirror i u n (y.move p) z h' ∧
      ∀ q, q ≠ p → u.seen h' q = u.seen h q := by
  by_cases done : ∃ d, y.pc p = .done d
  · obtain ⟨d,hd⟩ := done
    rw [Config.frozen hd]
    exact ⟨x,h,m,fun _ _ => rfl⟩
  have he : y.pc p = project i u p (x.pc p) := by
    rcases m.pc p with a | ⟨_,b,_⟩
    · exact a
    · exact (done ⟨_,b⟩).elim
  obtain ⟨c,k,hk⟩ := awake m.opp p
  rcases classify_call i c with ha | rfl | ⟨a,rfl⟩
  · exact ⟨_,_,m.away hk he ha,fun _ _ => rfl⟩
  · exact ⟨_,_,m.peek_move hk he,fun _ _ => rfl⟩
  change Letter → Code I K V at k
  by_cases stop : a = u.stop
  · subst a
    rw [hk,project_stop] at he
    exact (done ⟨_,he⟩).elim
  by_cases last : a = .t5
  · subst a
    by_cases hh : h = full
    · subst h; exact ⟨_,_,m.stop_last hk he,fun _ _ => rfl⟩
    · exact ⟨_,_,m.wait_last hk he hh,fun _ _ => rfl⟩
  · exact ⟨_,_,m.entry hk he stop last,fun _ e => seen_other _ _ e.symm⟩

end Mirror

end Joint

end TruthMines.Results.EqualPower
