module

public import TruthMines.Results.EqualPower.Stamp

/-!
# Opposite solo outcomes and agreement in the projected protocol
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

theorem reach (m : Mirror i u n y x h) (l : List Bool) :
    ∃ z h', Mirror i u n (y.run l) z h' ∧
      ∀ p, p ∉ l → u.seen h' p = u.seen h p := by
  induction l generalizing x y h with
  | nil => exact ⟨x,h,m,fun _ _ => rfl⟩
  | cons p l ih =>
    obtain ⟨x',r,hr,he⟩ := m.next p
    obtain ⟨z,t,hz,ht⟩ := ih hr
    refine ⟨z,t,hz,fun q hq => ?_⟩
    rw [List.mem_cons,not_or] at hq
    exact (ht q hq.2).trans (he q hq.1)

theorem final_ticket {d : Bool} (m : Mirror i u n y x h) (e : y.pc p = .done d) :
    (d = p ∧ Pending x i p u.stop) ∨ (h = full ∧ d = !p ∧ Pending x i p .t5) := by
  rcases m.pc p with a | ⟨b,c,hc⟩
  · rw [e] at a
    obtain ⟨c,k,hk⟩ := awake m.opp p
    rw [hk] at a
    rcases classify_call i c with ha | rfl | ⟨v,rfl⟩
    · rw [project_away ha] at a; contradiction
    · change Letter → Code I K V at k
      rw [project_peek] at a
      contradiction
    change Letter → Code I K V at k
    by_cases stop : v = u.stop
    · subst v
      rw [project_stop] at a
      exact .inl ⟨Tree.done.inj a,k,hk⟩
    by_cases last : v = .t5
    · subst v; rw [project_last] at a; contradiction
    · rw [project_stamp stop last] at a; contradiction
  · exact .inr ⟨b,Tree.done.inj (e.symm.trans c),hc⟩

theorem distinct (m : Mirror i u n y x h) (e : p ≠ q)
    (hp : Pending x i p a) (hq : Pending x i q a)
    (stop : a = u.stop ∨ a = .t5) : False := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  obtain rfl := both e (m.prior hf stop) (m.prior hg stop)
  obtain ⟨_,hk⟩ := fuel m.bound
  have he := two_steps e m.opp hk hf hg
  have hd : (Dor.dead.add a).add a = .dead := by cases a <;> rfl
  rw [hd] at he
  rcases stop with rfl | rfl
  · exact he (repeated u).1
  · exact he (repeated u).2

theorem safe (m : Mirror i u n y x h) : y.Safe := by
  intro l p q d e hd he
  by_cases ne : p = q
  · subst q; exact Tree.done.inj (hd.symm.trans he)
  obtain ⟨z,t,hz,_⟩ := m.reach l
  rcases hz.final_ticket hd with ⟨rfl,hp⟩ | ⟨_,rfl,hp⟩ <;>
    rcases hz.final_ticket he with ⟨rfl,hq⟩ | ⟨_,rfl,hq⟩
  · exact (hz.distinct ne hp hq (.inl rfl)).elim
  · cases d <;> cases q <;> trivial
  · cases p <;> cases e <;> trivial
  · exact (hz.distinct ne hp hq (.inr rfl)).elim

theorem solo (m : Mirror i u n y x empty) (hy : y.Bound n) : y.Both := by
  intro p
  let l := List.replicate n p
  obtain ⟨d,hd⟩ := Config.solo y p (hy p)
  obtain ⟨z,t,hz,he⟩ := m.reach l
  rcases hz.final_ticket hd with ⟨rfl,_⟩ | ⟨rfl,_,_⟩
  · exact ⟨_,_,hd⟩
  · have eq := he (!p) (by cases p <;> simp [l])
    simp [full,empty,seen] at eq

end Mirror

end Joint

end TruthMines.Results.EqualPower
