module

public import TruthMines.Results.EqualPower.Mirror

/-!
# Simulating background operations and reveals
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

variable {c : Cmd I K V} {k : c.Result → Code I K V}

theorem seen_elsewhere (m : Mirror i u n y x h)
    (e : x.pc p = .ask c k) (hc : ∀ a, c ≠ put i a) :
    u.seen h p = true := by
  by_contra hn
  obtain ⟨f,hf⟩ := m.first p (by simpa using hn)
  exact hc _ (Tree.ask.inj (e.symm.trans hf)).1

theorem away (m : Mirror i u n y x h) (e : x.pc p = .ask c k)
    (he : y.pc p = project i u p (x.pc p)) (ha : Away i c) :
    Mirror i u n (y.move p) (x.move p) h := by
  rw [e,project_away ha] at he
  have act : (setD x i (mock h)).pc p = .ask c k := e
  apply m.update (m.bound.next _)
  · obtain ⟨d,l,r⟩ := m.opp
    exact ⟨d,by rw [← away_move e ha]; exact l.next p,by rw [← away_move e ha]; exact r.next p⟩
  · rw [← away_move e ha,Config.moved he,Config.moved act,m.mem]
  · have eq := congrArg (fun z => z.pc p) (away_move e ha (mock h))
    rw [Config.moved act] at eq
    simp only [set_pc,update_self] at eq
    rw [Config.moved he,← eq,m.mem]
    simp only [update_self]
  · apply m.seen_elsewhere e
    rintro a rfl
    exact ha rfl
  · exact fun _ hj => Config.other hj
  · exact fun _ _ => rfl

theorem peek_reply (hm : y.mem = (setD x i s).mem) (e : y.pc p = .ask (peek i) f) :
    (y.move p).mem = y.mem ∧ (y.move p).pc p = f s.reveal := by
  rw [Config.moved e]
  simp only [peek,Call.eval,joint,kit,product,step,update_self,hm,setD]
  simp

theorem peek_move (m : Mirror i u n y x h) (e : x.pc p = .ask (peek i) f)
    (he : y.pc p = project i u p (x.pc p)) :
    Mirror i u n (y.move p) (setPC x p (f 1)) h := by
  rw [e,project_peek] at he
  obtain ⟨a,b⟩ := peek_reply m.mem he
  have hb : (setD x i (u.real h)).Bound n := m.bound
  have ht := hb.next p
  rw [reveal_set e,white] at ht
  apply m.update (z := setPC x p (f 1)) ht
  · obtain ⟨d,l,r⟩ := m.opp
    have hu := l.next p
    have hv := r.next p
    rw [reveal_set e,white] at hu
    rw [reveal_set e] at hv
    exact ⟨d,hu,hv⟩
  · exact a.trans m.mem
  · rw [pc_at]; exact b
  · apply m.seen_elsewhere e
    intro a hc
    exact nomatch eq_of_heq (Call.use.inj hc).2
  · exact fun _ hj => pc_away _ hj _
  · exact fun _ _ => rfl

end Mirror

end Joint

end TruthMines.Results.EqualPower
