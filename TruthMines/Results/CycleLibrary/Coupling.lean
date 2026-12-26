module

public import TruthMines.Results.CycleLibrary.Caps

/-!
# A decreasing global bound couples the library to its finite trees
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

namespace Library
variable {I R V U : Type} {S T : Set ℕ} {M : Library S I R V U} {b N k m : ℕ}
  {e : Test b} {p q : Reader} {d : Hue} {l : List Reader}
variable {D : Type} {x : Scene S I R V U} {y : Run Reader S I R V D}

abbrev Relation (S : Set ℕ) (I R V U D : Type) :=
  Reader → ℕ → Phase U → Words Reader S I R V D → Prop

structure Tracks (M : Library S I R V U) (e : Test b) (d : Hue) (N : ℕ)
    (F : Relation S I R V U D) (x : Scene S I R V U) (y : Run Reader S I R V D) : Prop where
  mem : x.mem = y.mem
  local_ok : ∃ n ≤ N, (M.machine e d).Depth x n ∧ ∀ p, ∃ k ≥ n, F p k (x.pc p) (y.pc p)

variable {F : Relation S I R V U D}

theorem Tracks.advance (h : Tracks M e d N F x y) (p : Reader)
    (active : (M.machine e d).Active x p)
    (moves : ∀ k, F p (k+1) (x.pc p) (y.pc p) →
      ∃ (c : Request Reader S I R V), ∃ f g,
        (M.machine e d).next p (x.pc p) = .ask c f ∧ y.pc p = .ask c g ∧
        ∀ v, F p k (f v) (g v) ∨ F p N (f v) (g v)) :
    Tracks M e d N F ((M.machine e d).step x p) (y.move p) := by
  obtain ⟨n,hn,dep,ht⟩ := h.local_ok
  obtain ⟨m,hm,dep'⟩ := dep.next active
  obtain ⟨k,hk,hp⟩ := ht p
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨c,f,g,hf,hg,step⟩ := moves k hp
    refine ⟨?_,m,hm.le.trans hn,dep',fun q => ?_⟩
    · rw [moved hg]; simp only [System.step,hf,h.mem]
    by_cases ne : q = p
    · subst q; rw [moved hg]
      simp only [System.step,hf,h.mem,update_self]
      rcases step (c.eval p y.mem).2 with v | v
      · exact ⟨_,by omega,v⟩
      · exact ⟨_,by omega,v⟩
    · rw [System.other _ _ ne,other ne]
      obtain ⟨r,hr,he⟩ := ht q; exact ⟨_,hm.le.trans hr,he⟩

def FinishedCode (M : Library S I R V U) (N : ℕ) (e : Test b) (d : Hue) :
    Relation S I R V U Evidence := fun p k z t => t = M.code N e d p k z

abbrev Full (M : Library S I R V U) (e : Test b) (d : Hue) (N : ℕ) :=
  Tracks M e d N (M.FinishedCode N e d)

variable {z : Finals S I R V}

theorem full_step (h : M.Full e d N x z) (p : Reader) :
    M.Full e d N ((M.machine e d).step x p) (z.move p) := by
  by_cases over : ∃ o, x.pc p = .over o
  · obtain ⟨o,ho⟩ := over
    obtain ⟨_,_,_,hp⟩ := h.local_ok
    obtain ⟨_,_,he⟩ := hp p
    unfold FinishedCode at he
    rw [ho,code] at he
    rw [System.stopped (M := M.machine e d) (x := x) (p := p) (d := ()) (by
      simp [System.Decided,machine,ho]),frozen he]
    exact h
  apply h.advance
  · intro j hd
    unfold System.Decided at hd
    cases ex : x.pc p with
    | over o => exact over ⟨o,ex⟩
    | _ => simp [machine,ex,perform] at hd
  intro k hk
  unfold FinishedCode at hk ⊢
  cases ex : x.pc p with
  | over o => exact (over ⟨_,ex⟩).elim
  | marking u =>
    rw [ex,code,markTree,cut,Tree.bind_ask,Tree.bind_ask] at hk
    refine ⟨_,_,_,rfl,hk,fun v => ?_⟩
    cases M.after p (firstJob p) u v
    · exact .inl rfl
    · exact .inr rfl
  | reserving u =>
    rw [ex,code,queryTree,cut,Tree.bind_ask] at hk
    refine ⟨_,_,_,rfl,hk,fun v => ?_⟩
    cases M.after p (secondJob (e.role p) (e.vertex p)) u v
    · exact .inl rfl
    · exact .inr rfl
  | testing a u =>
    rw [ex,code,lastTree,cut,Tree.bind_ask] at hk
    refine ⟨_,_,_,rfl,hk,fun v => ?_⟩
    cases M.after p (lastJob (e.role p) d a) u v
    · exact .inl rfl
    · exact .inr rfl

theorem full_done {v : Evidence} (h : M.Full e d N x z) (he : z.pc p = .done v) :
    ∃ o, x.pc p = .over o ∧ evidence (e.role p) o = v := by
  obtain ⟨n,_,hn,hs⟩ := h.local_ok
  obtain ⟨k,hk,hp⟩ := hs p
  unfold FinishedCode at hp
  by_cases over : ∃ o, x.pc p = .over o
  · obtain ⟨o,ho⟩ := over
    rw [ho,code] at hp
    exact ⟨o,ho,Tree.done.inj (hp.symm.trans he)⟩
  have act : (M.machine e d).Active x p := by
    intro j hd
    unfold System.Decided at hd
    cases ex : x.pc p with
    | over o => exact over ⟨o,ex⟩
    | _ => simp [machine,ex,perform] at hd
  obtain ⟨_,_,_⟩ := hn.next act
  cases k with
  | zero => omega
  | succ k =>
    rw [he] at hp
    cases ex : x.pc p with
    | over o => exact (over ⟨o,ex⟩).elim
    | _ => simp [ex,code,markTree,queryTree,lastTree,cut] at hp

end Library

end TruthMines.Results.CycleLibrary
