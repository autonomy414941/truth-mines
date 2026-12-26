module

public import TruthMines.Results.CycleLibrary.Phases

/-!
# Executing the simulation in actual call order
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

namespace Direct
variable {S T : Set ℕ} {f : Simulation (library T) (library S)} {b : ℕ} {e : Test b} {d : Hue}
  {x y : Store S} {p q a : Reader} {m : Set Name} {c s : Set Reader} {z : Cell}
  {out : Reader → Report} {l : List Reader}

def Built (T : Set ℕ) {b : ℕ} (e : Test b) (d : Hue) (out : Reader → Report)
    (a : Reader) (m : Set Name) (c s : Set Reader) (z : Cell) :=
  match a with
  | none => m = ∅ ∧ c = ∅ ∧ s = ∅ ∧ z = (State.empty,Page.fresh)
  | some t => Serial T e d out t m c s z

structure Trace (f : Simulation (library T) (library S)) {b : ℕ} (e : Test b) (d : Hue)
    (a : Reader) (out : Reader → Report) (x : Store S) : Prop where
  data : ∃ (m : Set Name) (c s : Set Reader) (z : Cell), Phases e d m c s x ∧
    x.mem.cells () = f.state z ∧ Built T e d out a m c s z

theorem Trace.wait (h : Trace f e d a out x) (no : sent (x.pc p) = none) :
    Trace f e d a out (tick f e d x p) := by
  obtain ⟨m,c,s,z,hp,hm,hb⟩ := h.data
  refine ⟨m,c,s,z,hp.step (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) ?_,
    by rw [cell,no]; exact hm,hb⟩
  have hh := hp p
  rcases he : x.pc p with ((_ | _) | (_ | _) | ⟨v,_|_⟩ | _) <;>
    simp [he,PhaseFits,next,correct,sent] at no hh ⊢ <;> exact hh

theorem memory (hm : x.mem.cells () = f.state z) {o : Command} (he : sent (x.pc p) = some o) :
    (tick f e d x p).mem.cells () = f.state (transition T o z).1 := by
  rw [cell,he,hm]; exact f.next _ _

theorem report (hm : x.mem.cells () = f.state z) (o : Command) :
    response f x o = (transition T o z).2 := by rw [response,hm]; exact f.response _ _

theorem Trace.advance (h : Trace f e d a out x) (allowed : a ≠ none ∨ p ∈ markers)
    (ok : Fits (tick f e d x p) out) :
    ∃ a', (a' = a ∨ (a = none ∧ a' = p)) ∧ Trace f e d a' out (tick f e d x p) := by
  by_cases no : sent (x.pc p) = none
  · exact ⟨_,.inl rfl,h.wait no⟩
  obtain ⟨m,c,s,z,hp,hm,hb⟩ := h.data
  have hh := hp p
  have ht := ok p
  rw [own] at ht
  rcases he : x.pc p with ((_ | o) | (_ | o) | ⟨v,_|o⟩ | _)
  all_goals try (rw [he] at no; exact (no rfl).elim)
  · rw [he,PhaseFits] at hh
    obtain ⟨ne,hn,hu,hv,eq⟩ := hh
    change o = _ at eq
    subst o
    obtain ⟨j,rfl⟩ := Option.ne_none_iff_exists'.mp ne
    have hj : j ∉ m := by simpa [present] using hn
    let a' := if a = none then some j else a
    refine ⟨a',by unfold a'; split <;> tauto,⟨insert j m,c,s,_,?_,memory hm (o := firstJob (some j))
      (by rw [he]; rfl),?_⟩⟩
    · apply hp.step (fun _ e => present_mark e) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      simp [he,next,PhaseFits,present,hu,hv,correct]
    · cases a with
      | none =>
        obtain ⟨rfl,rfl,rfl,rfl⟩ := hb
        simp [a',Built]
        exact Serial.first
      | some t => exact Serial.mark _ hb hj
  · rw [he,PhaseFits] at hh
    obtain ⟨hmk,hn,hu,eq⟩ := hh
    change o = _ at eq
    subst o
    let op := secondJob (e.role p) (e.vertex p)
    refine ⟨a,.inl rfl,⟨m,insert p c,s,_,?_,memory hm (o := op) (by rw [he]; rfl),?_⟩⟩
    · apply hp.step (fun _ _ => Iff.rfl) (fun _ e => by simp [e]) (fun _ _ => Iff.rfl)
      simp [he,next,PhaseFits,hmk,hu,correct]
    · cases a with
      | none =>
        have ne := (in_markers p).mp (allowed.resolve_left (by simp))
        obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp ne
        rw [hb.1] at hmk
        exact (hmk j hj).elim
      | some t =>
        rw [he,next,Consistent,report hm] at ht
        exact Serial.reserve p hb hn ht
  · rw [he,PhaseFits] at hh
    obtain ⟨hmk,hn,hu,eq⟩ := hh
    change o = _ at eq
    subst o
    let op := lastJob (e.role p) d v
    refine ⟨a,.inl rfl,⟨m,c,insert p s,_,?_,memory hm (o := op) (by rw [he]; rfl),?_⟩⟩
    · apply hp.step (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ e => by simp [e])
      simp [he,next,PhaseFits,hmk,hn]
    · cases a with
      | none => rw [hb.2.1] at hn; exact hn.elim
      | some t =>
        rw [he,next,Consistent,report hm] at ht
        have eq : v = (out p).1 := congrArg Prod.fst ht
        subst v
        exact Serial.trial p hb hn hu (congrArg Prod.snd ht)

end Direct

end TruthMines.Results.CycleLibrary
