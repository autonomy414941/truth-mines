module

public import TruthMines.Results.FivePorts.Collect

/-!
# The first marked input is never adopted
-/

@[expose] public noncomputable section

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects Core.Distributed.SharedMemory
open Core.Distributed.WaitFreeSystems

variable {P V D : Type} {s : Setup P V} {w y : W s D} {i j : Actor}


def Avoid (p : Actor) : Phase D → Prop
  | .flag _ _ g => p ∉ g
  | .seek js => p ∉ js
  | .copy k _ => k ≠ p
  | _ => True

def Avoided (w : W s D) (p : Actor) := ∀ j, Avoid p (w.pc j).phase

def Barrier (w : W s D) :=
  (∀ p, ¬Retired w p) ∨ ∃ p, Retired w p ∧ Avoided w p

variable {u : Actor → D} {l : List Actor} {p : Actor}

theorem Avoid.fresh {ph : Phase D} (h : ¬ ph.retired) : Avoid p ph := by
  cases ph <;> simp [Phase.retired,Avoid] at *

theorem Avoided.keep (r : ∀ i, Row s u l w i) (a : Move s w i y)
    (h : Retired w p) (e : Avoided w p) : Avoided y p := by
  intro j
  by_cases ne : j = i
  · subst j
    have q := e i
    cases a with
    | post | mark => simp [write,PC.set,Avoid]
    | request g => simp [issue,PC.answered,g,Avoid]
    | @flag k ks t g =>
      rw [g,Avoid] at q
      simp only [advance,update_self,PC.check]
      have f : p ∉ (if (w.mem.regs k).map Prod.snd = some true then t else k::t) := by
        split
        · exact q
        · next h' =>
          intro e
          rcases List.mem_cons.mp e with rfl|e
          · exact h' ((r p).flagged.mpr h)
          · exact q e
      cases ks <;> exact f
    | @seek k ks g =>
      rw [g,Avoid] at q
      simp only [advance,update_self]
      cases w.mem.regs k
      · exact fun t => q (List.mem_cons.mpr (.inr t))
      · exact fun t => q (List.mem_cons.mpr (.inl t.symm))
    | stop => exact q
  · rw [a.pc ne]
    exact e j

theorem Barrier.next (r : ∀ i, Row s u l w i) (a : Move s w i y) (b : Barrier w) :
    Barrier y := by
  rcases b with b|⟨p,h,e⟩
  · by_cases hi : Retired y i
    · refine .inr ⟨i,hi,?_⟩
      intro j
      by_cases ne : j = i
      · subst j
        have g := b i
        cases a with
        | @flag _ _ _ f | @seek _ _ f => exact (g (by simp [Retired,f,Phase.retired])).elim
        | stop => exact (g hi).elim
        | mark => simp [write,PC.set,Avoid]
        | post => simp [Retired,write,PC.set,Phase.retired] at hi
        | request e => simp [Retired,issue,e,PC.answered,Phase.retired] at hi
      · rw [a.pc ne]
        exact Avoid.fresh (b j)
    · left
      intro j
      by_cases ne : j = i
      · subst j; exact hi
      · rw [Retired,a.pc ne]; exact b _
  · exact .inr ⟨p,a.marked h,e.keep r a h⟩

theorem barrier (s : Setup P V) (u : Actor → D) (l : List Actor) :
    Barrier ((s.protocol D).run u l) := by
  induction l using List.reverseRecOn with
  | nil => exact .inl (fun _ => id)
  | append_singleton l j ih =>
    rw [System.run,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ih.next (rows s u l) (moves s _ _)

theorem omitted (b : Blocks s.response s.plan) (r : ∀ i, Row s u l w i) (t : Trace s w)
    (h : Barrier w) : ∃ p, ¬ Own s w p ∧ Avoided w p := by
  rcases h with g|⟨p,h,e⟩
  · obtain ⟨p,f⟩ := not_all b r t
    refine ⟨p,f,fun j => ?_⟩
    exact Avoid.fresh (g j)
  · refine ⟨p,?_,e⟩
    intro k
    rw [Retired,k.1] at h
    exact h

end TruthMines.Results.FivePorts
