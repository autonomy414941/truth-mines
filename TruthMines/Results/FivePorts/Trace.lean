module

public import TruthMines.Results.FivePorts.Steps

/-!
# Projecting every schedule onto a sequential play
-/

@[expose] public noncomputable section

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects Core.Distributed.SharedMemory
open Core.Distributed.WaitFreeSystems

variable {P V D : Type} {s : Setup P V} {w y : W s D} {i j : Actor}


def Trace (s : Setup P V) (w : W s D) : Prop :=
  ∃ e, w.mem.cells () = e.map s.op ∧
    Play s.response s.plan.init (fun p => (w.pc p).issued) (fun p => (w.pc p).replies) e

theorem Trace.keep {l : PC D} (h : Trace s w) (i : Actor) (a : l.issued = (w.pc i).issued)
    (b : l.replies = (w.pc i).replies) (g : y.mem.cells () = w.mem.cells ())
    (c : y.pc = update w.pc i l) : Trace s y := by
  obtain ⟨e,he,run⟩ := h
  refine ⟨e,g.trans he,?_⟩
  have f : (fun p => (y.pc p).issued) = fun p => (w.pc p).issued := by
    funext p
    rw [c]; by_cases hp : p = i <;> simp [hp,a]
  have r : (fun p => (y.pc p).replies) = fun p => (w.pc p).replies := by
    funext p
    rw [c]; by_cases hp : p = i <;> simp [hp,b]
  rwa [f,r]

theorem Trace.issue {x : Name} {xs : Word} (h : Trace s w) (i : Actor) :
    Trace s (FivePorts.issue w i x xs) := by
  obtain ⟨e,he,run⟩ := h
  refine ⟨x :: e,by simp [FivePorts.issue,he],?_⟩
  convert run.snoc i x using 1
  all_goals
    funext j
    by_cases hj : j = i <;>
      simp [FivePorts.issue,hj,PC.answered,single,put,empty,he,Setup.response,Setup.op,rule]

theorem Trace.next (h : Trace s w) (m : Move s w i y) : Trace s y := by
  cases m with
  | request => exact h.issue _
  | stop => exact h
  | post => exact h.keep i (l := (w.pc i).set .work) rfl rfl rfl rfl
  | mark => exact h.keep i (l := (w.pc i).set (.flag .main [.one,.two] [])) rfl rfl rfl rfl
  | @flag j js g =>
    refine h.keep i (l := (w.pc i).check j js g (w.mem.regs j)) ?_ ?_ rfl rfl
    all_goals cases js <;> rfl
  | @seek j js =>
    refine h.keep i (l := (w.pc i).take j js (w.mem.regs j)) ?_ ?_ rfl rfl
    all_goals cases w.mem.regs j <;> rfl

theorem trace (s : Setup P V) (u : Actor → D) (l : List Actor) :
    Trace s ((s.protocol D).run u l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨_,rfl,.done _⟩
  | append_singleton l i ih =>
    rw [System.run,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ih.next (moves s _ i)

end TruthMines.Results.FivePorts
