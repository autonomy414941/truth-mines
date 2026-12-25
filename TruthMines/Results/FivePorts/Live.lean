module

public import TruthMines.Results.FivePorts.Rows

/-!
# At least one posted register is unmarked
-/

@[expose] public noncomputable section

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects Core.Distributed.SharedMemory
open Core.Distributed.WaitFreeSystems

variable {P V D : Type} {s : Setup P V} {w y : W s D} {i j : Actor}


variable {u : Actor → D} {l : List Actor}

theorem Retired.posted (h : Retired w i) : Posted w i := by
  intro e
  rw [Retired,e] at h
  exact h

theorem Move.held (a : Move s w i y) (h : Posted w j) : Posted y j := by
  by_cases ne : j = i
  · subst j
    cases a with
    | stop => exact h
    | @flag k ks g => cases ks <;> simp [Posted,advance,PC.check,PC.advance,PC.set]
    | @seek k ks => cases w.mem.regs k <;> simp [Posted,advance,PC.take,PC.set]
    | request e => simp [Posted,issue,PC.answered,e]
    | _ => simp [Posted,write,PC.set]
  · rwa [Posted,a.pc ne]

theorem Move.marked (a : Move s w i y) (h : Retired w j) : Retired y j := by
  by_cases ne : j = i
  · subst j
    cases a with
    | stop => exact h
    | @flag k ks g => cases ks <;> simp [Retired,advance,PC.check,PC.advance,PC.set,Phase.retired]
    | @seek k ks => cases w.mem.regs k <;> simp [Retired,advance,PC.take,PC.set,Phase.retired]
    | post e | request e _ | mark e _ _ => rw [Retired,e] at h; exact False.elim h
  · rwa [Retired,a.pc ne]

theorem Row.flagged (g : Row s u l w i) :
    (w.mem.regs i).map Prod.snd = some true ↔ Retired w i := by
  rw [g.contents,slot]
  by_cases h : (w.pc i).phase = .start
  · simp [h,Retired,Phase.retired]
  · simp [h,Retired]

theorem Row.published (g : Row s u l w i) :
    w.mem.regs i ≠ none ↔ Posted w i := by
  rw [g.contents,slot]
  simp [Posted]

theorem Row.stored (g : Row s u l w i) {v : D} {b : Bool} (h : w.mem.regs i = some (v,b)) :
    Posted w i ∧ v = u i := by
  have p := g.published.mp (by simp [h])
  rw [g.contents,slot,ite_eq_right_of_eq_false _ _ (eq_false p)] at h
  exact ⟨p,(congrArg Prod.fst (Option.some.inj h)).symm.trans g.input⟩

/-- At the boundary between the two collects, a partially executed
script suffices. If every posted process has retired, their scripts
project onto a complete play of that nonempty subfamily, which must
contain a winner. -/
theorem live (r : ∀ i, Row s u l w i) (h : Trace s w) (a : Posted w i) :
    ∃ j, Posted w j ∧ ¬ Retired w j := by
  by_contra! no
  obtain ⟨e,_,run⟩ := h
  have eq : (fun i => (w.pc i).issued) = mask s.plan.script (Posted w) := by
    funext j
    by_cases hj : Posted w j
    · have f := (r j).split
      rw [((r j).lost (no j hj)).1,List.append_nil] at f
      simp [mask,hj,f]
    · have z := (r j).virgin (not_not.mp hj)
      simp [mask,hj,z]
  rw [eq] at run
  obtain ⟨j,hj,hwin⟩ := keeper s.plan _ ⟨i,a⟩ run
  exact ((r j).lost (no j hj)).2 hwin

theorem not_all (b : Blocks s.response s.plan) (r : ∀ i, Row s u l w i)
    (h : Trace s w) : ∃ i, ¬ Own s w i := by
  by_contra! all
  obtain ⟨e,_,run⟩ := h
  have eq : (fun i => (w.pc i).issued) = s.plan.script := by
    funext j
    simpa [(all j).2.1] using (r j).split
  rw [eq] at run
  exact b ⟨_,_,run,fun i => (all i).2.2⟩

end TruthMines.Results.FivePorts
