module

public import TruthMines.Results.FivePorts.Live

/-!
# Safety of the two scans with separately interleaved reads
-/

@[expose] public noncomputable section

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects Core.Distributed.SharedMemory
open Core.Distributed.WaitFreeSystems

variable {P V D : Type} {s : Setup P V} {w y : W s D} {i j : Actor}


def Safe (w : W s D) (u : Actor → D) : Phase D → Prop
  | .flag j js g => ∀ k, ¬Retired w k → k ∈ j :: js ∨ k ∈ g
  | .seek js => ∃ k ∈ js, Posted w k
  | .copy k d => Posted w k ∧ d = u k
  | _ => True

variable {u : Actor → D} {l : List Actor}

theorem Safe.next (a : Move s w i y) {ph : Phase D} (h : Safe w u ph) : Safe y u ph := by
  cases ph with
  | flag j js g => exact fun k n => h k fun f => n (a.marked f)
  | seek js =>
    obtain ⟨k,hk,hp⟩ := h
    exact ⟨k,hk,a.held hp⟩
  | copy k d => exact ⟨a.held h.1,h.2⟩
  | _ => trivial

theorem finish_flags (r : ∀ i, Row s u l w i) (h : Trace s w) (a : Posted w i)
    (todo g : List Actor) (safe : ∀ k, ¬ Retired w k → k ∈ todo ∨ k ∈ g) :
    Safe w u ((w.pc i).advance todo g).phase := by
  cases todo with
  | nil =>
    obtain ⟨j,hj,nj⟩ := live r h a
    exact ⟨j,(safe j nj).resolve_left (List.not_mem_nil),hj⟩
  | cons => exact safe

theorem safe_step (r : ∀ i, Row s u l w i) (h : Trace s w)
    (g : Safe w u (w.pc i).phase) (a : Move s w i y) : Safe y u (y.pc i).phase := by
  apply Safe.next a
  cases a with
  | post => simp [write,PC.set,Safe]
  | request e => simp [issue,PC.answered,e,Safe]
  | mark =>
    simp only [write,update_self,PC.set,Safe]
    intro k _
    cases k <;> simp
  | @flag j js ks e =>
    rw [e,Safe] at g
    simp only [advance,update_self,PC.check]
    apply finish_flags r h (by simp [Posted,e])
    intro k nk
    rcases g k nk with t|t
    · rcases List.mem_cons.mp t with rfl|t
      · exact .inr (by simp [mt (r k).flagged.mp nk])
      · exact .inl t
    · right; split <;> simp [t]
  | @seek j js e =>
    rw [e,Safe] at g
    simp only [advance,update_self]
    cases eq : w.mem.regs j with
    | some val => exact (r j).stored eq
    | none =>
      obtain ⟨k,hk,p⟩ := g
      rcases List.mem_cons.mp hk with rfl|t
      · exact ((r k).published.mpr p eq).elim
      · exact ⟨k,t,p⟩
  | stop => exact g

theorem safe (s : Setup P V) (u : Actor → D) (l : List Actor) (i : Actor) :
    let w := (s.protocol D).run u l
    Safe w u (w.pc i).phase := by
  induction l using List.reverseRecOn with
  | nil => trivial
  | append_singleton l j ih =>
    rw [System.run,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have a := moves s ((s.protocol D).run u l) j
    by_cases ne : i = j
    · subst j; exact safe_step (rows s u l) (trace s u l) ih a
    · have g := Safe.next a ih
      rw [← a.pc ne] at g
      exact g

end TruthMines.Results.FivePorts
