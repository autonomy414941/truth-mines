module

public import TruthMines.Results.EqualPower.Projection

/-!
# Running pulse protocols on product instances
-/

@[expose] public section

namespace TruthMines.Results.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

variable {T : Object} {P I K V : Type} {i : I}


namespace Promote

variable {S D : Type}

def send : Instruction P (bank I K V) S D → Instruction P (joint I K V) S D
  | .done d => .done d
  | .ask .read f => .ask .read f
  | .ask (.write k v) f => .ask (.write k v) f
  | .ask (.post q v) f => .ask (.post q v) f
  | .ask (.use j a) f => .ask (.use j (.base a)) f

def mem (m : Memory P (bank I K V)) : Memory P (joint I K V) :=
  ⟨fun j => (m.cells j,.fresh),m.regs,m.logs⟩

def world (x : World P (bank I K V) S) : World P (joint I K V) S := ⟨mem x.mem,x.pc⟩

variable (M : System P (bank I K V) S D)

def up : System P (joint I K V) S D :=
  ⟨mem M.mem,M.start,fun p a => send (M.next p a)⟩

theorem next (x : World P (bank I K V) S) (p : P) :
    (up M).step (world x) p = world (M.step x p) := by
  simp only [up,world,System.step]
  cases e : M.next p (x.pc p) with
  | done b => rfl
  | ask c f =>
    cases c with
    | read | write => rfl
    | post q v =>
      simp only [send,Call.eval]
      split <;> rfl
    | use i a =>
      simp only [send,Call.eval,mem,joint,kit,product,step,bank,device]
      congr 2
      funext j
      by_cases h : j = i
      · subst j; simp only [update_self]
      · simp only [update_of_ne h]

theorem link (u : P → D) (l : List P) :
    (up M).run u l = world (M.run u l) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l p ih =>
    have h := next M (M.run u l) p
    rw [← ih] at h
    simpa only [System.run,List.foldl_append,List.foldl_cons,List.foldl_nil] using h

theorem decide_iff (u : P → D) (l : List P) (p : P) (d : D) :
    (up M).Decided ((up M).run u l) p d ↔ M.Decided (M.run u l) p d := by
  rw [link]
  simp only [System.Decided,world,up]
  cases e : M.next p ((M.run u l).pc p) with
  | done b => simp [send]
  | ask c f => cases c <;> simp [send]

theorem solves (h : M.SolvesTwo) : (up M).SolvesTwo := by
  refine ⟨(live_iff _).mpr ?_,?_,?_,?_⟩
  · intro u s p hp
    obtain ⟨t,d,hd⟩ := (live_iff M).mp h.live u s p hp
    exact ⟨t,d,(decide_iff M u _ _ _).mpr hd⟩
  · intro u l p q v f
    rw [link]
    simp only [up,world]
    cases e : M.next p ((M.run u l).pc p) with
    | done b => simp [send]
    | ask c g =>
      cases c with
      | post => exact (h.ordinary _ _ _ _ _ _ e).elim
      | read | write | use => intro he; cases he
  · intro u l p d hd
    exact h.valid u l p d ((decide_iff M u l p d).mp hd)
  · intro u l
    obtain ⟨a,b,ho⟩ := h.agree u l
    exact ⟨a,b,fun p d hd => ho p d ((decide_iff M u l p d).mp hd)⟩

end Promote

end TruthMines.Results.EqualPower
