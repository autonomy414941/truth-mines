module

public import TruthMines.CycleLibrary.Rename

/-!
# Transporting arbitrary set agreement protocols through an atomic simulation
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {S T : Object} {P I R V U D : Type} {k : ℕ}

def Single {L : Kit} (M : System P L U D) :=
  ∀ input l p f, M.next p ((M.run input l).pc p) = .ask .read f →
    ∃ r : L.Key, ∀ a b, a r = b r → f a = f b

structure BoundSet {L : Kit} (M : System P L U D) (k : ℕ) : Prop where
  ordinary : M.Ordinary
  single : Single M
  wait : M.WaitFree
  valid : M.Valid
  agree : ∀ input l, ∃ s : Finset D, s.card ≤ k ∧ ∀ p d, M.Decided (M.run input l) p d → d ∈ s

/-- Process ids are the integers from zero through j−1. -/
def Permits (S : Object) (j k : ℕ) :=
  ∀ D : Type, ∃ (I R V U : Type) (M : System (Fin j) (EqualPower.kit S I R V) U D), BoundSet M k

namespace Simulation

variable (f : Simulation T S) (M : System P (EqualPower.kit T I R V) U D)

def instr : Instruction P (EqualPower.kit T I R V) U D → Instruction P (EqualPower.kit S I R V) U D
  | .done d => .done d
  | .ask .read g => .ask .read g
  | .ask (.write r v) g => .ask (.write r v) g
  | .ask (.post q v) g => .ask (.post q v) g
  | .ask (.use i o) g => .ask (.use i (f.send o)) (g ∘ f.receive)

def mem (x : EqualPower.Mem P T I R V) : EqualPower.Mem P S I R V :=
  ⟨fun i => f.state (x.cells i),x.regs,x.logs⟩

def world (x : World P (EqualPower.kit T I R V) U) : World P (EqualPower.kit S I R V) U :=
  ⟨f.mem x.mem,x.pc⟩

def up : System P (EqualPower.kit S I R V) U D :=
  ⟨f.mem M.mem,M.start,fun p z => f.instr (M.next p z)⟩

theorem step (x : World P (EqualPower.kit T I R V) U) (p : P) :
    (f.up M).step (f.world x) p = f.world (M.step x p) := by
  simp only [up,world,System.step]
  cases e : M.next p (x.pc p) with
  | done b => rfl
  | ask c g =>
    cases c with
    | read | write => rfl
    | post q v =>
      simp only [instr,Call.eval]; split <;> rfl
    | use i a =>
      simp only [instr,Call.eval,mem,EqualPower.kit,f.next]
      congr 2
      funext j
      by_cases h : j = i
      · subst j; simp only [update_self]
      · simp only [update_of_ne h]
      · exact congrArg g (f.response a _)

theorem link (u : P → D) (l : List P) :
    (f.up M).run u l = f.world (M.run u l) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l p ih =>
    have h := f.step M (M.run u l) p
    rw [←ih] at h
    simpa only [System.run,List.foldl_append,List.foldl_cons,List.foldl_nil] using h

theorem decided (u : P → D) (l : List P) (p : P) (d : D) :
    (f.up M).Decided ((f.up M).run u l) p d ↔ M.Decided (M.run u l) p d := by
  rw [link]
  simp only [System.Decided,world,up]
  cases e : M.next p ((M.run u l).pc p) with
  | done b => simp [instr]
  | ask c g => cases c <;> simp [instr]

theorem preserves (h : BoundSet M k) : BoundSet (f.up M) k := by
  refine ⟨?_,?_,(EqualPower.live_iff _).mpr ?_,?_,?_⟩
  · intro u l p q v g
    rw [link]
    simp only [up,world]
    cases e : M.next p ((M.run u l).pc p) with
    | done b => simp [instr]
    | ask c a =>
      cases c with
      | post => exact (h.ordinary _ _ _ _ _ _ e).elim
      | read | write | use => intro he; cases he
  · intro u l p g
    rw [link]
    simp only [up,world]
    cases e : M.next p ((M.run u l).pc p) with
    | done b => simp [instr]
    | ask c a =>
      cases c with
      | read =>
        intro he; cases he
        exact h.single _ _ _ _ e
      | post | write | use => intro he; cases he
  · intro u s p hp
    obtain ⟨t,d,hd⟩ := (EqualPower.live_iff M).mp h.wait u s p hp
    exact ⟨t,d,(f.decided M u _ _ _).mpr hd⟩
  · intro u l p d hd
    exact h.valid u l p d ((f.decided M u l p d).mp hd)
  · intro u l
    obtain ⟨s,hs,hm⟩ := h.agree u l
    exact ⟨s,hs,fun p d hd => hm p d ((f.decided M u l p d).mp hd)⟩

include f in
theorem permits {j : ℕ} (h : Permits T j k) : Permits S j k := by
  intro D
  obtain ⟨I,R,V,U,M,hm⟩ := h D
  exact ⟨_,_,_,_,f.up M,f.preserves M hm⟩

end Simulation

end TruthMines.CycleLibrary
