module

public import TruthMines.FivePorts.Omitted
public import TruthMines.FivePorts.Progress

/-!
# Three processes and at most two decisions
-/

@[expose] public noncomputable section

namespace TruthMines.FivePorts

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects Core.Distributed.SharedMemory
open Core.Distributed.WaitFreeSystems

variable {P V D : Type} {s : Setup P V} {w y : W s D} {i j : Actor}


variable {u : Actor → D} {l : List Actor}

abbrev Uses (s : Setup P V) (u : Actor → D) (l : List Actor) (i : Actor)
    (a : P × V) : Prop :=
  UsesPort s.table (s.protocol D) u l i a

abbrev DisjointPorts (s : Setup P V) (D : Type) : Prop :=
  Core.Distributed.LinearizableObjects.DisjointPorts s.table (s.protocol D)

theorem uses_script {a : P × V} (h : Uses s u l i a) :
    ∃ x ∈ s.plan.script i, a = s.op x := by
  obtain ⟨g,hg⟩ := h
  have q := (rows s u l i).split
  generalize ((s.protocol D).run u l).pc i = t at hg q
  simp only [Setup.protocol] at hg
  cases e : t.phase <;> rw [e] at hg
  case work =>
    cases f : t.todo <;> rw [f] at hg q
    · simp only at hg; split at hg <;> cases hg
    · cases hg
      exact ⟨_,by rw [← q]; exact List.mem_append.mpr (.inr (List.mem_cons_self ..)),rfl⟩
  case seek js => cases js <;> cases hg
  all_goals cases hg

theorem ports (s : Setup P V) (D : Type) : DisjointPorts s D := by
  intro u v l r p q a b ha hb e
  obtain ⟨x,hx,rfl⟩ := uses_script ha
  obtain ⟨z,hz,rfl⟩ := uses_script hb
  have g : x = z := s.ports.injective e
  subst z
  exact s.plan.apart p q _ hx hz

theorem sources (b : Blocks s.response s.plan) (u : Actor → D) (l : List Actor) :
    ∃ p, ∀ i d, (s.protocol D).Decided ((s.protocol D).run u l) i d →
      ∃ j ∈ l, j ≠ p ∧ d = u j := by
  have r := rows s u l
  obtain ⟨p,hp,e⟩ := omitted b r (trace s u l) (barrier s u l)
  refine ⟨p,?_⟩
  intro i d h
  have g := safe s u l i
  dsimp only at g
  rcases done.mp h with ⟨own,hd⟩|⟨j,hj⟩|⟨bad,_⟩
  · have post : Posted ((s.protocol D).run u l) i := by simp [Posted,own.1]
    exact ⟨i,(r i).active post,fun he => hp (he ▸ own),hd.trans (r i).input⟩
  · have f := e i
    rw [hj] at f g
    exact ⟨j,(r j).active g.1,f,g.2⟩
  · simp [bad,Safe] at g

/-- A wait-free solution with disjoint ports and single-location register reads. -/
structure Solves (s : Setup P V) (D : Type) : Prop where
  registers : ∀ i, (s.protocol D).mem.regs i = none
  ordinary : (s.protocol D).Ordinary
  narrow : Narrow (s := s) (s.protocol D)
  disjoint : DisjointPorts s D
  progress : (s.protocol D).WaitFree
  valid : ∀ u l p d, (s.protocol D).Decided ((s.protocol D).run u l) p d →
    ∃ q ∈ l, d = u q
  agree : (s.protocol D).Two

theorem solves (b : Blocks s.response s.plan) (D : Type) : Solves s D where
  registers _ := rfl
  ordinary := ordinary s D
  narrow := width s D
  disjoint := ports s D
  progress := progress s D
  valid u l i d h := by
    obtain ⟨_,f⟩ := sources b u l
    obtain ⟨j,hj,_,e⟩ := f i d h
    exact ⟨j,hj,e⟩
  agree u l := by
    obtain ⟨p,f⟩ := sources b u l
    have g : ∃ a b, ∀ j, j ≠ p → j = a ∨ j = b := by
      cases p
      · exact ⟨.one,.two,by intro j; cases j <;> simp⟩
      · exact ⟨.main,.two,by intro j; cases j <;> simp⟩
      · exact ⟨.main,.one,by intro j; cases j <;> simp⟩
    obtain ⟨a,c,g⟩ := g
    refine ⟨u a,u c,?_⟩
    intro i d h
    obtain ⟨j,_,ne,rfl⟩ := f i d h
    exact (g j ne).imp (congrArg u) (congrArg u)

end TruthMines.FivePorts
