module

public import TruthMines.AgreementExtraction.First
public import TruthMines.AgreementExtraction.Progress

/-!
# Well-formed access through distinct ports
-/

@[expose] public noncomputable section

namespace TruthMines.AgreementExtraction

open scoped Classical
open Finset Function

open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.LinearizableObjects

variable {P V I D S : Type} {f : Table P V} {t : Test P V I} {w y : W f I D}
    {u : I → D} {l : List I} {p q : I} {op : P × V}

abbrev Uses (M : System I (kit f I D) S D) (u : I → D) (l : List I) (p : I)
    (a : P × V) : Prop :=
  Core.Distributed.LinearizableObjects.UsesPort f M u l p a

/-- Different actors never use the same port, even in different executions. -/
abbrev DisjointPorts (M : System I (kit f I D) S D) : Prop :=
  Core.Distributed.LinearizableObjects.DisjointPorts f M

def AtMostOnce (M : System I (kit f I D) S D) : Prop :=
  ∀ u l p a, Uses M u l p a → ∀ r b, ¬Uses M u (l ++ p :: r) p b

variable [Fintype I]

theorem uses_ready (h : Uses (algorithm f t D) u l p op) :
    p ∈ t.active ∧ op = t.call p ∧ ∃ d, ((algorithm f t D).run u l).pc p = .ready d := by
  obtain ⟨g,hg⟩ := h
  have hw := inputs f t u l p
  cases e : ((algorithm f t D).run u l).pc p with
  | ready d =>
    rw [e] at hg hw
    cases hg
    exact ⟨hw.2.2.2,rfl,d,rfl⟩
  | seek _ xs => rw [e] at hg; cases xs <;> cases hg
  | _ => rw [e] at hg; cases hg

theorem ports (f : Table P V) (t : Test P V I) (D : Type) :
    DisjointPorts (algorithm f t D) := by
  intro u v l r p q a b ha hb e
  obtain ⟨hp,rfl,_⟩ := uses_ready ha
  obtain ⟨hq,rfl,_⟩ := uses_ready hb
  exact t.apart hp hq e

theorem late (h : ¬(w.pc q).early) (a : Move t w p y) : ¬(y.pc q).early := by
  by_cases ne : q = p
  · subst q
    cases a with
    | get e | post e => rw [e] at h; exact (h trivial).elim
    | stop _ => exact h
    | _ => simp [advance,write,Local.early]
  · rwa [a.pc ne]

theorem once (f : Table P V) (t : Test P V I) (D : Type) :
    AtMostOnce (algorithm f t D) := by
  intro u l p a hu r b hb
  obtain ⟨_,_,d,hd⟩ := uses_ready hu
  obtain ⟨_,_,d',hd'⟩ := uses_ready hb
  let M := algorithm f t D
  have keep (w : W f I D) (h : ¬(w.pc p).early) (s : List I) :
      ¬((s.foldl M.step w).pc p).early := by
    induction s generalizing w with
    | nil => exact h
    | cons i s ih => exact ih _ (late h (moves t _ _))
  have hl : ¬((M.step (M.run u l) p).pc p).early := by
    unfold M
    rw [query f t hd]
    simp only [issue,update_self]
    split <;> simp [Local.early]
  rw [System.run,List.foldl_append,List.foldl_cons] at hd'
  have := keep _ hl r
  change (r.foldl M.step (M.step (M.run u l) p)).pc p = .ready d' at hd'
  rw [hd'] at this
  exact this trivial

end TruthMines.AgreementExtraction
