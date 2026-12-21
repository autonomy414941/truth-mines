module

public import TruthMines.SubConsensus.Layer

/-!
# Successive layers never restore an eliminated candidate
-/

@[expose] public section

namespace TruthMines.SubConsensus

open Function
open scoped Classical
open Core.Distributed.SharedMemory

variable {P D : Type}

namespace Reduce

variable {L : Log P D} {p : P} {g : Triple P} {a b k : ℕ}

variable {A B C : P → ℕ} {u w v : P → P} {l : List (Triple P)}

theorem From.trans (h : From A B u v) (k : From B C v w) : From A C u w := by
  intro p
  obtain ⟨q,hq,hc⟩ := k p
  obtain ⟨r,hr,hb⟩ := h q
  exact ⟨r,hr.trans hq,hb.trans hc⟩

theorem Limits.keep (h : Limits v g) (k : From B C v w) : Limits w g := by
  obtain ⟨i,j,hi⟩ := h
  refine ⟨i,j,fun p he => ?_⟩
  obtain ⟨q,hq,_⟩ := k p
  rw [← hq] at he ⊢
  exact hi q he

theorem stage (h : rounds l (.race g)) : g ∈ l := by
  induction l with
  | nil => exact False.elim h
  | cons _ l ih =>
    rw [rounds] at h
    exact List.mem_cons.mpr (h.imp Stage.race.inj ih)

theorem reduce_spec (hf : Fresh L) (hl : l.Nodup)
    (h : ∀ p, L.Part p tag (rounds l) (reduce l (u p)) (A p) (B p) (w p)) :
    From A B u w ∧ ∀ g ∈ l, Limits w g := by
  induction l generalizing A u with
  | nil =>
    exact ⟨fun p => ⟨p,(h p).did.ret.1,(h p).did.le⟩,by simp⟩
  | cons g l ih =>
    obtain ⟨hg,hl⟩ := List.nodup_cons.mp hl
    have split (p : P) := Tape.Part.split
      (R := (· = .race g)) (S := rounds l) (h p) (play_cost g (u p)).uses
      (fun i => (reduce_cost l i).uses) (by rintro _ rfl hs; exact hg (stage hs))
    choose v C hp hr using split
    obtain ⟨hv,hw⟩ := ih hl hr
    refine ⟨(origin hf hp).trans hv,?_⟩
    intro f h
    rcases List.mem_cons.mp h with rfl | he
    · exact (two hp).keep hv
    · exact hw _ he

/-- All functions from three letters are used as indices. We do not
need an order on processes or a separate enumeration of injections. -/
noncomputable def all (P : Type) [Fintype P] : List (Triple P) :=
  Finset.univ.toList

def Two {E : Type} (out : P → E) := ∃ x y, ∀ p, out p = x ∨ out p = y

theorem survivors [Fintype P] [Nonempty P] (h : ∀ g ∈ all P, Limits w g) : Two w := by
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  by_cases same : ∀ q, w q = w p
  · exact ⟨w p,w p,fun q => .inl (same q)⟩
  push Not at same
  obtain ⟨q,hq⟩ := same
  refine ⟨w p,w q,fun r => ?_⟩
  let g : Triple P := fun i => if i = 0 then w p else if i = 1 then w q else w r
  obtain ⟨x,y,hg⟩ := h g (by simp [all])
  have ha := hg p ⟨0,rfl⟩
  have hb := hg q ⟨1,rfl⟩
  have hc := hg r ⟨2,rfl⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> simp_all only [ne_eq,not_true_eq_false,or_true,true_or]

end Reduce

end TruthMines.SubConsensus
