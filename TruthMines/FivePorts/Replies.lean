module

public import TruthMines.FivePorts.Play

/-!
# Restricting an arbitrary deterministic specification to five proposals
-/

@[expose] public noncomputable section

namespace TruthMines.FivePorts

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects

def values (r : Rule) : Word → Finset Name
  | [] => ∅
  | x :: p => insert (r (x :: p)) (values r p)

structure Bounded (r : Rule) : Prop where
  valid : ∀ x p, r (x::p) ∈ x::p
  limit : ∀ p, (values r p).card ≤ 3

variable {P V : Type} (f : Table P V) (a : Name ↪ P) (b : Name ↪ V)

def call (x : Name) := (a x,b x)

def rule : Rule
  | [] => 0
  | x::p => invFun b (f (p.map (call a b)) (call a b x))

theorem image_eq (p : Word) :
    values (rule f a b) p = (answers f (p.map (call a b))).image (invFun b) := by
  induction p with
  | nil => simp [answers,values]
  | cons x p ih => simp [values,answers,ih,rule]

theorem bounded (hf : DLSA f 3) : Bounded (rule f a b) := by
  constructor
  · intro x p
    have e := leftInverse_invFun b.injective
    rcases hf.valid (p.map (call a b)) (call a b x) with h|⟨y,hy,h⟩
    · exact List.mem_cons.mpr (.inl (by rw [rule,h]; exact e _))
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      have u : rule f a b (x :: p) = z := by rw [rule,h]; exact e _
      exact List.mem_cons.mpr (.inr (u.symm ▸ hz))
  · intro p
    rw [image_eq]
    exact card_image_le.trans (hf.bound _)

def inside (x : Name) : Word → Prop
  | [] => False
  | a::p => x = a ∨ inside x p

theorem Bounded.inside {r : Rule} (h : Bounded r) (x : Name) (p : Word) :
    FivePorts.inside (r (x::p)) (x::p) := by
  suffices ∀ y w, y ∈ w → FivePorts.inside y w from this _ _ (h.valid x p)
  intro y w
  induction w with
  | nil => simp
  | cons a w ih => exact fun m => (List.mem_cons.mp m).imp_right ih

def repeat4 (a b c d : Name) : Prop :=
  a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d

theorem more {s : Finset Name} {a b c d : Name} (hs : s.card ≤ 3)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) : repeat4 a b c d := by
  by_contra h
  simp [repeat4] at h
  have ht : ({a,b,c,d} : Finset Name) ⊆ s := by
    intro x h
    simp at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  have ht' := (card_le_card ht).trans hs
  simp [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2] at ht'

theorem Bounded.four {r : Rule} (h : Bounded r) (a b c d : Name) :
    repeat4 (r [a]) (r [b,a]) (r [c,b,a]) (r [d,c,b,a]) :=
  more (h.limit [d,c,b,a]) (by simp [values]) (by simp [values])
    (by simp [values]) (by simp [values])

def repeat5 (a b c d e : Name) : Prop :=
  repeat4 a b c e ∧ repeat4 a b d e ∧ repeat4 a c d e ∧ repeat4 b c d e

theorem Bounded.five {r : Rule} (h : Bounded r) (a b c d e : Name) :
    repeat5 (r [a]) (r [b,a]) (r [c,b,a]) (r [d,c,b,a]) (r [e,d,c,b,a]) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply more (h.limit [e,d,c,b,a]) <;> simp [values]

end TruthMines.FivePorts
