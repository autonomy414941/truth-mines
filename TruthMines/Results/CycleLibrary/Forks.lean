module

public import TruthMines.Results.CycleLibrary.Races

/-!
# A split forces simultaneous opening marks
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {P I R V D E : Type} {S : Set ℕ} {x y : Run P S I R V D} {i j : I}
  {p q : P} {k m : ℕ} {A W : Finset P} {z z' : Page}
variable {t : P → E}

structure Fork (A W : Finset P) (x : Run P S I R V D) (t : P → E) : Prop where
  observers : Audience A W
  active : ∀ p ∈ A, ∃ c f, x.pc p = .ask c f
  posts : ∀ p ∈ A, ∀ q v f, x.pc p = .ask (.post q v) f → q ∈ A
  diff : ∃ p ∈ A, ∃ q ∈ A, t p ≠ t q
  apart : ∀ p ∈ A, ∀ q ∈ A, t p ≠ t q → Dist A W (x.move p) (x.move q)

structure Opening (A : Finset P) (x : Run P S I R V D) (i : I) (a : P → Name) where
  fresh : get x i = .fresh
  next : P → Output → Words P S I R V D
  ready : ∀ p ∈ A, x.pc p = .ask (.use i (.job (.mark (a p)))) (next p)

namespace Fork
variable (h : Fork A W x t)
include h

theorem opponent (_hp : p ∈ A) : ∃ q ∈ A, t p ≠ t q := by
  obtain ⟨a,ha,b,hb,ne⟩ := h.diff
  by_cases e : t p = t a
  · exact ⟨b,hb,e.symm ▸ ne⟩
  · exact ⟨a,ha,e⟩

theorem address (hx : x.Bound k) :
    ∃ i : I, ∀ p ∈ A, ∃ o f, x.pc p = .ask (.use i o) f := by
  have act (p : P) : ∃ c f, p ∈ A → x.pc p = .ask c f := by
    by_cases hp : p ∈ A
    · obtain ⟨c,f,e⟩ := h.active p hp; exact ⟨c,f,fun _ => e⟩
    · exact ⟨.read,fun _ => x.pc p,fun w => (hp w).elim⟩
  choose c f hf using act
  have cmp (i : P) (hi : i ∈ A) (j : P) (hj : j ∈ A) (ne : t i ≠ t j) :=
    contention h.observers hx (hf i hi) (hf j hj) hi hj (ne_of_apply_ne t ne)
      (h.apart i hi j hj ne)
  obtain ⟨a,ha,b,hb,ne⟩ := h.diff
  have eq (j : P) (hj : j ∈ A) :
      (c j).genuine j ∧ (c j).target = (c a).target ∧ (c j).target ≠ none := by
    by_cases e : t j = t a
    · have h₁ := cmp j hj b hb (e.symm ▸ ne)
      have h₂ := cmp b hb a ha ne.symm
      exact ⟨h₁.1,h₁.2.2.1.trans h₂.2.2.1,h₁.2.2.2⟩
    · exact ⟨(cmp j hj a ha e).1,(cmp j hj a ha e).2.2⟩
  cases e : (c a).target with
  | none => exact ((eq a ha).2.2 e).elim
  | some addr =>
    cases addr with
    | inl j =>
      have hj : j ∈ A := by
        have hfa := hf a ha
        generalize f a = z at hfa
        generalize c a = w at e z hfa
        cases w <;> simp [Call.target] at e
        subst j; exact h.posts a ha _ _ _ hfa
      have u := (eq j hj).1
      have v := (eq j hj).2.1.trans e
      generalize c j = w at u v
      cases w <;> simp [Call.target,Call.genuine] at u v
      exact (u v.symm).elim
    | inr i =>
      refine ⟨i,fun j hj => ?_⟩
      have hh := hf j hj
      have he := (eq j hj).2.1.trans e
      generalize f j = z at hh
      generalize c j = w at he z hh
      cases w <;> simp [Call.target] at he
      subst i; exact ⟨_,_,hh⟩

theorem opens [Fintype P] (hx : x.Bound k) :
    ∃ (i : I) (a : P → Name), Nonempty (Opening A x i a) := by
  obtain ⟨i,hi⟩ := h.address hx
  have obs (p : P) (hp : p ∈ A) :
      get x i = .fresh ∧ ∃ a f, x.pc p = .ask (.use i (.job (.mark a))) f := by
    obtain ⟨q,hq,ne⟩ := h.opponent hp
    obtain ⟨o,f,hf⟩ := hi p hp
    obtain ⟨v,g,hg⟩ := hi q hq
    obtain ⟨hs,a,rfl⟩ := only_marks h.observers hx hf hg hp hq (ne_of_apply_ne t ne)
      (h.apart p hp q hq ne)
    exact ⟨hs,a,_,hf⟩
  have act (p : P) : ∃ a f, p ∈ A → x.pc p = .ask (.use i (.job (.mark a))) f := by
    by_cases hp : p ∈ A
    · obtain ⟨a,f,e⟩ := (obs p hp).2; exact ⟨a,f,fun _ => e⟩
    · exact ⟨markName 0,fun _ => x.pc p,fun w => (hp w).elim⟩
  choose a f hf using act
  obtain ⟨p,hp,_⟩ := h.diff
  exact ⟨i,a,⟨⟨(obs p hp).1,f,hf⟩⟩⟩

end Fork

end TruthMines.Results.CycleLibrary
