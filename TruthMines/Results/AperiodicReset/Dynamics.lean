module

public import TruthMines.Results.AperiodicReset.Region
public import TruthMines.Results.AperiodicReset.Statement

/-!
# Aperiodicity and images on which a word is injective

Every orbit of an individual word eventually stabilizes. In particular
a word permuting a subset fixes that subset pointwise.
-/

@[expose] public section


open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AperiodicReset

variable {Q α : Type*} {A : Automaton Q α}

/-- On a finite state set, every orbit of every word ends at a fixed point. -/
def Aperiodic (A : Automaton Q α) : Prop :=
  ∀ (w : List α) (x : Q), ∃ i : ℕ, (act A w)^[i+1] x = (act A w)^[i] x

private lemma cancel {f : Q → Q} {x : Q} {i : ℕ}
    (hi : f^[i+1] x = f^[i] x) {k : ℕ} (hk : 0 < k) (hx : f^[k] x = x) : f x = x := by
  induction i generalizing x with
  | zero => exact hi
  | succ i ih =>
    have h : f (f x) = f x := ih (x := f x) (by
      rwa [← Function.iterate_succ_apply,← Function.iterate_succ_apply f i]) (by
        rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',hx])
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Function.iterate_succ_apply,Function.iterate_fixed h] at hx
    exact hx

lemma Aperiodic.letters (ha : Aperiodic A) : AcyclicLetters A := by
  intro a x k hk he
  obtain ⟨i,hi⟩ := ha [a] x
  apply cancel hi hk
  have hh (n : ℕ) (y : Q) : (act A [a])^[n] y = A.eval y (List.replicate n a) := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply,ih,List.replicate_succ]
      rfl
  rwa [hh]

lemma Aperiodic.fixed [DecidableEq Q] (ha : Aperiodic A) {S : Finset Q} {w : List α}
    (hsub : A.image S w ⊆ S) (hc : #S ≤ #(A.image S w)) (x : Q) (hx : x ∈ S) :
    A.eval x w = x := by
  have inj : Set.InjOn (act A w) ↑S := card_image_iff.mp
    (le_antisymm (A.card_image_le S w) hc)
  let f := act A w
  have hs : ∀ i : ℕ, f^[i] x ∈ S := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hsub (A.mem_image.mpr ⟨_,ih,rfl⟩)
  obtain ⟨i,hi⟩ := ha w x
  change f^[i+1] x = f^[i] x at hi
  induction i with
  | zero => exact hi
  | succ i ih =>
    rw [Function.iterate_succ_apply' f (i+1),Function.iterate_succ_apply' f i x] at hi
    apply ih
    exact inj (hs (i+1)) (hs i) (by rw [Function.iterate_succ_apply' f i x]; exact hi)

lemma Aperiodic.project {B : Type*} {D : Automaton B α}
    (ha : Aperiodic A) (p : Q → B) (hp : Function.Surjective p)
    (he : ∀ x w, p (A.eval x w) = D.eval (p x) w) : Aperiodic D := by
  intro w y
  obtain ⟨x,rfl⟩ := hp y
  have hh : Function.Semiconj p (act A w) (act D w) := fun z => he z w
  obtain ⟨i,hi⟩ := ha w x
  exact ⟨i, by rw [← hh.iterate_right (i+1) x,← hh.iterate_right i x,hi]⟩

end TruthMines.Results.AperiodicReset
