module

public import TruthMines.Core.Automata.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite automaton pushforward

For a word, sum weights along the fibers of its evaluation map.
A single semiring-parametric linear map gives both the real mass
transport and the rational Krylov variation operator. The same
functoriality, positivity, pullback-sum identity and conservation
lemmas apply to both.
-/

@[expose] public section

namespace TruthMines.Core.Automata

open scoped BigOperators
open Finset

namespace Automaton

variable {Q α R : Type*} [Fintype Q] [DecidableEq Q] [Semiring R]

/-- The explicit fiber-sum evaluation is the native pushforward on finite functions. -/
lemma pushFun_eq_native (A : Automaton Q α) (w : List α) :
    (fun z : Q → R => fun dst : Q => ∑ src ∈ Finset.univ.filter (fun p => A.eval p w = dst), z src) =
      ⇑(FunOnFinite.linearMap R R (fun x => A.eval x w)) := by
  funext z dst
  exact (FunOnFinite.linearMap_apply_apply R R (fun x => A.eval x w) z dst).symm

/-- Linear pushforward along word evaluation, with explicit computable fiber sums.
The linearity proofs come from Mathlib's finite-function pushforward. -/
def pushMap (A : Automaton Q α) (w : List α) : (Q → R) →ₗ[R] (Q → R) where
  toFun z dst := ∑ src ∈ Finset.univ.filter (fun p => A.eval p w = dst), z src
  map_add' x y := by
    let f : (Q → R) → Q → R := fun z dst =>
      ∑ src ∈ Finset.univ.filter (fun p => A.eval p w = dst), z src
    have hf : f = ⇑(FunOnFinite.linearMap R R (fun x => A.eval x w)) :=
      pushFun_eq_native A w
    change f (x + y) = f x + f y
    rw [hf]
    exact (FunOnFinite.linearMap R R (fun x => A.eval x w)).map_add x y
  map_smul' m x := by
    let f : (Q → R) → Q → R := fun z dst =>
      ∑ src ∈ Finset.univ.filter (fun p => A.eval p w = dst), z src
    have hf : f = ⇑(FunOnFinite.linearMap R R (fun x => A.eval x w)) :=
      pushFun_eq_native A w
    change f (m • x) = m • f x
    rw [hf]
    exact (FunOnFinite.linearMap R R (fun x => A.eval x w)).map_smul m x

/-- Agreement with Mathlib's native linear map on finite functions. -/
lemma pushMap_eq_native (A : Automaton Q α) (w : List α) :
    A.pushMap (R := R) w = FunOnFinite.linearMap R R (fun x => A.eval x w) :=
  DFunLike.ext' (pushFun_eq_native (R := R) A w)

/-- Equivalent indicator-sum expression for the pushforward at one state. -/
lemma pushMap_apply_eq_sum_ite (A : Automaton Q α) (w : List α) (p : Q → R) (j : Q) :
    A.pushMap w p j = ∑ x, if A.eval x w = j then p x else 0 := by
  change (∑ x ∈ Finset.univ.filter (fun x => A.eval x w = j), p x) = _
  rw [Finset.sum_filter]

@[simp]
lemma pushMap_nil (A : Automaton Q α) (z : Q → R) :
    A.pushMap [] z = z := by
  rw [pushMap_eq_native]
  change FunOnFinite.linearMap R R (id : Q → Q) z = z
  rw [FunOnFinite.linearMap_id, LinearMap.id_apply]

lemma pushMap_append (A : Automaton Q α) (firstWord secondWord : List α) (z : Q → R) :
    A.pushMap (firstWord ++ secondWord) z = A.pushMap secondWord (A.pushMap firstWord z) := by
  simp only [pushMap_eq_native]
  have he : (fun x => A.eval x (firstWord ++ secondWord)) =
      (fun x => A.eval x secondWord).comp (fun x => A.eval x firstWord) :=
    funext fun x => A.eval_append x firstWord secondWord
  rw [he, FunOnFinite.linearMap_comp, LinearMap.comp_apply]

lemma pushMap_nonneg [Preorder R] [AddLeftMono R] (A : Automaton Q α) {p : Q → R} (hp : ∀ x, 0 ≤ p x)
    (w : List α) (y : Q) :
    0 ≤ A.pushMap w p y :=
  Finset.sum_nonneg fun x _ => hp x

/-- A nonnegative weight remains a lower bound on the weight at its destination. -/
lemma le_pushMap [Preorder R] [AddLeftMono R] (A : Automaton Q α)
    {p : Q → R} (hp : ∀ x, 0 ≤ p x) (w : List α) (x : Q) :
    p x ≤ A.pushMap w p (A.eval x w) :=
  Finset.single_le_sum (fun y _ => hp y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)

/-- Pushforward-preimage duality: summing `A.pushMap w p` over `F` equals summing `p` over
`A.preimage F w`. -/
lemma sum_pushMap_eq_sum_preimage (A : Automaton Q α) (p : Q → R) (w : List α) (F : Finset Q) :
    ∑ y ∈ F, A.pushMap w p y = ∑ x ∈ A.preimage F w, p x := by
  exact Finset.sum_fiberwise_eq_sum_filter Finset.univ F (fun x => A.eval x w) p

/-- Total mass conservation under `A.pushMap w`. -/
lemma sum_univ_pushMap (A : Automaton Q α) (w : List α) (p : Q → R) :
    ∑ y : Q, A.pushMap w p y = ∑ x : Q, p x :=
  Finset.sum_fiberwise Finset.univ (fun x => A.eval x w) p

end Automaton

end TruthMines.Core.Automata
