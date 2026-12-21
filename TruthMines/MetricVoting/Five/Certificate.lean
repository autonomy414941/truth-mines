module

public import TruthMines.MetricVoting.Five.Rays

/-!
# The external proof obligation for five candidates

A certificate tree covers one full cone of ballot frequencies. Each leaf
carries five integer lottery vectors. Internal nodes need only an edge
and its exact midpoint. See the accompanying certificate family for the
enumeration, encoding and independent checker.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Finset

abbrev Generators := Slot → Slot → ℕ
abbrev Tickets := Slot → C → ℕ

noncomputable def value (P : Slot → C → ℕ) (x : C → ℝ) (w : Slot → ℝ) (q : C → ℝ) : ℝ :=
  ∑ c, q c * ∑ t, w t * entry 0.5316 (P t) x c

noncomputable def cross (P : Slot → C → ℕ) (x : C → ℝ) (R : Generators) (Q : Tickets)
    (i j : Slot) : ℝ :=
  value P x (fun t => R i t) (fun c => Q j c)

def PairBound (u : Slot → Slot → ℝ) : Prop :=
  (∀ i, u i i ≤ 0) ∧ ∀ i j, i ≠ j →
    u i j + u j i ≤ 0 ∨ 4 * (u i j + u j i)^2 ≤ u i i * u j j

inductive Covered (P : Slot → C → ℕ) (a : C) : Generators → Prop
  | leaf (R : Generators) (Q : Tickets)
      (positive : ∀ i, ∃ c, 0 < Q i c)
      (rows : ∀ x, Required P a x → PairBound (cross P x R Q)) : Covered P a R
  | split (R : Generators) (i j : Slot) (m : Slot → ℕ)
      (distinct : i ≠ j) (midpoint : ∀ t, 2 * m t = R i t + R j t)
      (left : Covered P a (Function.update R i m))
      (right : Covered P a (Function.update R j m)) : Covered P a R

def root (i t : Slot) : ℕ := if i = t then 2^19 else 0

def Certificate : Prop :=
  ∀ P : Slot → C → ℕ, Valid P → Function.Injective P →
    (∀ i j, i ≠ j → ∃ t, P t i < P t j) → ∀ a : C, Covered P a root

end TruthMines.MetricVoting.Five
