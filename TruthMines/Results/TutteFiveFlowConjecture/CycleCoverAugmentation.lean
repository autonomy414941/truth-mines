module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import TruthMines.Results.TutteFiveFlowConjecture.Defs

/-!
# Klein-Four Group Basis Automorphism Helpers

Provides linear basis automorphisms (`kleinBasisMap`) and coordinate summation lemmas on
`ZMod 2 × ZMod 2` used in `SingleDefectFiveFlow.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

/-! ### Reusable Klein-Four Group Basis Helpers -/

lemma prod_fst_sum_zmod2 {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ZMod 2 × ZMod 2) :
    (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [ha, ih]

lemma prod_snd_sum_zmod2 {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ZMod 2 × ZMod 2) :
    (∑ x ∈ s, f x).2 = ∑ x ∈ s, (f x).2 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [ha, ih]

lemma klein_exists_second_nonzero :
    ∀ c : ZMod 2 × ZMod 2, c ≠ 0 → ∃ c₂ : ZMod 2 × ZMod 2, c₂ ≠ 0 ∧ c₂ ≠ c := by decide

/-- Linear automorphism of `ZMod 2 × ZMod 2` mapping two distinct nonzero elements `c₁, c₂` to
`(1, 0)` and `(0, 1)`, and `c₁ + c₂` to `(1, 1)`. -/
def kleinBasisMap (c₁ c₂ x : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if x = 0 then (0, 0)
  else if x = c₁ then (1, 0)
  else if x = c₂ then (0, 1)
  else (1, 1)

lemma kleinBasisMap_zero :
    ∀ c₁ c₂ : ZMod 2 × ZMod 2, kleinBasisMap c₁ c₂ 0 = 0 := by decide

lemma kleinBasisMap_add :
    ∀ c₁ c₂ : ZMod 2 × ZMod 2, c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
      ∀ x y : ZMod 2 × ZMod 2,
        kleinBasisMap c₁ c₂ (x + y) = kleinBasisMap c₁ c₂ x + kleinBasisMap c₁ c₂ y := by decide

lemma kleinBasisMap_eq_zero_iff :
    ∀ c₁ c₂ : ZMod 2 × ZMod 2, c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
      ∀ x : ZMod 2 × ZMod 2, kleinBasisMap c₁ c₂ x = 0 ↔ x = 0 := by decide

lemma map_sum_klein {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ZMod 2 × ZMod 2)
    (m : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2)
    (h0 : m 0 = 0) (hadd : ∀ x y, m (x + y) = m x + m y) :
    m (∑ a ∈ s, f a) = ∑ a ∈ s, m (f a) := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a s ha ih => simp only [Finset.sum_insert ha, hadd, ih]

end TruthMines.Results.TutteFiveFlowConjecture
