module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-! The grouped summation identity used in counting after exceptional
measurement values are fixed. The identity is over the actual finite
assignment sets and remains valid for signed or arbitrary ring weights. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Classical
open Finset

section

variable {G R : Type*} [Fintype G] [DecidableEq G] [CommRing R]
variable {A Y : G → Type*} [∀ g, Fintype (A g)] [∀ g, Fintype (Y g)]

/-- Separate a finite weighted sum into group-local sums at fixed
measurement values. Every full assignment has one measurement tuple;
there are no assumptions of positivity, injectivity, or surjectivity. -/
theorem grouped_sum
    (measurement : ∀ g, A g → Y g) (admissible : ∀ g, A g → Prop)
    (weight : ∀ g, A g → (∀ g, Y g) → R) :
    (∑ a : ∀ g, A g,
      if ∀ g, admissible g (a g) then
        ∏ g, weight g (a g) (fun h => measurement h (a h)) else 0) =
      ∑ y : ∀ g, Y g,
        ∏ g, ∑ a ∈ univ.filter (fun a => measurement g a = y g ∧ admissible g a),
          weight g a y := by
  classical
  have hProd (a : ∀ g, A g) (y : ∀ g, Y g) :
      (∏ g, if measurement g (a g) = y g ∧ admissible g (a g)
        then weight g (a g) y else 0) =
      if (fun h => measurement h (a h)) = y ∧ ∀ g, admissible g (a g)
        then ∏ g, weight g (a g) y else 0 := by
    by_cases h : (fun h => measurement h (a h)) = y ∧ ∀ g, admissible g (a g)
    · rw [ite_eq_left h]
      apply Finset.prod_congr rfl
      intro g hg
      rw [ite_eq_left ⟨congrFun h.1 g, h.2 g⟩]
    · rw [ite_eq_right h]
      have hn : ¬∀ g, measurement g (a g) = y g ∧ admissible g (a g) := by
        intro hh
        exact h ⟨funext fun g => (hh g).1, fun g => (hh g).2⟩
      push Not at hn
      obtain ⟨g, hg⟩ := hn
      apply Finset.prod_eq_zero (mem_univ g)
      exact ite_eq_right (fun hh => hg hh.1 hh.2)
  symm
  calc
    _ = ∑ y : ∀ g, Y g,
        ∏ g, ∑ a : A g, if measurement g a = y g ∧ admissible g a
          then weight g a y else 0 := by
        simp_rw [Finset.sum_filter]
    _ = ∑ y : ∀ g, Y g, ∑ a : ∀ g, A g,
        ∏ g, if measurement g (a g) = y g ∧ admissible g (a g)
          then weight g (a g) y else 0 := by
        apply Finset.sum_congr rfl
        intro y hy
        exact Fintype.prod_sum _
    _ = ∑ a : ∀ g, A g, ∑ y : ∀ g, Y g,
        if (fun h => measurement h (a h)) = y ∧ ∀ g, admissible g (a g)
          then ∏ g, weight g (a g) y else 0 := by
        simp_rw [hProd]
        exact Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_eq_single (fun h => measurement h (a h))]
        · simp
        · intro y hy hne
          simp [Ne.symm hne]
        · simp

end

section Assignment

variable {V G : Type*} [Fintype V] [Fintype G] [DecidableEq G]

/-- The actual variables in one group of a partition. -/
abbrev GroupVariables (group : V → G) (g : G) := {v : V // group v = g}

omit [Fintype V] [Fintype G] [DecidableEq G] in
/-- Restriction to disjoint groups and assembly of the full assignment
are genuine inverses. -/
def assignmentByGroup (group : V → G) :
    (V → Bool) ≃ (∀ g, GroupVariables group g → Bool) where
  toFun x g v := x v.1
  invFun a v := a (group v) ⟨v, rfl⟩
  left_inv x := rfl
  right_inv a := by
    funext g v
    rcases v with ⟨v, hv⟩
    subst g
    rfl

/-- A canonical total extension of a group assignment, used only when
the relevant expression has already been proved group-local. -/
def extendGroup (group : V → G) (g : G) (a : GroupVariables group g → Bool) :
    V → Bool := fun v => if h : group v = g then a ⟨v, h⟩ else false

omit [Fintype V] [Fintype G] in
lemma extendGroup_eq (group : V → G) (g : G) (x : V → Bool) (v : V)
    (h : group v = g) :
    extendGroup group g (assignmentByGroup group x g) v = x v := by
  simp [extendGroup, assignmentByGroup, h]

omit [Fintype G] in
/-- Group assignment enumeration size is exactly two per variable. -/
theorem card_groupAssignments (group : V → G) (g : G) :
    Fintype.card (GroupVariables group g → Bool) =
      2 ^ (univ.filter fun v : V => group v = g).card := by
  classical
  rw [Fintype.card_fun, Fintype.card_subtype]
  simp

end Assignment

end TruthMines.Core.Complexity.SubexponentialSAT
