module

public import TruthMines.PairedTrees.Components

/-! Finite tests for *all* weightings, with one test per root pair
and one per unoriented port pair. A profile counts how many vertices of
each pair of types occur in a complete finite simultaneous tree. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.PairedTrees

open scoped ComplexOrder

abbrev Profile (A B : Type) := A → B → ℕ

variable {A B : Type}

def atom (x : A) (y : B) : Profile A B :=
  fun i j => if i = x ∧ j = y then 1 else 0

variable [Fintype A] [Fintype B]

/-- Sum of products of coefficients, with multiplicities. -/
def test (α : A → ℂ) (β : B → ℂ) : Profile A B →+ ℂ where
  toFun N := ∑ x, ∑ y, (N x y : ℂ) * (α x * β y)
  map_zero' := by simp
  map_add' N M := by simp [add_mul, Finset.sum_add_distrib]

@[simp] theorem test_atom (α : A → ℂ) (β : B → ℂ) (x : A) (y : B) :
    test α β (atom x y) = α x * β y := by
  simp [test, atom, ite_and, ite_mul]

variable {T : Type} {P S : T → Type} [Fintype T]
    [∀ t, Fintype (P t)] [∀ t, Fintype (S t)]
    (a : Model A P) (b : Model B S)

/-- Index the tests by root pairs and port pairs. -/
abbrev Tests {T : Type} (A B : Type) (P S : T → Type) :=
  A × B ⊕ (Σ t, P t × S t)

def suite (C : Blocks P S (Profile A B)) : Tests A B P S → Profile A B
  | .inl (x, y) => atom x y + ∑ s, along a b x y s C
  | .inr ⟨t, i, j⟩ => C (true, t) i j + C (false, t) i j

theorem suite_allowed (C : Blocks P S (Profile A B))
    (hc : ∀ s i j, Branch a b atom s i j (C s i j)) (k : Tests A B P S) :
    ComponentSum a b atom (suite a b C k) := by
  rcases k with (⟨x, y⟩ | ⟨t, i, j⟩)
  · exact ⟨x, y, C, fun u k l _ _ => hc u k l, rfl⟩
  · exact (hc (true, t) i j).glue C hc

def evaluated (α : A → ℂ) (β : B → ℂ) (C : Blocks P S (Profile A B)) :
    Blocks P S ℂ := fun s => Matrix.of fun i j => test α β (C s i j)

omit [Fintype T] in
theorem test_along (α : A → ℂ) (β : B → ℂ) (C : Blocks P S (Profile A B))
    (x : A) (y : B) (s : Letter T) :
    test α β (along a b x y s C) = along a b x y s (evaluated α β C) := by
  simp [along, evaluated, map_sum, apply_ite (test α β)]

/-- No cancellation rule is assumed. Balancing all tests forces a
flow whose divergence is the product of the two vertex weightings. -/
theorem flow_of_balance (C : Blocks P S (Profile A B))
    (α : A → ℂ) (β : B → ℂ) (h : ∀ k, test α β (suite a b C k) = 0) :
    (∀ t, evaluated α β C (true, t) = -evaluated α β C (false, t)) ∧
      ∀ x y, α x * β y = -∑ s, along a b x y s (evaluated α β C) := by
  constructor
  · intro t
    ext i j
    apply eq_neg_of_add_eq_zero_left
    simpa only [suite, map_add, evaluated, Matrix.of_apply, Matrix.neg_apply] using h (.inr ⟨t, i, j⟩)
  · intro x y
    apply eq_neg_of_add_eq_zero_left
    simpa only [suite, map_add, test_atom, map_sum, test_along] using h (.inl (x, y))

end TruthMines.PairedTrees
