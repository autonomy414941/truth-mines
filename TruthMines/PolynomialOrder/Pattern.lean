module

public import TruthMines.PolynomialOrder.Disk
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Polynomial
open scoped Classical
namespace TruthMines.PolynomialOrder

/-!
## A countable test order

Use the finite and cofinite subsets of two rows of atoms, together
with the two rows themselves. In a pointwise representation, separating
each singleton from its complement produces a point where membership
of the atom can be read with a fixed positive gap.
-/

abbrev Atom := ℕ × Bool

def family : Set (Set Atom) :=
  (Set.range fun s : Finset Atom => (s : Set Atom)) ∪
  (Set.range fun s : Finset Atom => (s : Set Atom)ᶜ) ∪
  (Set.range fun b : Bool => {i : Atom | i.2 = b})

abbrev Test := ↥family

instance : Countable Test := by
  apply Set.Countable.to_subtype
  exact ((Set.countable_range _).union (Set.countable_range _)).union (Set.countable_range _)

def small (s : Finset Atom) : Test := ⟨s, .inl (.inl ⟨s,rfl⟩)⟩
def large (s : Finset Atom) : Test := ⟨(s : Set Atom)ᶜ, .inl (.inr ⟨s,rfl⟩)⟩
def row (b : Bool) : Test := ⟨{i : Atom | i.2 = b}, .inr ⟨b,rfl⟩⟩

theorem le_top (a : Test) : a ≤ large ∅ := by
  change (a.val : Set Atom) ⊆ (↑(∅ : Finset Atom) : Set Atom)ᶜ
  simp

theorem atom_le {i : Atom} {a : Test} (h : i ∈ a.val) : small {i} ≤ a := by
  change (↑({i} : Finset Atom) : Set Atom) ⊆ a.val
  simpa

theorem le_coatom {i : Atom} {a : Test} (h : i ∉ a.val) : a ≤ large {i} := by
  change a.val ⊆ (↑({i} : Finset Atom) : Set Atom)ᶜ
  intro j hj
  simpa using (show j ≠ i by rintro rfl; exact h hj)

def Realizes (s t : ℝ) (F : Test → ℝ[X]) : Prop :=
  ∀ a b, a ≤ b ↔ ∀ x ∈ Set.Icc s t, (F a).eval x ≤ (F b).eval x

structure Witnesses (s t : ℝ) (F : Test → ℝ[X]) where
  x : Atom → ℝ
  inside : ∀ i, x i ∈ Set.Icc s t
  gap : Atom → ℝ
  positive : ∀ i, 0 < gap i
  read : ∀ (i : Atom) (a b : Test), i ∈ a.val → i ∉ b.val →
    gap i ≤ (F a - F b).eval (x i)

theorem witnesses {s t : ℝ} {F : Test → ℝ[X]} (h : Realizes s t F) :
    Nonempty (Witnesses s t F) := by
  have hh (i : Atom) : ∃ x ∈ Set.Icc s t,
      (F (large {i})).eval x < (F (small {i})).eval x := by
    have hn : ¬ small {i} ≤ large {i} := by
      intro he
      have hh : i ∈ (large {i}).val := he (show i ∈ (small {i}).val by simp [small])
      simp [large] at hh
    rw [h] at hn
    push Not at hn
    exact hn
  choose x hx hd using hh
  refine ⟨x, hx, fun i => (F (small {i})).eval (x i) - (F (large {i})).eval (x i),
    fun i => sub_pos.mpr (hd i), ?_⟩
  intro i a b ha hb
  rw [eval_sub]
  exact sub_le_sub ((h _ _).mp (atom_le ha) _ (hx i)) ((h _ _).mp (le_coatom hb) _ (hx i))

namespace Witnesses
variable {s t : ℝ} {F : Test → ℝ[X]} (w : Witnesses s t F)

theorem separates (i : Atom) (a b : Test) (ha : i ∈ a.val) (hb : i ∉ b.val) :
    (F b).eval (w.x i) < (F a).eval (w.x i) := by
  have ht := (w.positive i).trans_le (w.read i a b ha hb)
  rwa [eval_sub, sub_pos] at ht

theorem injective : Function.Injective w.x := by
  intro i j he
  by_contra hn
  have h₁ := w.separates i (small {i}) (small {j}) (by simp [small]) (by simp [small, hn])
  have h₂ := w.separates j (small {j}) (small {i}) (by simp [small]) (by simp [small, Ne.symm hn])
  rw [he] at h₁
  exact (not_lt_of_ge h₁.le) h₂

end Witnesses

end TruthMines.PolynomialOrder
