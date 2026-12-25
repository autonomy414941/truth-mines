module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Averaging a product when only one factor can change
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.HighGirthDegeneracy

variable {V : Type*}

/-- An elementary affine averaging relation for a choice with weights p and 1-p. -/
def Fair (p a b c : ℚ) : Prop := p * b + (1-p) * c = a

namespace Fair

variable {p a b c : ℚ}

theorem same (p a : ℚ) : Fair p a a a := by
  unfold Fair
  ring

theorem affine (h : Fair p a b c) (u v : ℚ) :
    Fair p (u + v*a) (u + v*b) (u + v*c) := by
  unfold Fair at *
  rw [← h]
  ring

theorem add {a' b' c' : ℚ} (h : Fair p a b c) (h' : Fair p a' b' c') :
    Fair p (a+a') (b+b') (c+c') := by
  unfold Fair at *
  linarith

theorem sum {s : Finset V} {f g k : V → ℚ}
    (h : ∀ i ∈ s, Fair p (f i) (g i) (k i)) :
    Fair p (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, k i) := by
  unfold Fair
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl h

/-- Only one coordinate of the product may depend on the choice. This also covers
the case where none of the coordinates changes. -/
theorem prod {s : Finset V} {f g k : V → ℚ} {P : V → Prop}
    (one : ∀ x ∈ s, ∀ y ∈ s, P x → P y → x = y)
    (fixed : ∀ i ∈ s, ¬ P i → g i = f i ∧ k i = f i)
    (h : ∀ i ∈ s, Fair p (f i) (g i) (k i)) :
    Fair p (∏ i ∈ s, f i) (∏ i ∈ s, g i) (∏ i ∈ s, k i) := by
  by_cases e : ∃ i ∈ s, P i
  · obtain ⟨i, hi, pi⟩ := e
    have eq (j) (hj : j ∈ s.erase i) : g j = f j ∧ k j = f j := by
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      exact fixed j hj (fun pj => hne (one j hj i hi pj pi))
    rw [← s.prod_erase_mul f hi, ← s.prod_erase_mul g hi, ← s.prod_erase_mul k hi,
      prod_congr (s₁ := s.erase i) (f := g) (g := f) rfl (fun j hj => (eq j hj).1),
      prod_congr (s₁ := s.erase i) (f := k) (g := f) rfl (fun j hj => (eq j hj).2)]
    simpa using (h i hi).affine 0 (∏ j ∈ s.erase i, f j)
  · have eq (j) (hj : j ∈ s) := fixed j hj (fun pj => e ⟨j, hj, pj⟩)
    rw [prod_congr (s₁ := s) (f := g) (g := f) rfl (fun j hj => (eq j hj).1),
      prod_congr (s₁ := s) (f := k) (g := f) rfl (fun j hj => (eq j hj).2)]
    exact same _ _

theorem choose (h : Fair p a b c) (hzero : 0 ≤ p) (hlim : p < 1) :
    (0 < p ∧ b ≤ a) ∨ c ≤ a := by
  unfold Fair at h
  by_cases hc : c ≤ a
  · exact Or.inr hc
  by_cases hp : 0 < p
  · left
    refine ⟨hp, ?_⟩
    by_contra hb
    nlinarith [mul_pos hp (sub_pos.mpr (not_le.mp hb)),
      mul_pos (sub_pos.mpr hlim) (sub_pos.mpr (not_le.mp hc))]
  · have ep : p = 0 := le_antisymm (not_lt.mp hp) hzero
    simp [ep] at h
    exact Or.inr h.le

end Fair

end TruthMines.Results.HighGirthDegeneracy
