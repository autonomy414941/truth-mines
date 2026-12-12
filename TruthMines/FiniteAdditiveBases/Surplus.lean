module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

/-!
# Surplus measure of a finite additive basis

Here `M` is the number of integers to be covered, including zero.
The certificates in `experiments/finite-additive-bases` use the Fourier
moments of the surplus after doubling diagonal representations.
-/

@[expose] public section

open Finset Complex

namespace TruthMines.FiniteAdditiveBases

def Covers (A : Finset ℕ) (M : ℕ) : Prop :=
  ∀ s < M, ∃ a ∈ A, ∃ b ∈ A, a + b = s

def count {α : Type} (B : Finset α) (f : α → ℕ) (s : ℕ) : ℕ :=
  (B.filter fun x => f x = s).card

def reps (A : Finset ℕ) (s : ℕ) : ℕ :=
  count (A ×ˢ A) (fun p => p.1 + p.2) s + count A (fun a => a + a) s

variable {A : Finset ℕ} {M s : ℕ} {l : ℝ}

theorem two_le_reps (h : Covers A M) (hs : s < M) : 2 ≤ reps A s := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h s hs
  unfold reps count
  by_cases hab : a = b
  · subst b
    have h₁ : 0 < ((A ×ˢ A).filter fun p => p.1 + p.2 = a + a).card :=
      card_pos.mpr ⟨(a, a), by simp [ha]⟩
    have h₂ : 0 < (A.filter fun x => x + x = a + a).card :=
      card_pos.mpr ⟨a, by simp [ha]⟩
    exact Nat.add_le_add h₁ h₂
  · have hsub : ({(a, b), (b, a)} : Finset (ℕ × ℕ)) ⊆
        ((A ×ˢ A).filter fun p => p.1 + p.2 = a + b) := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [ha, hb, add_comm]
    have hc := card_le_card hsub
    rw [card_pair (by simp [hab])] at hc
    exact hc.trans (Nat.le_add_right _ _)

noncomputable def surplus (A : Finset ℕ) (M : ℕ) (l : ℝ) (s : ℕ) : ℝ :=
  (reps A s : ℝ) / A.card ^ 2 - if s < M then l / M else 0

theorem surplus_nonneg (h : Covers A M) (hk : 0 < A.card)
    (hl : l * A.card ^ 2 ≤ 2 * (M : ℝ)) (s : ℕ) : 0 ≤ surplus A M l s := by
  unfold surplus
  rw [sub_nonneg]
  split
  next hs =>
    have hM : 0 < (M : ℝ) := by exact_mod_cast (Nat.zero_le s).trans_lt hs
    have hc : (2 : ℝ) ≤ reps A s := by exact_mod_cast two_le_reps h hs
    exact (div_le_div_iff₀ hM (by positivity)).mpr
      (hl.trans (mul_le_mul_of_nonneg_right hc hM.le))
  next => positivity

theorem surplus_restricted (h : ∀ a ∈ A, 2 * a < M) (hs : M ≤ s) :
    surplus A M l s = 0 := by
  have hp : ((A ×ˢ A).filter fun p => p.1 + p.2 = s) = ∅ := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, notMem_empty, iff_false]
    rintro ⟨⟨ha, hb⟩, rfl⟩
    have := h a ha
    have := h b hb
    omega
  have hd : (A.filter fun a => a + a = s) = ∅ := by
    ext a
    simp only [mem_filter, notMem_empty, iff_false]
    rintro ⟨ha, rfl⟩
    have := h a ha
    omega
  simp [surplus, reps, count, hp, hd, not_lt.mpr hs]

private theorem count_sum {α : Type} (B : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ B, f x < 2 * M) (z : ℂ) :
    ∑ s ∈ range (2 * M), (count B f s : ℂ) * z ^ s = ∑ x ∈ B, z ^ f x := by
  simp only [count, ← sum_boole, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x hx => by rw [sum_ite_eq, ite_eq_left (mem_range.mpr (hf x hx)), one_mul]

theorem surplus_moment (h : ∀ a ∈ A, a < M) (z : ℂ) :
    ∑ s ∈ range (2 * M), (surplus A M l s : ℂ) * z ^ s =
      ((∑ a ∈ A, z ^ a) / A.card) ^ 2 +
      (∑ a ∈ A, z ^ (a + a)) / (A.card : ℂ) ^ 2 -
      l * ((∑ s ∈ range M, z ^ s) / M) := by
  have hp : ∀ p ∈ A ×ˢ A, p.1 + p.2 < 2 * M := by
    rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact (Nat.add_lt_add (h a ha) (h b hb)).trans_eq (two_mul M).symm
  have hd : ∀ a ∈ A, a + a < 2 * M := by
    intro a ha
    have := h a ha
    omega
  have hr : (range (2 * M)).filter (fun s => s < M) = range M := by
    ext s
    simp only [mem_filter, mem_range]
    omega
  simp only [surplus, reps, ofReal_sub, ofReal_div, ofReal_pow, ofReal_natCast, apply_ite
    ofReal, ofReal_zero, Nat.cast_add, ofReal_add, sub_mul, add_div, add_mul, div_mul_eq_mul_div,
    ite_mul, zero_mul, sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_filter, hr]
  rw [count_sum _ _ hp, count_sum _ _ hd, sum_product]
  simp only [pow_add, ← mul_sum, ← sum_mul, div_pow]
  ring

end TruthMines.FiniteAdditiveBases
