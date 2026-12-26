module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic functions on a square

The Chinese remainder theorem separates averages for coprime periods.
An incomplete square loses at most two strips of width the period.
-/

open Finset

@[expose] public section

namespace TruthMines.Results.RuzsaTypical

abbrev square (n : ℕ) := range n ×ˢ range n

def reduce (d : ℕ) (x : ℕ × ℕ) := (x.1 % d, x.2 % d)

/-- Periodic in each of the two arguments independently. -/
def Period (d : ℕ) (f : ℕ × ℕ → ℝ) : Prop := ∀ x, f (reduce d x) = f x

variable {a b d : ℕ} {f g : ℕ × ℕ → ℝ}

theorem mem_square {x : ℕ × ℕ} : x ∈ square d ↔ x.1 < d ∧ x.2 < d := by
  simp only [square, mem_product, mem_range]

theorem card_square (d : ℕ) : (square d).card = d ^ 2 := by simp [square, sq]

theorem Period.dvd (hf : Period a f) (h : a ∣ b) : Period b f := by
  intro x
  rw [← hf (reduce b x), show reduce a (reduce b x) = reduce a x by
    simp only [reduce, Nat.mod_mod_of_dvd _ h], hf]

theorem Period.mul (hf : Period d f) (hg : Period d g) :
    Period d (fun x ↦ f x * g x) := fun x ↦ congrArg₂ (· * ·) (hf x) (hg x)

private theorem split_square
    (F : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ))
    (hF : ∀ x ∈ square (a * b), F x ∈ square a ×ˢ square b)
    (hi : Set.InjOn F (square (a * b) : Set (ℕ × ℕ)))
    (w : (ℕ × ℕ) × (ℕ × ℕ) → ℝ) :
    ∑ x ∈ square (a * b), w (F x) = ∑ y ∈ square a ×ˢ square b, w y := by
  have he : (square (a * b)).image F = square a ×ˢ square b := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr hF) ?_
    rw [card_image_of_injOn hi, card_product, card_square, card_square, card_square, mul_pow]
  rw [← he, sum_image hi]

/-- Factor a complete sum over coprime periods. -/
theorem sum_coprime (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b)
    (hf : Period a f) (hg : Period b g) :
    ∑ x ∈ square (a * b), f x * g x =
      (∑ x ∈ square a, f x) * (∑ y ∈ square b, g y) := by
  have hmem (x : ℕ × ℕ) (n : ℕ) (hn : 0 < n) :
      reduce n x ∈ square n := mem_square.mpr ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn⟩
  let F (x : ℕ × ℕ) := (reduce a x, reduce b x)
  have hi : Set.InjOn F (square (a * b) : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    have eq {u v : ℕ} (hu : u < a * b) (hv : v < a * b)
        (e : u % a = v % a) (e' : u % b = v % b) : u = v :=
      ((Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨e, e'⟩).eq_of_lt_of_lt hu hv
    obtain ⟨hx₁, hx₂⟩ := mem_square.mp hx
    obtain ⟨hy₁, hy₂⟩ := mem_square.mp hy
    exact Prod.ext (eq hx₁ hy₁ (congrArg (·.1.1) he) (congrArg (·.2.1) he))
      (eq hx₂ hy₂ (congrArg (·.1.2) he) (congrArg (·.2.2) he))
  rw [sum_mul_sum, ← sum_product']
  have hh := split_square F (fun x _ ↦ mem_product.mpr ⟨hmem x a ha, hmem x b hb⟩)
    hi (fun y ↦ f y.1 * g y.2)
  simpa only [F, hf _, hg _] using hh

private theorem sum_multiple (hd : 0 < d) (hf : Period d f) (k : ℕ) :
    ∑ x ∈ square (k * d), f x = (k : ℝ) ^ 2 * ∑ x ∈ square d, f x := by
  let F (x : ℕ × ℕ) := ((x.1 / d, x.2 / d), reduce d x)
  have hm : ∀ x ∈ square (k * d), F x ∈ square k ×ˢ square d := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_square.mp hx
    exact mem_product.mpr ⟨mem_square.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr hx₁,
      (Nat.div_lt_iff_lt_mul hd).mpr hx₂⟩, mem_square.mpr ⟨Nat.mod_lt _ hd, Nat.mod_lt _ hd⟩⟩
  have hi : Set.InjOn F (square (k * d) : Set (ℕ × ℕ)) := by
    intro x _ y _ he
    have eq {u v : ℕ} (e : u / d = v / d) (e' : u % d = v % d) : u = v := by
      calc
        _ = u % d + d * (u / d) := (Nat.mod_add_div u d).symm
        _ = v := by rw [e, e', Nat.mod_add_div]
    exact Prod.ext (eq (congrArg (·.1.1) he) (congrArg (·.2.1) he))
      (eq (congrArg (·.1.2) he) (congrArg (·.2.2) he))
  have hh := split_square F hm hi (fun y ↦ f y.2)
  rw [sum_product (square k) (square d)] at hh
  simpa only [F, hf _, sum_const, card_square, nsmul_eq_mul, Nat.cast_pow] using hh

/-- An upper bound for complete squares extends to an arbitrary side length. -/
theorem incomplete_square {μ : ℝ} (hd : 0 < d) (hf : Period d f)
    (hf' : ∀ x, f x ≤ 1) (hm : 0 ≤ μ) (hc : ∑ x ∈ square d, f x ≤ (d : ℝ) ^ 2 * μ)
    (N : ℕ) :
    ∑ x ∈ square N, f x ≤ (N : ℝ) ^ 2 * μ + 2 * N * d := by
  let k := N / d
  have hlo : k * d ≤ N := Nat.div_mul_le_self N d
  have hhi : N < k * d + d := by
    have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (N / d))
    rwa [Nat.succ_mul] at h
  have hsub : square (k * d) ⊆ square N := fun x hx ↦
    mem_square.mpr ⟨(mem_square.mp hx).1.trans_le hlo, (mem_square.mp hx).2.trans_le hlo⟩
  rw [← sum_sdiff hsub, add_comm, sum_multiple hd hf]
  apply add_le_add
  · calc
      _ ≤ (k : ℝ) ^ 2 * (d ^ 2 * μ) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = ((k : ℝ) * d) ^ 2 * μ := by ring
      _ ≤ _ := by
        have hle : (k : ℝ) * d ≤ N := by exact_mod_cast hlo
        gcongr
  · refine (sum_le_card_nsmul _ _ 1 (fun x _ ↦ hf' x)).trans ?_
    rw [nsmul_eq_mul, mul_one, card_sdiff_of_subset hsub, card_square, card_square]
    have hle : N ^ 2 - (k * d) ^ 2 ≤ 2 * N * d := by
      have hh : N ^ 2 ≤ 2 * N * d + (k * d) ^ 2 := by
        nlinarith [Nat.mul_le_mul_right (N + k * d) hhi.le, Nat.mul_le_mul_right d hlo]
      exact Nat.sub_le_iff_le_add.mpr hh
    exact_mod_cast hle

end TruthMines.Results.RuzsaTypical
