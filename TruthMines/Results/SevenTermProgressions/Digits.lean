module

public import TruthMines.Results.SevenTermProgressions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting a prefix at a time

The extra digit holds the overflow after multiplication. This permits even
bases and makes the passage from prefixes to digits lossless.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.SevenTermProgressions

variable {q x : ℤ}

theorem split_prefix (hq : 0 < q) (j : ℕ) (x : ℤ) :
    x % q^(j+1) = x % q^j + q^j * digit q j x := by
  have h : 0 < q^j := by positivity
  have a := Int.emod_nonneg x h.ne'
  have b := Int.emod_lt_of_pos x h
  have c := Int.emod_nonneg (x / q^j) hq.ne'
  have d := Int.emod_lt_of_pos (x / q^j) hq
  unfold digit
  apply ((Int.ediv_emod_unique (q := x / q^j / q) (by positivity)).mpr ?_).2
  refine ⟨?_, add_nonneg a (mul_nonneg h.le c), ?_⟩
  · rw [pow_succ, add_assoc, mul_assoc, ← mul_add, Int.emod_add_mul_ediv,
      Int.emod_add_mul_ediv]
  · have hh := mul_le_mul_of_nonneg_left (show x / q^j % q + 1 ≤ q by omega) h.le
    rw [pow_succ]
    linarith

/-- A cell inside the prefix interval gives the quotient and remainder
after multiplication. -/
theorem period_parts {p m r : ℤ} (hp : 0 < p) (h₀ : 0 ≤ m*(x%p)-r*p)
    (h₁ : m*(x%p)-r*p < p) :
    m*x / p = m*(x/p)+r ∧ m*x % p = m*(x%p)-r*p := by
  apply (Int.ediv_emod_unique hp).mpr
  refine ⟨?_, h₀, h₁⟩
  linear_combination m * Int.emod_add_mul_ediv x p

theorem digit_bound (hq : 0 < q) (j : ℕ) (x : ℤ) :
    0 ≤ digit q j x ∧ digit q j x < q :=
  ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩

theorem prefix_sum (hq : 0 < q) (n : ℕ) (x : ℤ) :
    ∑ j ∈ range n, q^j * digit q j x = x % q^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, split_prefix hq]

def Lift (P : Seq → Prop) (q m : ℤ) (d : ℕ) (A : Finset ℤ) : Prop :=
  ∀ f : Seq, InSet A f → P f → ∀ j < d, P (fun i => (m * f i) % q^(j+1))

variable {m : ℤ} {d : ℕ} {A : Finset ℤ} {f : Seq}

theorem expanded (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (hA : A ⊆ Ico 0 (q^d)) (hx : x ∈ A) :
    (m * x) % q^(d+1) = m * x := by
  obtain ⟨hx₀, hx₁⟩ := mem_Ico.mp (hA hx)
  rw [pow_succ']
  exact Int.emod_eq_of_lt (by positivity)
    ((mul_lt_mul_of_pos_left hx₁ hm).trans_le (mul_le_mul_of_nonneg_right hmq (by positivity)))

theorem linear_digits (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (hA : A ⊆ Ico 0 (q^d)) (hl : Lift Linear q m d A)
    (hf : InSet A f) (hp : Linear f) (j : ℕ) (hj : j < d+1) :
    Linear (fun i => digit q j (m * f i)) := by
  have h : ∀ k ≤ d+1, Linear (fun i => (m * f i) % q^k) := by
    rintro (_|k) hk
    · simp [Linear, d2]
    by_cases hkd : k < d
    · exact hl f hf hp k hkd
    have eq : k = d := by omega
    subst k
    intro i hi
    simp only [d2, expanded hq hm hmq hA (hf i (by omega)),
      expanded hq hm hmq hA (hf (i+1) (by omega)),
      expanded hq hm hmq hA (hf (i+2) (by omega))]
    have hx := hp i hi
    unfold d2 at hx
    linear_combination m * hx
  intro i hi
  have h₀ := h j (by omega) i hi
  have h₁ := h (j+1) (by omega) i hi
  simp only [d2, split_prefix hq j] at h₁
  unfold d2 at h₀ ⊢
  apply mul_left_cancel₀ (show q^j ≠ 0 by positivity)
  rw [mul_zero]
  linear_combination h₁ - h₀

theorem quadratic_digits (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (hA : A ⊆ Ico 0 (q^d)) (hl : Lift Quadratic q m d A)
    (hf : InSet A f) (hp : Quadratic f) (j : ℕ) (hj : j < d+1) :
    Quadratic (fun i => digit q j (m * f i)) := by
  have h : ∀ k ≤ d+1, Quadratic (fun i => (m * f i) % q^k) := by
    rintro (_|k) hk
    · simp [Quadratic, d3]
    by_cases hkd : k < d
    · exact hl f hf hp k hkd
    have eq : k = d := by omega
    subst k
    intro i hi
    simp only [d3, expanded hq hm hmq hA (hf i (by omega)),
      expanded hq hm hmq hA (hf (i+1) (by omega)),
      expanded hq hm hmq hA (hf (i+2) (by omega)),
      expanded hq hm hmq hA (hf (i+3) (by omega))]
    have hx := hp i hi
    unfold d3 at hx
    linear_combination m * hx
  intro i hi
  have h₀ := h j (by omega) i hi
  have h₁ := h (j+1) (by omega) i hi
  simp only [d3, split_prefix hq j] at h₁
  unfold d3 at h₀ ⊢
  apply mul_left_cancel₀ (show q^j ≠ 0 by positivity)
  rw [mul_zero]
  linear_combination h₁ - h₀

end TruthMines.Results.SevenTermProgressions
