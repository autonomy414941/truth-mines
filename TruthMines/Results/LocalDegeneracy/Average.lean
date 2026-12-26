module

public import TruthMines.Results.LocalDegeneracy.Shearer

/-!
# Weighted averages for choosing a color
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

/-- A rational distribution, with mass zero outside the finite list. -/
structure Law (K : Type*) where
  choices : Finset K
  mass : K → ℚ
  nn : ∀ i, 0 ≤ mass i
  off : ∀ i ∉ choices, mass i = 0
  total : ∑ i ∈ choices, mass i = 1

namespace Law

variable {K : Type*} (L : Law K)

def mean (f : K → ℚ) : ℚ := ∑ i ∈ L.choices, L.mass i * f i

@[simp] theorem const (a : ℚ) : L.mean (fun _ => a) = a := by
  rw [mean, ← sum_mul, L.total, one_mul]

theorem mono {f g : K → ℚ} (h : ∀ i, f i ≤ g i) : L.mean f ≤ L.mean g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (L.nn i)

theorem nonneg {f : K → ℚ} (h : ∀ i, 0 ≤ f i) : 0 ≤ L.mean f :=
  sum_nonneg fun i _ => mul_nonneg (L.nn i) (h i)

theorem add (f g : K → ℚ) :
    L.mean (fun i => f i + g i) = L.mean f + L.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem sub (f g : K → ℚ) :
    L.mean (fun i => f i - g i) = L.mean f - L.mean g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem scale (a : ℚ) (f : K → ℚ) :
    L.mean (fun i => a * f i) = a * L.mean f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mul (f : K → ℚ) (a : ℚ) :
    L.mean (fun i => f i * a) = L.mean f * a := by
  simp only [mean, sum_mul, mul_assoc]

theorem sum {J : Type*} (S : Finset J) (f : K → J → ℚ) :
    L.mean (fun i => ∑ j ∈ S, f i j) = ∑ j ∈ S, L.mean (fun i => f i j) := by
  simp only [mean, mul_sum]
  exact sum_comm

theorem pick {a : ℚ} {f : K → ℚ} (h : a ≤ L.mean f) :
    ∃ i ∈ L.choices, 0 < L.mass i ∧ a ≤ f i := by
  by_contra! h'
  have ex : ∃ i ∈ L.choices, 0 < L.mass i := by
    by_contra! hz
    have := sum_nonpos hz
    rw [L.total] at this
    norm_num at this
  have cmp (i) (hi : i ∈ L.choices) : L.mass i * f i ≤ L.mass i * a := by
    rcases (L.nn i).eq_or_lt with he | hp
    · simp [← he]
    exact (mul_lt_mul_of_pos_left (h' i hi hp) hp).le
  obtain ⟨i, hi, hp⟩ := ex
  have strict : L.mean f < L.mean (fun _ => a) :=
    sum_lt_sum cmp ⟨i, hi, mul_lt_mul_of_pos_left (h' i hi hp) hp⟩
  rw [const] at strict
  exact h.not_gt strict

theorem single (c : K) (a b : ℚ) :
    L.mean (fun i => if i = c then a else b) = b + L.mass c * (a-b) := by
  have eq (i : K) : (if i = c then a else b) = b + (if i = c then a-b else 0) := by
    split <;> ring
  simp_rw [eq]
  rw [L.add, L.const]
  unfold mean
  simp only [mul_ite, mul_zero, sum_ite_eq']
  by_cases hc : c ∈ L.choices
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc, L.off c hc, zero_mul]

end Law

end TruthMines.Results.LocalDegeneracy
