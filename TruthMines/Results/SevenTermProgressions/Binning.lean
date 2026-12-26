module

public import TruthMines.Results.SevenTermProgressions.Digits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a row test to a set of integers

Use seven integer bins, one per position. Scaling prefix scores to a
common denominator keeps all comparisons integral. The same argument
handles both the linear and the quadratic test.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.SevenTermProgressions

structure RowTest (P : Seq → Prop) (m : ℤ) where
  valid : ℤ → ℤ → Prop
  weight : ℤ → ℕ → ℤ → ℤ
  bound : ∀ {p x : ℤ}, 0 < p → valid p x → ∀ i < 7,
    -20*p ≤ weight p i x ∧ weight p i x ≤ 20*p
  balance : ∀ {p x : ℤ}, 0 < p → valid p x → (∑ i ∈ range 7, weight p i x) = 0
  detect : ∀ {p : ℤ} {f : Seq}, 0 < p → P f → (∀ i < 7, valid p (f i)) →
    0 ≤ (∑ i ∈ range 7, weight p i (f i)) ∧
    (p ≤ 60000 * (∑ i ∈ range 7, weight p i (f i)) ∨ P (fun i => (m*f i) % p))

namespace RowTest

variable {P : Seq → Prop} {m q x : ℤ} {d : ℕ} {S : Finset ℤ}
variable (T : RowTest P m)

/-- The scaled score at position i. Prefix j has period q^(j+1). -/
def total (q : ℤ) (d i : ℕ) (x : ℤ) : ℤ :=
  ∑ j ∈ range d, q^(d-(j+1)) * T.weight (q^(j+1)) i x

def bins (q : ℤ) (d : ℕ) (x : ℤ) (i : Fin 7) : ℤ :=
  (1000000 * T.total q d i x) / q^d

private theorem scale {j : ℕ} (hj : j < d) :
    q^(d-(j+1)) * q^(j+1) = q^d := by
  rw [← pow_add, Nat.sub_add_cancel hj]

private theorem total_bound (hq : 0 < q) (hv : ∀ j < d, T.valid (q^(j+1)) x)
    {i : ℕ} (hi : i < 7) :
    -20*d*q^d ≤ T.total q d i x ∧ T.total q d i x ≤ 20*d*q^d := by
  have H (j : ℕ) (hj : j ∈ range d) :
      -20*q^d ≤ q^(d-(j+1)) * T.weight (q^(j+1)) i x ∧
      q^(d-(j+1)) * T.weight (q^(j+1)) i x ≤ 20*q^d := by
    obtain ⟨hl,hu⟩ := T.bound (by positivity) (hv j (mem_range.mp hj)) i hi
    have hh : 0 < q^(d-(j+1)) := by positivity
    have he := scale (q := q) (mem_range.mp hj)
    constructor
    · linarith [mul_le_mul_of_nonneg_left hl hh.le]
    · linarith [mul_le_mul_of_nonneg_left hu hh.le]
  have h₀ := sum_le_sum (s := range d) (fun j hj => (H j hj).1)
  have h₁ := sum_le_sum (s := range d) (fun j hj => (H j hj).2)
  rw [sum_const, card_range, nsmul_eq_mul] at h₀ h₁
  unfold total
  constructor <;> linarith

private theorem zero_total (hq : 0 < q) (hv : ∀ j < d, T.valid (q^(j+1)) x) :
    ∑ i ∈ range 7, T.total q d i x = 0 := by
  unfold total
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  rw [← mul_sum, T.balance (by positivity) (hv j (mem_range.mp hj)), mul_zero]

private theorem equal_bins {u v Q : ℤ} (hQ : 0 < Q) (h : u/Q = v/Q) : u < v + Q := by
  have a := Int.ediv_mul_add_emod u Q
  rw [h] at a
  linarith [Int.ediv_mul_le v hQ.ne', Int.emod_lt_of_pos u hQ]

private theorem common {A : Finset ℤ} (hq : 0 < q)
    (hv : ∀ x ∈ A, ∀ j < d, T.valid (q^(j+1)) x)
    (hc : ∀ x ∈ A, ∀ y ∈ A, T.bins q d x = T.bins q d y) :
    Lift P q m d A := by
  intro f hf hp j hj
  let cost := fun l => ∑ i ∈ range 7, T.weight (q^(l+1)) i (f i)
  have H (l : ℕ) (hl : l < d) := T.detect (p := q^(l+1)) (by positivity) hp
    (fun i hi => hv (f i) (hf i hi) l hl)
  have hh (i : ℕ) (hi : i ∈ range 7) :
      1000000 * T.total q d i (f i) < 1000000 * T.total q d i (f 0) + q^d :=
    equal_bins (by positivity) (congrFun (hc _ (hf i (mem_range.mp hi)) _ (hf 0 (by decide)))
      ⟨i,mem_range.mp hi⟩)
  have small := sum_lt_sum_of_nonempty (s := range 7) ⟨0, by simp⟩ hh
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, T.zero_total hq (hv _ (hf 0 (by decide))),
      sum_const, card_range, nsmul_eq_mul] at small
  have swap : (∑ i ∈ range 7, T.total q d i (f i)) =
      ∑ l ∈ range d, q^(d-(l+1)) * cost l := by
    unfold total cost
    rw [sum_comm]
    simp only [mul_sum]
  rw [swap] at small
  have one := single_le_sum (s := range d) (f := fun l => q^(d-(l+1))*cost l)
    (fun l hl => mul_nonneg (by positivity) (H l (mem_range.mp hl)).1) (mem_range.mpr hj)
  rcases (H j hj).2 with bad | good
  · have hb : q^d ≤ 60000 * (q^(d-(j+1)) * cost j) := by
      have hh := mul_le_mul_of_nonneg_left bad (show 0 ≤ q^(d-(j+1)) by positivity)
      rw [scale hj] at hh
      unfold cost
      linarith
    have hh : 0 < q^d := by positivity
    norm_num at small
    linarith
  · exact good

/-- Keeping a single color class costs at most a polynomial in the dimension. -/
theorem select (hq : 0 < q) (hv : ∀ x ∈ S, ∀ j < d, T.valid (q^(j+1)) x) :
    ∃ C ⊆ S, Lift P q m d C ∧ (#S : ℤ) ≤ (40000000*(d : ℤ)+1)^7 * #C := by
  let I := Icc (-20000000*(d : ℤ)) (20000000*(d : ℤ))
  let B := Fintype.piFinset (fun _ : Fin 7 => I)
  have hb : B.Nonempty := by
    refine ⟨fun _ => 0, Fintype.mem_piFinset.mpr (fun _ => mem_Icc.mpr ?_)⟩
    constructor <;> omega
  have hv' : ∀ x ∈ S, T.bins q d x ∈ B := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have h := T.total_bound hq (hv x hx) i.isLt
    have hp : 0 < q^d := by positivity
    rw [mem_Icc, bins, Int.le_ediv_iff_mul_le hp, Int.ediv_le_iff_le_mul hp]
    constructor <;> linarith
  obtain ⟨b,_,hc⟩ := large_fiber _ hb hv'
  refine ⟨{x ∈ S | T.bins q d x = b}, filter_subset _ _, T.common hq ?_ ?_, ?_⟩
  · exact fun x hx => hv x (mem_filter.mp hx).1
  · exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · have card : (#B : ℤ) = (40000000*(d : ℤ)+1)^7 := by
      simp only [B, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
        Nat.cast_pow, I, Int.card_Icc_of_le (-20000000*(d : ℤ)) (20000000*(d : ℤ)) (by omega)]
      congr 1
      ring
    rw [← card]
    exact_mod_cast hc

end RowTest

end TruthMines.Results.SevenTermProgressions
