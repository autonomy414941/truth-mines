module

public import TruthMines.WalshGrowth.Cube
public import Mathlib.Algebra.BigOperators.Field

/-!
# Block sizes in a uniform coloring
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

variable {ι J : Type*} [DecidableEq J] [Fintype J]

def count (S : Finset ι) (c : ι → J) (j : J) : ℝ :=
  (S.filter fun i => c i = j).card

omit [Fintype J] in
lemma count_nn (S : Finset ι) (c : ι → J) (j : J) : 0 ≤ count S c j := by
  unfold count
  positivity

theorem count_sum (S : Finset ι) (c : ι → J) :
    ∑ j, count S c j = S.card := by
  unfold count
  norm_cast
  simpa using sum_fiberwise S c (fun _ => (1:ℕ))

def second (S : Finset ι) (c : ι → J) := ∑ j, (count S c j)^2

def third (S : Finset ι) (c : ι → J) := ∑ j, ((count S c j)^3 - count S c j)

variable [DecidableEq ι] [Fintype ι] [Nonempty J]

omit [Fintype ι] [Fintype J] [Nonempty J] in
lemma count_step {i : ι} {S : Finset ι} (hi : i ∉ S) (c : ι → J) (j k : J) :
    count (insert i S) (Function.update c i j) k =
      count S c k + if j = k then 1 else 0 := by
  have he : S.filter (fun x => Function.update c i j x = k) = S.filter (fun x => c x = k) :=
    filter_congr fun x hx => by
      rw [Function.update_of_ne (show x ≠ i by rintro rfl; contradiction)]
  unfold count
  rw [filter_insert, he, Function.update_self]
  by_cases h : j = k
  · rw [ite_eq_left h, ite_eq_left h, card_insert_of_notMem
      (fun hh => hi (mem_filter.mp hh).1), Nat.cast_add, Nat.cast_one]
  rw [ite_eq_right h, ite_eq_right h, add_zero]

omit [Fintype ι] [Nonempty J] in
private theorem second_step {i : ι} {S : Finset ι} (hi : i ∉ S) (c : ι → J) (j : J) :
    second (insert i S) (Function.update c i j) =
      second S c + (2 * count S c j + 1) := by
  have h (k : J) : count (insert i S) (Function.update c i j) k ^2 =
      count S c k ^2 + if j = k then 2 * count S c k + 1 else 0 := by
    rw [count_step hi]
    split <;> ring
  simp only [second, h, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]

omit [Fintype ι] [Nonempty J] in
private theorem third_step {i : ι} {S : Finset ι} (hi : i ∉ S) (c : ι → J) (j : J) :
    third (insert i S) (Function.update c i j) =
      third S c + 3 * ((count S c j)^2 + count S c j) := by
  have h (k : J) : count (insert i S) (Function.update c i j) k ^3 -
      count (insert i S) (Function.update c i j) k =
      (count S c k ^3 - count S c k) +
        if j = k then 3 * ((count S c k)^2 + count S c k) else 0 := by
    rw [count_step hi]
    split <;> ring
  simp only [third, h, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]

theorem moments (S : Finset ι) {L : ℝ} (hL : (Fintype.card J : ℝ) = L) :
    (𝔼 c : ι → J, second S c) ≤ (S.card:ℝ) + (S.card:ℝ)^2/L ∧
    (𝔼 c : ι → J, third S c) ≤ 3*(S.card:ℝ)^2/L + (S.card:ℝ)^3/L^2 := by
  have hl : 0 < L := by rw [← hL]; positivity
  induction S using Finset.induction_on with
  | empty => simp [second,third,count]
  | @insert i S hi ih =>
    have hh (c : ι → J) : (𝔼 j, count S c j) = S.card / L := by
      rw [Fintype.expect_eq_sum_div_card, count_sum, hL]
    constructor
    · rw [refresh i]
      simp only [second_step hi, expect_add_distrib, ← mul_expect, Fintype.expect_const,
        hh, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      refine (add_le_add ih.1 le_rfl).trans ?_
      field_simp
      linarith
    · have hq (c : ι → J) : (𝔼 j, count S c j ^ 2) = second S c / L := by
        rw [Fintype.expect_eq_sum_div_card, second, hL]
      rw [refresh i]
      simp only [third_step hi, expect_add_distrib, ← mul_expect, Fintype.expect_const,
        hh, hq, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, ← expect_div]
      refine (add_le_add ih.2 (mul_le_mul_of_nonneg_left (add_le_add
        (div_le_div_of_nonneg_right ih.1 hl.le) le_rfl) (by norm_num : (0:ℝ) ≤ 3))).trans ?_
      field_simp
      nlinarith [show 0 ≤ (S.card:ℝ) by positivity]

def balanced (S : Finset ι) (c : ι → J) : Prop :=
  ∀ j, 2 * count S c j ≤ (S.card:ℝ)

def credit (L r b t : ℝ) :=
  L*(r+1) + 200*r/L + 392 - 4/r*b - 32*L/r^2*t

omit [DecidableEq ι] [Fintype ι] [Nonempty J] [Fintype J] in
lemma third_nn (S : Finset ι) (c : ι → J) (j : J) :
    0 ≤ count S c j ^3 - count S c j := by
  unfold count
  generalize (S.filter fun i => c i = j).card = n
  cases n with
  | zero => norm_num
  | succ n =>
    exact sub_nonneg.mpr (le_self_pow₀ (by simp) (by decide))

omit [DecidableEq ι] [Fintype ι] [Nonempty J] in
theorem bad_credit {S : Finset ι} (hs : 3 ≤ S.card) {L : ℝ} (hL : 1000 ≤ L)
    {c : ι → J} (h : ¬ balanced S c) :
    credit L S.card (second S c) (third S c) ≤ 0 := by
  unfold balanced at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hr : (3:ℝ) ≤ S.card := by exact_mod_cast hs
  have hrp : 0 < (S.card:ℝ) := by linarith
  have hp : 0 < L := by linarith
  have h1 : (S.card:ℝ)^3 ≤ 16 * third S c := by
    have hh := pow_le_pow_left₀ hrp.le hj.le 3
    have hu : 2 ≤ count S c j ^2 := by nlinarith
    have hl := single_le_sum (f := fun i => count S c i ^3 - count S c i)
      (fun i _ => third_nn S c i) (mem_univ j)
    unfold third
    nlinarith [mul_le_mul_of_nonneg_right hu (count_nn S c j)]
  have h2 : 2 * L * S.card ≤ 32*L/(S.card:ℝ)^2*third S c := by
    field_simp
    linarith
  have h3 : 200*(S.card:ℝ)/L ≤ (S.card:ℝ) := by
    rw [div_le_iff₀ hp]
    nlinarith
  have h4 : 0 ≤ 4/(S.card:ℝ)*second S c := by unfold second; positivity
  unfold credit
  nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hr)]

theorem expected_credit {S : Finset ι} (hs : 3 ≤ S.card) {L : ℝ} (hL : 1000 ≤ L)
    (hl : (Fintype.card J : ℝ) = L) :
    (L + 1/L)*((S.card:ℝ)+1) ≤
      𝔼 c : ι → J, credit L S.card (second S c) (third S c) := by
  have hr : (3:ℝ) ≤ S.card := by exact_mod_cast hs
  have hrp : 0 < (S.card:ℝ) := by linarith
  have hp : 0 < L := by linarith
  obtain ⟨h1,h2⟩ := moments S hl
  simp only [credit, expect_sub_distrib, Fintype.expect_const, ← mul_expect]
  apply le_trans _ (sub_le_sub (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4/(S.card:ℝ))))
    (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 32*L/(S.card:ℝ)^2)))
  field_simp
  nlinarith [show 0 ≤ (S.card:ℝ)^2 * L by positivity,
    mul_le_mul_of_nonneg_right hr (sq_nonneg (S.card:ℝ))]

end TruthMines.WalshGrowth
