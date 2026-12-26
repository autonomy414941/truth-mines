module

public import TruthMines.Results.TripleGap.Switch
public import TruthMines.Results.TripleGap.Budget

/-!
# Tilted suffix weights for signed four-tuple differences
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FourGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum TripleGap

variable {A : Type} {a b : ℕ}

def mu : ℝ := 4 * beta

theorem mu_pos : 0 < mu := by unfold mu; have := beta_pos; positivity

def ker (z : Grid 2) : ℝ :=
  if z.val = 2 then 1 else if z.val = 1 ∨ z.val = 3 then r else 0

theorem ker_nonneg (z : Grid 2) : 0 ≤ ker z := by
  unfold ker
  split_ifs <;> first | exact r_pos.le | norm_num

def oddStep (z : Grid 2) : ℝ :=
  if z.val = 1 ∨ z.val = 3 then 1 else 0

theorem oddStep_nonneg (z : Grid 2) : 0 ≤ oddStep z := by
  unfold oddStep
  split_ifs <;> norm_num

private theorem ker_aux {x y : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) :
    (if x + 2 - y = 2 then (1 : ℝ) else if x + 2 - y = 1 ∨ x + 2 - y = 3 then r else 0) =
      K x y := by
  unfold K
  interval_cases x <;> interval_cases y <;> norm_num

theorem ker_eq (g : A → Word b) (u : Quad A) (k : Fin b) :
    ker (delta g u k) = K (row g u true k) (row g u false k) := by
  simp only [ker, delta]
  convert ker_aux (row_le g u true k) (row_le g u false k) using 1
  split_ifs <;> simp_all
  split_ifs <;> simp_all

theorem parity_row (g : A → Word b) (u : Quad A) (k : Fin b) :
    ∏ i : I, parity (g (u i) k) = (-1 : ℝ) ^ (row g u true k + row g u false k) := by
  rw [Fintype.prod_prod_type, Fintype.prod_bool, pow_add]
  congr 1
  · unfold row
    rw [← Finset.prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro j _
    cases g (u (true, j)) k <;> simp [parity]
  · unfold row
    rw [← Finset.prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro j _
    cases g (u (false, j)) k <;> simp [parity]

private theorem odd_aux {x y : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) :
    2 * (if x + 2 - y = 1 ∨ x + 2 - y = 3 then (1 : ℝ) else 0) * K x y =
      (1 - (-1 : ℝ) ^ (x + y)) * K x y := by
  unfold K
  interval_cases x <;> interval_cases y <;> norm_num

theorem odd_coord_identity (g : A → Word b) (u : Quad A) (k : Fin b) :
    2 * oddStep (delta g u k) * value g u =
      (1 - ∏ i : I, parity (g (u i) k)) * value g u := by
  rw [parity_row, value, ← mul_prod_erase _ _ (mem_univ k)]
  have h : 2 * oddStep (delta g u k) * K (row g u true k) (row g u false k) =
      (1 - (-1 : ℝ) ^ (row g u true k + row g u false k)) *
        K (row g u true k) (row g u false k) := by
    simp only [oddStep, delta]
    convert odd_aux (row_le g u true k) (row_le g u false k) using 3
    split_ifs <;> simp_all
  linear_combination h * ∏ i ∈ univ.erase k, K (row g u true i) (row g u false i)

variable [Fintype A]

theorem odd_coord_bound (f : A → Word a) (g : A → Word b) (k : Fin b) :
    ∑ u ∈ hits 2 f, oddStep (delta g u k) * value g u ≤ mu * Q f g := by
  have hh := parity_bound f g k
  have hc : 0 < 3 + 4 * r := by have := r_pos; positivity
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 2) hc)
  have hmu : (3 + 4 * r) * (2 * (mu * Q f g)) = 8 * r * Q f g := by
    unfold mu beta
    field_simp
    ring
  rw [mul_comm 2 (3 + 4 * r), mul_assoc, mul_assoc (3 + 4 * r) 2, hmu, mul_sum (a := 2)]
  have he : ∑ u ∈ hits 2 f, 2 * (oddStep (delta g u k) * value g u) =
      Q f g - ∑ u ∈ hits 2 f, (∏ i : I, parity (g (u i) k)) * value g u := by
    unfold Q
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    rw [← mul_assoc, odd_coord_identity, sub_mul, one_mul]
  rw [he]
  linarith

def countOdd (z : Fin b → Grid 2) : ℝ := ∑ k, oddStep (z k)

theorem odd_bound (f : A → Word a) (g : A → Word b) :
    ∑ u ∈ hits 2 f, countOdd (delta g u) * value g u ≤ (b : ℝ) * mu * Q f g := by
  have he : ∑ u ∈ hits 2 f, countOdd (delta g u) * value g u =
      ∑ k : Fin b, ∑ u ∈ hits 2 f, oddStep (delta g u k) * value g u := by
    simp only [countOdd, sum_mul]
    rw [sum_comm]
  rw [he]
  refine (sum_le_sum (fun k _ ↦ odd_coord_bound f g k)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

def S4 : ℝ := log L + mu * log (3 / 2 : ℝ)

theorem S4_pos : 0 < S4 := by
  have hL : 1 < L := by unfold L; linarith [r_pos]
  exact add_pos (log_pos hL) (mul_pos mu_pos (log_pos (by norm_num)))

def price (z : Grid 2) : ℝ :=
  ker z * exp (-log (3 / 2 : ℝ) * oddStep z)

theorem price_nonneg (z : Grid 2) : 0 ≤ price z :=
  mul_nonneg (ker_nonneg z) (exp_pos _).le

theorem price_sum : ∑ z : Grid 2, price z = L := by
  change (∑ z : Fin 5, price z) = _
  have he : exp (-log (3 / 2 : ℝ)) = 2 / 3 := by
    rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  norm_num [Fin.sum_univ_succ, price, ker, oddStep, L, he]
  ring

def payment (z : Fin b → Grid 2) : ℝ := ∏ k, price (z k)

theorem payment_nonneg (z : Fin b → Grid 2) : 0 ≤ payment z :=
  prod_nonneg (fun _ _ ↦ price_nonneg _)

theorem payment_sum : ∑ z : Fin b → Grid 2, payment z = L ^ b := by
  unfold payment
  rw [← Fintype.prod_sum (fun (_ : Fin b) ↦ price)]
  simp only [price_sum, prod_const, card_univ, Fintype.card_fin]

omit [Fintype A] in
theorem payment_eq (g : A → Word b) (u : Quad A) :
    payment (delta g u) = value g u * exp (-log (3 / 2 : ℝ) * countOdd (delta g u)) := by
  unfold payment price value countOdd
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
  congr 1
  apply prod_congr rfl
  intro k _
  exact ker_eq g u k

def weightLine (g : A → Word b) (u : Quad A) : ℝ :=
  (1 + log (3 / 2 : ℝ) * ((b : ℝ) * mu - countOdd (delta g u))) * value g u

omit [Fintype A] in
theorem weight_payment (g : A → Word b) (u : Quad A) :
    weightLine g u ≤ exp ((b : ℝ) * mu * log (3 / 2 : ℝ)) * payment (delta g u) := by
  rw [weightLine, payment_eq, mul_left_comm (exp _), ← exp_add, mul_comm _ (value g u), add_comm 1]
  apply mul_le_mul_of_nonneg_left _ (value_nonneg g u)
  convert add_one_le_exp (log (3 / 2 : ℝ) * ((b : ℝ) * mu - countOdd (delta g u))) using 2
  ring

def penalty (b : ℕ) : ℝ := 1 + log (3 / 2 : ℝ) * ((b : ℝ) * mu)

theorem penalty_pos (b : ℕ) : 0 < penalty b := by
  have h1 : 0 < log (3 / 2 : ℝ) := log_pos (by norm_num)
  have h2 := mu_pos
  unfold penalty
  positivity

omit [Fintype A] in
theorem weight_penalty (g : A → Word b) (u : Quad A) :
    weightLine g u ≤ penalty b * value g u := by
  apply mul_le_mul_of_nonneg_right _ (value_nonneg _ _)
  have he : 0 ≤ countOdd (delta g u) := sum_nonneg (fun _ _ ↦ oddStep_nonneg _)
  have hl : 0 ≤ log (3 / 2 : ℝ) := log_nonneg (by norm_num)
  unfold penalty
  linarith [mul_nonneg hl he]

end TruthMines.Results.FourGap
