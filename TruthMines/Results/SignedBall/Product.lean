module

public import TruthMines.Results.SignedBall.Dual
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# One exceptional component

On tuples of faces charge the common part M once. On a tuple with
one exceptional face, charge just its relative weight. The sums split
as products even though the exceptional index is not fixed.
-/

@[expose] public section

namespace TruthMines.Results.SignedBall

open Finset

variable {I B : Type} [Fintype I] [DecidableEq I]

noncomputable def charge (M : ℝ) (d r : B → ℝ) (y : I → B) : ℝ :=
  M * (∏ j, d (y j)) + ∑ i, r (y i) * ∏ j ∈ univ.erase i, d (y j)

private theorem separate (i : I) (f g : I → ℝ) :
    (∏ j, if j = i then f j else g j) = f i * ∏ j ∈ univ.erase i, g j := by
  rw [← mul_prod_erase _ _ (mem_univ i), ite_eq_left rfl]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [ite_eq_right (mem_erase.mp hj).1]

private theorem total_one [Fintype B] (d r : B → ℝ) (i : I) :
    (∑ y : I → B, r (y i) * ∏ j ∈ univ.erase i, d (y j)) =
      (∑ z, r z) * (∑ z, d z) ^ (Fintype.card I - 1) := by
  let f (j : I) (z : B) := if j = i then r z else d z
  calc
    _ = ∑ y : I → B, ∏ j, f j (y j) := by
      exact sum_congr rfl fun y _ => (separate i (fun j => r (y j)) (fun j => d (y j))).symm
    _ = ∏ j, ∑ z, f j z := (Fintype.prod_sum f).symm
    _ = _ := by
      simp only [f, sum_ite_irrel, separate, prod_const, card_erase_of_mem (mem_univ _), card_univ]

theorem total_charge [Fintype B] (M : ℝ) (d r : B → ℝ) :
    (∑ y : I → B, charge M d r y) =
      M * (∑ z, d z) ^ Fintype.card I +
      Fintype.card I * ((∑ z, r z) * (∑ z, d z) ^ (Fintype.card I - 1)) := by
  unfold charge
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  have hf := Fintype.prod_sum (fun (_ : I) (z : B) => d z)
  rw [prod_const, card_univ] at hf
  simp only [← hf, total_one, sum_const, card_univ, nsmul_eq_mul]

theorem charge_at (M : ℝ) {d r : B → ℝ} {y : I → B} {i : I}
    (hd : ∀ j, j ≠ i → d (y j) = 1) (hr : ∀ j, j ≠ i → r (y j) = 0) :
    charge M d r y = M * d (y i) + r (y i) := by
  have he : (∏ j ∈ univ.erase i, d (y j)) = 1 :=
    prod_eq_one fun j hj => hd j (mem_erase.mp hj).1
  rw [charge, ← mul_prod_erase _ _ (mem_univ i), sum_eq_single_of_mem i (mem_univ _), he,
    mul_one, mul_one]
  intro j _ hj
  rw [hr j hj, zero_mul]

theorem sum_line {α : Type} (i : I) (S : I → Finset α) (f : α → ℝ) :
    (∑ y ∈ Fintype.piFinset S, f (y i)) =
      (∑ z ∈ S i, f z) * ∏ j ∈ univ.erase i, ((S j).card : ℝ) := by
  let g (j : I) (z : α) : ℝ := if j = i then f z else 1
  calc
    _ = ∑ y ∈ Fintype.piFinset S, ∏ j, g j (y j) := by
      refine sum_congr rfl fun y _ => ?_
      simp only [g, separate, prod_const_one, mul_one]
    _ = ∏ j, ∑ z ∈ S j, g j z := (prod_univ_sum S g).symm
    _ = _ := by
      simp only [g, sum_ite_irrel, separate, sum_const, nsmul_eq_mul, mul_one]

theorem negative_total {B : Type} [Fintype B] (M : ℝ) {d r : B → ℝ}
    (hd : 0 < ∑ z, d z) (hr : (∑ z, r z) < 0) :
    ∃ n : ℕ, (∑ y : Fin (n+1) → B, charge M d r y) < 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (M * (∑ z, d z) / -(∑ z, r z))
  have hs : M * (∑ z, d z) + (↑(n+1 : ℕ) : ℝ) * (∑ z, r z) < 0 := by
    have hg : M * (∑ z, d z) / -(∑ z, r z) < (↑(n+1 : ℕ) : ℝ) :=
      hn.trans (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    have h := (div_lt_iff₀ (neg_pos.mpr hr)).mp hg
    rw [mul_neg] at h
    linarith
  refine ⟨n, ?_⟩
  rw [total_charge, Fintype.card_fin, Nat.add_sub_cancel, pow_succ]
  convert mul_neg_of_neg_of_pos hs (pow_pos hd n) using 1
  ring

end TruthMines.Results.SignedBall
