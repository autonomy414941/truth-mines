module

public import TruthMines.EvenSums.Repeated

/-!
# Absorbing all repeated entries into a lower-order cardinality term
-/

@[expose] public section

noncomputable section

namespace TruthMines.EvenSums

open Finset Function Real
open scoped Classical

variable {A : Type} [Fintype A] {a s : ℕ}

theorem absorb_power (hs : 1 ≤ s) {d x : ℝ} (hd : 0 ≤ d) :
    d * x^(2*s-2) ≤ x^(2*s) + d^s := by
  have he : x^(2*s-2) = (x^2)^(s-1) := by rw [← pow_mul, Nat.mul_sub, mul_one]
  rw [he, pow_mul]
  rcases le_total d (x^2) with h|h
  · have hh := mul_le_mul_of_nonneg_right h (pow_nonneg (sq_nonneg x) (s-1))
    rw [← pow_succ', Nat.sub_add_cancel hs] at hh
    exact hh.trans (le_add_of_nonneg_right (pow_nonneg hd _))
  · have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg x) h (s-1)) hd
    rw [← pow_succ', Nat.sub_add_cancel hs] at hh
    exact hh.trans (le_add_of_nonneg_left (pow_nonneg (sq_nonneg _) _))

theorem absorb_bad (hs : 1 ≤ s) (f : A → Word a) {d : ℝ} (hd : 0 ≤ d) :
    d * (bad s f).card ≤
      energy s f + (d * ((2*s:ℕ):ℝ)^2 * Fintype.card A)^s := by
  let k := d * ((2*s:ℕ):ℝ)^2 * Fintype.card A
  have hk : 0 ≤ k := by unfold k; positivity
  apply le_of_mul_le_mul_left _ (volume_pos s a)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (bad_bound s f) hd).trans ?_
  have hi := sum_le_sum (s := (univ : Finset (Points s a))) (fun t _ ↦
    absorb_power (x := ‖amp f t‖) hs hk)
  rw [← mul_sum, sum_add_distrib, ← fourier, sum_const, card_univ, nsmul_eq_mul, card_points] at hi
  rw [prev]
  unfold k at hi
  linarith

end TruthMines.EvenSums
