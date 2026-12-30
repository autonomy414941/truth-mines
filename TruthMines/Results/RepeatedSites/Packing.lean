module

public import TruthMines.Results.RepeatedSites.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

noncomputable section

namespace TruthMines.Results.RepeatedSites

open Finset
open scoped BigOperators Classical

private theorem link (n k : ℕ) (L : ℝ) (hL : 0 < L) :
    (n.choose k : ℝ) ≤ Real.exp (n / L) * L ^ k := by
  refine (Nat.choose_le_pow_div (α := ℝ) k n).trans ?_
  calc
    _ = ((n / L) ^ k / (k.factorial : ℝ)) * L ^ k := by
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) k)
      (by positivity)

theorem payload_bound : Claim.payload := by
  intro J _ _ n q k hk
  let L : ℝ := Fintype.card J
  have hL : 0 < L := Nat.cast_pos.mpr Fintype.card_pos
  have he : Real.exp (n / L) ^ Fintype.card J = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    change Real.exp (L * (n / L)) = _
    congr 1
    field_simp
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, hk, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hall (s : Finset J) :
      (∏ j ∈ s, (n.choose (k j) : ℝ)) ≤ ∏ j ∈ s, Real.exp (n / L) * L ^ k j := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [prod_insert hj, prod_insert hj]
      exact mul_le_mul (link n (k j) L hL) ih (by positivity) (by positivity)
  refine (hall univ).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, he, prod_pow_eq_pow_sum, hk, mul_pow]

private theorem finish (m : ℕ) (hm : 0 < m) {T : Shape} {r u : ℕ}
    (h : Chop (2 * m) T r u) (hsize : r + u * m ≤ T.slots) :
    ∃ x k, Chop (2 * m) T x k ∧ x < m ∧ x + k * m ≤ T.slots := by
  by_cases hr : r < m
  · exact ⟨r, u, h, hr, hsize⟩
  refine ⟨0, u + 1, h.close (by omega), hm, ?_⟩
  rw [add_mul, one_mul]
  omega

theorem cutting_bound : Claim.cutting := by
  intro m hm T
  induction T with
  | slot =>
    apply finish m hm (Chop.slot (by omega))
    simp [Shape.slots]
  | fork l r hl hr =>
    obtain ⟨x, u, L, hx, hs⟩ := hl
    obtain ⟨y, v, R, hy, ht⟩ := hr
    apply finish m hm (L.join R (by omega))
    rw [add_mul, Shape.slots]
    omega

end TruthMines.Results.RepeatedSites
