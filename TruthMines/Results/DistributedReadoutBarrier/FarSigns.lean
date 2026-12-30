module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The choice of parity signs

Giving a factor of four to each satisfied row gives a bound valid for any
incidence table with these dimensions. No decoding assumption is needed.
-/

open Finset
namespace TruthMines.Results.DistributedReadoutBarrier

variable {n : ℕ}

private def score (p : Slot n → Wire n) (x : Input n) (c : Row n → Fin 2) : ℕ :=
  ∏ r, if parity p x r = c r then 4 else 1

private theorem score_total (p : Slot n → Wire n) (x : Input n) :
    ∑ c, score p x c = 5 ^ (16*n) := by
  unfold score
  rw [← Fintype.prod_sum (κ := fun _ : Row n => Fin 2)
    (fun r b => if parity p x r = b then (4 : ℕ) else 1)]
  have h (b : Fin 2) : (∑ j : Fin 2, if b = j then (4 : ℕ) else 1) = 5 := by
    rw [Fin.sum_univ_two]
    fin_cases b <;> decide
  simp_rw [h, prod_const, card_univ, Row, Fintype.card_fin]

private theorem score_power (p : Slot n → Wire n) (x : Input n) (c : Row n → Fin 2) :
    score p x c = 4 ^ (16*n - (Instance.mk p c).violations x) := by
  have a := card_filter_add_card_filter_not (s := (univ : Finset (Row n)))
    (fun r => parity p x r = c r)
  simp only [card_univ, Row, Fintype.card_fin] at a
  have h (r : Row n) : (Instance.mk p c).bit x r ≠ 0 ↔ ¬parity p x r = c r := by
    unfold Instance.bit
    split <;> simp_all
  unfold score Instance.violations
  rw [Finset.prod_ite, prod_const, prod_const, one_pow, mul_one]
  simp_rw [h]
  congr 1
  exact (Nat.eq_sub_of_add_eq a)

public theorem far_signs (hn : 0 < n) (p : Slot n → Wire n) :
    ∃ c : Row n → Fin 2, ∀ x : Input n, n ≤ (Instance.mk p c).violations x := by
  have lt : (∑ c, ∑ x, score p x c) < ∑ _c : Row n → Fin 2, 4^(15*n) := by
    rw [sum_comm]
    simp only [score_total, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Input, Wire, Row,
      Fintype.card_fun, Fintype.card_fin]
    rw [pow_mul, pow_mul (5:ℕ), pow_mul (2:ℕ) 16, pow_mul (4:ℕ), ← mul_pow, ← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  by_contra! bad
  refine not_le_of_gt lt (sum_le_sum (fun c _ => ?_))
  obtain ⟨x,hx⟩ := bad c
  apply le_trans _ (single_le_sum (f := fun x => score p x c)
    (fun _ _ => Nat.zero_le _) (mem_univ x))
  rw [score_power]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end TruthMines.Results.DistributedReadoutBarrier
