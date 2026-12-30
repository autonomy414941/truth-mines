module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Cycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
/-! Cancellation of internal checks and complementary reports on every odd program. -/

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section
namespace ParityCycle

variable {n d : ℕ} [NeZero n]


public theorem odd_one (n : ℕ) [NeZero n] : (∑ i, oneSign n i) = 1 := by
  simp [oneSign]

public theorem odd_residual (r x : Bits n) : (∑ i, residual r x i) = ∑ i, r i := by
  have he : (∑ i : Fin n, x (i + 1)) = ∑ i, x i := Equiv.sum_comp (Equiv.addRight 1) x
  simp only [residual, sum_add_distrib, sum_sub_distrib, he, sub_self, add_zero]

public theorem sum_paths (hd : d ≤ n) (r : Bits n) (i : Fin n) :
    paths d r (i,false) + paths d r (i,true) = ∑ j, r j := by
  have hs (t : Fin n) : (t.val : Fin n) = t := Fin.cast_val_eq_self t
  have he := Fin.sum_univ_eq_sum_range (fun j => r (i + (j : Fin n))) n
  simp only [hs] at he
  simp only [paths, arc, Bool.false_eq_true, ite_false, ite_true]
  rw [sum_range_add_sum_Ico _ hd, ← he]
  exact Equiv.sum_comp (Equiv.addLeft i) r

private theorem short (d : ℕ) (r x : Bits n) (i : Fin n) :
    paths d (residual r x) (i,false) = reports d (paths d r) x (i,false) := by
  have he := sum_range_sub (fun j => x (i + (j : Fin n))) d
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, ← add_assoc] at he
  simp only [paths, reports, arc, Bool.false_eq_true, ite_false, residual, sum_add_distrib]
  rw [he]

public theorem executed (hd : d ≤ n) (r x : Bits n) :
    reports d (paths d r) x = paths d (residual r x) := by
  funext p
  obtain ⟨i,b⟩ := p
  cases b
  · exact (short d r x i).symm
  have hx := sum_paths hd (residual r x) i
  rw [odd_residual, ← sum_paths hd r i, short] at hx
  have hp (a b c t : Fin 2) (he : a + t + c = a + b) : b + t = c := by
    revert a b c t
    decide
  exact hp _ _ _ _ hx

private theorem pair_count (a b t : Fin 2) (he : a+b = 1) :
    (b+t).val + (a+t).val = 1 := by
  revert a b t
  decide

public theorem pair_rejects (hd : d ≤ n) {r : Bits n} (hr : (∑ i, r i) = 1) (x : Bits n)
    (i : Fin n) : ∑ b, (reports d (paths d r) x (i,b)).val = 1 := by
  rw [Fintype.sum_bool]
  exact pair_count _ _ _ ((sum_paths hd r i).trans hr)

public theorem rejects_exact (hd : d ≤ n) {r : Bits n} (hr : (∑ i, r i) = 1) (x : Bits n) :
    rejects (reports d (paths d r) x) = n := by
  unfold rejects
  rw [Fintype.sum_prod_type]
  simp only [pair_rejects hd hr]
  simp

public theorem paths_zero (d n : ℕ) [NeZero n] : paths d (0 : Bits n) = 0 := by
  funext p
  simp [paths]

end ParityCycle
end
end TruthMines.Results.DistributedReadoutBarrier
