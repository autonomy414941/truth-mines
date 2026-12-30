module

public import TruthMines.Results.DworkWalks.Statement
import TruthMines.Results.DworkWalks.Moment
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Evaluation of the least-residue moment over the integers. -/

public section

namespace TruthMines.Results.DworkWalks

open Finset

variable {p : ℕ} [Fact p.Prime]

theorem residue_sum (F : ℕ → ℤ) :
    (∑ a : ZMod p, F a.val) = ∑ i ∈ range p, F i := by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  have hv : Function.Bijective (fun i : Fin p => (i.val : ZMod p)) := by
    constructor
    · intro i j hij
      have e := congrArg ZMod.val hij
      rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at e
      exact Fin.ext e
    · intro i
      exact ⟨⟨i.val, i.val_lt⟩, ZMod.natCast_zmod_val i⟩
  refine Fintype.sum_bijective _ hv _ _ fun i => ?_
  rw [ZMod.val_natCast_of_lt i.isLt]

theorem range_first (n : ℕ) :
    2 * (∑ i ∈ range n, (i : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linear_combination ih

theorem range_second (n : ℕ) :
    6 * (∑ i ∈ range n, (i : ℤ) ^ 2) =
      (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linear_combination ih

theorem variance :
    12 * ((p : ℤ) * (∑ a : ZMod p, (a.val : ℤ) ^ 2) -
      (∑ a : ZMod p, (a.val : ℤ)) ^ 2) = (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - 1) := by
  rw [residue_sum (p := p) (fun i => (i : ℤ) ^ 2),
      residue_sum (p := p) (fun i => (i : ℤ))]
  have he := congrArg (fun x : ℤ => x ^ 2) (range_first p)
  linear_combination 2 * (p : ℤ) * range_second p - 3 * he

theorem residue_moment (D : ZMod p → ℤ) (hD : (∑ i, D i) = 0) :
    12 * (∑ u, ∑ b, walk D u b ^ 2) =
      (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - 1) * ∑ i, D i ^ 2 := by
  unfold walk
  rw [moment_eq D _ hD, ← mul_assoc, variance]

end TruthMines.Results.DworkWalks
