module

public import Mathlib.Data.Nat.Log
public import TruthMines.Results.LocalDegeneracy.Lists

/-!
# Logarithmic savings under a stretched exponential maximum degree bound
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

open TruthMines.Core.Combinatorics SimpleGraph

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d n k : ℕ}

/-- An integer form of Bradač, Fox, Steiner, Sudakov and Zhang, Problem 6.2.
Here Δ ≤ 2^n and n ≤ d^(k/(k+1)), with any fixed k. -/
theorem colorable_proof (hn : 0 < n) (power : n^(k+1) ≤ d^k) (large : 2^(11*(k+1)) ≤ d)
    (deg : Degenerate G d) (tri : G.CliqueFree 3) (delta : G.maxDegree ≤ 2^n) :
    G.Colorable ((1408*(k+1)*d) / Nat.log 2 d) := by
  let t := Nat.log 2 d
  let r := t/(11*(k+1))
  have hd : 0 < d := lt_of_lt_of_le (by positivity) large
  have hp : 0 < 11*(k+1) := by positivity
  have big : 11*(k+1) ≤ t := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) large
  have hr : 0 < r := Nat.div_pos big hp
  have size : n * 2^(11*r) ≤ d := by
    apply (Nat.pow_le_pow_iff_left (by omega : k+1 ≠ 0)).mp
    rw [mul_pow, ← pow_mul, pow_succ d]
    have bound : 11*r*(k+1) ≤ t := by
      rw [mul_right_comm]
      exact Nat.mul_div_le t _
    exact Nat.mul_le_mul power ((Nat.pow_le_pow_right (by decide) bound).trans
      (Nat.pow_log_le_self _ hd.ne'))
  have cost : 64*d/r ≤ (1408*(k+1)*d)/t := by
    apply (Nat.le_div_iff_mul_le (hp.trans_le big)).mpr
    have le : t ≤ 22*(k+1)*r := by
      have hh : t < 11*(k+1)*(r+1) := Nat.lt_mul_div_succ t hp
      nlinarith only [hh, Nat.mul_le_mul_left (11*(k+1)) hr]
    calc
      _ ≤ 64*d/r * (22*(k+1)*r) := Nat.mul_le_mul_left _ le
      _ = 22*(k+1)*(64*d/r*r) := by ring
      _ ≤ 22*(k+1)*(64*d) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self (64*d) r)
      _ = _ := by ring
  let q := (1408*(k+1)*d)/t
  obtain ⟨c, _⟩ := list_coloring_proof (fun _ => (univ : Finset (Fin q))) hn hr size deg tri delta
    (fun _ => by simpa [q] using cost)
  exact ⟨c⟩

end TruthMines.Results.LocalDegeneracy
