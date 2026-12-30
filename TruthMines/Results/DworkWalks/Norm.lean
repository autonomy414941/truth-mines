module

public import TruthMines.Results.DworkWalks.Statement
import TruthMines.Results.DworkWalks.Residues
import TruthMines.Results.DworkWalks.Doubling
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An upper bound on the second moment from the doubling relation. -/

public section

namespace TruthMines.Results.DworkWalks

open Finset

variable {p : ℕ} [Fact p.Prime]

theorem two_unit (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have lt : 2 < p := by
    have := (Fact.out : p.Prime).one_lt
    omega
  have h : (2 : ZMod p).val = 2 := by
    simpa using (ZMod.val_natCast_of_lt lt)
  intro he
  rw [he, ZMod.val_zero] at h
  omega

theorem constant_zero (D : ZMod p → ℤ) (hD : (∑ i, D i) = 0) (b : ZMod p) :
    walk D 0 b = 0 := by
  simp only [walk, transform, zero_mul, zero_add, ← sum_mul, hD]

theorem shift_sum (D : ZMod p → ℤ) (u : ZMod p) :
    (∑ b, walk D u (b + shift p) ^ 2) = ∑ b, walk D u b ^ 2 :=
  Equiv.sum_comp (Equiv.addRight (shift p)) (fun b => walk D u b ^ 2)

theorem double_sum (hp : p ≠ 2) (D : ZMod p → ℤ) :
    (∑ u, ∑ b, walk D (2 * u) (2 * b) ^ 2) = ∑ u, ∑ b, walk D u b ^ 2 := by
  let e := Equiv.mulLeft₀ (2 : ZMod p) (two_unit hp)
  refine Fintype.sum_equiv e _ _ fun u => ?_
  exact Equiv.sum_comp e (fun b => walk D (2 * u) b ^ 2)

theorem row_upper (hp : p ≠ 2) (D : ZMod p → ℤ) {h : ℤ} (hD : (∑ i, D i) = 0)
    (hb : Bounded D h) (u : ZMod p) :
    (∑ b, (walk D u b ^ 2 + walk D u (b + shift p) ^ 2 +
        walk D (2 * u) (2 * b) ^ 2)) +
      (if u = 0 then (p : ℤ) * (2 * ((p : ℤ) * h) ^ 2) else 0) ≤
        (p : ℤ) * (2 * ((p : ℤ) * h) ^ 2) := by
  by_cases hu : u = 0
  · subst u
    simp [constant_zero D hD]
  rw [ite_eq_right hu, add_zero]
  calc
    _ ≤ ∑ _b : ZMod p, 2 * ((p : ℤ) * h) ^ 2 := by
      refine sum_le_sum fun b _ => ?_
      have hs := hb (2 * u) (2 * b)
      rw [double_walk hp D hD] at hs ⊢
      exact two_squares (hb _ _) (hb _ _) hs
    _ = _ := by simp [ZMod.card]

theorem moment_upper (hp : p ≠ 2) (D : ZMod p → ℤ) {h : ℤ} (hD : (∑ i, D i) = 0)
    (hb : Bounded D h) :
    3 * (∑ u, ∑ b, walk D u b ^ 2) + (p : ℤ) * (2 * ((p : ℤ) * h) ^ 2) ≤
      (p : ℤ) * ((p : ℤ) * (2 * ((p : ℤ) * h) ^ 2)) := by
  have hu := sum_le_sum (s := (univ : Finset (ZMod p))) fun u _ =>
    row_upper hp D hD hb u
  simp only [sum_add_distrib, shift_sum, double_sum hp] at hu
  simp [ZMod.card] at hu
  linarith only [hu]

theorem norm_le (hp : p ≠ 2) (D : ZMod p → ℤ) {h : ℤ} (hD : (∑ i, D i) = 0)
    (hb : Bounded D h) :
    ((p : ℤ) + 1) * (∑ i, D i ^ 2) ≤ 8 * (p : ℤ) * h ^ 2 := by
  have hp1 : 1 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht : 0 < (p : ℤ) ^ 2 * ((p : ℤ) - 1) :=
    mul_pos (by positivity) (sub_pos.mpr hp1)
  apply le_of_mul_le_mul_left _ ht
  linear_combination 4 * moment_upper hp D hD hb - residue_moment D hD

end TruthMines.Results.DworkWalks
