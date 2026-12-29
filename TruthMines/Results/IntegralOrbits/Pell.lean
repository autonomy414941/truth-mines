module

public import TruthMines.Results.IntegralOrbits.Chain
public import Mathlib.NumberTheory.PellMatiyasevic

/-!
# Integral arguments in a Pell progression

Write N for the largest root. Putting x = N+(2N−1)u² makes
2x−1 = (2N−1)v² whenever v²−2u² = 1. We take v+u√2 to be a
positive power of 3+2√2 and keep an exponential upper bound on x.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralOrbits

theorem three : 1 < (3:ℕ) := by decide

def u (k : ℕ) : ℤ := 2 * (Pell.yn three (k+1) : ℤ)
def v (k : ℕ) : ℤ := Pell.xn three (k+1)

lemma pell (k : ℕ) : v k ^ 2 - 2*u k ^ 2 = 1 := by
  let y : ℤ := Pell.yn three (k+1)
  have he : v k * v k - 8*y*y = 1 := Pell.pell_eqz three (k+1)
  change v k ^ 2 - 2*(2*y)^2 = 1
  linear_combination he

lemma u_pos (k : ℕ) : 0 < u k := by
  have h := Pell.yn_ge_n three (k+1)
  have hp : 0 < Pell.yn three (k+1) := by omega
  unfold u
  positivity

lemma v_pos (k : ℕ) : 0 < v k := by
  unfold v
  exact_mod_cast Pell.x_pos three (k+1)

lemma u_strict : StrictMono u := by
  intro i j h
  exact mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr
    (Pell.strictMono_y three (Nat.succ_lt_succ h))) (by decide : (0:ℤ) < 2)

lemma u_size (k : ℕ) : u k ≤ 2*6^k := by
  have h : Pell.yn three (k+1) ≤ 6^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      have he := Pell.yn_succ_succ three k
      exact (Nat.le.intro he).trans (Nat.mul_le_mul_left 6 ih)
  unfold u
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by decide : (0:ℤ) ≤ 2)

def last (g : ℕ) := (2:ℤ)^(2*g)

def gap (g : ℕ) := 2*last g-1

def arg (g k : ℕ) := last g + gap g * u k ^ 2

lemma last_one (g : ℕ) : 1 ≤ last g := one_le_pow₀ (by decide : (1:ℤ) ≤ 2)

lemma gap_pos (g : ℕ) : 0 < gap g := by unfold gap; linarith [last_one g]

lemma arg_strict (g : ℕ) : StrictMono (arg g) := by
  intro i j hij
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (u_strict hij) (u_pos i).le (by decide : 2 ≠ (0:ℕ))) (gap_pos g)) _

lemma arg_min (g k : ℕ) : 2^(2*g+1) ≤ arg g k := by
  rw [pow_succ]
  have h := le_mul_of_one_le_right (gap_pos g).le (one_le_pow₀ (show 1 ≤ u k from u_pos k) (n := 2))
  change last g * 2 ≤ last g + gap g * u k ^ 2
  unfold gap at *
  linarith [last_one g]

lemma arg_pos (g k : ℕ) : 0 < arg g k :=
  lt_of_lt_of_le (by positivity) (arg_min g k)

lemma arg_max (g k : ℕ) : arg g k ≤ (36*last g)^(k+1) := by
  have hn := last_one g
  have hm : 36 ≤ 36*last g := by omega
  have he : (2*(6:ℤ)^k)^2 = 4*36^k := by rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (u_pos k).le (u_size k) 2)
    (gap_pos g).le
  rw [he] at hu
  rw [pow_succ']
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by decide) hm k) (by omega))
  unfold arg gap
  unfold gap at hu
  nlinarith [one_le_pow₀ (by decide : (1:ℤ) ≤ 36) (n := k)]

end IntegralOrbits
