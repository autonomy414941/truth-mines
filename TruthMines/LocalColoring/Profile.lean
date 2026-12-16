module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The ball-size recurrence and its leading term

One step of the recurrence keeps the whole preceding profile and adds
increments from every second radius. The explicit estimate uses the
trapezoid bound for a monomial on an interval of length two.
-/

@[expose] public section

namespace TruthMines.LocalColoring

/-- Ceiling of (a+1)m/a for a positive. -/
def gain (a m : ℕ) := ((a+1)*m) ⌈/⌉ a

lemma gain_le {a m n : ℕ} (ha : 0 < a) : gain a m ≤ n ↔ (a+1)*m ≤ a*n :=
  ceilDiv_le_iff_le_mul ha

/-- Lower bound contributed by the vertices outside the recursive set. -/
def layers (a : ℕ) (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | j+2 => layers a p j + gain a (p j)

/-- Lower bound for a ball of radius j when the chromatic number
exceeds d*a+1 and the local number is at most a+1. -/
def profile (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, j => max (2*j+1) ((a+2)*((j+2)/3))
  | d+2, j => profile a (d+1) j + layers a (profile a (d+1)) j

private lemma trapezoid (j d : ℕ) :
    (j+2)^(d+1) ≤ j^(d+1) + (d+1)*(j^d+(j+2)^d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁ := Nat.mul_le_mul_left (j+1) ih
    have h₂ := Nat.mul_le_mul_left (d+1) (Nat.pow_le_pow_left (show j ≤ j+2 by omega) d)
    simp only [pow_succ] at h₁ ⊢
    nlinarith only [h₁, h₂]

private lemma layers_power {a B C d : ℕ} (ha : 0 < a) {p : ℕ → ℕ}
    (hp : ∀ j, C*j^(d+1) ≤ B*p j) (j : ℕ) :
    (a+1)*C*j^(d+2) ≤ 2*a*(d+2)*B*layers a p j + (a+1)*C*(d+2)*j^(d+1) := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [layers, mul_zero, zero_add, one_pow, one_pow, mul_one, mul_one]
    exact Nat.le_mul_of_pos_right _ (by omega)
  | more j ih _ =>
    have h₁ := Nat.mul_le_mul_left ((a+1)*C) (trapezoid j (d+1))
    have h₂ := Nat.mul_le_mul_left (2*(d+2)*B)
      ((gain_le (m := p j) ha).mp le_rfl)
    have h₃ := Nat.mul_le_mul_left (2*(d+2)*(a+1)) (hp j)
    rw [layers]
    nlinarith only [ih, h₁, h₂, h₃]

private lemma profile_power_succ {a : ℕ} (ha : 0 < a) (d j : ℕ) :
    2*(a+1)^d*j^(d+1) ≤ (2*a)^d*(d+1).factorial*profile a (d+1) j := by
  induction d generalizing j with
  | zero =>
    simp only [Nat.zero_add, pow_zero, mul_one, pow_one, Nat.factorial_one, one_mul, profile]
    exact le_trans (by omega : 2*j ≤ 2*j+1) (le_max_left _ _)
  | succ d ih =>
    have h₁ := layers_power (d := d) ha ih j
    have h₂ := Nat.mul_le_mul_left ((a+1)*(d+2)) (ih j)
    have h₃ := Nat.mul_le_mul_right ((d+2)*(2*a)^d*(d+1).factorial*profile a (d+1) j)
      (show a+1 ≤ 2*a by omega)
    rw [profile, Nat.factorial_succ (d+1), pow_succ (a+1) d, pow_succ (2*a) d]
    nlinarith only [h₁, h₂, h₃]

theorem profile_power {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (j : ℕ) :
    2*(a+1)^(d-1)*j^d ≤ (2*a)^(d-1)*d.factorial*profile a d j := by
  cases d with
  | zero => omega
  | succ d => exact profile_power_succ ha d j

end TruthMines.LocalColoring
