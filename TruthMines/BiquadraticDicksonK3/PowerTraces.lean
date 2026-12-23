module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Power traces without denominator growth in the certificates

For r + r⁻¹ = a/m use the second-kind recurrence U₀=0, U₁=1,
Uₙ₊₂=aUₙ₊₁-m²Uₙ. Its norm identity controls the square class of
the discriminant for every positive power, even after a change of
the coefficient field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

variable {R : Type*} [CommRing R]

def seq (a m : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n+2 => a * seq a m (n+1) - m^2 * seq a m n

theorem seq_step (a m : R) (n : ℕ) :
    seq a m (n+2) = a * seq a m (n+1) - m^2 * seq a m n := by rw [seq]

def powerNumer (a m : R) (n : ℕ) : R := 2*seq a m (n+1) - a*seq a m n

def delta (a m : R) := a^2 - 4*m^2

theorem seq_norm (a m : R) (n : ℕ) :
    seq a m (n+1)^2 - a*seq a m (n+1)*seq a m n + m^2*seq a m n^2 = (m^n)^2 := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    rw [seq_step a m n, pow_succ m]
    linear_combination m^2*ih

theorem discriminant_power (a m : R) (n : ℕ) :
    delta (powerNumer a m n) (m^n) = delta a m * seq a m n ^ 2 := by
  unfold delta powerNumer
  linear_combination 4 * seq_norm a m n

theorem seq_zero (a : R) (n : ℕ) : seq a 0 (n+1) = a^n := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    rw [seq_step a 0 n, ih, pow_succ' a n, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero]

theorem numer_rec (a m : R) (n : ℕ) :
    powerNumer a m (n+2) = a * powerNumer a m (n+1) - m^2 * powerNumer a m n := by
  unfold powerNumer
  rw [seq_step a m (n+1), seq_step a m n]
  ring

variable {K : Type*} [Field K]

def powerTrace (a m : K) (n : ℕ) := powerNumer a m n / m^n

theorem power_delta (a m : K) (hm : m ≠ 0) (n : ℕ) :
    powerTrace a m n ^ 2 - 4 = delta a m * (seq a m n / m^n)^2 := by
  unfold powerTrace
  rw [div_pow, div_pow, ← mul_div_assoc]
  have hd := discriminant_power a m n
  unfold delta at hd ⊢
  field_simp
  linear_combination hd

theorem power_formula {a m r : K} (hm : m ≠ 0) (hr : r ≠ 0)
    (he : r + r⁻¹ = a / m) (n : ℕ) : powerTrace a m n = r^n + (r^n)⁻¹ := by
  unfold powerTrace
  rw [div_eq_iff (pow_ne_zero n hm)]
  have ha := (eq_div_iff hm).mp he
  induction n using Nat.twoStepInduction with
  | zero => simp [powerNumer, seq, one_add_one_eq_two]
  | one => simpa [powerNumer, seq, two_mul] using ha.symm
  | more n ih ih' =>
    rw [numer_rec, ih', ih, ← ha, pow_succ r (n+1), pow_succ r n,
      pow_succ m (n+1), pow_succ m n]
    field_simp
    ring

end Sample


end TruthMines.BiquadraticDicksonK3
