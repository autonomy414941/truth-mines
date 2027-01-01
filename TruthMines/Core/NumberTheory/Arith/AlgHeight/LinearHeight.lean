-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Operations
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Rational
import TruthMines.Core.NumberTheory.Arith.AlgHeight.Int
import Mathlib.Tactic.Linarith

/-!
# Linearly growing absolute logarithmic height

The native absolute height is the common sequence condition. For rational
sequences its equivalent integer-representative formulation permits
unreduced numerators and denominators; no second height predicate is
needed. Arithmetic closure uses the existing height operations.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

open Filter Real

/-- At most linear growth of absolute logarithmic height. -/
def LinearHeight {K : Type} [Field K] [CharZero K] (u : ℕ → K) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, height (u n) ≤ B * n

namespace LinearHeight

variable {K : Type} [Field K] [CharZero K] {u v : ℕ → K}

/-- Constant sequences have at most linear height. -/
theorem const (a : K) : LinearHeight (fun _ : ℕ => a) := by
  refine ⟨height a, height_nonneg _, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact le_mul_of_one_le_right (height_nonneg _) (by exact_mod_cast hn)

variable [Algebra.IsAlgebraic ℚ K]

theorem neg (hu : LinearHeight u) : LinearHeight (fun n => -u n) := by
  obtain ⟨B,hB,h⟩ := hu
  exact ⟨B,hB,h.mono fun n hn => by simpa only [height_neg] using hn⟩

theorem inv (hu : LinearHeight u) : LinearHeight (fun n => (u n)⁻¹) := by
  obtain ⟨B,hB,h⟩ := hu
  exact ⟨B,hB,h.mono fun n hn => by simpa only [height_inv] using hn⟩

theorem mul (hu : LinearHeight u) (hv : LinearHeight v) :
    LinearHeight (fun n => u n * v n) := by
  obtain ⟨B,hB,h⟩ := hu
  obtain ⟨C,hC,k⟩ := hv
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  filter_upwards [h,k] with n hn kn
  exact (height_mul_le ..).trans (by rw [add_mul]; exact add_le_add hn kn)

theorem add (hu : LinearHeight u) (hv : LinearHeight v) :
    LinearHeight (fun n => u n + v n) := by
  obtain ⟨B,hB,h⟩ := hu
  obtain ⟨C,hC,k⟩ := hv
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨B+C+log 2,add_nonneg (add_nonneg hB hC) h2,?_⟩
  filter_upwards [h,k,eventually_ge_atTop (1 : ℕ)] with n hn kn hn1
  have he : log 2 ≤ log 2 * n := le_mul_of_one_le_right h2 (by exact_mod_cast hn1)
  refine (height_add_le ..).trans ?_
  rw [add_mul,add_mul]
  linarith

theorem sub (hu : LinearHeight u) (hv : LinearHeight v) :
    LinearHeight (fun n => u n - v n) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem div (hu : LinearHeight u) (hv : LinearHeight v) :
    LinearHeight (fun n => u n / v n) := by
  simpa only [div_eq_mul_inv] using hu.mul hv.inv

theorem square (hu : LinearHeight u) : LinearHeight (fun n => (u n)^2) := by
  simpa only [sq] using hu.mul hu

end LinearHeight

private theorem intHeight_le_exp {x : ℤ} {H : ℝ} (hH : 0 ≤ H)
    (hx : ‖x‖ ≤ exp H) : height (x : ℚ) ≤ H := by
  rw [height_intCast ℚ]
  exact (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp hH) hx)

/-- Exponentially bounded integer sequences have linearly growing height
when regarded as rational numbers. -/
theorem LinearHeight.of_int {p : ℕ → ℤ} {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ᶠ n in atTop, ‖p n‖ ≤ exp (B * n)) :
    LinearHeight (fun n => (p n : ℚ)) := by
  exact ⟨B,hB,hp.mono fun n hn => intHeight_le_exp (mul_nonneg hB (Nat.cast_nonneg n)) hn⟩

/-- Linear rational height is equivalent to the existence of eventually
exponentially bounded integer representatives. The representatives need
not be reduced, and the bounding exponent is allowed to change. -/
theorem linearHeight_iff_representatives {u : ℕ → ℚ} :
    LinearHeight u ↔ ∃ (B : ℝ), 0 ≤ B ∧ ∃ (p d : ℕ → ℤ), ∀ᶠ n in atTop,
      d n ≠ 0 ∧ (p n : ℚ) = d n * u n ∧
        ‖p n‖ ≤ exp (B * n) ∧ ‖d n‖ ≤ exp (B * n) := by
  constructor
  · rintro ⟨B,hB,h⟩
    refine ⟨B,hB,fun n => (u n).num,fun n => (u n).den,?_⟩
    filter_upwards [h] with n hn
    have hd := (u n).den_pos
    have hb := height_rat_num_den_bounds (u n)
    have he := Real.exp_le_exp.mpr hn
    refine ⟨by positivity,?_,?_,by rw [Int.norm_natCast]; exact hb.2.trans he⟩
    · rw [Int.cast_natCast,Rat.den_mul_eq_num]
    · simpa only [Int.norm_eq_abs,Nat.cast_natAbs,Int.cast_abs] using hb.1.trans he
  · rintro ⟨B,hB,p,d,h⟩
    refine ⟨B+B,add_nonneg hB hB,?_⟩
    filter_upwards [h] with n hn
    obtain ⟨hd,he,hp,hq⟩ := hn
    have hd' : (d n : ℚ) ≠ 0 := by exact_mod_cast hd
    have hu : u n = (p n : ℚ) / (d n : ℚ) :=
      (eq_div_iff hd').2 (by simpa [mul_comm] using he.symm)
    have hBn : 0 ≤ B * n := mul_nonneg hB (Nat.cast_nonneg _)
    rw [hu]
    calc
      height ((p n : ℚ) / (d n : ℚ)) ≤ height (p n : ℚ) + height (d n : ℚ) :=
        height_div_le _ _
      _ ≤ B * n + B * n := add_le_add (intHeight_le_exp hBn hp) (intHeight_le_exp hBn hq)
      _ = (B + B) * n := by rw [add_mul]

end TruthMines.Core.NumberTheory.Arith
