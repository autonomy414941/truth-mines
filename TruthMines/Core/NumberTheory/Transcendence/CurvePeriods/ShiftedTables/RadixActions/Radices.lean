module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Boxes
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shifts in integer bases

Allow arbitrary digit positions in finitely many integer bases.
The residue of a position modulo 2n has a common denominator of
exponential size, independently of the position and of the number
of shifts occurring in an approximation.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling along_le)

open Core.NumberTheory.Transcendence Filter Finset

abbrev Radix := {b : ℕ // 1 < b}

abbrev Positions := Radix → ℕ → ℕ

namespace Radix

theorem pos (b : Radix) : 0 < b.val := Nat.zero_lt_of_lt b.property

def step (b : Radix) (n : ℕ) : ℕ := b.val ^ (2 * n)

theorem step_pos (b : Radix) (n : ℕ) : 0 < b.step n := pow_pos b.pos _

def clock (b : Radix) (n : ℕ) : ℚ := (b.step n : ℚ)⁻¹

def cost (b : Radix) : ℝ := 2 * Real.log b.val

theorem cost_nonneg (b : Radix) : 0 ≤ b.cost :=
  mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast b.property.le))

theorem step_eq (b : Radix) (n : ℕ) : (b.step n : ℝ) = scale b.cost n := by
  have hb : (0 : ℝ) < b.val := by exact_mod_cast b.pos
  simp only [step, cost, scale, Nat.cast_pow]
  rw [mul_right_comm, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul,
    Real.exp_nat_mul, Real.exp_log hb]

theorem controlled (b : Radix) : LinearHeight b.clock := by
  apply linearHeight_iff_representatives.mpr
  refine ⟨b.cost, b.cost_nonneg, fun _ => 1, fun n => b.step n, Eventually.of_forall fun n => ?_⟩
  have hp := b.step_pos n
  have hstep := b.step_eq n
  unfold scale at hstep
  rw [← hstep]
  simp [clock, hp.ne']
  exact_mod_cast hp

theorem step_ge (b : Radix) (n : ℕ) : scale 1 n ≤ (b.step n : ℝ) := by
  rw [scale, mul_comm, Real.exp_nat_mul, step, Nat.cast_pow, pow_mul]
  have hb : (2 : ℝ) ≤ b.val := by exact_mod_cast b.property
  exact pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_one_lt_d9.le.trans (by nlinarith)) _

theorem small [Sampling] (b : Radix) : complexify b.clock ∈ growth (-1) := by
  apply mem_growth
  apply Eventually.of_forall
  intro n

  rw [complexify_apply, clock, Rat.cast_inv, Rat.cast_natCast, norm_inv,
    Complex.norm_natCast, scale, neg_mul, Real.exp_neg]
  exact inv_anti₀ (scale_pos 1 n) (b.step_ge n)

end Radix

variable {B C : Finset Radix}

/-- Shifting a radix point independently in each base. -/
def shift (B : Finset Radix) (s : Positions) (n : ℕ) : ℚ :=
  ∏ b ∈ B, (b.val : ℚ)⁻¹ ^ (s b n)

@[simp] theorem shift_zero (B : Finset Radix) : shift B 0 = 1 := by
  ext
  simp [shift]

theorem shift_add (B : Finset Radix) (s t : Positions) :
    shift B (s + t) = shift B s * shift B t := by
  ext
  simp only [shift, Pi.add_apply, Pi.mul_apply, pow_add, prod_mul_distrib]

/-- Every exponent is reduced to a residue before taking the shift. -/
def residue (B : Finset Radix) (s : Positions) : ℕ → ℚ :=
  shift B (fun b n => s b n % (2 * n))

@[simp] theorem residue_zero (B : Finset Radix) : residue B 0 = 1 := by
  ext
  simp [residue, shift]

theorem cost_nonneg (B : Finset Radix) : 0 ≤ ∑ b ∈ B, b.cost :=
  sum_nonneg fun b _ => b.cost_nonneg

theorem height_residues [Sampling] (B : Finset Radix) :
    HeightBound (residue B) (∑ b ∈ B, b.cost) := by
  refine ⟨fun n => ∏ b ∈ B, (b.step n : ℤ),
    fun n s => ∏ b ∈ B, (b.val : ℤ) ^ (2 * n - (s b n % (2 * n))), ?_⟩
  filter_upwards [(eventually_gt_atTop 0).filter_mono along_le] with n hn
  rw [scale_sum]
  have h (b : Radix) : ‖(b.step n : ℤ)‖ = scale b.cost n := by
    simp [b.step_eq n]
  refine ⟨prod_ne_zero_iff.mpr (fun b _ => by exact_mod_cast (b.step_pos n).ne'),
    by simp_rw [norm_prod, h]; exact le_rfl, fun s => ⟨?_, ?_⟩⟩
  · rw [Int.cast_prod, Int.cast_prod, residue, shift, ← prod_mul_distrib]
    apply prod_congr rfl
    intro b _
    have hb : (b.val : ℚ) ≠ 0 := by exact_mod_cast b.pos.ne'
    rw [Radix.step, Int.cast_pow, Int.cast_natCast, Int.cast_natCast, Nat.cast_pow,
      inv_pow, pow_sub₀ _ hb (Nat.mod_lt _ (by omega)).le]
  · rw [norm_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b _ => ?_
    have hb : (1 : ℝ) ≤ b.val := by exact_mod_cast b.property.le
    rw [← b.step_eq, Radix.step, Nat.cast_pow, norm_pow, Int.norm_eq_abs,
      Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact pow_le_pow_right₀ hb (Nat.sub_le ..)

theorem HeightBound.prod [Sampling] {I J : Type} {x : I → ℕ → ℚ} {z : J → ℕ → ℚ}
    {H K : ℝ} (hx : HeightBound x H) (hz : HeightBound z K) :
    HeightBound (fun p : I × J => x p.1 * z p.2) (H + K) := by
  obtain ⟨d, p, hp⟩ := hx
  obtain ⟨e, q, hq⟩ := hz
  refine ⟨d * e, fun n a => p n a.1 * q n a.2, ?_⟩
  filter_upwards [hp, hq] with n hn hm
  rw [Pi.mul_apply, scale_add, norm_mul]
  refine ⟨mul_ne_zero hn.1 hm.1,
    mul_le_mul hn.2.1 hm.2.1 (norm_nonneg _) (scale_pos _ n).le, fun a => ?_⟩
  rw [Int.cast_mul, (hn.2.2 a.1).1, (hm.2.2 a.2).1, Int.cast_mul,
    Pi.mul_apply, mul_mul_mul_comm, norm_mul]
  exact ⟨rfl, mul_le_mul (hn.2.2 a.1).2 (hm.2.2 a.2).2 (norm_nonneg _) (scale_pos _ n).le⟩

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
