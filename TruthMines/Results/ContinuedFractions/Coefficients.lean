module

public import TruthMines.Results.ContinuedFractions.JumpBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Coefficients of the centered equations

Put y = L(x-c) and y' = L(x'-c'). The four slots give the coefficients
of 1, y', y and yy' respectively on the right of the equation for y.
For each slot we store three rational sequences, independent of the
power selected in the transition.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

inductive Slot
  | constant | next | self | both
  deriving DecidableEq

instance : Fintype Slot :=
  ⟨{.constant, .next, .self, .both}, by intro t; cases t <;> simp⟩

namespace Jump

variable {d : ℕ → ℤ} {b p H : ℕ} (J : Jump d p H)

def coeff (L a : ℚ) (M : Mat ℚ) : Slot → ℚ
  | .constant => L * (M 1 0 - J.c * M 0 0 + (M 1 1 - J.c * M 0 1)*J.c') / J.divisor
  | .next => (M 1 1 - J.c * M 0 1) / J.divisor
  | .self => (a * J.divisor - (M 0 0 + M 0 1 * J.c')) / J.divisor
  | .both => (-M 0 1 / L) / J.divisor

def entry (L : ℚ) (t : Part) := J.coeff L t.weight (J.piece t)

def mixed (L : ℚ) (h : ℕ) := J.coeff L 1 (J.run.period.mix J.N h)

private theorem add_smul (L a u : ℚ) (M V : Mat ℚ) (s : Slot) :
    J.coeff L a (M + u • V) s = J.coeff L a M s + u * J.coeff L 0 V s := by
  cases s <;> simp only [coeff, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem mixed_eq (L : ℚ) (h : ℕ) (s : Slot) :
    J.mixed L h s = J.entry L .fixed s +
      (J.run.period.sign h * J.entry L .first s) * J.run.period.ratio (J.run.period.m-2*h) +
      (J.run.period.sign (J.run.period.m-h) * J.entry L .second s) * J.run.period.ratio (2*h) := by
  unfold mixed TracePeriod.mix
  rw [add_smul, add_smul, mul_right_comm (J.run.period.sign h),
    mul_right_comm (J.run.period.sign (J.run.period.m-h))]
  rfl

private theorem abs_unit_mul {x y u : ℚ} (hx : |x| ≤ 1) (hy : |y| ≤ u) : |x*y| ≤ u := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

private theorem abs_unit_right {x y u : ℚ} (hx : |x| ≤ u) (hy : |y| ≤ 1) : |x*y| ≤ u :=
  (mul_comm x y).symm ▸ abs_unit_mul hy hx

variable (hd : Alphabet d b)
include hd

private theorem row (t : Part) (s : Fin 2) :
    |J.piece t 1 s-J.c*J.piece t 0 s| ≤ 30*(q d J.start p)⁻¹ := by
  have h₁ := abs_le.mp (J.piece_bound hd t 1 s)
  have h₂ := abs_le.mp (abs_unit_mul (hd.center_abs J.start p) (J.piece_bound hd t 0 s))
  have h₃ := abs_le.mp (abs_unit_mul t.bound (hd.row_small (i := J.start) J.lower s))
  unfold N at h₁ h₂
  unfold c
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem self_bound (t : Part) :
    |t.weight * J.divisor - (J.piece t 0 0 + J.piece t 0 1 * J.c')| ≤
      28*(q d J.start p)⁻¹ := by
  have h₁ := abs_le.mp (J.piece_bound hd t 0 0)
  rw [show J.N 0 0 = 1 from hd.norm_one ..] at h₁
  have h₂ := abs_le.mp (abs_unit_right (J.piece_bound hd t 0 1)
    (show |J.c'| ≤ 1 from hd.center_abs ..))
  unfold divisor
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem div_bound {a u : ℚ} (ha : |a| ≤ u) : |a / J.divisor| ≤ u := by
  rw [abs_div, abs_of_pos (zero_lt_one.trans_le (J.divisor_ge hd))]
  exact (div_le_self (abs_nonneg _) (J.divisor_ge hd)).trans ha

theorem entry_bound {L : ℚ} (hL : 1 ≤ L) (hq : L^2 ≤ q d J.start p) (t : Part) (s : Slot) :
    |J.entry L t s| ≤ 60 / L := by
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have h₀ : (q d J.start p)⁻¹ ≤ 1 / L := by
    rw [one_div]
    exact inv_anti₀ hpos ((le_self_pow₀ hL (by decide : 2 ≠ 0)).trans hq)
  have h₁ : L * (q d J.start p)⁻¹ ≤ 1 / L := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (hd.q_pos ..) hpos, one_mul, ← sq]
    exact hq
  have hz : 0 ≤ (q d J.start p)⁻¹ := inv_nonneg.mpr (hd.q_pos ..).le
  simp only [div_eq_mul_inv] at h₀ h₁
  cases s <;> rw [entry, coeff] <;> apply J.div_bound hd
  · rw [abs_mul, abs_of_pos hpos]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans
      (add_le_add (J.row hd t 0) (abs_unit_right (J.row hd t 1) (hd.center_abs ..)))) hpos.le).trans ?_
    simp only [div_eq_mul_inv]; linarith
  · exact (J.row hd t 1).trans (by simp only [div_eq_mul_inv]; linarith)
  · exact (J.self_bound hd t).trans (by simp only [div_eq_mul_inv]; linarith)
  · have hh := abs_le.mp (J.piece_bound hd t 0 1)
    have hg := abs_le.mp (abs_unit_mul t.bound (hd.norm_abs J.start J.length 0 1))
    have hi := inv_le_one_of_one_le₀ (hd.q_one J.start p)
    unfold N at hh
    rw [abs_div, abs_neg, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hpos.le

end Jump
end TruthMines.ContinuedFractions
