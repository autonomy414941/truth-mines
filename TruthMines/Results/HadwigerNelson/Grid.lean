module

public import TruthMines.Results.HadwigerNelson.CircularEstimate
public import Mathlib.Data.Nat.Sqrt

/-!
# Outward rounding for the height estimates

All search choices will be recomputed as natural numbers on a common
grid. Only the inequalities below are used to interpret arithmetic
on the grid as bounds for real integrals.
-/

@[expose] public noncomputable section

open Set Real

namespace TruthMines.Results.HadwigerNelson.Grid

def scale : ℕ := 1000000000000

def val (a : ℕ) : ℝ := a / (scale : ℝ)

def down (a b : ℕ) : ℕ := a * b / scale

def up (a b : ℕ) : ℕ := down a b + 1

def quotient (a b : ℕ) : ℕ := a * scale / b

def ceiling (a b : ℕ) : ℕ := quotient a b + 1

/-- A fixed number of Newton steps gives a candidate that is cheap to
reduce in the kernel. Check both inequalities before using it. -/
def root (n : ℕ) : ℕ :=
  let step := fun x : ℕ => (x + n / x) / 2
  let r := step (step (step (step (step (step (step scale))))))
  if r * r ≤ n ∧ n < (r+1)*(r+1) then r else Nat.sqrt n

theorem root_eq (n : ℕ) : root n = Nat.sqrt n := by
  unfold root
  dsimp only
  split
  next h => exact Nat.eq_sqrt.mpr h
  next => rfl

def chord (a : ℕ) : ℕ := root (scale * scale - a * a)

def chordHi (a : ℕ) : ℕ := chord a + 1

theorem scale_pos : 0 < scale := by decide

theorem scale_real_pos : (0 : ℝ) < scale := by exact_mod_cast scale_pos

@[simp] theorem val_zero : val 0 = 0 := by simp [val]

@[simp] theorem val_scale : val scale = 1 := div_self scale_real_pos.ne'

theorem val_nonneg (a : ℕ) : 0 ≤ val a := by unfold val; positivity

theorem val_pos {a : ℕ} (h : 0 < a) : 0 < val a :=
  div_pos (by positivity) scale_real_pos

theorem val_mono {a b : ℕ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) scale_real_pos.le

theorem val_strict {a b : ℕ} (h : a < b) : val a < val b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) scale_real_pos

@[simp] theorem val_add (a b : ℕ) : val (a + b) = val a + val b := by
  simp only [val, Nat.cast_add, add_div]

theorem val_mul (a b : ℕ) : val (a * b) = a * val b := by
  simp only [val, Nat.cast_mul, mul_div_assoc]

theorem val_sub {a b : ℕ} (h : b ≤ a) : val (a - b) = val a - val b := by
  rw [val, Nat.cast_sub h, sub_div]
  rfl

theorem val_sub_le (a b : ℕ) : val a - val b ≤ val (a - b) := by
  rw [sub_le_iff_le_add, ← val_add]
  exact val_mono (Nat.sub_le_iff_le_add.mp le_rfl)

theorem val_sub_of_pos {a b : ℕ} (h : 0 < a - b) : val (a - b) = val a - val b :=
  val_sub (by omega)

@[simp] theorem val_min (a b : ℕ) : val (min a b) = min (val a) (val b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (val_mono h)]
  · rw [min_eq_right h, min_eq_right (val_mono h)]

@[simp] theorem val_max (a b : ℕ) : val (max a b) = max (val a) (val b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (val_mono h)]
  · rw [max_eq_left h, max_eq_left (val_mono h)]

theorem val_down (a b : ℕ) : val (down a b) ≤ val a * val b := by
  have h : ((down a b : ℕ) : ℝ) * scale ≤ (a : ℝ) * b := by
    exact_mod_cast Nat.div_mul_le_self (a * b) scale
  have hs := scale_real_pos
  unfold val
  field_simp
  exact h

theorem val_up (a b : ℕ) : val a * val b ≤ val (up a b) := by
  have h : (a : ℝ) * b < scale * (up a b : ℝ) := by
    unfold up down
    exact_mod_cast Nat.lt_mul_div_succ (a * b) scale_pos
  have hs := scale_real_pos
  unfold val
  field_simp
  linarith

theorem val_quotient (a b : ℕ) : val (quotient a b) * val b ≤ val a := by
  have h : (quotient a b : ℝ) * b ≤ (a : ℝ) * scale := by
    exact_mod_cast Nat.div_mul_le_self (a * scale) b
  have hs := scale_real_pos
  unfold val
  field_simp
  exact h.trans_eq (mul_comm _ _)

theorem val_ceiling (a : ℕ) {b : ℕ} (hb : 0 < b) : val a ≤ val (ceiling a b) * val b := by
  have h : (a : ℝ) * scale < b * (ceiling a b : ℝ) := by
    unfold ceiling quotient
    exact_mod_cast Nat.lt_mul_div_succ (a * scale) hb
  have hs := scale_real_pos
  unfold val
  field_simp
  linarith

theorem val_quotient_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    val (quotient a b) ≤ val a / val b := (le_div_iff₀ (val_pos hb)).mpr (val_quotient a b)

theorem val_le_ceiling (a : ℕ) {b : ℕ} (hb : 0 < b) :
    val a / val b ≤ val (ceiling a b) := (div_le_iff₀ (val_pos hb)).mpr (val_ceiling a hb)

theorem val_div_up (a : ℕ) {b : ℕ} (hb : 0 < b) : val a / b ≤ val (a / b + 1) := by
  have h : (a : ℝ) < b * ((a / b + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ a hb
  rw [div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  unfold val
  have hs := scale_real_pos
  field_simp
  linarith

theorem chord_lo (a : ℕ) : val (chord a) ≤ run (val a) := by
  by_cases ha : a ≤ scale
  · have hsq := Nat.sqrt_le (scale * scale - a * a)
    have h : (chord a : ℝ) * chord a ≤ (scale : ℝ) * scale - (a : ℝ) * a := by
      rw [chord, root_eq, le_sub_iff_add_le]
      exact_mod_cast Nat.add_le_of_le_sub (Nat.mul_le_mul ha ha) hsq
    apply Real.le_sqrt_of_sq_le
    unfold val
    have hs := scale_real_pos
    field_simp
    linarith
  · have h : scale * scale ≤ a * a := Nat.mul_le_mul (le_of_not_ge ha) (le_of_not_ge ha)
    simpa [chord, root_eq, Nat.sub_eq_zero_of_le h] using run_nonneg (val a)

theorem chord_hi (a : ℕ) : run (val a) ≤ val (chordHi a) := by
  have h : (scale : ℝ) * scale - (a : ℝ) * a ≤ (chordHi a : ℝ) * chordHi a := by
    rw [chordHi, chord, root_eq, sub_le_iff_le_add]
    exact_mod_cast (Nat.sub_le_iff_le_add.mp
      (Nat.lt_succ_sqrt (scale * scale - a * a)).le)
  refine Real.sqrt_le_iff.mpr ⟨val_nonneg _, ?_⟩
  have hs := scale_real_pos
  unfold val
  field_simp
  linarith

end TruthMines.Results.HadwigerNelson.Grid
