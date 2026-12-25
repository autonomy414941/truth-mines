module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scalar calibration for Newton's resistance on a disk of radius one.
We maximize the reduction in resistance from a horizontal graph. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.NewtonResistance

/-- Reduction in drag per unit projected area at slope p. -/
def gain (p : ℝ) : ℝ := p ^ 2 / (1 + p ^ 2)

/-- The calibration as a function of height. -/
def g (M t : ℝ) : ℝ := (1 / 2 - M + 5 * M ^ 2) * t + 3 / 4 * t ^ 2

def gSlope (M t : ℝ) : ℝ := 1 / 2 - M + 5 * M ^ 2 + 3 / 2 * t

theorem gain_nonneg (p : ℝ) : 0 ≤ gain p := by unfold gain; positivity

theorem gain_le_one (p : ℝ) : gain p ≤ 1 :=
  (div_le_one (by positivity : 0 < 1 + p ^ 2)).mpr (by linarith)

theorem gain_le_sq (p : ℝ) : gain p ≤ p ^ 2 :=
  div_le_self (sq_nonneg _) (by linarith [sq_nonneg p])

variable {M t p : ℝ}

theorem gSlope_bound (hM : M ≤ 1 / 10000) (ht : 0 ≤ t) :
    49 / 100 ≤ gSlope M t := by
  unfold gSlope
  linarith [sq_nonneg M]

theorem g_increase (hM : M ≤ 1 / 10000) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    (t - s) / 4 ≤ g M t - g M s := by
  have he := mul_nonneg (sub_nonneg.mpr (gSlope_bound hM hs)) (sub_nonneg.mpr ht)
  unfold gSlope at he
  unfold g
  linarith [sq_nonneg (t - s)]

theorem g_mono (hM : M ≤ 1 / 10000) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    g M s ≤ g M t := by linarith [g_increase hM hs ht]

theorem g_nonneg (hM : M ≤ 1 / 10000) (ht : 0 ≤ t) : 0 ≤ g M t := by
  simpa [g] using g_mono hM le_rfl ht

/-- At slopes near one, complete a square against the exact slack
p/2 − gain(p) to absorb a first-order change of the multiplier. -/
private theorem slack (hp : 1 / 2 ≤ p) {a : ℝ} (ha : a ^ 2 ≤ M ^ 2) :
    gain p ≤ p / 2 + a * (p - 1) + (5 / 2) * M ^ 2 * p := by
  have hp' : 0 < p := by linarith
  have he : a ^ 2 * (1 + p ^ 2) ≤ 5 * M ^ 2 * p ^ 2 := by
    calc
      _ ≤ M ^ 2 * (1 + p ^ 2) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ ≤ M ^ 2 * (5 * p ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      _ = _ := by ring
  apply (mul_le_mul_iff_right₀ hp').mp
  unfold gain
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 1 + p ^ 2)]
  have hh := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1 + p ^ 2)
  linarith [sq_nonneg (p * (p - 1) + a * (1 + p ^ 2))]

theorem calibrated (hM : M ≤ 1 / 10000) (ht : 0 ≤ t) (htM : t ≤ M)
    (hp : 1 / 16 ≤ p) {d : ℝ} (hd : p - t ≤ d) :
    gain p ≤ 2 * (g M M - g M t) + gSlope M t * min d 4 := by
  have hs := gSlope_bound hM ht
  have hg := g_mono hM ht htM
  have hM' := ht.trans htM
  rcases le_total 4 d with hd' | hd'
  · rw [min_eq_right hd']
    linarith [gain_le_one p]
  rw [min_eq_left hd']
  have hp' : 0 ≤ p := by linarith
  rcases le_total p (1 / 2) with h | h
  · have hb : gain p ≤ (2 / 5) * p := by
      unfold gain
      rw [div_le_iff₀ (by positivity : 0 < 1 + p ^ 2)]
      have hh := mul_nonneg hp' (mul_nonneg (show 0 ≤ 1 - 2 * p by linarith)
        (show 0 ≤ 2 - p by linarith))
      linarith
    have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ d by linarith)
    linarith
  · have ha : (-M + 3 / 2 * t) ^ 2 ≤ M ^ 2 := by
      nlinarith [mul_nonneg ht (sub_nonneg.mpr htM)]
    have hb := slack h ha
    have hc := mul_le_mul_of_nonneg_left hd (show 0 ≤ gSlope M t by linarith)
    have he := mul_nonneg (sq_nonneg M) (show 0 ≤ 5 / 2 * p - 1 / 2 + 5 * (2 * M - 3 * t) by
      linarith)
    unfold g gSlope at *
    linarith [mul_nonneg ht (sub_nonneg.mpr htM)]

theorem calibrated_small (hM : M ≤ 1 / 10000) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (h : p ≤ 1 / 16) {d : ℝ} (hd : p / 4 ≤ d) :
    gain p ≤ gSlope M t * min d 4 := by
  have hs := gSlope_bound hM ht
  have hm : p / 4 ≤ min d 4 := le_min hd (by linarith)
  have he := mul_le_mul hs hm (by positivity) (show 0 ≤ gSlope M t by linarith)
  nlinarith [gain_le_sq p]

/-- Passing to a finite dilation costs only a uniform quadratic error. -/
theorem g_step {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 4) {e : ℝ} :
    e * (gSlope M t * d - 12 * e) ≤ g M t - g M (t - e * d) := by
  have h := mul_nonneg (sq_nonneg e) (show 0 ≤ 16 - d ^ 2 by nlinarith)
  unfold g gSlope
  linarith

end TruthMines.Results.NewtonResistance
