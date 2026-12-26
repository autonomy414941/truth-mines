module

public import TruthMines.Results.WilsonElectricTail.Convolution

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

/-- Leading factorial in the per-dimension coefficient of the plaquette. -/
def mainTerm (b : ℝ) (m : ℕ) : ℝ := (b/2)^m / ((m+1).factorial : ℝ)

theorem main_succ (b : ℝ) (m : ℕ) :
    mainTerm b (m+1) = mainTerm b m * (b / (2 * (m+2 : ℝ))) := by
  unfold mainTerm
  rw [pow_succ, Nat.factorial_succ (m+1), Nat.cast_mul]
  rw [show (((m+1)+1 : ℕ) : ℝ) = (m+2 : ℝ) by push_cast; ring]
  field_simp

private theorem step_upper {b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    adjacentRatio (m+1) b ≤ b / (2 * (m+2 : ℝ)) := by
  rw [adjacentRatio_eq_cf]
  apply div_le_div_of_nonneg_left hb (by positivity)
  push_cast
  linarith [mul_nonneg hb (adjacentRatio_nonneg (m+2) hb)]

theorem ratio_upper {b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    normalizedRatio m b ≤ mainTerm b m := by
  induction m with
  | zero => simp [mainTerm]
  | succ m ih =>
    rw [main_succ, show normalizedRatio (m+1) b =
      normalizedRatio m b * adjacentRatio (m+1) b from Finset.prod_range_succ _ _]
    exact mul_le_mul ih (step_upper hb m) (adjacentRatio_nonneg _ hb) ((normalizedRatio_nonneg _ hb).trans ih)

private theorem step_lower {b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    b / (2 * (m+2 : ℝ)) ≤ adjacentRatio (m+1) b *
      Real.exp (b^2 / (4 * (m+2 : ℝ)) - b^2 / (4 * (m+3 : ℝ))) := by
  have hp : 0 < 2 * (m+2 : ℝ) + b * adjacentRatio (m+2) b :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hb (adjacentRatio_nonneg _ hb))
  rw [adjacentRatio_eq_cf (m+1), show (((m+1)+1 : ℕ) : ℝ) = (m+2 : ℝ) by push_cast; ring]
  let a := adjacentRatio (m+2) b
  let d := 2 * (m+2 : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have e : b/d = b / (d+b*a) * (b*a/d + 1) := by
    have hq : 0 < d+b*a := hp
    field_simp
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hb hp.le)
  apply le_trans _ (Real.add_one_le_exp _)
  apply add_le_add_left
  have hu : a ≤ b / (2 * (m+3 : ℝ)) := by
    convert step_upper hb (m+1) using 2
    push_cast
    ring
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hb) hd.le).trans_eq
  dsimp [d]
  field_simp
  ring

/-- Use the continued fraction twice. Its relative error sums by telescoping,
so the lower bound loses a constant independent of the spin. -/
theorem ratio_lower {b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    Real.exp (-(b^2/8)) * mainTerm b m ≤ normalizedRatio m b := by
  have h (j : ℕ) : mainTerm b j ≤
      normalizedRatio j b * Real.exp (b^2/8 - b^2 / (4 * (j+2 : ℝ))) := by
    induction j with
    | zero => norm_num [mainTerm]
    | succ j ih =>
      rw [main_succ, show normalizedRatio (j+1) b =
        normalizedRatio j b * adjacentRatio (j+1) b from Finset.prod_range_succ _ _]
      apply (mul_le_mul ih (step_lower hb j) (by positivity)
        (mul_nonneg (normalizedRatio_nonneg _ hb) (Real.exp_pos _).le)).trans_eq
      rw [mul_mul_mul_comm, ← Real.exp_add]
      push_cast
      congr 2
      ring
  have u := mul_le_mul_of_nonneg_left (h m) (Real.exp_pos (-(b^2/8))).le
  apply u.trans
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_of_le_one_right (normalizedRatio_nonneg _ hb)
  exact Real.exp_le_one_iff.mpr (by linarith [show 0 ≤ b^2 / (4 * (m+2 : ℝ)) by positivity])

theorem coeff_zero_le {b : ℝ} (hb : 0 ≤ b) : wilsonCharacterCoeff 0 b ≤ 1 := by
  unfold wilsonCharacterCoeff
  simp_rw [spinCharacter_zero, mul_one]
  exact (le_abs_self _).trans (abs_av fun x => (abs_of_pos (W_pos b x)).le.trans (W_le hb x))

theorem coeff_zero_ge {b : ℝ} (hb : 0 ≤ b) :
    Real.exp (-2*b) ≤ wilsonCharacterCoeff 0 b := by
  unfold wilsonCharacterCoeff
  simp_rw [spinCharacter_zero, mul_one]
  simpa [Measure.real_def] using integral_mono (μ := dg)
    (integrable_const (Real.exp (-2*b))) (cInt (cW b)) (fun x => W_ge hb x)

end TruthMines.Results.WilsonElectricTail
