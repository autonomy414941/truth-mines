module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalLagRow
public import Mathlib.Analysis.MeanInequalities

/-!
# A power extrapolation for the selected row

Two delays separated by d steps yield a lower bound at a further
delay t. The denominator may be relaxed upwards.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H) {p n i j t d : ℕ}

private theorem lag_young {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (ht : 0 < t)
    (hd : d ≤ t) : (t:ℝ) * x^d * r^(t-d) ≤
      (d:ℝ)*x^t + ((t-d:ℕ):ℝ)*r^t := by
  have hh : (0:ℝ) < t := by positivity
  have he : (d:ℝ)/t + ((t-d:ℕ):ℝ)/t = 1 := by
    rw [← add_div,← Nat.cast_add,Nat.add_sub_of_le hd,div_self hh.ne']
  have ha := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
    (pow_nonneg hx t) (pow_nonneg hr t) he
  have aux (y : ℝ) (hy : 0 ≤ y) (i : ℕ) : (y^t)^((i:ℝ)/t) = y^i := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hy,mul_div_cancel₀ _ hh.ne',Real.rpow_natCast]
  rw [aux x hx,aux r hr] at ha
  field_simp at ha
  linarith

theorem leg_extrapolate (A : H →L[ℂ] H) {o : T.Index} (ho : 0 < T.value o)
    (hd : 0 < d) (hdt : d ≤ t) (hp : i+t < p)
    {r B : ℝ} (hr : 0 ≤ r) (hi : T.leg p i A o ≤ B)
    (hj : r^d * B ≤ T.leg p (i+d) A o) :
    r^t * B ≤ T.leg p (i+t) A o := by
  have ht : 0 < t := hd.trans_le hdt
  have hu : (t:ℝ)*r^(t-d) * T.leg p (i+d) A o ≤
      (d:ℝ)*T.leg p (i+t) A o + (((t-d:ℕ):ℝ)*r^t) * T.leg p i A o := by
    have hh (n : ℕ) (hn : n < p) := T.leg_sum hn A o
    refine hasSum_le (fun k => ?_) ((hh (i+d) (by omega)).mul_left _)
      (((hh (i+t) hp).mul_left _).add ((hh i (by omega)).mul_left _))
    rw [T.skip A ho (by omega : i+d ≤ p),T.skip A ho hp.le]
    have hv : 0 ≤ T.weight p 0 i A (o,k) := T.weight_nonneg (by omega) _ _ _ _
    linarith only [mul_le_mul_of_nonneg_right
      (lag_young (div_nonneg (T.nonneg k) ho.le) hr ht hdt) hv]
  have ha := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (t:ℝ)*r^(t-d))
  have hb := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ((t-d:ℕ):ℝ)*r^t)
  rw [mul_assoc,← mul_assoc (r^(t-d)),← pow_add,Nat.sub_add_cancel hdt] at ha
  rw [Nat.cast_sub hdt] at hu hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ))
  linarith only [ha,hb,hu]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
