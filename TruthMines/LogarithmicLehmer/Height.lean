module

public import TruthMines.LogarithmicLehmer.Reflection

/-!
# The positive logarithm and the outer constant
-/

@[expose] public noncomputable section

namespace TruthMines.LogarithmicLehmer

open scoped Classical ComplexConjugate
open Finset Polynomial

open Real

def logs (P : ℤ[X]) (z : ℂ) := log ‖(liftC P).eval z‖

/-- Average positive logarithm of the quotient on the unit circle.
Taking the difference first gives a formula defined even at its finitely
many zeros and poles. -/
def height (P Q : ℤ[X]) :=
  circleAverage (fun z => max (logs P z - logs Q z) 0) 0 1

private theorem log_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    log (x^2 + y^2) ≤ log 2 + 2 * (log y + max (log x - log y) 0) := by
  have h : log y + max (log x - log y) 0 = max (log x) (log y) := by
    rw [add_max,add_zero,add_sub_cancel]
  rw [h]
  by_cases hh : x^2 + y^2 = 0
  · have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    simp [hx,hy,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hp : 0 < x^2+y^2 := lt_of_le_of_ne (by positivity) (Ne.symm hh)
  rcases le_total x y with hxy|hyx
  · have hpos : 0 < y := by nlinarith
    refine (log_le_log hp (show x^2+y^2 ≤ 2*y^2 by nlinarith)).trans ?_
    rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)) _
  · have hpos : 0 < x := by nlinarith
    refine (log_le_log hp (show x^2+y^2 ≤ 2*x^2 by nlinarith)).trans ?_
    rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)) _

theorem measure_bound {P Q : ℤ[X]} {L : ℝ}
    (hu : (liftC Q).mahlerMeasure = 1) (hl : height P Q ≤ L)
    (ht : combined P Q ≠ 0) : (combined P Q).mahlerMeasure ≤ exp (log 2 + 2*L) := by
  let f (z : ℂ) := max (logs P z - logs Q z) 0
  have hi (p : ℂ[X]) : CircleIntegrable (fun z => log ‖p.eval z‖) 0 1 :=
    (circleIntegrable_def _ _ _).mpr p.intervalIntegrable_mahlerMeasure
  have hq : CircleIntegrable (logs Q) 0 1 := hi (liftC Q)
  have hf : CircleIntegrable f 0 1 := by
    rw [circleIntegrable_def,intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp
      ((liftC P).intervalIntegrable_mahlerMeasure.sub
        (liftC Q).intervalIntegrable_mahlerMeasure)).pos_part
  have hc := circleIntegrable_const (log 2) (0:ℂ) 1
  have h₂ : CircleIntegrable ((2:ℝ) • (logs Q + f)) 0 1 := (hq.add hf).const_smul
  have hh := circleAverage_mono (hi (combined P Q)) (hc.add h₂) (by
    intro z hz
    rw [combined_norm P Q (by simpa [Metric.mem_sphere] using hz)]
    exact log_bound _ _ (norm_nonneg _) (norm_nonneg _))
  rw [circleAverage_add hc h₂,circleAverage_const,circleAverage_smul,
    circleAverage_add hq hf,smul_eq_mul] at hh
  have hz : circleAverage (logs Q) 0 1 = 0 := by
    change (liftC Q).logMahlerMeasure = 0
    rw [logMahlerMeasure_eq_log_MahlerMeasure,hu,log_one]
  rw [hz,zero_add] at hh
  rw [mahlerMeasure_def_of_ne_zero ht]
  apply exp_le_exp.mpr
  exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left hl (by norm_num)) _)

end TruthMines.LogarithmicLehmer
