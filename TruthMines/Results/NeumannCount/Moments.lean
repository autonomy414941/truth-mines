module

public import TruthMines.Results.NeumannCount.Fourier
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Frequency volume and energy moments
-/

open MeasureTheory Metric Set
@[expose] public noncomputable section
namespace TruthMines.Results.NeumannCount

variable {d : ℕ} {R : ℝ}

theorem mass_pos (d : ℕ) (hR : 0 < R) : 0 < ballMass d R :=
  ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne

theorem ball_int {E : Type*} [NormedAddCommGroup E] {f : Space d → E}
    (hf : Continuous f) (R : ℝ) :
    IntegrableOn f (ball 0 R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall

variable [NeZero d]

theorem mass_formula (d : ℕ) [NeZero d] (hR : 0 ≤ R) :
    ballMass d R = R^d * ballMass d 1 := by
  simp only [ballMass, Measure.real, Measure.addHaar_ball volume _ hR, ENNReal.toReal_mul,
    finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (pow_nonneg hR d)]

theorem mean_power (d : ℕ) [NeZero d] (hR : 0 ≤ R) (k : ℕ) :
    (∫ x in ball (0 : Space d) R, ‖x‖^k) =
      ballMass d R * (d:ℝ) * R^k / (d+k : ℝ) := by
  let f : ℝ → ℝ := (Iio R).indicator fun r => r ^ k
  have he : (ball (0 : Space d) R).indicator (fun x => ‖x‖^k) = fun x => f ‖x‖ := by
    funext x
    simp [f, indicator, mem_ball]
  rw [← integral_indicator measurableSet_ball, he, integral_fun_norm_addHaar volume f]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  have hi : (∫ r in Ioi (0 : ℝ), r^(d-1) * f r) = R^(d+k) / (d+k : ℝ) := by
    have hg : (fun r => r^(d-1) * f r) =
        (Iio R).indicator (fun r => r^(d-1+k)) := by
      funext r
      simp only [f, pow_add, Set.indicator_mul_right]
    rw [hg, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR, integral_pow]
    have hd := NeZero.pos d
    have hs : d-1+k+1 = d+k := by omega
    rw [zero_pow (by omega : d-1+k+1 ≠ 0), sub_zero, hs,
      show (↑(d-1+k) : ℝ) + 1 = d+k by exact_mod_cast hs]
  rw [hi, mass_formula d hR, pow_add]
  unfold ballMass
  ring

/-- Average diagonal of the frequency Gram matrix, apart from the spatial mass. -/
def meanGap (d : ℕ) (R : ℝ) := 2*R^2 / ((d:ℝ)+2)

theorem gap_pos (d : ℕ) (hR : 0 < R) : 0 < meanGap d R := by
  unfold meanGap
  positivity

theorem first_moment (d : ℕ) [NeZero d] (hR : 0 ≤ R) :
    (∫ x in ball (0 : Space d) R, R^2 - ‖x‖^2) = ballMass d R * meanGap d R := by
  rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) (ball_int (by fun_prop) _),
    mean_power d hR, setIntegral_const, smul_eq_mul]
  norm_num [meanGap, ballMass]
  field_simp
  ring

theorem second_moment (d : ℕ) [NeZero d] (hR : 0 ≤ R) (s : ℝ) :
    (∫ x in ball (0 : Space d) R, (s - ‖x‖^2)^2) =
      ballMass d R * (s^2 - 2*s*d*R^2/((d:ℝ)+2) + d*R^4/((d:ℝ)+4)) := by
  have h₀ : IntegrableOn (fun _ : Space d => s^2) (ball 0 R) :=
    integrableOn_const measure_ball_lt_top.ne
  have h₂ : IntegrableOn (fun x : Space d => 2*s*‖x‖^2) (ball 0 R) := ball_int (by fun_prop) _
  have h₄ : IntegrableOn (fun x : Space d => ‖x‖^4) (ball 0 R) := ball_int (by fun_prop) _
  simp_rw [show ∀ x : Space d, (s-‖x‖^2)^2 = s^2-2*s*‖x‖^2+‖x‖^4 from fun x => by ring]
  have h₀₂ : IntegrableOn (fun x : Space d => s^2-2*s*‖x‖^2) (ball 0 R) := h₀.sub h₂
  rw [integral_add h₀₂ h₄, integral_sub h₀ h₂, setIntegral_const, smul_eq_mul,
    integral_const_mul, mean_power d hR, mean_power d hR]
  norm_num [ballMass]
  ring

end TruthMines.Results.NeumannCount
