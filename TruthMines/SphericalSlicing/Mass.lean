module

public import TruthMines.SphericalSlicing.OddTest

/-!
# Transverse mass and concentration at scale ε
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

open ReciprocalIsotropy

lemma scale_gaussian {f : E → ℝ} {ε : ℝ} (he : 0 < ε) :
    (∫ x, f x ∂γ) = (ε ^ Module.finrank ℝ E / ∫ x : E, bell x) *
      ∫ x : E, bell (ε • x) * f (ε • x) := by
  have H := integral_withDensity_eq_integral_toReal_smul (μ := volume)
    (f := fun x : E => ENNReal.ofReal (bell x)) (by unfold bell; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f
  rw [bell_dist, integral_smul_measure, ENNReal.toReal_ofReal bell_pos.le] at H
  simp only [smul_eq_mul, bell, ENNReal.toReal_ofReal (exp_pos _).le] at H
  rw [Measure.integral_comp_smul volume (fun x => bell x * f x), smul_eq_mul,
    abs_of_pos (by positivity)]
  have hp := bell_pos (E := E)
  field_simp
  rw [mul_comm]
  exact H

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def mass (n : ℕ) (ε : ℝ) :=
  ∫ w : Model n, profile n 0 (‖w‖/ε) ∂stdGaussian _

def tail (n : ℕ) (ε : ℝ) :=
  ∫ w : Model n, ‖w‖ * profile n 0 (‖w‖/ε) ∂stdGaussian _

def tailConst (n : ℕ) :=
  (∫ w : Model n, ‖w‖ * profile n 0 ‖w‖) / ∫ w : Model n, bell w

lemma tailConst_nonneg (n : ℕ) : 0 ≤ tailConst n :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (profile_pos ..).le) bell_pos.le

lemma weight_integrable_gaussian (n : ℕ) (ε : ℝ) :
    Integrable (fun w : Model n => profile n 0 (‖w‖/ε)) (stdGaussian _) := by
  refine (integrable_const 1).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (profile_pos ..)]
  exact profile_le_one ..

lemma mass_pos (n : ℕ) (ε : ℝ) : 0 < mass n ε := by
  rw [mass, integral_pos_iff_support_of_nonneg (fun _ => (profile_pos ..).le)
    (weight_integrable_gaussian n ε)]
  have h : Function.support (fun w : Model n => profile n 0 (‖w‖/ε)) = univ :=
    eq_univ_of_forall (fun _ => (profile_pos ..).ne')
  rw [h, measure_univ]
  exact zero_lt_one

private lemma scaled_mass {ε : ℝ} (he : 0 < ε) :
    mass n ε = (ε ^ n / ∫ w : Model n, bell w) *
      ∫ w : Model n, bell (ε • w) * profile n 0 ‖w‖ := by
  rw [mass, scale_gaussian he, finrank_euclideanSpace_fin]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos he, mul_div_cancel_left₀ _ he.ne']

lemma mass_lower (hn : 0 < n) {ε : ℝ} (he : 0 < ε) (hε : ε ≤ 1) :
    ε^n * mass n 1 ≤ mass n ε := by
  have hp := bell_pos (E := Model n)
  have hi := (profile_moments (k := n) (E := Model n)
    (by rw [finrank_euclideanSpace_fin]; omega)).1
  rw [scaled_mass zero_lt_one, scaled_mass he, one_pow, ← mul_assoc, ← mul_div_assoc, mul_one]
  simp only [one_smul]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (ae_of_all _ fun w => mul_nonneg (exp_pos _).le (profile_pos ..).le)
    (hi.bdd_mul (by unfold bell; fun_prop) (c := 1) (ae_of_all _ fun w => ?_))
    (ae_of_all _ fun w => ?_)) (by positivity)
  · rw [Real.norm_eq_abs, bell, abs_of_pos (exp_pos _), exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  · refine mul_le_mul_of_nonneg_right ?_ (profile_pos ..).le
    rw [bell, bell, exp_le_exp, norm_smul, Real.norm_eq_abs, abs_of_pos he]
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) hε) 2) (by norm_num)

lemma tail_upper (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    tail n ε ≤ ε^n * ε * tailConst n := by
  have hp := bell_pos (E := Model n)
  have hi := (profile_moments (k := n) (E := Model n)
    (by rw [finrank_euclideanSpace_fin]; omega)).2
  rw [tail, scale_gaussian he, finrank_euclideanSpace_fin, tailConst]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos he, mul_div_cancel_left₀ _ he.ne', mul_assoc]
  have H : (∫ w : Model n, bell (ε • w) * (ε * (‖w‖ * profile n 0 ‖w‖))) ≤
      ε * ∫ w : Model n, ‖w‖ * profile n 0 ‖w‖ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun w =>
      mul_nonneg (exp_pos _).le (mul_nonneg he.le (mul_nonneg (norm_nonneg _) (profile_pos ..).le)))
      (hi.const_mul ε) (ae_of_all _ fun w => ?_)
    exact mul_le_of_le_one_left
      (mul_nonneg he.le (mul_nonneg (norm_nonneg _) (profile_pos ..).le))
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))
  exact (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ ε^n / ∫ w : Model n, bell w)).trans
    (le_of_eq (by ring))

end TruthMines.SphericalSlicing
