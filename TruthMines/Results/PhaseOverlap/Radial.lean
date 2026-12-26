module

public import TruthMines.Results.PhaseOverlap.Statement
public import TruthMines.Results.ReciprocalIsotropy.Radial
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Gaussian radial moments

The ratio of consecutive radial integrals gives the mean length.
The two-step recurrence is enough to simplify products of means in
neighbouring dimensions.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap.Frame

open ReciprocalIsotropy

private lemma J_gamma (k : ℕ) :
    J k = (1/2 : ℝ) ^ (-((k:ℝ)+1) / 2) * (1/2) * Gamma (((k:ℝ)+1) / 2) := by
  simpa only [Real.rpow_natCast, Real.rpow_two, J] using
    integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := k) (b := 1/2)
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)

lemma J_pos (k : ℕ) : 0 < J k := by
  rw [J_gamma]
  exact mul_pos (by positivity) (Gamma_pos_of_pos (by positivity))

lemma J_succ (k : ℕ) : J (k+2) = (k+1:ℝ) * J k := by
  rw [J_gamma, J_gamma, Nat.cast_add, Nat.cast_ofNat,
    show -((k:ℝ)+2+1)/2 = -((k:ℝ)+1)/2 + (-1) by ring,
    show ((k:ℝ)+2+1)/2 = ((k:ℝ)+1)/2 + 1 by ring,
    Gamma_add_one (by positivity), Real.rpow_add (by norm_num), Real.rpow_neg_one]
  ring

lemma J_two : J 2 = √(2 * π) / 2 := by
  have h₀ : J 0 = √(2 * π) / 2 := by
    simpa [J, integral_gaussian_Ioi, div_eq_mul_inv, mul_comm] using
      integral_gaussian_Ioi (1 / 2)
  rw [J_succ 0, h₀]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "d" => Module.finrank ℝ E

private lemma weighted [Nontrivial E] {k : ℕ} {f : ℝ → ℝ}
    (hs : ∀ t : ℝ, 0 < t → t ^ (d - 1) * f t = t ^ k) :
    (∫ x : E, bell x * f ‖x‖) = (d:ℝ) * volume.real (ball (0 : E) 1) * J k := by
  unfold bell
  rw [integral_fun_norm_addHaar (volume : Measure E) (fun t => exp (-(1/2) * t^2) * f t)]
  simp only [nsmul_eq_mul, smul_eq_mul, ← mul_assoc, J]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [← hs t ht]
  ring

lemma mean_radial {k : ℕ} (hd : 0 < d) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hs : ∀ t : ℝ, 0 < t → t ^ (d - 1) * f t = t ^ k) :
    (∫⁻ x : E, ENNReal.ofReal (f ‖x‖) ∂stdGaussian E) =
      ENNReal.ofReal (J k / J (d-1)) := by
  have := Module.nontrivial_of_finrank_pos hd
  have h₀ : (∫ x : E, bell x) = (d:ℝ) * volume.real (ball (0 : E) 1) * J (d-1) := by
    simpa using weighted (E := E) (f := fun _ => 1) (k := d-1) (fun _ _ => mul_one _)
  have hm : Measurable (fun x : E => ENNReal.ofReal (bell x)) := by unfold bell; fun_prop
  have hi : (∫ x : E, f ‖x‖ ∂stdGaussian E) = J k / J (d-1) := by
    apply mul_left_cancel₀ (bell_pos (E := E)).ne'
    have h : (∫ x : E, bell x) * (∫ x : E, f ‖x‖ ∂stdGaussian E) =
        ∫ x : E, bell x * f ‖x‖ := by
      have h' := integral_smul_measure (μ := stdGaussian E) (fun x : E => f ‖x‖)
        (ENNReal.ofReal (∫ x : E, bell x))
      rw [← bell_dist, integral_withDensity_eq_integral_toReal_smul hm
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal bell_pos.le] at h'
      simpa only [smul_eq_mul, bell, ENNReal.toReal_ofReal (exp_pos _).le] using h'.symm
    rw [h, weighted hs, h₀]
    field_simp [(J_pos (d-1)).ne']
  have hu := (hi.trans_gt (div_pos (J_pos _) (J_pos _))).ne'
  rw [← hi, ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero hu)
    (ae_of_all _ (fun x => hf _ (norm_nonneg x)))]

end TruthMines.PhaseOverlap.Frame
