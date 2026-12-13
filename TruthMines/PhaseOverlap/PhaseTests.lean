module

public import TruthMines.PhaseOverlap.TwoCharts
public import TruthMines.PhaseOverlap.PhaseEnergy
public import Mathlib.Probability.Distributions.Cauchy

/-!
# Sharp quadratic testing for the projective phase

A uniform angle modulo π has standard Cauchy slope. We test the overlap
of the two observed laws with arbitrary nonnegative measurable functions
of both the frame and the slope. The cost on the input side uses only
the two labels and the angle between a cross-pair.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

local notation "P" => ENNReal.ofReal π

private lemma pi_inv : P * P⁻¹ = 1 :=
  ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top

private lemma inv_finite : P⁻¹ ≠ ∞ :=
  ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr pi_pos).ne'

lemma law_cauchy :
    cauchyMeasure 0 1 = volume.withDensity (fun t => P⁻¹ * weight t) := by
  rw [cauchyMeasure_of_scale_ne_zero _ one_ne_zero]
  apply withDensity_congr_ae
  have h : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  filter_upwards [h] with t ht
  simp only [cauchyPDF_def, cauchyPDFReal_def', NNReal.coe_one, inv_one, mul_one, sub_zero,
    div_one, weight, ite_eq_right ht, ENNReal.ofReal_mul (inv_pos.mpr pi_pos).le,
    ENNReal.ofReal_inv_of_pos pi_pos]

private lemma cauchy_cost {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    P * (∫⁻ t, weight t * (P⁻¹ * f t)^2) = ∫⁻ t, f t^2 ∂cauchyMeasure 0 1 := by
  have hm : Measurable (fun t => P⁻¹ * weight t) := measurable_const.mul weight_measurable
  rw [law_cauchy, lintegral_withDensity_eq_lintegral_mul _ hm (hf.pow_const (2 : ℕ)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  rw [Pi.mul_apply, mul_pow, sq (P⁻¹), mul_left_comm, ← mul_assoc P, ← mul_assoc P,
    pi_inv, one_mul, ← mul_assoc, mul_comm (weight t)]

def dimensionalFactor (d : ℕ) := ENNReal.ofReal (((d:ℝ)-2) / ((d:ℝ)-1))

lemma dimensionalFactor_eq (n : ℕ) : dimensionalFactor (n+3) = Frame.correction n := by
  rw [dimensionalFactor, Frame.correction, Nat.cast_add, Nat.cast_ofNat]
  congr 1
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "L" => Frame.law E
local notation "d" => Module.finrank ℝ E

private lemma scaling (ρ : E × E → Measure ℝ) (F : (E × E) × ℝ → ℝ≥0∞) :
    P * (2 * ∫⁻ p, observe ρ (fun z => P⁻¹ * F z) p ∂L) =
      2 * ∫⁻ p, observe ρ F p ∂L := by
  simp only [observe, lintegral_const_mul' _ _ inv_finite]
  rw [mul_left_comm, ← mul_assoc P, pi_inv, one_mul]

lemma angular_scaling {n : ℕ} (hn : d = n+3)
    (μ ν : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (l r : Label (sphere (0 : E) 1)) :
    P * (2 * (Frame.correction n * averageEnergy μ ν l r)) =
      dimensionalFactor d * energy μ ν l r angularKernel := by
    rw [hn, dimensionalFactor_eq, ← energy_eq, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
    ring

lemma cauchy_scaling {F : (E × E) × ℝ → ℝ≥0∞} (hf : Measurable F) :
    P * (∫⁻ p, ∫⁻ t, weight t * (P⁻¹ * F (p,t))^2 ∂volume ∂L) =
      ∫⁻ p, ∫⁻ t, F (p,t)^2 ∂cauchyMeasure 0 1 ∂L := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun p => cauchy_cost (f := fun t => F (p,t))
      (hf.comp measurable_prodMk_left)

/-- Joint quadratic dual bound, with sharp constant in every dimension d ≥ 3. -/
theorem phase_tests (hd : 3 ≤ d) (μ ν : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (l r : Label (sphere (0 : E) 1))
    {F : (E × E) × ℝ → ℝ≥0∞} (hf : Measurable F) :
    2 * (∫⁻ p, observe (common μ ν) F p ∂L) ≤
      2 * (∫⁻ p, observe (paid μ ν l r) F p ∂L) +
        (∫⁻ p, ∫⁻ t, F (p,t)^2 ∂cauchyMeasure 0 1 ∂L) +
          dimensionalFactor d * energy μ ν l r angularKernel := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, d = n+3 := ⟨d-3, by omega⟩
  have hf' : Measurable (fun z => P⁻¹ * F z) := measurable_const.mul hf
  have h := mul_le_mul_right (Frame.two_charts hn μ ν l r hf') P
  rw [mul_add, mul_add, scaling, scaling, angular_scaling hn, cauchy_scaling hf] at h
  exact h

end TruthMines.PhaseOverlap
