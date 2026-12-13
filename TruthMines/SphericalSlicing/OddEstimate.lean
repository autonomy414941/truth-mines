module

public import TruthMines.SphericalSlicing.Inversion

/-!
# Quantitative hemisphere recovery of odd functions
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def loss (n : ℕ) :=
  (expense n 0 + 14 * moment^2 * tailConst n) / (moment * axial * mass n 1)

lemma loss_pos (n : ℕ) : 0 < loss n := by
  have := expense_pos n 0
  have := moment_pos
  have := tailConst_nonneg n
  have := axial_pos
  have := mass_pos n 1
  unfold loss
  positivity

private lemma combine {n : ℕ} (hn : 0 < n) {ε P D A : ℝ} (he : 0 < ε) (hε : ε ≤ 1)
    (hD : 0 ≤ D)
    (h1 : moment * |A| ≤ ε * expense n 0 * D)
    (h2 : |A - axial * mass n ε * P| ≤ 2 * (7 * moment * tail n ε)) :
    ε^n * |P| ≤ loss n * ε * (ε^n + D) := by
  have hm := moment_pos
  have ha := axial_pos
  have hx := mass_pos n 1
  have ht := tailConst_nonneg n
  have hk := expense_pos n 0
  have h3 : axial * mass n ε * |P| ≤ |A| + 14 * moment * (ε^n * ε * tailConst n) := by
    have hu := abs_sub_abs_le_abs_sub (axial * mass n ε * P) A
    rw [abs_sub_comm, abs_mul, abs_of_pos (mul_pos ha (mass_pos ..))] at hu
    linarith only [hu, h2, mul_le_mul_of_nonneg_left (tail_upper hn he) hm.le]
  have h4 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mass_lower hn he hε) ha.le) (abs_nonneg P)).trans h3
  unfold loss
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h4 hm.le, h1,
    show 0 ≤ expense n 0 * ε * ε^n by positivity,
    show 0 ≤ moment^2 * tailConst n * ε * D by positivity]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

local notation "S" => sphere (0 : E) 1
variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {b : (sphere (0 : E) 1) → ℝ} {f : E → ℝ}

namespace Multiplier

variable (hb : Multiplier b) (hf : OddTest f) {n : ℕ} {ε : ℝ}
include hb hf

omit [FiniteDimensional ℝ E] in
lemma test_integrable :
    Integrable (fun x : S => b x * f x) μ := by
  refine int_bounded (hb.meas.mul (hf.continuous.measurable.comp measurable_subtype_coe))
    (K := 1) fun x => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb.bound x)).trans
    ((hf.bound _).trans (by simp))

lemma pair_error (hd : Module.finrank ℝ E = n+1) (ε : ℝ) :
    |pair μ ν b (smooth f ε n 0) - axial * mass n ε * pair μ ν b f| ≤
      2 * (7 * moment * tail n ε) := by
  rw [pair, pair, ← gap_smul]
  refine gap_error (hb.smooth_integrable μ hf ..) (hb.smooth_integrable ν hf ..)
    ((hb.test_integrable μ hf).const_mul _) ((hb.test_integrable ν hf).const_mul _) (fun x => ?_)
  rw [mul_left_comm (axial * _), ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb.bound x)).trans
    (hf.approximation hd ε (by simp))

/-- Uniform in the multiplier, the test function and both source measures. -/
theorem odd_estimate (hd : Module.finrank ℝ E = n+1) (hn : 2 ≤ n)
    (he : 0 < ε) (hε : ε ≤ 1) :
    ε^n * |pair μ ν b f| ≤ loss n * ε * (ε^n + hemispheres μ ν b) :=
  combine (by omega) he hε (hemispheres_nonneg μ ν b)
    (hb.inversion μ ν hf (by omega) he hε n 0) (hb.pair_error μ ν hf hd ε)

end Multiplier

end TruthMines.SphericalSlicing
