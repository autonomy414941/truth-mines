module

public import TruthMines.Results.ReciprocalIsotropy.Rotation
public import TruthMines.Results.ReciprocalIsotropy.Gaussian
import TruthMines.Core.Probability.GaussianProjection

/-!
# Absolute integrability for the two-sample identities

Integrating a bounded integrable test of the score over the second sample
gains one inverse power of the gradient. This is enough for cross terms.
For ratios, Young's inequality assigns half a power of the reciprocal
to a square-integrable Gaussian and the remaining singularity to the test.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Finset
open scoped RealInnerProductSpace
open TruthMines.Core.Probability.GaussianProjection

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "ν" => Measure.prod (stdGaussian E) (stdGaussian E)

def normalConst := (√(2 * π))⁻¹

lemma normalConst_pos : 0 < normalConst := by unfold normalConst; positivity

/-- Write the law of a projection in terms of its precision. -/
lemma projection_integral {u : E} (hu : u ≠ 0) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ y, g ⟪u, y⟫ ∂γ) = (normalConst * ‖u‖⁻¹) *
      ∫ t : ℝ, exp (-(t ^ 2 / 2) * (‖u‖ ^ 2)⁻¹) * g t := by
  have hn := norm_pos_iff.mpr hu
  have h : (‖u‖ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hn)).ne'
  rw [← integral_map (φ := fun y => ⟪u, y⟫) (by fun_prop) hg.aestronglyMeasurable,
    map_inner, integral_gaussianReal_eq_integral_smul h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [gaussianPDFReal, normalConst]
  rw [smul_eq_mul, Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq hn.le, mul_inv, sub_zero, mul_assoc]
  congr 3
  ring

lemma projection_bound {u : E} (hu : u ≠ 0) {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable g) :
    (∫ y, ‖g ⟪u, y⟫‖ ∂γ) ≤ normalConst * ‖u‖⁻¹ * ∫ t, ‖g t‖ := by
  rw [projection_integral hu hg.norm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg normalConst_pos.le (by positivity))
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by dsimp; positivity)
    hi.norm (ae_of_all _ fun t => ?_)
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (by positivity)))

namespace Arrangement

variable (A : Arrangement ι E)

lemma integrable_test {L : E → ℝ} (hL : Measurable L)
    (hI : Integrable (fun x => |L x| * ‖A.field x‖⁻¹) γ)
    {g : ℝ → ℝ} (hg : Measurable g) (hi : Integrable g)
    {K : ℝ} (hb : ∀ t, ‖g t‖ ≤ K) :
    Integrable (fun z : E × E => L z.1 * g (A.score z)) ν := by
  have hm : Measurable (fun z : E × E => L z.1 * g (A.score z)) := by fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x => ?_, ?_⟩
  · exact (Integrable.of_bound (μ := γ) (f := fun y => g (A.score (x, y))) (by apply Measurable.aestronglyMeasurable; fun_prop)
      K (ae_of_all _ fun y => hb (A.score (x, y)))).const_mul (L x)
  refine (hI.mul_const (normalConst * ∫ t, ‖g t‖)).mono'
    hm.norm.aestronglyMeasurable.integral_prod_right' ?_
  filter_upwards [A.ae_regular] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp only [norm_mul, score, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (projection_bound (A.field_ne hx) hg hi)
    (norm_nonneg (L x))).trans_eq ?_
  rw [Real.norm_eq_abs]
  ring

private lemma cross_bound {a b k r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (h₁ : a ≤ k * r) (h₂ : b ≤ k * r) : a * b * r⁻¹ ≤ k * min a b := by
  rw [← div_eq_mul_inv, div_le_iff₀ hr]
  rcases le_total a b with h|h
  · rw [min_eq_left h, mul_right_comm, mul_comm _ a]
    exact mul_le_mul_of_nonneg_left h₂ ha
  · rw [min_eq_right h, mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₁ hb

lemma integrable_cross {i j : ι} (hij : i ≠ j) :
    Integrable (fun x => |⟪A.v i, x⟫⁻¹ * ⟪A.v j, x⟫⁻¹| * ‖A.field x‖⁻¹) γ := by
  obtain ⟨B, -, hB⟩ := A.chamber_bound
  refine ((A.integrable_min hij).const_mul B).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [A.ae_regular] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul]
  exact cross_bound (abs_nonneg _) (abs_nonneg _) (norm_pos_iff.mpr (A.field_ne hx))
    (hB x hx i) (hB x hx j)

private lemma integrable_cube (i : ι) :
    Integrable (fun x => |halfInv ⟪A.v i, x⟫ ^ 3| * ‖A.field x‖⁻¹) γ := by
  obtain ⟨B, -, hB⟩ := A.chamber_bound
  refine ((integrable_halfInv (A.ne_zero i)).mul_const B).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [A.ae_regular] with x hx
  have h : 0 ≤ halfInv ⟪A.v i, x⟫ := by unfold halfInv; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    ← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.mpr (A.field_ne hx)), mul_assoc,
    pow_succ', sq_halfInv]
  exact mul_le_mul_of_nonneg_left (hB x hx i) h

private lemma young (a b t : ℝ) :
    ‖b / a * t‖ ≤ halfInv a * b ^ 2 + halfInv a ^ 3 * t ^ 2 := by
  have h : 0 ≤ halfInv a := by unfold halfInv; positivity
  rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_mul, ← sq_halfInv]
  have H := mul_nonneg h (sq_nonneg (|b| - halfInv a * |t|))
  have H' := mul_nonneg h (sq_nonneg (|b| + halfInv a * |t|))
  rw [← sq_abs b, ← sq_abs t]
  linear_combination H * (3 / 4) + H' * (1 / 4)

lemma integrable_ratio (i : ι) {g : ℝ → ℝ} (hg : Measurable g) (hi : Integrable g)
    {K : ℝ} (hb : ∀ t, ‖g t‖ ≤ K) :
    Integrable (fun z => A.ratio z i * g (A.score z)) ν := by
  have hg₂ : Integrable (fun t => g t ^ 2) := by
    simp_rw [sq]
    exact hi.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hb)
  have ht := A.integrable_test (L := fun x => halfInv ⟪A.v i, x⟫ ^ 3) (by fun_prop)
    (A.integrable_cube i) (g := fun t => g t ^ 2) (by fun_prop) hg₂
    (K := K ^ 2) (fun t => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb t) 2)
  have hy : Integrable (fun y => ⟪A.v i, y⟫ ^ 2) γ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mp (IsGaussian.memLp_dual γ (innerSL ℝ (A.v i)) 2 (by simp))
  refine (((integrable_halfInv (A.ne_zero i)).mul_prod hy).add ht).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun z => ?_)
  exact young _ _ _

end Arrangement
end TruthMines.ReciprocalIsotropy
