module

public import TruthMines.Results.PositiveTwists.Contraction
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # A summable density for all rows and ordinates -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

def weight (D : Rows ι) (it : ι × ℝ) : ℝ :=
  D.height 1 it.1 it.2 * D.decay it.1 it.2

theorem weight_pos (D : Rows ι) (it : ι × ℝ) : 0 < D.weight it :=
  mul_pos (D.hpos le_rfl _ _) (D.dpos _ _)

theorem weight_cont (D : Rows ι) (i : ι) : Continuous (fun t => D.weight (i,t)) := by
  simp only [weight, height, decay]
  fun_prop (disch := intro; positivity)

theorem weight_bound (D : Rows ι) (i : ι) (t : ℝ) :
    D.weight (i,t) ≤ (1 + D.q i) * Real.exp (-D.β * D.q i) *
      (3 * (1 + ‖t‖) ^ (-(3/2 : ℝ))) := by
  rw [Real.norm_eq_abs]
  have hp : 1 ≤ 1+|t| := by simp
  have hq := D.q_nonneg i
  have hh : D.height 1 i t ≤ (1+D.q i) * 3 * (1+|t|) ^ (1/2:ℝ) := by
    have h1 := Real.one_le_rpow hp (by norm_num : (0:ℝ) ≤ 1/2)
    have h2 := Real.log_le_rpow_div (zero_le_one.trans hp) (by norm_num : (0:ℝ) < 1/2)
    unfold height
    nlinarith
  have he : (1+|t|) ^ (-(3/2:ℝ)) = (1+|t|) ^ (1/2:ℝ) / (1+|t|)^2 := by
    rw [show -(3/2:ℝ) = (1/2:ℝ)-2 by norm_num,
      Real.rpow_sub (by positivity), Real.rpow_two]
  refine (mul_le_mul_of_nonneg_right hh (D.dpos i t).le).trans ?_
  rw [he, decay]
  exact le_of_eq (by ring)

def ordinateMajor (t : ℝ) := 3 * (1 + ‖t‖) ^ (-(3/2 : ℝ))

theorem int_ordinateMajor : Integrable ordinateMajor :=
  (integrable_one_add_norm (by simp; norm_num :
    (Module.finrank ℝ ℝ : ℝ) < 3/2)).const_mul _

theorem weight_int (D : Rows ι) (i : ι) : Integrable (fun t => D.weight (i,t)) := by
  refine (int_ordinateMajor.const_mul ((1+D.q i) * Real.exp (-D.β * D.q i))).mono'
    (D.weight_cont i).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (D.weight_pos _)]
  exact D.weight_bound i t

theorem integral_weight_pos (D : Rows ι) (i : ι) :
    0 ≤ ∫ t, D.weight (i,t) := integral_nonneg (fun _ => (D.weight_pos _).le)

theorem mass_ge (D : Rows ι) : 1 ≤ D.mass := by
  exact le_add_of_nonneg_right (tsum_nonneg (D.integral_weight_pos))

theorem budget_ge (D : Rows ι) {C : ℝ} (hc : 1 ≤ C) : 1 ≤ D.budget C :=
  one_le_mul_of_one_le_of_one_le (by linarith) D.mass_ge

theorem weight_sum (D : Rows ι) : Summable (fun i => ∫ t, D.weight (i,t)) := by
  apply Summable.of_nonneg_of_le D.integral_weight_pos _ (D.count.mul_right (∫ t, ordinateMajor t))
  intro i
  rw [← integral_const_mul]
  exact integral_mono (D.weight_int i) (int_ordinateMajor.const_mul _) (D.weight_bound i)

variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Counting measure in the row, Lebesgue measure in the ordinate. -/
abbrev board (ι : Type) [MeasurableSpace ι] : Measure (ι × ℝ) :=
  Measure.count.prod volume

theorem line_sum {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : ι × ℝ → V} (hf : Integrable f (board ι)) :
    (∫ it, f it ∂board ι) = ∑' i, ∫ t : ℝ, f (i,t) := by
  rw [integral_prod f hf, integral_countable hf.integral_prod_left]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]

theorem weight_integrable (D : Rows ι) : Integrable D.weight (board ι) := by
  have hm : Measurable D.weight :=
    measurable_from_prod_countable_right fun i => (D.weight_cont i).measurable
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ D.weight_int, integrable_count_iff.mpr ?_⟩
  convert D.weight_sum using 1
  funext i
  simp only [Real.norm_eq_abs, abs_of_pos (D.weight_pos _), abs_of_nonneg (D.integral_weight_pos _)]

theorem integral_weight (D : Rows ι) : (∫ it, D.weight it ∂board ι) ≤ D.mass := by
  rw [line_sum D.weight_integrable]
  exact le_add_of_nonneg_left zero_le_one

end Rows

end TruthMines.Results.PositiveTwists
