module

public import TruthMines.SphericalSlicing.Cancellation

/-!
# Testing a difference of probability measures
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

def gap (μ ν : Measure A) (f : A → ℝ) :=
  (∫ x, f x ∂μ) - ∫ x, f x ∂ν

variable {μ ν : Measure A} {P : Measure B} {f g : A → ℝ}

lemma gap_smul (μ ν : Measure A) (c : ℝ) (f : A → ℝ) :
    gap μ ν (fun x => c * f x) = c * gap μ ν f := by
  simp only [gap, integral_const_mul, mul_sub]

lemma gap_sub (h1 : Integrable f μ) (h2 : Integrable f ν)
    (h3 : Integrable g μ) (h4 : Integrable g ν) :
    gap μ ν (fun x => f x - g x) = gap μ ν f - gap μ ν g := by
  rw [gap, gap, gap, integral_sub h1 h3, integral_sub h2 h4]
  ring

lemma gap_add (h1 : Integrable f μ) (h2 : Integrable f ν)
    (h3 : Integrable g μ) (h4 : Integrable g ν) :
    gap μ ν (fun x => f x + g x) = gap μ ν f + gap μ ν g := by
  rw [gap, gap, gap, integral_add h1 h3, integral_add h2 h4]
  ring

lemma gap_congr (μ ν : Measure A) (h : ∀ x, f x = g x) : gap μ ν f = gap μ ν g :=
  congrArg _ (funext h)

lemma int_bounded [IsFiniteMeasure μ] (hm : Measurable f) {K : ℝ} (hb : ∀ x, |f x| ≤ K) :
    Integrable f μ :=
  (integrable_const K).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma abs_mean_le {C : ℝ} (h : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)).trans (by simp)

lemma gap_bound (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : ℝ} (h : ∀ x, |f x| ≤ C) : |gap μ ν f| ≤ 2*C := by
  rw [gap, two_mul]
  exact (abs_sub ..).trans (add_le_add (abs_mean_le h) (abs_mean_le h))

lemma gap_error {C : ℝ} (h1 : Integrable f μ) (h2 : Integrable f ν)
    (h3 : Integrable g μ) (h4 : Integrable g ν) (h : ∀ x, |f x - g x| ≤ C) :
    |gap μ ν f - gap μ ν g| ≤ 2*C := by
  rw [← gap_sub h1 h2 h3 h4]
  exact gap_bound μ ν h

variable [SFinite P]

lemma gap_integral {F : A → B → ℝ} (h1 : Integrable (Function.uncurry F) (μ.prod P))
    (h2 : Integrable (Function.uncurry F) (ν.prod P)) :
    gap μ ν (fun x => ∫ y, F x y ∂P) = ∫ y, gap μ ν (fun x => F x y) ∂P := by
  simp only [gap]
  rw [integral_integral_swap h1, integral_integral_swap h2,
    integral_sub (f := fun y => ∫ x, F x y ∂μ) (g := fun y => ∫ x, F x y ∂ν)
      h1.integral_prod_right h2.integral_prod_right]

lemma measurable_gap (μ ν : Measure A) [SFinite μ] [SFinite ν]
    {F : B → A → ℝ} (hm : Measurable (Function.uncurry F)) :
    Measurable (fun y => gap μ ν (F y)) :=
  (measurable_integral hm).sub (measurable_integral hm)

end TruthMines.SphericalSlicing
