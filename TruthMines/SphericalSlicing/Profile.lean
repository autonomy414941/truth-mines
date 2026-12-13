module

public import TruthMines.SphericalSlicing.Ridge
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Positive finite differences of the square root kernel

Taking the differences before estimating is essential. The resulting
profile is positive and has as many finite moments as needed.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def weight (k j : ℕ) (u t : ℝ) :=
  exp (-((j:ℝ) + 1 + u ^ 2) * t ^ 2) * (1 - exp (-t^2)) ^ k

def profile (k j : ℕ) (u : ℝ) := (∫ t, weight k j u t) / √π

lemma weight_nonneg (k j : ℕ) (u t : ℝ) : 0 ≤ weight k j u t := by
  unfold weight
  have h : 0 ≤ 1 - exp (-t^2) := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
  positivity

lemma weight_le (k j : ℕ) (u t : ℝ) : weight k j u t ≤ exp (-((j:ℝ)+1+u^2) * t^2) := by
  apply mul_le_of_le_one_right (exp_pos _).le
  exact pow_le_one₀ (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith)))
    (sub_le_self _ (exp_pos _).le)

lemma weight_integrable (k j : ℕ) (u : ℝ) : Integrable (weight k j u) := by
  refine (integrable_exp_neg_mul_sq (show 0 < (j:ℝ) + 1 + u^2 by positivity)).mono'
    (by unfold weight; fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg ..)]
  exact weight_le ..

lemma profile_pos (k j : ℕ) (u : ℝ) : 0 < profile k j u := by
  apply div_pos _ (by positivity)
  refine integral_pos_of_integrable_nonneg_nonzero (by unfold weight; fun_prop)
    (weight_integrable k j u) (weight_nonneg k j u) (x := 1) ?_
  unfold weight
  have h : 0 < 1 - exp (-(1:ℝ)^2) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  positivity

lemma measurable_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure B} [SFinite μ] {f : A → B → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫ y, f x y ∂μ) :=
  hf.stronglyMeasurable.integral_prod_right'.measurable

@[fun_prop] lemma measurable_profile (k j : ℕ) : Measurable (profile k j) := by
  unfold profile weight
  exact (measurable_integral (by unfold Function.uncurry; fun_prop)).div_const _

lemma profile_zero (j : ℕ) (u : ℝ) : profile 0 j u = 1 / √((j:ℝ)+1+u^2) := by
  simp only [profile, weight, pow_zero, mul_one, integral_gaussian, Real.sqrt_div pi_pos.le]
  field_simp

lemma profile_le_one (k j : ℕ) (u : ℝ) : profile k j u ≤ 1 := by
  calc profile k j u
    _ ≤ profile 0 j u := div_le_div_of_nonneg_right
      (integral_mono (weight_integrable ..) (weight_integrable ..)
        (fun t => by simpa [weight] using weight_le k j u t)) (by positivity)
    _ ≤ 1 := by
      rw [profile_zero, div_le_iff₀ (by positivity), one_mul, Real.one_le_sqrt]
      linarith [Nat.cast_nonneg (α := ℝ) j, sq_nonneg u]

lemma profile_succ (k j : ℕ) (u : ℝ) :
    profile (k+1) j u = profile k j u - profile k (j+1) u := by
  rw [profile, profile, profile, ← sub_div, ← integral_sub (weight_integrable ..) (weight_integrable ..)]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [weight, Nat.cast_add, Nat.cast_one, pow_succ _ k]
  rw [show -((j:ℝ)+1+1+u^2)*t^2 = -((j:ℝ)+1+u^2)*t^2 + -t^2 by ring, exp_add]
  ring

end TruthMines.SphericalSlicing
