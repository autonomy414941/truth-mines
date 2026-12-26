module

public import TruthMines.Results.ReciprocalIsotropy.Singular
public import TruthMines.Results.ReciprocalIsotropy.Moments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recovering conditional moments from one-sided Gaussian windows

Testing with t on the interval (√(2n), √(2(n+1))] produces the nth power of
exp(-height), multiplied by a positive factor independent of n. This avoids
differentiating a family of singular integrals.
-/

@[expose] public section

open MeasureTheory Set Real Finset ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy

def edge (n : ℕ) := √(2 * (n : ℝ))

def cut (n : ℕ) : ℝ → ℝ := (Set.Ioc (edge n) (edge (n + 1))).indicator (fun _ => 1)

def window (n : ℕ) (t : ℝ) := t * cut n t

def damp (h : ℝ) := normalConst * √h * ((1 - exp (-h)) / h)

@[fun_prop] lemma measurable_cut (n : ℕ) : Measurable (cut n) :=
  measurable_const.indicator measurableSet_Ioc

@[fun_prop] lemma measurable_window (n : ℕ) : Measurable (window n) := by unfold window; fun_prop

@[fun_prop] lemma measurable_damp : Measurable damp := by unfold damp; fun_prop

lemma damp_pos {h : ℝ} (hh : 0 < h) : 0 < damp h :=
  mul_pos (mul_pos normalConst_pos (sqrt_pos_of_pos hh))
    (div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hh))) hh)

lemma cut_bound (n : ℕ) (t : ℝ) : ‖cut n t‖ ≤ 1 := by
  by_cases h : t ∈ Set.Ioc (edge n) (edge (n+1)) <;> simp [cut, h]

lemma window_bound (n : ℕ) (t : ℝ) : ‖window n t‖ ≤ edge (n + 1) := by
  have hn : 0 ≤ edge n := sqrt_nonneg _
  by_cases h : t ∈ Set.Ioc (edge n) (edge (n+1))
  · simpa [window, cut, h, Real.norm_eq_abs, abs_of_nonneg (hn.trans h.1.le)] using h.2
  · simpa [window, cut, h] using (show 0 ≤ edge (n+1) from sqrt_nonneg _)

lemma cut_integrable (n : ℕ) : Integrable (cut n) := by
  rw [cut, integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const measure_Ioc_lt_top.ne

lemma window_integrable (n : ℕ) : Integrable (window n) := by
  have hw : window n = (Set.Ioc (edge n) (edge (n + 1))).indicator id := by
    ext t
    by_cases ht : t ∈ Set.Ioc (edge n) (edge (n+1)) <;> simp [window, cut, ht]
  rw [hw, integrable_indicator_iff measurableSet_Ioc]
  exact (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self

lemma window_integral (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫ t, exp (-(t ^ 2 / 2) * h) * window n t) =
       (1 - exp (-h)) / h * exp (-h) ^ n := by
  let f := fun t : ℝ => -exp (-(t ^ 2 / 2) * h) / h
  have hn : edge n ≤ edge (n + 1) := Real.sqrt_le_sqrt (by push_cast; linarith)
  have hd (t : ℝ) : HasDerivAt f (exp (-(t ^ 2 / 2) * h) * t) t := by
    have H := ((((((hasDerivAt_id' t).pow 2).div_const 2).neg.mul_const h).exp).neg.div_const h)
    convert H using 1
    simp only [Pi.neg_apply, Pi.pow_apply]
    field_simp
    ring
  have hf (k : ℕ) : f (edge k) = -exp (-h) ^ k / h := by
    dsimp [f, edge]
    rw [sq_sqrt (by positivity), show -(2 * k / 2 : ℝ) * h = k * -h by ring, exp_nat_mul]
  have hw : (fun t => exp (-(t ^ 2 / 2) * h) * window n t) =
      (Set.Ioc (edge n) (edge (n + 1))).indicator (fun t => exp (-(t ^ 2 / 2) * h) * t) := by
    ext t
    by_cases ht : t ∈ Set.Ioc (edge n) (edge (n+1)) <;> simp [window, cut, ht]
  rw [hw, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hn,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous (fun t : ℝ => exp (-(t ^ 2 / 2) * h) * t)).intervalIntegrable _ _),
    hf, hf, pow_succ]
  ring

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "ν" => Measure.prod (stdGaussian E) (stdGaussian E)

namespace Arrangement

variable (A : Arrangement ι E)

def code (x : E) := exp (-A.height x)

@[fun_prop] lemma measurable_code : Measurable A.code := by unfold code; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma code_mem (x : E) : A.code x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold height; positivity))⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma decode (x : E) : -log (A.code x) = A.height x := by simp [code]

lemma window_mean {x : E} (hx : A.Regular x) (n : ℕ) :
    (∫ y, window n (A.score (x, y)) ∂γ) = damp (A.height x) * A.code x ^ n := by
  change (∫ y, window n ⟪A.field x, y⟫ ∂γ) = _
  rw [projection_integral (A.field_ne hx) (measurable_window n),
    ← show A.height x = (‖A.field x‖ ^ 2)⁻¹ from rfl, window_integral n (A.height_pos hx), damp, code]
  rw [show √(A.height x) = ‖A.field x‖⁻¹ from by
    rw [height, sqrt_inv, sqrt_sq (norm_nonneg _)]]
  ring

lemma transfer {D : E → ℝ} {F : E × E → ℝ} {n : ℕ} (hi : Integrable F ν)
    (hF : ∀ x, A.Regular x → (∫ y, F (x, y) ∂γ) = D x * ∫ y, window n (A.score (x, y)) ∂γ) :
    Integrable (fun x => D x * damp (A.height x) * A.code x ^ n) γ ∧
    (∫ x, D x * damp (A.height x) * A.code x ^ n ∂γ) = ∫ z, F z ∂ν := by
  have he : (fun x => ∫ y, F (x, y) ∂γ) =ᵐ[γ]
      fun x => D x * damp (A.height x) * A.code x ^ n := by
    filter_upwards [A.ae_regular] with x hx
    rw [hF x hx, A.window_mean hx n, mul_assoc]
  exact ⟨hi.integral_prod_left.congr he, (integral_congr_ae he.symm).trans (integral_prod F hi).symm⟩

lemma zero_test {D : E → ℝ} (hD : Measurable D)
    (hm : ∀ n : ℕ, Integrable (fun x => D x * damp (A.height x) * A.code x ^ n) γ ∧
      (∫ x, D x * damp (A.height x) * A.code x ^ n ∂γ) = 0)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, D x * f (A.height x) ∂γ) = 0 := by
  have hi : Integrable (fun x => D x * damp (A.height x)) γ := by simpa using (hm 0).1
  have h := weighted_zero_of_moments A.measurable_code (ae_of_all _ A.code_mem)
    (D := fun x => D x * damp (A.height x)) (by fun_prop) hi (fun n => (hm n).2)
    (f := fun t => f (-log t) / damp (-log t)) (by fun_prop)
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [A.ae_regular] with x hx
  rw [A.decode, mul_assoc, mul_div_cancel₀ _ (damp_pos (A.height_pos hx)).ne']

end Arrangement
end TruthMines.ReciprocalIsotropy
