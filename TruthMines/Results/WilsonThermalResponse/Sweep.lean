module

public import TruthMines.Results.WilsonThermalResponse.Pool
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonThermalResponse

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

open MeasureTheory Real

namespace Pool

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The two estimates on the conditional weighted test are the trivial L¹ estimate
and the Hölder estimate from the product Sobolev bound. -/
theorem conditional_test {a d y f z p t : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hy : 0 ≤ y) (hf : 0 ≤ f)
    (hz : 0 < z) (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : p * (1-t) = t)
    (h1 : y ≤ d) (h2 : y ≤ a * f ^ p) :
    y ≤ z ^ t * ((1-t) * a + t * (d * f / z)) := by
  have h := sub_nonneg.mpr ht'
  calc
    y = y ^ (1-t) * y ^ t := by
      rw [← rpow_add_of_nonneg hy h ht, sub_add_cancel, rpow_one]
    _ ≤ (a * f ^ p) ^ (1-t) * d ^ t := by
      exact mul_le_mul (rpow_le_rpow hy h2 h) (rpow_le_rpow hy h1 ht)
        (rpow_nonneg hy _) (rpow_nonneg (hy.trans h2) _)
    _ = z ^ t * (a ^ (1-t) * (d * f / z) ^ t) := by
      rw [mul_rpow ha (rpow_nonneg hf _), ← rpow_mul hf, hp,
        div_rpow (mul_nonneg hd hf) hz.le, mul_rpow hd hf]
      have hz' := rpow_pos_of_pos hz t
      field_simp
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (geom_mean_le_arith_mean2_weighted h ht ha
        (div_nonneg (mul_nonneg hd hf) hz.le) (sub_add_cancel 1 t)) (rpow_nonneg hz.le _)

/-- The functions may live on a marked space. In that case the integrals also sum
over the mark. In one resampling step y, d and f stand for averages of the weighted
test, the weight and the test. The cost a is the squared mixed-derivative norm. -/
structure Resampling (μ : Measure Ω) (p T A B : ℝ) where
  a : Ω → ℝ
  d : Ω → ℝ
  y : Ω → ℝ
  f : Ω → ℝ
  int_a : Integrable a μ
  int_y : Integrable y μ
  int_next : Integrable (fun x => d x * f x) μ
  estimates : ∀ᵐ x ∂μ, 0 ≤ a x ∧ 0 ≤ d x ∧ 0 ≤ y x ∧ 0 ≤ f x ∧ y x ≤ d x ∧
    y x ≤ a x * f x ^ p
  budget : ∫ x, a x ∂μ ≤ T
  input : A = ∫ x, y x ∂μ
  output : B = ∫ x, d x * f x ∂μ

theorem Resampling.pull {p t T A B z : ℝ} (w : Resampling μ p T A B)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : p * (1-t) = t) (hz : 0 < z) (hb : B ≤ T * z) :
    A ≤ T * z ^ t := by
  let g := fun x => w.d x * w.f x / z
  have hi := w.int_a.const_mul (1-t)
  have hg : Integrable g μ := w.int_next.div_const z
  have h := integral_mono_ae w.int_y ((hi.add (hg.const_mul t)).const_mul (z ^ t)) (by
    filter_upwards [w.estimates] with x hx
    obtain ⟨ha,hd,hy,hf,h1,h2⟩ := hx
    exact conditional_test ha hd hy hf hz ht ht' hp h1 h2)
  have hgt : (∫ x, g x ∂μ) ≤ T := by
    dsimp only [g]
    rw [integral_div, ← w.output]
    exact (div_le_iff₀ hz).mpr hb
  rw [w.input]
  refine h.trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hi (hg.const_mul t), integral_const_mul,
    integral_const_mul, mul_comm T]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hz.le _)
  linarith only [mul_le_mul_of_nonneg_left w.budget (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hgt ht]

theorem pull_sequence {p t T z : ℝ} {A : ℕ → ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : p * (1-t) = t) (hz : 0 < z)
    (n : ℕ) (step : ∀ j < n, Resampling μ p T (A j) (A (j+1)))
    (h : A n ≤ T * z) : A 0 ≤ T * z ^ (t ^ n) := by
  induction n generalizing z with
  | zero => simpa using h
  | succ n ih =>
    have h' := (step n (Nat.lt_succ_self _)).pull ht ht' hp hz h
    rw [pow_succ', rpow_mul hz.le]
    exact ih (rpow_pos_of_pos hz _) (fun j hj => step j (Nat.lt_succ_of_lt hj)) h'

end Pool

end TruthMines.Results.WilsonThermalResponse
