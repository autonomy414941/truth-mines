module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftHaarColumn
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Normalized changes of density

Control the squared relative error after multiplying the reference
measure by any weight in [a,1]. Both laws are probability measures
after the change.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel

open _root_.MeasureTheory

theorem stable {a b m q c d : ℝ}
    (hm : 0 < m) (h : m+a-(1-a)*c ≤ 2*b) (he : q-2*b+m ≤ c)
    (hpos : 0 < a-(1-a)*c) (hd : 0 ≤ d) (hc : c ≤ d*(a-(1-a)*c)) :
    0 < b ∧ q*m/b^2 - 1 ≤ d := by
  have hb : 0 < b := by linarith
  have hw : m*(a-(1-a)*c) ≤ b^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left h hm.le, sq_nonneg (b-m)]
  refine ⟨hb,?_⟩
  rw [sub_le_iff_le_add, div_le_iff₀ (pow_pos hb _)]
  nlinarith only [mul_le_mul_of_nonneg_right he hm.le, sq_nonneg (m-b),
    mul_le_mul_of_nonneg_left hc hm.le, mul_le_mul_of_nonneg_left hw hd]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

def changeLaw (w : C(X, ℝ)) : Measure X :=
  μ.withDensity fun x => ENNReal.ofReal (w x / (∫ z, w z ∂μ))

omit [CompactSpace X] [IsProbabilityMeasure μ] in
theorem changeIntegral (w : C(X, ℝ)) (hw : ∀ x, 0 ≤ w x)
    (f : X → ℝ) :
    (∫ x, f x ∂changeLaw μ w) = (∫ x, w x * f x ∂μ) / (∫ z, w z ∂μ) := by
  have m : 0 ≤ ∫ z, w z ∂μ := integral_nonneg hw
  rw [changeLaw, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (div_nonneg (hw _) m), smul_eq_mul]
  ring

omit [CompactSpace X] [IsProbabilityMeasure μ] in
theorem changeProb (w : C(X, ℝ)) (hw : ∀ x, 0 ≤ w x)
    (hp : 0 < ∫ x, w x ∂μ) : IsProbabilityMeasure (changeLaw μ w) := by
  rw [isProbabilityMeasure_iff_real]
  simpa [div_self hp.ne'] using changeIntegral μ w hw (fun _ => 1)

theorem moments {a c : ℝ} (w R : C(X, ℝ)) (ha : 0 < a)
    (hw : ∀ x, w x ∈ Set.Icc a 1) (hr : ∫ x, R x ∂μ = 1)
    (hc : (∫ x, (R x-1)^2 ∂μ) ≤ c) :
    0 < (∫ x, w x ∂μ) ∧
    (∫ x, w x ∂μ)+a-(1-a)*c ≤ 2*(∫ x, w x * R x ∂μ) ∧
    (∫ x, w x * (R x)^2 ∂μ)-2*(∫ x, w x * R x ∂μ)+(∫ x, w x ∂μ) ≤ c := by
  have h1 : a ≤ 1 := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    exact (hw x).1.trans (hw x).2
  have m : a ≤ ∫ x, w x ∂μ := by
    simpa using integral_mono (μ := μ) (integrable_const a)
      (finite w.continuous) (fun x => (hw x).1)
  refine ⟨ha.trans_le m,?_,?_⟩
  · have h (x : X) : w x-a+2*a*R x-(1-a)*(R x-1)^2 ≤ 2*(w x*R x) := by
      linarith only [mul_nonneg (sub_nonneg.mpr (hw x).1) (sq_nonneg (R x)),
        mul_nonneg (sub_nonneg.mpr (hw x).2) (sq_nonneg (R x-1))]
    have e := integral_mono (μ := μ) (finite (by fun_prop)) (finite (by fun_prop)) h
    rw [integral_sub (finite (by fun_prop)) (finite (by fun_prop)),
      integral_add (finite (by fun_prop)) (finite (by fun_prop)),
      integral_sub (finite w.continuous) (integrable_const _), integral_const,
      probReal_univ, one_smul,integral_const_mul, hr, integral_const_mul, integral_const_mul] at e
    linarith only [e, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h1)]
  · have h (x : X) : w x * R x ^ 2-2*(w x*R x)+w x ≤ (R x-1)^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr (hw x).2) (sq_nonneg (R x-1))]
    have e := integral_mono (μ := μ) (finite (by fun_prop)) (finite (by fun_prop)) h
    rw [integral_add (finite (by fun_prop)) (finite w.continuous),
      integral_sub (finite (by fun_prop)) (finite (by fun_prop)), integral_const_mul] at e
    exact e.trans hc

theorem reweighted {a c d : ℝ} (w R : C(X, ℝ)) (ha : 0 < a)
    (hw : ∀ x, w x ∈ Set.Icc a 1) (hr : ∫ x, R x ∂μ = 1)
    (hc : (∫ x, (R x-1)^2 ∂μ) ≤ c) (hpos : 0 < a-(1-a)*c)
    (hd : 0 ≤ d) (he : c ≤ d*(a-(1-a)*c)) :
    (∫ x, R x / (∫ z, R z ∂changeLaw μ w) ∂changeLaw μ w) = 1 ∧
    (∫ x, (R x / (∫ z, R z ∂changeLaw μ w)-1)^2 ∂changeLaw μ w) ≤ d := by
  obtain ⟨m,h,q⟩ := moments μ w R ha hw hr hc
  obtain ⟨b,hb⟩ := stable m h q hpos hd he
  have hp : ∀ x, 0 ≤ w x := fun x => ha.le.trans (hw x).1
  let := changeProb μ w hp m
  have v := normalizedColumn (changeLaw μ w) R
    (by rw [changeIntegral μ w hp]; exact div_pos b m)
  refine ⟨v.1,?_⟩
  rw [v.2,changeIntegral μ w hp,changeIntegral μ w hp]
  convert hb using 1
  field_simp

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel
