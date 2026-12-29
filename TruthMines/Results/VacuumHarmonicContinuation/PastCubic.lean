module

public import TruthMines.Results.VacuumHarmonicContinuation.PastLayers
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cubic maximal inequality on every initial subinterval -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Past

variable {a b t l m : ℝ} {f : ℝ → ℝ}

lemma layer_linear (v w : ℝ) :
    (∫ x in (0:ℝ)..w, x * (v - x)) = v * w^2/2 - w^3/3 := by
  have he (x : ℝ) : x * (v-x) = x*v - x^2 := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_mul_const,integral_id,integral_pow]
  · norm_num
    ring
  · exact (continuous_id.mul continuous_const).intervalIntegrable _ _
  exact (continuous_id.pow 2).intervalIntegrable _ _

theorem peak_cube (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ f t) :
    0 ≤ ∫ t in a..b, 4*f t^3 - peak a f t^3 := by
  have hi := layers hab hf hn (k := id) continuousOn_id (fun _ h => h)
  simp only [id_eq,layer_linear] at hi
  have he : 0 ≤ ∫ t in a..b, 6 * (f t * peak a f t^2/2 - peak a f t^3/3) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_nonneg (by norm_num) hi
  have hm := peak_cont hf
  refine he.trans (intervalIntegral.integral_mono_on hab ?_ ?_ ?_)
  · exact ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)
  · exact ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)
  intro t ht
  have hn' := (hn t ht).trans (peak_self hf ht)
  have h := mul_nonneg (sq_nonneg (2*f t - peak a f t)) (add_nonneg (hn t ht) hn')
  nlinarith only [h]

lemma positive_weight {w v : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hp : 0 ≤ w b) (hn : ∀ x ∈ Icc a b, v x ≤ 0)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt w (v x) x)
    (h : ∀ t ∈ Icc a b, 0 ≤ ∫ s in a..t, f s) :
    0 ≤ ∫ s in a..b, w s * f s := by
  let G (t : ℝ) := ∫ s in a..t, f s
  have hc : ContinuousOn G (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval
      (f := f) (a := a) (b := b) (μ := volume) (by rw [uIcc_of_le hab]; exact hf.integrableOn_Icc)
  have hi : IntervalIntegrable (fun x => w x * f x) volume a b := (hw.mul hf).intervalIntegrable_of_Icc (μ := volume) hab
  have hj : IntervalIntegrable (fun x => v x * G x) volume a b := (hv.mul hc).intervalIntegrable_of_Icc (μ := volume) hab
  have he : (∫ t in a..b, v t * G t + w t * f t) = w b * G b - w a * G a := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      (f := fun t => w t * G t) (hw.mul hc) ?_ (hj.add hi)
    intro t ht
    have hc' := hf.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hft := (hf.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc
      (μ := volume) ht.1.le
    have hg : HasDerivAt G (f t) t := intervalIntegral.integral_hasDerivAt_right hft
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) hc'
    exact ((hd t ht).mul hg).hasDerivWithinAt
  have h₀ : (∫ t in a..b, v t * G t) ≤ 0 := by
    simpa using intervalIntegral.integral_mono_on hab hj (intervalIntegrable_const (c := (0:ℝ)))
      (fun t ht => mul_nonpos_of_nonpos_of_nonneg (hn t ht) (h t ht))
  have h₁ : 0 ≤ w b * G b := mul_nonneg hp (h b (right_mem_Icc.mpr hab))
  have h₂ : G a = 0 := intervalIntegral.integral_same
  rw [intervalIntegral.integral_add hj hi,h₂,mul_zero,sub_zero] at he
  linarith

theorem weighted_cube {w v : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hw : ContinuousOn w (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hp : 0 ≤ w b) (hn' : ∀ x ∈ Icc a b, v x ≤ 0)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt w (v x) x) :
    (∫ t in a..b, w t * peak a f t^3) ≤ 4*(∫ t in a..b, w t * f t^3) := by
  have hm := peak_cont hf
  have h := positive_weight (f := fun t => 4*f t^3 - peak a f t^3) hab
    (by fun_prop) hw hv hp hn' hd fun t ht =>
      peak_cube ht.1 (hf.mono (Icc_subset_Icc_right ht.2))
        (fun _ h => hn _ (Icc_subset_Icc_right ht.2 h))
  simp only [mul_sub,mul_left_comm (w _) (4:ℝ)] at h
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul] at h
  · exact sub_nonneg.mp h
  · exact ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)
  exact ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)

end Past

end TruthMines.Results.VacuumHarmonicContinuation
