/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.MetricMomentExtrapolation.Moments
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public noncomputable section

namespace TruthMines.Core.Analysis.MetricMomentExtrapolation

open Finset Set MeasureTheory

/-- Length measure on a finite threshold interval. -/
def thresholdMeasure (a b : ℝ) : Measure ℝ := volume.restrict (Ioc a b)

instance thresholdFinite (a b : ℝ) : IsFiniteMeasure (thresholdMeasure a b) := by
  unfold thresholdMeasure; infer_instance

theorem thresholdMass {a b : ℝ} (h : a ≤ b) :
    (thresholdMeasure a b).real Set.univ = b-a := by
  rw [thresholdMeasure, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le h]

/-- Indicator of the thresholds that separate two real numbers. -/
def gapIndicator (u v : ℝ) : ℝ → ℝ :=
  (Ico (min u v) (max u v)).indicator (fun _ => 1)

theorem gap_integrable (a b u v : ℝ) :
    Integrable (gapIndicator u v) (thresholdMeasure a b) :=
  (integrable_const (1:ℝ)).indicator measurableSet_Ico

theorem gap_integral_le (a b u v : ℝ) :
    (∫ R, gapIndicator u v R ∂thresholdMeasure a b) ≤ |u-v| := by
  rw [gapIndicator, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one,
    thresholdMeasure, measureReal_restrict_apply measurableSet_Ico]
  calc
    _ ≤ volume.real (Ico (min u v) (max u v)) := measureReal_mono inter_subset_left (by simp [Real.volume_Ico])
    _ = |u-v| := by rw [Real.volume_real_Ico_of_le min_le_max, max_sub_min_eq_abs, abs_sub_comm v u]

theorem gap_integral_eq {a b u v : ℝ} (ha : a < min u v) (hb : max u v ≤ b) :
    (∫ R, gapIndicator u v R ∂thresholdMeasure a b) = |u-v| := by
  rw [gapIndicator, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one,
    thresholdMeasure, measureReal_restrict_apply measurableSet_Ico,
    inter_eq_left.mpr (show Ico (min u v) (max u v) ⊆ Ioc a b from
      fun _ h => ⟨ha.trans_le h.1, h.2.le.trans hb⟩),
    Real.volume_real_Ico_of_le min_le_max, max_sub_min_eq_abs, abs_sub_comm v u]

theorem gap_eq_abs (u v R : ℝ) :
    gapIndicator u v R = |(if u ≤ R then (1:ℝ) else 0) -
      (if v ≤ R then (1:ℝ) else 0)| := by
  by_cases huv : u ≤ v
  · by_cases hu : u ≤ R <;> by_cases hv : v ≤ R
    · simp [gapIndicator, min_eq_left huv, max_eq_right huv, hu, hv, Set.mem_Ico]
    · simp [gapIndicator, min_eq_left huv, max_eq_right huv, hu, hv, Set.mem_Ico,
        lt_of_not_ge hv]
    · exact (hu (huv.trans hv)).elim
    · simp [gapIndicator, min_eq_left huv, max_eq_right huv, hu, hv, Set.mem_Ico]
  · have hvu := le_of_lt (lt_of_not_ge huv)
    by_cases hu : u ≤ R <;> by_cases hv : v ≤ R
    · simp [gapIndicator, min_eq_right hvu, max_eq_left hvu, hu, hv, Set.mem_Ico]
    · exact (hv (hvu.trans hu)).elim
    · simp [gapIndicator, min_eq_right hvu, max_eq_left hvu, hu, hv, Set.mem_Ico,
        lt_of_not_ge hu]
    · simp [gapIndicator, min_eq_right hvu, max_eq_left hvu, hu, hv, Set.mem_Ico]

variable {ι : Type} [Fintype ι]

theorem integrable_mean (w : ι → ℝ) {ν : Measure ℝ} (f : ι → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) ν) :
    Integrable (fun R => mean w (fun i => f i R)) ν := by
  unfold mean dotProduct
  exact integrable_finsetSum _ (fun i _ => (hf i).const_mul (w i))

theorem integral_mean (w : ι → ℝ) {ν : Measure ℝ} (f : ι → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) ν) :
    (∫ R, mean w (fun i => f i R) ∂ν) = mean w (fun i => ∫ R, f i R ∂ν) := by
  unfold mean dotProduct
  rw [integral_finsetSum _ (fun i _ => (hf i).const_mul (w i))]
  simp_rw [integral_const_mul]

variable {n : ℕ}

theorem integrable_pair (f : Fin n → Fin n → ℝ → ℝ) {ν : Measure ℝ}
    (hf : ∀ i j, Integrable (f i j) ν) :
    Integrable (fun R => pairMean (fun i j => f i j R)) ν := by
  simp_rw [pair_eq_mean]
  exact integrable_mean _ _ (fun ij => hf ij.1 ij.2)

theorem integral_pair (f : Fin n → Fin n → ℝ → ℝ) {ν : Measure ℝ}
    (hf : ∀ i j, Integrable (f i j) ν) :
    (∫ R, pairMean (fun i j => f i j R) ∂ν) = pairMean (fun i j => ∫ R, f i j R ∂ν) := by
  simp_rw [pair_eq_mean]
  exact integral_mean _ _ (fun ij => hf ij.1 ij.2)

theorem integrable_step (A : Fin n → Fin n → ℝ) (f : Fin n → Fin n → ℝ → ℝ)
    {ν : Measure ℝ} (hf : ∀ i j, Integrable (f i j) ν) :
    Integrable (fun R => stepMean A (fun i j => f i j R)) ν := by
  simp_rw [step_eq_mean]
  exact integrable_mean _ _ (fun ij => hf ij.1 ij.2)

theorem integral_step (A : Fin n → Fin n → ℝ) (f : Fin n → Fin n → ℝ → ℝ)
    {ν : Measure ℝ} (hf : ∀ i j, Integrable (f i j) ν) :
    (∫ R, stepMean A (fun i j => f i j R) ∂ν) =
      stepMean A (fun i j => ∫ R, f i j R ∂ν) := by
  simp_rw [step_eq_mean]
  exact integral_mean _ _ (fun ij => hf ij.1 ij.2)

end TruthMines.Core.Analysis.MetricMomentExtrapolation
