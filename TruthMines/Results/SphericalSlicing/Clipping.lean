module

public import TruthMines.Results.SphericalSlicing.Mixtures
public import TruthMines.Results.SphericalSlicing.EvenEstimate
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Detecting the first positive offset

Test the height with its positive part clipped at a small multiple of
the spacing. The expectation almost saturates the clip on every
positive layer. At offset zero the signed contrast is exactly zero.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing.Sharp

local notation "N" => gaussianReal 0 1

open TruthMines.PhaseOverlap.Frame

local notation "η" => NormedSpace.normalize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

def clip (a : S) (d : ℝ) (x : E) := min (max ⟪(a:E),x⟫ 0) d

lemma clip_bound (a : S) {d : ℝ} (hd : 0 ≤ d) (x : E) : |clip a d x| ≤ d := by
  rw [clip, abs_of_nonneg (le_min (le_max_right ..) hd)]
  exact min_le_right ..

lemma clip_lip (a : S) (d : ℝ) : LipschitzWith 1 (clip a d) := by
  apply (unit_lipschitz_iff _).mpr
  intro x y
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ (by simp))
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm ..).trans (by simp)

private lemma clip_rise (a : S) (d : ℝ) {t : ℝ} (ht : t ≠ 0) (x : E) :
    clip a d (rise a t x) = min (max (t / ‖sheet a t x‖) 0) d := by
  rw [clip, rise_eq a ht, NormedSpace.normalize, real_inner_smul_right,
    sheet_height, div_eq_inv_mul]

private lemma clip_error (a : S) {K ε t : ℝ} (hK : 0 < K) (he : 0 < ε) (he' : ε ≤ 1)
    (ht : ε ≤ t) (x : E) :
    |clip a (ε/K) (rise a t x) - clip a (ε/K) (rise a (-t) x) - ε/K| ≤
      (ε/K)/K * (1+‖x‖) := by
  have hp := he.trans_le ht
  have hd : 0 ≤ ε/K := by positivity
  rw [clip_rise _ _ hp.ne', clip_rise _ _ (neg_ne_zero.mpr hp.ne'),
    max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith : -t ≤ 0) (norm_nonneg _)),
    min_eq_left hd, sub_zero, max_eq_left (div_nonneg hp.le (norm_nonneg _))]
  by_cases hu : K ≤ 1+‖x‖
  · have hh := div_nonneg hp.le (norm_nonneg (sheet a t x))
    calc
      _ ≤ ε/K := by rw [abs_of_nonpos (sub_nonpos.mpr (min_le_right ..))]
                    linarith [le_min hh hd]
      _ = ε/K/K*K := (div_mul_cancel₀ _ hK.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  have hn := norm_pos_iff.mpr (sheet_ne a hp.ne' x)
  have hlo : ε/K ≤ t/‖sheet a t x‖ := by
    rw [div_le_div_iff₀ hK hn]
    exact (mul_le_mul_of_nonneg_left (sheet_bound a hp.le x) he.le).trans (by
      nlinarith [mul_le_mul_of_nonneg_right ht (norm_nonneg x)])
  rw [min_eq_right hlo, sub_self, abs_zero]
  positivity

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

lemma clip_layer {n : ℕ} (hd : Module.finrank ℝ E = n+1)
    (a : S) {K ε t : ℝ} (hK : 0 < K) (he : 0 < ε) (he' : ε ≤ 1) (ht : ε ≤ t) :
    |gap (layer a t) (layer a (-t)) (fun x => clip a (ε/K) x) - ε/K| ≤
      (ε/K)/K * (1+meanRadius n) := by
  let f (x : S) := clip a (ε/K) x
  have hf : Measurable f := (clip_lip a _).continuous.measurable.comp measurable_subtype_coe
  have hb (x : S) : |f x| ≤ ε/K := clip_bound a (by positivity) x
  have hi (s : ℝ) : Integrable (fun x => f (rise a s x)) γ :=
    int_bounded (hf.comp (measurable_rise _ _)) (K := ε/K) (fun _ => hb _)
  have hj : Integrable (fun x => f (rise a t x) - f (rise a (-t) x)) γ := (hi _).sub (hi _)
  have hn : Integrable (fun x => ‖x‖) γ := IsGaussian.integrable_id.norm
  change |gap _ _ f - _| ≤ _
  have heq := integral_sub hj (integrable_const (ε/K))
  simp only [integral_const, probReal_univ, one_smul] at heq
  rw [layer_gap _ _ hf hb, ← heq, ← Real.norm_eq_abs]
  have hi' : Integrable (fun x => 1+‖x‖) γ := (integrable_const _).add hn
  refine (norm_integral_le_of_norm_le (hi'.const_mul (ε/K/K))
    (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs]; exact clip_error a hK he he' ht x
  · rw [integral_const_mul, integral_add (integrable_const 1) hn, mean_radius hd]
    simp

end TruthMines.SphericalSlicing.Sharp
