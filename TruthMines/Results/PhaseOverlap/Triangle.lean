module

public import TruthMines.Results.PhaseOverlap.Labels
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sharp averaging over moving intervals

Two points at distance d are simultaneously in a moving interval of
radius b for a set of centres of length (2b − d)₊. Integration of this
triangle against a small-ball estimate preserves the constant.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

def width (b : ℝ) : ℝ≥0∞ := ENNReal.ofReal (2 * b)

lemma width_pos {b : ℝ} (hb : 0 < b) : 0 < width b :=
  ENNReal.ofReal_pos.mpr (by positivity)

lemma width_ne_top (b : ℝ) : width b ≠ ∞ := ENNReal.ofReal_ne_top

def triangle (b d : ℝ) := ENNReal.ofReal (2 * b - d)

lemma intersection_length (x y b : ℝ) :
    volume (closedBall x b ∩ closedBall y b) = triangle b (dist x y) := by
  rw [Real.closedBall_eq_Icc, Real.closedBall_eq_Icc, Icc_inter_Icc, Real.volume_Icc,
    triangle, Real.dist_eq]
  congr 1
  rcases le_total x y with h|h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg (by linarith)]
    ring

private lemma integral_width {b : ℝ} (hb : 0 < b) :
    (∫⁻ s in Ioc 0 (2*b), width s) = width b ^ 2 := by
  have hp : (0 : ℝ) ≤ 2*b := by positivity
  have hi : IntegrableOn (fun s : ℝ => 2 * s) (Ioc 0 (2*b)) :=
    (show Continuous (fun s : ℝ => 2 * s) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 (2*b))] (fun s : ℝ => 2 * s) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => mul_nonneg (by norm_num) hs.1.le
  unfold width
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le hp, intervalIntegral.integral_const_mul,
    integral_id, ← ENNReal.ofReal_pow hp]
  congr 1
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A centred small-ball bound with respect to the parameter measure. -/
def Transverse (γ : Measure Ω) (D : Ω → ℝ) (k : ℝ≥0∞) : Prop :=
  ∀ s : ℝ, 0 < s → γ {g | D g < s} ≤ k * width s

theorem triangle_average {γ : Measure Ω} [SFinite γ] {D : Ω → ℝ} {k : ℝ≥0∞}
    (hm : Measurable D) (hn : ∀ g, 0 ≤ D g) (ht : Transverse γ D k)
    {b : ℝ} (hb : 0 < b) :
    (∫⁻ g, triangle b (D g) ∂γ) ≤ k * width b ^ 2 := by
  let A : Set (Ω × ℝ) := {p | D p.1 < p.2 ∧ p.2 ≤ 2*b}
  have hA : MeasurableSet A :=
    (measurableSet_lt (hm.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have he : (γ.prod volume) A = ∫⁻ g, triangle b (D g) ∂γ := by
    rw [Measure.prod_apply hA]
    exact lintegral_congr fun g => Real.volume_Ioc (a := D g) (b := 2*b)
  rw [← he, Measure.prod_apply_symm hA, ← integral_width hb,
    ← lintegral_const_mul _ (show Measurable width by unfold width; fun_prop),
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun s => ?_
  by_cases hs : s ∈ Ioc 0 (2*b)
  · rw [indicator_of_mem hs]
    exact (measure_mono (fun g hg => hg.1)).trans (ht s hs.1)
  · have he' : (fun g => (g, s)) ⁻¹' A = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun g hg => hs ⟨(hn g).trans_lt hg.1, hg.2⟩
    rw [he', measure_empty]; exact zero_le

end TruthMines.PhaseOverlap
