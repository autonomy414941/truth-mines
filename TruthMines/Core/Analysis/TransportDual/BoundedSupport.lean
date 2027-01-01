/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.TransportDual.UnboundedSliced
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounded support and coupling cost bounds

Almost-everywhere Euclidean norm bounds imply integrability of continuous
real observables and give the native power-cost bound for every coupling.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Core.Analysis.SlicedTransport

/-- A measure carried almost everywhere by the closed ball about zero. -/
def Inside {d : ℕ} (P : Measure (Space d)) (B : ℝ) := ∀ᵐ x ∂P, ‖x‖ ≤ B

section ContinuousFunctions

variable {d : ℕ} {P : Measure (Space d)} {B : ℝ}

lemma Inside.int [IsFiniteMeasure P] (h : Inside P B) {f : Space d → ℝ}
    (hf : Continuous f) : Integrable f P := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Space d) B).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [h] with x hx using hC x (by simpa using hx)

lemma Inside.first [IsFiniteMeasure P] (h : Inside P B) : First P := h.int continuous_norm

end ContinuousFunctions

variable {d : ℕ} {B s C : ℝ} {μ ν : Measure (Space d)}
  {γ : Measure (Space d × Space d)} [IsProbabilityMeasure γ]

theorem Inside.cost_integrable (hμ : Inside μ B) (hν : Inside ν B) (hs : 0 ≤ s)
    (hl : γ.fst = μ) (hr : γ.snd = ν) :
    Integrable (fun z => dist z.1 z.2 ^ s) γ := by
  subst μ ν
  refine Integrable.of_bound ((Real.continuous_rpow_const hs).comp
    (continuous_fst.dist continuous_snd)).aestronglyMeasurable ((B+B) ^ s) ?_
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hμ,
    ae_of_ae_map measurable_snd.aemeasurable hν] with z hx hy
  rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
  exact Real.rpow_le_rpow dist_nonneg
    ((dist_le_norm_add_norm ..).trans (add_le_add hx hy)) hs

theorem Inside.cost_lower (hμ : Inside μ B) (hν : Inside ν B) (hs : 0 ≤ s)
    (hl : γ.fst = μ) (hr : γ.snd = ν) {f : Space d → ℝ} (hc : Continuous f)
    (ha : C ≤ ∫ x, f x ∂μ) (he : ∀ᵐ y ∂ν, ∀ x, f x ≤ dist x y ^ s) :
    Integrable (fun z => dist z.1 z.2 ^ s) γ ∧ C ≤ ∫ z, dist z.1 z.2 ^ s ∂γ := by
  subst μ ν
  have hi := hμ.cost_integrable hν hs (γ := γ) rfl rfl
  rw [Measure.fst,integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable] at ha
  refine ⟨hi,ha.trans (integral_mono_ae ((hμ.int hc).comp_aemeasurable
    measurable_fst.aemeasurable) hi ?_)⟩
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable he] with z hz using hz z.1

end TruthMines.Core.Analysis.SlicedTransport
