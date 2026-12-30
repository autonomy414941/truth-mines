/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.Statement
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Tightness on the genuine noncompact infinite plaquette space

The countably many real plaquette coordinates have individual
compact intervals chosen with a summable allocation of the tail
probabilities. Tychonoff compactness, the actual countable union
bound and Prokhorov's theorem produce a subsequential probability
law on the frozen full space `PlaquetteConfigZ4`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

abbrev PlaquetteIndexZ4 := SiteZ4 × Fin 4 × Fin 4

/-- Actual coordinate on the full infinite plaquette product. -/
def plaquetteCoordinate (p : PlaquetteIndexZ4) (F : PlaquetteConfigZ4) : ℝ :=
  F p.1 p.2.1 p.2.2

theorem continuous_plaquetteCoordinate (p : PlaquetteIndexZ4) :
    Continuous (plaquetteCoordinate p) := by unfold plaquetteCoordinate; fun_prop

/-- Uniform first absolute moments on individual coordinates are
enough for tightness on the genuine countable real product. No
uniform bound on a global supremum is required. -/
theorem plaquetteMeasure_tight (μ : ℕ → ProbabilityMeasure PlaquetteConfigZ4)
    (C : PlaquetteIndexZ4 → NNReal)
    (hC : ∀ n p, (∫⁻ F, ENNReal.ofReal |plaquetteCoordinate p F|
      ∂(μ n : Measure PlaquetteConfigZ4)) ≤ (C p : ℝ≥0∞)) :
    IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure PlaquetteConfigZ4)) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ,hδ,hδsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' PlaquetteIndexZ4
  let R (p : PlaquetteIndexZ4) : NNReal := (C p+1)/δ p
  have hR (p : PlaquetteIndexZ4) : 0 < R p := div_pos (by positivity) (hδ p)
  let S : Set PlaquetteConfigZ4 := Set.pi Set.univ fun x ↦ Set.pi Set.univ fun μ ↦
    Set.pi Set.univ fun ν ↦ Metric.closedBall (0 : ℝ) (R (x,μ,ν) : ℝ)
  have hS : IsCompact S :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  have hcomp : Sᶜ = ⋃ p : PlaquetteIndexZ4, {F | (R p : ℝ) < |plaquetteCoordinate p F|} := by
    ext F
    simp [S,Set.mem_pi,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,plaquetteCoordinate,
      Prod.exists,not_forall,not_le]
  refine ⟨S,hS,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [hcomp]
  refine (measure_iUnion_le _).trans ?_
  refine (ENNReal.tsum_le_tsum fun p ↦ ?_).trans hδsum.le
  let f := fun F : PlaquetteConfigZ4 ↦ ENNReal.ofReal |plaquetteCoordinate p F|
  have hf : Measurable f :=
    (continuous_plaquetteCoordinate p).abs.measurable.ennreal_ofReal
  have hRne : (R p : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr (hR p)).ne'
  have hRtop : (R p : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  calc
    _ ≤ (μ n : Measure PlaquetteConfigZ4) {F | (R p : ℝ≥0∞) ≤ f F} := by
      apply measure_mono
      intro F hF
      change (R p : ℝ≥0∞) ≤ ENNReal.ofReal |plaquetteCoordinate p F|
      simpa using ENNReal.ofReal_le_ofReal hF.le
    _ ≤ (∫⁻ F, f F ∂(μ n : Measure PlaquetteConfigZ4)) / (R p : ℝ≥0∞) :=
      meas_ge_le_lintegral_div hf.aemeasurable hRne hRtop
    _ ≤ (C p : ℝ≥0∞) / (R p : ℝ≥0∞) := by gcongr; exact hC n p
    _ ≤ (δ p : ℝ≥0∞) := by
      apply (ENNReal.div_le_iff hRne hRtop).mpr
      rw [← ENNReal.coe_mul]
      apply ENNReal.coe_le_coe.mpr
      change C p ≤ δ p * ((C p+1)/δ p)
      rw [mul_comm,div_mul_cancel₀ _ (hδ p).ne']
      exact le_add_right le_rfl

/-- The actual noncompact plaquette laws therefore have a single
weakly convergent subsequence. -/
theorem plaquetteMeasure_exists_subseq
    (μ : ℕ → ProbabilityMeasure PlaquetteConfigZ4)
    (C : PlaquetteIndexZ4 → NNReal)
    (hC : ∀ n p, (∫⁻ F, ENNReal.ofReal |plaquetteCoordinate p F|
      ∂(μ n : Measure PlaquetteConfigZ4)) ≤ (C p : ℝ≥0∞)) :
    ∃ (ν : ProbabilityMeasure PlaquetteConfigZ4) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun n ↦ μ (φ n)) atTop (𝓝 ν) := by
  have hcompact : IsCompact (closure (Set.range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    have he : {((ν : ProbabilityMeasure PlaquetteConfigZ4) : Measure PlaquetteConfigZ4) |
        ν ∈ Set.range μ} = Set.range (fun n ↦ (μ n : Measure PlaquetteConfigZ4)) := by
      ext ν
      constructor
      · rintro ⟨_,⟨n,rfl⟩,rfl⟩; exact ⟨n,rfl⟩
      · rintro ⟨n,rfl⟩; exact ⟨_,⟨n,rfl⟩,rfl⟩
    rw [he]
    exact plaquetteMeasure_tight μ C hC
  obtain ⟨ν,_,φ,hφ,hν⟩ := hcompact.tendsto_subseq
    (x := μ) fun n ↦ subset_closure ⟨n,rfl⟩
  exact ⟨ν,φ,hφ,hν⟩

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
