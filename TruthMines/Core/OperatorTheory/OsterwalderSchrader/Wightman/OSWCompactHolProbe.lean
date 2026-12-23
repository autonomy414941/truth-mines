
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualAbsoluteBoundaryLegacy
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators

namespace OSWCompactWard
variable {E : Type*} [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- Holomorphic integration over a fixed compact support. Compactness
is in the actual full test space, not a statement about tensor products. -/
theorem compact_holomorphic_parameter_integral {A : Set ℂ} (hA : IsOpen A)
    {C : Set E} (hC : IsCompact C) (F : ℂ→E→ℂ)
    (hJ : ContinuousOn (fun p : ℂ×E => F p.1 p.2) (A×ˢ C))
    (hH : ∀ x∈C, DifferentiableOn ℂ (fun z => F z x) A)
    (hZ : ∀ z x, x∉C → F z x=0) :
    DifferentiableOn ℂ (fun z => ∫ x,F z x ∂μ) A := by
  let m : Measure C := Measure.comap Subtype.val μ
  have hCm : MeasurableSet C := hC.isClosed.measurableSet
  have hMap : Measure.map Subtype.val m = μ.restrict C := map_comap_subtype_coe hCm μ
  letI : IsFiniteMeasure m := ⟨by
    have e := congrArg (fun ν : Measure E => ν univ) hMap
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply MeasurableSet.univ,univ_inter] at e
    change m univ<⊤
    rw [e]
    exact hC.measure_lt_top⟩
  have hInt (z : ℂ) : (∫ x : C, F z x ∂m) = ∫ x, F z x ∂μ := by
    rw [integral_subtype_comap hCm,←integral_indicator hCm]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hx : x∈C
      · simp [hx]
      · simp [hx,hZ z x hx]
  intro q hq
  obtain ⟨r,hr,hrA⟩ := Metric.isOpen_iff.mp hA _ hq
  let B := Metric.ball q (r/2)
  have hB : B⊆A := fun z hz => hrA (Metric.ball_subset_ball (by linarith : r/2≤r) hz)
  have hBA : Metric.closedBall q (r/2)⊆A := (Metric.closedBall_subset_ball (by linarith : r/2<r)).trans hrA
  obtain ⟨M,hM⟩ := ((isCompact_closedBall q (r/2)).prod hC).exists_bound_of_continuousOn
    (hJ.mono (Set.prod_mono hBA Subset.rfl))
  let G (z : ℂ) (x : C) := F z x
  have hJg : ContinuousOn (fun p : ℂ×C => G p.1 p.2) (B×ˢ (univ : Set C)) := by
    apply hJ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
    exact fun p hp => ⟨hB hp.1,p.2.property⟩
  have hHg (x : C) : DifferentiableOn ℂ (fun z => G z x) B := (hH x x.property).mono hB
  have hDom (z : ℂ) (hz : z∈B) (x : C) : ‖G z x‖≤M :=
    hM (z,x) ⟨Metric.ball_subset_closedBall hz,x.property⟩
  have h := OSWIntegratedWickFamily.holomorphic_integrated_family_of_local_uniform_bound
    (μ:=m) Metric.isOpen_ball G hJg hHg (fun _=>M) (integrable_const M) hDom
  have hqB : q∈B := Metric.mem_ball_self (by linarith)
  have hd := (h q hqB).differentiableAt (Metric.isOpen_ball.mem_nhds hqB)
  simp only [G,hInt] at hd
  exact hd.differentiableWithinAt

#print axioms compact_holomorphic_parameter_integral
end OSWCompactWard
