module
public import TruthMines.Results.WilsonAdjointEdge.Frames
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Closed spectral incidence sets and measurability of the variational counting function. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section


variable {L : ℕ+}

theorem level_closed (L : ℕ+) (E : ℝ) (n : ℕ) :
    IsClosed {U : Config L | n ∈ levels U E} := by
  let : CompactSpace (Frame L n) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F : Set (Config L × Frame L n) :=
    ⋂ x : Modes n, {p | ‖p.2.val x‖ = ‖x‖ ∧
      energy p.1 ((flatten L).symm (p.2.val x)) ≤ E * ‖x‖^2}
  have hf : IsClosed F := by
    apply isClosed_iInter
    intro x
    have ht : Continuous fun p : Config L × Frame L n => p.2.val x :=
      (continuous_subtype_val.comp continuous_snd).clm_apply continuous_const
    have hu : Continuous fun p : Config L × Frame L n => (flatten L).symm (p.2.val x) :=
      ((flatten L).symm.toLinearMap.toContinuousLinearMap.continuous).comp ht
    have he := (continuous_energy L).comp (continuous_fst.prodMk hu)
    exact (isClosed_eq ht.norm continuous_const).inter (isClosed_le he continuous_const)
  have he : {U : Config L | n ∈ levels U E} = Prod.fst '' F := by
    ext U
    rw [mem_ofPred_eq,frame_iff]
    constructor
    · rintro ⟨T,hT⟩
      exact ⟨(U,T),mem_iInter.mpr hT,rfl⟩
    · rintro ⟨⟨V,T⟩,ht,rfl⟩
      exact ⟨T,mem_iInter.mp ht⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hf

theorem count_meas (L : ℕ+) (E : ℝ) : Measurable fun U : Config L => count U E := by
  apply measurable_of_Ici
  intro n
  have he : (fun U : Config L => count U E) ⁻¹' Ici n =
      ⋃ m : ℕ, ⋃ (_ : n ≤ m), {U : Config L | m ∈ levels U E} := by
    ext U
    rw [mem_preimage,mem_Ici,mem_iUnion₂]
    exact ⟨fun h => ⟨_,h,count_attained U E⟩,fun ⟨m,h,hm⟩ => h.trans (count_lower hm)⟩
  rw [he]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
    (level_closed L E m).measurableSet

theorem count_integrable (μ : Measure (Config L)) [IsFiniteMeasure μ] (E : ℝ) :
    Integrable (fun U : Config L => (count U E : ℝ)) μ := by
  have hm : Measurable fun U : Config L => (count U E : ℝ) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (count_meas L E)
  apply (integrable_const (μ := μ) (Module.finrank ℝ (Field L) : ℝ)).mono'
    hm.aestronglyMeasurable
  filter_upwards with U
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast count_bounded U E

end
end
end TruthMines.Results.WilsonAdjointEdge
