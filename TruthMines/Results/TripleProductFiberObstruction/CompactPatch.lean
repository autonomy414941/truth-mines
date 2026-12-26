/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.CompactInput

/-!
# Positive-volume neighborhoods for both cutoffs
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory Topology
open scoped NNReal
open TruthMines.Results.SelfDualConverseSharpness

public lemma compact_open_inside {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X] {x : X} {U : Set X} (h : U ∈ 𝓝 x) :
    ∃ V : Set X, IsCompact V ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ U := by
  obtain ⟨C,hC,hc⟩ := exists_compact_mem_nhds x
  obtain ⟨V,⟨hV,hx⟩,hsub⟩ := (nhds_basis_isClopen x).mem_iff.mp (Filter.inter_mem h hc)
  exact ⟨V,hC.of_isClosed_subset hV.1 (fun _ hy => (hsub hy).2),
    hV.2,hx,fun _ hy => (hsub hy).1⟩

public lemma one_mem_window (R : ℝ≥0) : 1 ∈ window R := by
  simp [window]

public lemma window_unit {R : ℝ≥0} (hr : 1 ≤ R) {x : Kˣ} (hx : x ∈ window R) :
    ‖(x : K)‖ = 1 := by
  apply norm_one_of_norm_sub_one_lt
  exact (le_mul_of_one_le_right (norm_nonneg _) (show 1 ≤ (R : ℝ) from hr)).trans_lt hx

public lemma window_open (R : ℝ≥0) : IsOpen (window R) :=
  isOpen_lt ((Units.continuous_val.sub continuous_const).norm.mul continuous_const) continuous_const

public lemma window_compact {R : ℝ≥0} (hr : 1 ≤ R) : IsCompact (window R) := by
  have hR : 1 ≤ (R : ℝ) := hr
  have hp := zero_lt_one.trans_le hR
  let B := Metric.ball (1 : K) (1/(R : ℝ))
  have hB : IsCompact B := (isCompact_closedBall _ _).of_isClosed_subset
    (IsUltrametricDist.isClosed_ball _ _) Metric.ball_subset_closedBall
  have he : window R = Units.val ⁻¹' B := by
    ext x
    simp only [window,B,Set.mem_ofPred_eq,Set.mem_preimage,Metric.mem_ball,dist_eq_norm,
      lt_div_iff₀ hp]
  rw [he]
  refine Units.isOpenEmbedding_val.isEmbedding.isInducing.isCompact_preimage' hB ?_
  intro x hx
  refine ⟨Units.mk0 x ?_,rfl⟩
  rintro rfl
  have hz : (1 : ℝ) < 1/(R : ℝ) := by simpa [B,Metric.mem_ball] using hx
  exact hz.not_ge (div_le_self zero_le_one hR)

public lemma volume_ne_zero {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ]
    {V : Set X} (ho : IsOpen V) (hc : IsCompact V) (hn : V.Nonempty) : μ.real V ≠ 0 :=
  (ENNReal.toReal_pos (ho.measure_pos μ hn).ne' hc.measure_lt_top.ne).ne'

end TruthMines.Results.TripleProductFiberObstruction.Chart
