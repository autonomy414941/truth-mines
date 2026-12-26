module

public import TruthMines.Results.ReciprocalCapacity.Gluing
public import TruthMines.Results.ReciprocalCapacity.Partition

/-!
# Entropy characterization of critical potentials

The approximating covers and closed sets can both be eliminated.
One disjoint compact partition suffices, with a condition on its sizes
and a condition on its masses.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.ReciprocalCapacity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ σ : Measure X} {d : ℕ} {c C A : ℝ≥0∞}

private lemma collars_vanish {ι : Type*} [Countable ι] {K : ι → Set X} {n : ι → ℕ}
    (hk : ∀ i, IsCompact (K i) ∧ σ (K i) = 0)
    (hs : (∑' i, σ (thickening (radius (n i)) (K i))) < ∞) :
    Tendsto (fun j => ∑' i, σ (thickening (radius (n i + j)) (K i))) atTop (𝓝 0) := by
  let : MeasurableSpace ι := ⊤
  let B i := σ (thickening (radius (n i)) (K i))
  let F (j : ℕ) i := σ (thickening (radius (n i + j)) (K i))
  have hi : (∫⁻ i, B i ∂Measure.count) ≠ ∞ := by rw [lintegral_count]; exact hs.ne
  have hd (j) : F j ≤ᵐ[Measure.count] B := ae_of_all _ fun i =>
    measure_mono (thickening_mono (radius_anti (Nat.le_add_right _ _)) _)
  have ht (i) : Tendsto (fun j => F j i) atTop (𝓝 0) := by
    have hc := tendsto_measure_thickening_of_isClosed (μ := σ)
      ⟨_, radius_pos (n i), ((ENNReal.le_tsum (f := B) i).trans_lt hs).ne⟩ (hk i).1.isClosed
    rw [(hk i).2] at hc
    apply hc.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_radius.comp
      (tendsto_atTop_mono (fun j => Nat.le_add_left j (n i)) tendsto_id),
      Eventually.of_forall fun _ => radius_pos _⟩
  have he := tendsto_lintegral_of_dominated_convergence (F := F) (f := fun _ => 0)
    B (fun _ => Measurable.of_discrete) hd hi (ae_of_all _ ht)
  simpa only [lintegral_count, tsum_zero] using he

theorem capacity_of_clustered [IsFiniteMeasure μ] (hd : 0 < d) (ha : A < ∞)
    (hv : ∀ x : X, ∀ b : ℝ, 0 < b → σ (ball x b) ≤ A * ENNReal.ofReal b ^ d)
    (hc : Clustered d μ σ) : Capacity μ σ := by
  obtain ⟨ι, hi, K, hdis, hk, hf, hdiam, hent⟩ := hc
  have hm : (∑' i, μ (K i)) < ∞ := by
    rw [← measure_iUnion hdis (fun i => (hk i).1.measurableSet)]
    exact measure_lt_top _ _
  obtain ⟨n,hs,hn⟩ := choose_depths hd hm hent
  have hu : (∑' i, σ (thickening (radius (n i)) (K i))) < ∞ := by
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun i =>
      collar_volume hv (hk i).1 (radius_pos (n i))))
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ha (by finiteness))
      (ENNReal.add_lt_top.mpr ⟨hdiam,hs⟩)
  intro ε hε
  obtain ⟨j,hj⟩ := ((collars_vanish hk hu).eventually (gt_mem_nhds hε)).exists
  refine ⟨(⋃ i, thickening (radius (n i + j)) (K i))ᶜ,
    (isOpen_iUnion (fun _ => isOpen_thickening)).isClosed_compl, ?_, ?_⟩
  · rw [compl_compl]
    exact (measure_iUnion_le _).trans_lt hj
  · apply (cost_of_pieces hf (fun i => n i + j)).trans_lt
    simp_rw [Nat.cast_add, add_mul, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    exact ENNReal.add_lt_top.mpr ⟨hn, ENNReal.mul_lt_top (by finiteness) hm⟩

theorem coverable_iff_clustered [ProperSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ]
    (hd : 0 < d) (h : Regular d σ c C) (ha : A < ∞)
    (hv : ∀ x : X, ∀ b : ℝ, 0 < b → σ (ball x b) ≤ A * ENNReal.ofReal b ^ d) :
    Coverable d μ ↔ Clustered d μ σ :=
  ⟨clustered_of_coverable h, fun hc => coverable_of_capacity h (capacity_of_clustered hd ha hv hc)⟩

end TruthMines.ReciprocalCapacity
