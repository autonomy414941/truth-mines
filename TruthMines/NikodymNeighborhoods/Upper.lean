module

public import TruthMines.NikodymNeighborhoods.Limit

/-!
# Arbitrarily slow growth on one sequence for all truncations
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.NikodymNeighborhoods

variable {G : ℝ → ℝ} (hG : Tendsto G (𝓝[>] 0) atTop)

theorem at_scale {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, area (slope hG) ε (scale hG k) ≤ ENNReal.ofReal (1 / ((k:ℝ)+1)) ∧
      weighted (slope hG) ε (scale hG k) / ENNReal.ofReal (G (scale hG k)) ≤
        ENNReal.ofReal (1 / ((k:ℝ)+1)) := by
  have H : Tendsto (fun k : ℕ => 3 / ((k:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3
  filter_upwards [H.eventually_le_const hε] with k hk
  obtain ⟨n,hn,hs⟩ := chain_step hG k
  have hv := fun p => slope_close hG p (k+1)
  simp only [hs] at hv
  unfold scale
  rw [hs]
  have hz := fun p (_ : p ∈ square) => slope_bound hG p
  have hvel := fun p (_ : p ∈ square) => hv p
  constructor
  · exact ((chain hG k).area_upper hn.toGood hk hz hvel).trans (ENNReal.ofReal_le_ofReal hn.area)
  apply ENNReal.div_le_of_le_mul
  apply ((chain hG k).weighted_upper hn.toGood hk hz hvel).trans
  apply (ENNReal.ofReal_le_ofReal hn.gauge).trans
  change _ ≤ _ * ENNReal.ofReal (G (dyad (2*n)))
  rw [← ENNReal.ofReal_mul (by positivity), one_div, mul_comm _ (G _), ← div_eq_mul_inv]

lemma reciprocal_zero :
    Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k:ℝ)+1))) atTop (𝓝 0) := by
  simpa only [ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem truncated_null {ε : ℝ} (hε : 0 < ε) :
    volume (truncated (slope hG) ε) = 0 := by
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto reciprocal_zero ?_)
  filter_upwards [at_scale hG hε] with k hk
  exact (measure_mono (self_subset_thickening (scale_pos hG k) _)).trans hk.1

theorem isNikodym_slope : IsNikodym (slope hG) := by
  refine ⟨(slope_measurable hG).aemeasurable, ?_⟩
  apply measure_mono_null (t := ⋃ k : ℕ, truncated (slope hG) (1 / ((k:ℝ)+1)))
  · rintro q ⟨p,hp,t,ht,rfl⟩
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt ht.1
    exact mem_iUnion.mpr ⟨k,p,hp,t,⟨hk.le,ht.2⟩,rfl⟩
  exact measure_iUnion_null fun k => truncated_null hG (by positivity)

theorem slow {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => weighted (slope hG) ε (scale hG k) / ENNReal.ofReal (G (scale hG k)))
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds reciprocal_zero
  · exact Eventually.of_forall fun _ => bot_le
  exact (at_scale hG hε).mono fun _ h => h.2

/-- No function diverging at zero can be inserted as a universal gain
over the reciprocal logarithm, even for bounded Borel slopes. -/
theorem sharp (G : ℝ → ℝ) (hG : Tendsto G (𝓝[>] 0) atTop) :
    ∃ (z : Plane → ℝ) (δ : ℕ → ℝ), IsNikodym z ∧ Measurable z ∧ (∀ p, |z p| ≤ 2) ∧
    StrictAnti δ ∧ Tendsto δ atTop (𝓝[>] 0) ∧
    ∀ ε > 0, Tendsto (fun j => weighted z ε (δ j) / ENNReal.ofReal (G (δ j))) atTop (𝓝 0) :=
  ⟨slope hG,scale hG,isNikodym_slope hG,slope_measurable hG,slope_bound hG,
    scale_strict hG,scale_zero hG,fun _ => slow hG⟩

end TruthMines.NikodymNeighborhoods
