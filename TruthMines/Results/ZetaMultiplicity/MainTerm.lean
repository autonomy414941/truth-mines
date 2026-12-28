module

public import TruthMines.Results.ZetaMultiplicity.HeightCount

/-!
# Stability of the main term

Subtract off the zeros of the auxiliary factor and allow a finite
correction for the orders at the two possible poles.
-/

@[expose] public noncomputable section

open Filter Set Real Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

private lemma disk_difference (x : ℝ) :
    diskCount (vanish (completedZeta K)) x =
      diskCount (vanish (centeredZeta K)) x - diskCount (vanish poleFactor) x := by
  let S := (centered_strip K).zeros (x / 2) ∪ poleFactor_strip.zeros (x / 2)
  have hc : ∀ z, ‖-1 - z‖ ≤ x → vanish (centeredZeta K) z ≠ 0 → z ∈ S := by
    intro z hz hn
    apply Finset.mem_union.mpr
    left
    rw [(centered_strip K).mem_zeros, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact ⟨hz, by_contra fun ht => hn (((centered_strip K).vanish_iff z).mpr ht)⟩
  have hp : ∀ z, ‖-1 - z‖ ≤ x → vanish poleFactor z ≠ 0 → z ∈ S := by
    intro z hz hn
    apply Finset.mem_union.mpr
    right
    rw [poleFactor_strip.mem_zeros, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact ⟨hz, by_contra fun ht => hn ((poleFactor_strip.vanish_iff z).mpr ht)⟩
  have hm : ∀ z, ‖-1 - z‖ ≤ x → vanish (completedZeta K) z ≠ 0 → z ∈ S := by
    intro z hz hn
    by_cases h : vanish poleFactor z = 0
    · exact hc z hz (by rwa [vanish_centered, h, zero_add])
    · exact hp z hz h
  rw [disk_sum _ _ hm, disk_sum _ _ hc, disk_sum _ _ hp, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by split <;> simp [vanish_centered]

private lemma disk_correction
    (he : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → multiplicity K z = vanish (completedZeta K) z) :
    ∃ c : ℝ, ∀ᶠ x in atTop, diskCount (multiplicity K) x =
      diskCount (vanish (completedZeta K)) x + c := by
  classical
  let T : Finset ℂ := {0, 1}
  let f (z : ℂ) : ℝ := multiplicity K z - (vanish (completedZeta K) z : ℝ)
  refine ⟨∑ z ∈ T, f z, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  let S := (mult_finite K x).toFinset ∪ T
  have hc : ∀ z, ‖-1 - z‖ ≤ x → multiplicity K z ≠ 0 → z ∈ S :=
    fun z hz hn => Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ⟨hz, hn⟩)
  have ht : ∀ z ∉ T, multiplicity K z = vanish (completedZeta K) z := by
    intro z hz
    simp [T] at hz
    exact he z hz.1 hz.2
  have hm : ∀ z, ‖-1 - z‖ ≤ x → vanish (completedZeta K) z ≠ 0 → z ∈ S := by
    intro z hz hn
    by_cases h : z ∈ T
    · exact Finset.mem_union_right _ h
    · exact hc z hz (by rwa [ht z h])
  rw [disk_sum _ _ hc, disk_sum _ _ hm, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  have hT : T ⊆ S := Finset.subset_union_right
  refine (Finset.sum_subset hT ?_).symm.trans ?_
  · intro z _ hz
    rw [ht z hz, sub_self]
  · apply Finset.sum_congr rfl
    intro z hz
    have hu : ‖-1 - z‖ ≤ x := by
      apply le_trans _ hx
      simp [T] at hz
      rcases hz with rfl | rfl <;> norm_num
    simp [hu, f]

theorem height_limit_of_orders
    (he : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → multiplicity K z = vanish (completedZeta K) z) :
    Tendsto (fun x => heightCount (multiplicity K) x / scale x) atTop
      (𝓝 ((Module.finrank ℚ K : ℝ) / π)) := by
  obtain ⟨c, hc⟩ := disk_correction K he
  have hd : Tendsto (fun x => diskCount (multiplicity K) x / scale x) atTop
      (𝓝 ((Module.finrank ℚ K : ℝ) / π)) := by
    have ht := ((centered_strip K).count.sub poleFactor_strip.count).add
      ((tendsto_const_nhds (x := c)).div_atTop scale_top)
    rw [zero_div, sub_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hc] with x hx
    rw [hx, disk_difference, add_div, sub_div]
  have hu := affine_limit hd zero_lt_one 2
  simp only [one_mul, mul_one] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hd hu
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_le_div_of_nonneg_right (count_bounds K x).1 (scale_pos hx).le
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_le_div_of_nonneg_right (count_bounds K x).2 (scale_pos hx).le

end TruthMines.ZetaMultiplicity
