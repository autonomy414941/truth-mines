module

public import TruthMines.ThermalPressure.Data

/-!
# Charging a signed sum to separated subfamilies
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

variable {α : Type*} [DecidableEq α]

/-- Greedy packing with signed weights. A neighborhood may include the
selected site, and may contain more than the sites in actual conflict. -/
theorem packing (w : α → ℝ) {D : ℕ} {C : ℝ}
    (near : α → Finset α) (hn : ∀ x, (near x).card ≤ D)
    (hs : ∀ x, x ∈ near x) {R : α → α → Prop} (hr : ∀ x y, y ∉ near x → R x y ∧ R y x)
    (s : Finset α) (hc : ∀ u ⊆ s, ∀ (_ : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → R i j),
      ∑ i ∈ u, w i ≤ C) : ∑ i ∈ s, w i ≤ (D:ℝ) * C := by
  induction s using Finset.strongInductionOn generalizing C with
  | _ s ih =>
    have h0 : 0 ≤ C := by simpa using hc ∅ (Finset.empty_subset s) (by simp)
    by_cases h : ∀ i ∈ s, w i ≤ 0
    · exact (Finset.sum_nonpos h).trans (by positivity)
    push Not at h
    obtain ⟨z,hz,hp⟩ := h
    obtain ⟨x,hx,hm⟩ := Finset.exists_max_image s w ⟨z,hz⟩
    have hxp := hp.trans_le (hm z hz)
    let t := s \ near x
    have ht : t ⊂ s := by
      refine ⟨Finset.sdiff_subset, fun h => ?_⟩
      exact (Finset.mem_sdiff.mp (h hx)).2 (hs x)
    have hh : ∑ i ∈ t, w i ≤ (D:ℝ) * (C - w x) := by
      refine ih t ht ?_
      intro u hu hR
      have hdis (i : α) (hi : i ∈ u) := (Finset.mem_sdiff.mp (hu hi)).2
      have hxu : x ∉ u := fun h => hdis _ h (hs x)
      have h' := hc (insert x u) (Finset.insert_subset hx (hu.trans ht.subset))
      rw [Finset.sum_insert hxu] at h'
      rw [le_sub_iff_add_le, add_comm]
      apply h'
      intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl|hi' <;> rcases Finset.mem_insert.mp hj with rfl|hj'
      · contradiction
      · exact (hr _ _ (hdis _ hj')).1
      · exact (hr _ _ (hdis _ hi')).2
      exact hR _ hi' _ hj' hij
    have hb : ∑ i ∈ s \ t, w i ≤ (D:ℝ) * w x := by
      have hu : s \ t ⊆ near x := by
        intro i hi
        obtain ⟨hi,hi'⟩ := Finset.mem_sdiff.mp hi
        exact Classical.byContradiction fun hh => hi' (Finset.mem_sdiff.mpr ⟨hi,hh⟩)
      have hd := (Finset.card_le_card hu).trans (hn x)
      refine (Finset.sum_le_sum (fun i hi => hm i (Finset.sdiff_subset hi))).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hxp.le
    rw [← Finset.sum_sdiff ht.subset]
    linarith

end TruthMines.ThermalPressure
