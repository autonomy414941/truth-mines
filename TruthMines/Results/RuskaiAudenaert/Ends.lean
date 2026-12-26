module

public import TruthMines.Results.RuskaiAudenaert.Chords

/-!
# Chords supplied by opposite rays
-/

@[expose] public section

namespace TruthMines.Results.RuskaiAudenaert
open Set Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L K : Set E} {x v : E}

/-- A last point on a feasible ray. -/
theorem ray_end (hc : IsCompact K) (hv : v ≠ 0)
    (step : ∃ t : ℝ, 0 < t ∧ x + t • v ∈ K) :
    ∃ t : ℝ, 0 < t ∧ x + t • v ∈ K ∧ ∀ u : ℝ, 0 < u → (x + t • v) + u • v ∉ K := by
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuousOn (f := fun z => z-x) (by fun_prop)
  have hp := norm_pos_iff.mpr hv
  let A := {t : ℝ | x + t • v ∈ K}
  have bd (t : ℝ) (ht : t ∈ A) : |t| ≤ B/‖v‖ := by
    have e := hb _ ht
    simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, le_div_iff₀ hp] using e
  have ha : IsCompact A := by
    apply (isCompact_Icc (a := -(B/‖v‖)) (b := B/‖v‖)).of_isClosed_subset
    · exact hc.isClosed.preimage (show Continuous (fun t : ℝ => x + t • v) by fun_prop)
    · exact fun t ht => abs_le.mp (bd t ht)
  obtain ⟨s, hs, hs'⟩ := step
  obtain ⟨t, ht, max⟩ := ha.exists_isMaxOn ⟨s, hs'⟩ continuousOn_id
  refine ⟨t, hs.trans_le (max hs'), ht, ?_⟩
  intro u hu h
  have htu : t+u ∈ A := by
    change x + (t+u) • v ∈ K
    rw [add_smul, ← add_assoc]
    exact h
  exact (not_le_of_gt (lt_add_of_pos_right t hu)) (max htu)

private theorem between_opposites (x v : E) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    x ∈ segment ℝ (x + s • v) (x + t • (-v)) := by
  have pos := add_pos hs ht
  have e : t/(s+t) + s/(s+t) = 1 := by rw [← add_div, add_comm t, div_self pos.ne']
  have f : t/(s+t)*s - s/(s+t)*t = 0 := by ring
  refine ⟨_, _, (div_pos ht pos).le, (div_pos hs pos).le, e, ?_⟩
  calc
    _ = (t/(s+t) + s/(s+t)) • x + (t/(s+t)*s - s/(s+t)*t) • v := by module
    _ = x := by rw [e, f, one_smul, zero_smul, add_zero]

theorem linked_of_rays [FiniteDimensional ℝ E] (hc : IsCompact L) (hx : x ∉ L)
    (ho : ∀ y ∈ L, ∀ z ∈ L, y ∉ openSegment ℝ x z)
    (W : Submodule ℝ E) (hd : 1 < finrank ℝ W)
    (hit : ∀ v ∈ W, v ≠ 0 → ∃ t : ℝ, 0 < t ∧ x + t • v ∈ L)
    (dirs : ∀ u ∈ L, ∀ v ∈ L, x ∈ openSegment ℝ u v → u-x ∈ W) :
    Linked L x := by
  refine ⟨L ∩ {y | y-x ∈ W}, inter_subset_left, radial_preconnected hc hx ho W hd hit,
    ?_, fun u hu v hv e => ⟨hu, dirs u hu v hv e⟩⟩
  let _ : Nontrivial W := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ W)
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have hp : (v : E) ≠ 0 := fun h => hv (Subtype.ext h)
  obtain ⟨s, hs, ha⟩ := hit v v.property hp
  obtain ⟨t, ht, hb⟩ := hit (-v.val) (W.neg_mem v.property) (neg_ne_zero.mpr hp)
  refine ⟨_, ⟨ha, ?_⟩, _, ⟨hb, ?_⟩, between_opposites x v s t hs ht⟩
  · simpa only [mem_ofPred_eq, add_sub_cancel_left] using W.smul_mem s v.property
  · simpa only [mem_ofPred_eq, add_sub_cancel_left] using W.smul_mem t (W.neg_mem v.property)

end TruthMines.Results.RuskaiAudenaert
