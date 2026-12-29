module

public import TruthMines.Results.FiveBody.Change

/-!
# Displacement through repeated close approaches

While a particle is outside the close set its speed is bounded by U.
Replace the whole interval between the first and last close approach
by motion of the center with the same speed bound.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {a b d U : ℝ} {x y : ℝ → Space}

lemma open_speed (hab : a ≤ b) (hx : ContinuousOn x (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ U) :
    ‖x b-x a‖ ≤ (b-a)*U := by
  have he : ‖x b-x a‖ ≤ ∫ _t in a..b, U := by
    refine norm_sub_le_integral_of_norm_deriv_le_of_le hab hx ?_ (Eventually.of_forall ?_)
      intervalIntegrable_const
    · intro t ht
      obtain ⟨v,hv,_⟩ := h t ht
      exact hv.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨v,hv,he⟩ := h t ht
      rwa [hv.deriv]
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using he

theorem excursion (hab : a ≤ b) (hd : 0 ≤ d) (hx : ContinuousOn x (Icc a b))
    (hy : ∀ t ∈ Icc a b, ∃ v, HasDerivAt y v t ∧ ‖v‖ ≤ U)
    {K : Set ℝ} (hc : IsCompact K) (hk : K ⊆ Icc a b)
    (hclose : ∀ t ∈ K, ‖y t - x t‖ ≤ d)
    (hfar : ∀ t ∈ Ioo a b, t ∉ K → ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ U) :
    ‖x b-x a‖ ≤ 2*d + (b-a)*U := by
  rcases K.eq_empty_or_nonempty with he|he
  · subst K
    exact (open_speed hab hx (fun t ht => hfar t ht (by simp))).trans
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨s,hs⟩ := hc.exists_isLeast he
  obtain ⟨t,ht⟩ := hc.exists_isGreatest he
  have h₁ := hk hs.1
  have h₂ := hk ht.1
  have h₃ := hs.2 ht.1
  have ha := open_speed h₁.1 (hx.mono (Icc_subset_Icc_right h₁.2)) (U := U)
    fun r hr => hfar r ⟨hr.1,hr.2.trans_le h₁.2⟩ (fun h => hr.2.not_ge (hs.2 h))
  have hb := open_speed h₂.2 (hx.mono (Icc_subset_Icc_left h₂.1)) (U := U)
    fun r hr => hfar r ⟨h₂.1.trans_lt hr.1,hr.2⟩ (fun h => hr.1.not_ge (ht.2 h))
  have hm := change_le_const h₃ (f := y) (C := U) fun r hr =>
    hy r (Icc_subset_Icc h₁.1 h₂.2 hr)
  have he := hclose t ht.1
  rw [norm_sub_rev] at he
  linarith only [norm_sub_le_norm_sub_add_norm_sub (x b) (x t) (x a),
    norm_sub_le_norm_sub_add_norm_sub (x t) (y t) (x a),
    norm_sub_le_norm_sub_add_norm_sub (y t) (y s) (x a),
    norm_sub_le_norm_sub_add_norm_sub (y s) (x s) (x a),ha,hb,hm,he,hclose s hs.1]

end TruthMines.FiveBody
