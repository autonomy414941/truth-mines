module

public import TruthMines.Results.AbcDensity.SmallCount
public import TruthMines.Results.AbcDensity.ConicTotal

/-!
# The boundary where the main term is linear in X

Cutting at a product X of the repetitions is too costly here.
Instead discard products above X^(1+δ) by the radical-to-height
bound. Of the remainder those of radical product at most X are
handled by a second tilt. Larger radical products force a conic
with small product of the squarefree coefficients.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {D δ : ℝ}

lemma discarded_critical (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ s : Finset RawTriple,
      (∀ i ∈ s, Admissible i ∧ (i.2.2:ℝ) ≤ X ∧ X^(1+δ) < (volume (repeats i):ℝ)) →
      (#s:ℝ) ≤ X := by
  obtain ⟨C,_,hu⟩ := ratio_count (half_pos hd)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    power_gap (by linarith : δ/2+(1-δ) < 1) C] with X hx he
  intro s hs
  have hp := zero_lt_one.trans hx
  rw [rpow_add hp,rpow_one,← mul_assoc] at he
  refine le_trans (hu X (X^(1-δ)) hx.le (by positivity) s ?_) he.le
  intro i hi
  obtain ⟨ha,hb,hc⟩ := hs i hi
  refine ⟨ha,hb,discarded_ratio ha hb ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc.le (by positivity))
  rw [← rpow_add hp,show 1-δ+(1+δ) = 2 by ring,rpow_two]

theorem coverage_critical : Coverage 1 := by
  intro r hr
  obtain ⟨δ,hd,_,hsmall⟩ := small_cutoff hr
  filter_upwards [hsmall,discarded_critical hd,absorb 1 hr (by norm_num : (0:ℝ) < 641) 6,
    eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1]
    with X hs hu he hx hl
  refine ⟨small X δ,filter_subset _ _,hs.le,?_⟩
  intro s h
  let P (i : RawTriple) := X < (volume (radicals (repeats i)):ℝ)
  have hc := conic_total hx (s.filter P) (by
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact ⟨(h i hi).1,(h i hi).2.1,hp⟩)
  have hv := hu (s.filter fun i => ¬P i) (by
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨ha,hb,hn⟩ := h i hi
    refine ⟨ha,hb,lt_of_not_ge (fun hm => hn ?_)⟩
    exact mem_filter.mpr ⟨in_cube ha hb,not_lt.mp hp,hm⟩)
  have hh := add_le_add hc hv
  rw [← Nat.cast_add,card_filter_add_card_filter_not] at hh
  have hg := pow_le_pow_left₀ (by linarith : 0 ≤ 1+log X) (by linarith : 1+log X ≤ 2*log X) 6
  have hk := one_le_pow₀ hl (n := 6)
  have hx₀ := zero_le_one.trans hx
  refine hh.trans (le_trans ?_ he.le)
  rw [estimate,rpow_one,zero_mul,exp_zero,mul_one]
  linarith only [mul_le_mul_of_nonneg_left hg hx₀,mul_le_mul_of_nonneg_left hk hx₀]

theorem coverage (hD : 1 ≤ D) : Coverage D := by
  rcases hD.eq_or_lt with h|h
  · rw [← h]
    exact coverage_critical
  exact coverage_above h

end TruthMines.Results.AbcDensity
