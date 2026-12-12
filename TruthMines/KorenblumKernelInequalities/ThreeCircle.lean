module

public import TruthMines.KorenblumKernelInequalities.SeriesComparison

/-!
# Redundancy of the three-circle inequalities

Here x and y are the negative and positive parts of d. The left side
of (13) in Eriksson has the extra factor β on the intermediate circle.
In the interpolating sequence this means choosing the *upper* endpoint
where d is negative.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TruthMines.KorenblumKernelInequalities

variable {c t s l : ℝ} {d : ℕ → ℝ}

def ThreeCircleTests (c : ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, c^2 < t → t < 1 → ∀ s l : ℝ, 0 ≤ s → 0 ≤ l → 0 < s + l →
    (∑' k, max (-d k) 0 / (1 + s * grid c k + l * beta c t / t^k)) ≤
      ∑' k, max (d k) 0 / (1 + s * grid c k + l / t^k)

private lemma weighted_comparison {w : ℕ → ℝ} (h : Summable (fun k => d k * w k))
    (hw : 0 ≤ ∑' k, d k * w k)
    (hneg : ∀ k, d k < 0 → w k = 1 / (1 + s * grid c k + l * beta c t / t^k))
    (hpos : ∀ k, 0 ≤ d k → w k = 1 / (1 + s * grid c k + l / t^k)) :
    (∑' k, max (-d k) 0 / (1 + s * grid c k + l * beta c t / t^k)) ≤
      ∑' k, max (d k) 0 / (1 + s * grid c k + l / t^k) := by
  apply le_trans _ ((split_comparison h hw).trans _)
  · apply le_of_eq
    apply tsum_congr
    intro k
    rcases lt_or_ge (d k) 0 with hk | hk
    · rw [hneg k hk, ← mul_div_assoc, mul_one]
    · rw [max_eq_right (neg_nonpos.mpr hk), zero_div, zero_mul]
  · apply le_of_eq
    apply tsum_congr
    intro k
    rcases lt_or_ge (d k) 0 with hk | hk
    · rw [max_eq_right hk.le, zero_div, zero_mul]
    · rw [hpos k hk, ← mul_div_assoc, mul_one]

/-- For every real sequence the entire three-circle family follows from
the one-parameter kernels at the same inner radius. Only convergence at
the particular intermediate radius in question is required. -/
theorem kernel_implies_three_circle (hc : 0 < c) (hc1 : c < 1)
    (ht : c^2 < t) (ht1 : t < 1) (hsum : Summable (fun k => d k * t^k))
    (hd : KernelTests c d) (hs : 0 ≤ s) (hl : 0 ≤ l) (hsl : 0 < s + l) :
    (∑' k, max (-d k) 0 / (1 + s * grid c k + l * beta c t / t^k)) ≤
      ∑' k, max (d k) 0 / (1 + s * grid c k + l / t^k) := by
  have ht0 : 0 < t := by linarith [sq_nonneg c]
  rcases hl.eq_or_lt with h | hl
  · subst l
    rw [add_zero] at hsl
    have ha : Summable (fun k => d k * (1 / (1 + s * grid c k))) := by
      apply ((abs_weight (sq_pos_of_pos hc) (inner_summable ht hsum)).div_const s).of_norm_bounded
      intro k
      have := grid_pos hc k
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 + s * grid c k)),
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (atom_le hc hsl k) (abs_nonneg _)
    exact weighted_comparison ha (kernel_atom hc hd hsl) (by intros; simp) (by intros; simp)
  obtain ⟨hb, hb1⟩ := beta_bounds hc hc1 ht ht1
  let x := fun k => if d k < 0 then t^k else beta c t * t^k
  have hlo (k : ℕ) : beta c t * t^k ≤ x k := by
    unfold x
    split
    · exact mul_le_of_le_one_left (by positivity) hb1.le
    · exact le_rfl
  have hhi (k : ℕ) : x k ≤ t^k := by
    unfold x
    split
    · exact le_rfl
    · exact mul_le_of_le_one_left (by positivity) hb1.le
  have hx0 (k : ℕ) : 0 ≤ x k := (show 0 ≤ beta c t * t^k by positivity).trans (hlo k)
  have hr := mul_pos hl hb
  have hw := transform_comparison hc ht hd hsum hs hr
    (circle_interpolation hc hc1 ht ht1 hlo hhi) hx0 hhi
  have ha : Summable (fun k => d k * transformed c s (l * beta c t) x k) := by
    apply ((abs_weight ht0 hsum).div_const _).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (transformed_nonneg hc hs hr hx0 k),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (transformed_upper hc hs hr hx0 hhi k) (abs_nonneg _)
  apply weighted_comparison ha hw
  · intro k hk
    have := grid_pos hc k
    simp only [transformed, x, ite_eq_left hk]
    field_simp
    ring
  · intro k hk
    have := grid_pos hc k
    simp only [transformed, x, ite_eq_right (not_lt.mpr hk)]
    field_simp
    ring

/-- The augmented relaxation has exactly the same feasible sequences. -/
theorem kernel_iff_all_tests (hc : 0 < c) (hc1 : c < 1)
    (hsum : ∀ t : ℝ, c^2 < t → t < 1 → Summable (fun k => d k * t^k)) :
    KernelTests c d ↔ KernelTests c d ∧ CircleTests c d ∧ ThreeCircleTests c d := by
  refine ⟨fun hd => ⟨hd, (kernel_iff_kernel_and_circle hc hc1 hsum).mp hd |>.2, ?_⟩, And.left⟩
  intro t ht ht1 s l
  exact kernel_implies_three_circle hc hc1 ht ht1 (hsum t ht ht1) hd

end TruthMines.KorenblumKernelInequalities
