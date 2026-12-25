module

public import TruthMines.Results.NikodymNeighborhoods.Scales

/-!
# A summable majorant with a vanishing ratio

When the normalized widths of the height intervals are summable,
the cost of changing the sweep coordinate remains bounded. We
reserve slack twice, for the number of intervals and for the slope.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

private def rootTail (w : ℕ → ℝ) (k : ℕ) := √(∑' i, w (i+k))

variable {w : ℕ → ℝ} (hp : ∀ i, 0 < w i) (hs : Summable w)

include hp hs in
private lemma rootTail_id (k : ℕ) :
    (rootTail w k)^2 = w k + (rootTail w (k+1))^2 := by
  unfold rootTail
  rw [Real.sq_sqrt (tsum_nonneg fun _ => (hp _).le), Real.sq_sqrt (tsum_nonneg fun _ => (hp _).le),
    ((summable_nat_add_iff k).mpr hs).tsum_eq_zero_add]
  simp only [zero_add,Nat.add_right_comm _ 1 k,add_assoc]

private lemma rootTail_zero (w : ℕ → ℝ) : Tendsto (rootTail w) atTop (𝓝 0) := by
  have h := (tendsto_sum_nat_add w).sqrt
  rw [Real.sqrt_zero] at h
  exact h

include hp hs in
theorem slack : ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ Summable b ∧
    Tendsto (fun k => w k / b k) atTop (𝓝 0) := by
  let f := rootTail w
  have hf (k : ℕ) : 0 ≤ f k := Real.sqrt_nonneg _
  have hid (k : ℕ) : (f k - f (k+1)) * (f k + f (k+1)) = w k := by
    unfold f
    nlinarith only [rootTail_id hp hs k]
  have hb (k : ℕ) : 0 < f k - f (k+1) := by
    exact pos_of_mul_pos_left ((hp k).trans_eq (hid k).symm) (add_nonneg (hf k) (hf (k+1)))
  refine ⟨fun k => f k - f (k+1), hb, ?_, ?_⟩
  · apply summable_of_sum_range_le (c := f 0) (fun k => (hb k).le)
    intro k
    rw [Finset.sum_range_sub']
    exact sub_le_self _ (hf k)
  have he (k : ℕ) : w k / (f k - f (k+1)) = f k + f (k+1) :=
    (div_eq_iff (hb k).ne').mpr ((hid k).symm.trans (mul_comm ..))
  simp_rw [he]
  have h0 : Tendsto f atTop (𝓝 0) := rootTail_zero w
  simpa [Function.comp_def] using h0.add (h0.comp (tendsto_add_atTop_nat 1))

end TruthMines.Results.NikodymNeighborhoods.Uniform
