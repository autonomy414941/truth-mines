module
public import WCCResearch.PastRecords

/-!
Pointwise product step of the higher order energy bound on a causal past.
The only degree constraint is that the scaled powers add to the order
of the remainder. The larger-radius case uses just one actual factor.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow

private theorem split_product_pos {x y b L G C : ℝ} {i j : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 1 ≤ C) (hl : 0 < L) (hb : 0 < b)
    (hg : 0 ≤ G) (hn : i + j ≠ 0)
    (hG : y ≤ L ^ i * G)
    (ha : ∀ r ∈ Ioc 0 L, r ^ i * x ≤ C * (b + r ^ (i + j) * G))
    (hd : ∀ r ∈ Ioc 0 L, r ^ j * y ≤ C * (b + r ^ (i + j) * G)) :
    x * y ≤ 4 * C ^ 2 * b * G := by
  have hc' : 0 ≤ C := by linarith
  by_cases h : b ≤ L ^ (i + j) * G
  · have hmem : b ∈ Icc ((0 : ℝ) ^ (i + j) * G) (L ^ (i + j) * G) := by
      exact ⟨by simpa [zero_pow hn] using hb.le, h⟩
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc hl.le
      (show ContinuousOn (fun r : ℝ => r ^ (i + j) * G) _ by fun_prop) hmem
    have hr0 : 0 < r := lt_of_le_of_ne hr.1 (by
      intro e
      subst r
      simp [zero_pow hn] at he
      exact hb.ne he)
    have hm := mul_le_mul (ha r ⟨hr0, hr.2⟩) (hd r ⟨hr0, hr.2⟩)
      (by positivity) (by positivity)
    apply le_of_mul_le_mul_left _ (pow_pos hr0 (i + j))
    calc
      _ = (r ^ i * x) * (r ^ j * y) := by rw [pow_add]; ring
      _ ≤ _ := hm
      _ = 4 * C ^ 2 * b * (r ^ (i + j) * G) := by
        change r ^ (i + j) * G = b at he
        rw [he]
        ring
      _ = _ := by ring
  · have hx' : L ^ i * x ≤ C * (b + b) :=
      (ha L ⟨hl, le_rfl⟩).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right (le_of_not_ge h) _) hc')
    calc
      x * y ≤ x * (L ^ i * G) := mul_le_mul_of_nonneg_left hG hx
      _ = (L ^ i * x) * G := by ring
      _ ≤ (C * (b + b)) * G := mul_le_mul_of_nonneg_right hx' hg
      _ = 2 * C * b * G := by ring
      _ ≤ _ := by gcongr <;> nlinarith

/-- Scale optimization in a ball of limited radius, including zero primitive. -/
theorem split_product {x y b L G C : ℝ} {i j : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 1 ≤ C) (hl : 0 < L) (hb : 0 ≤ b)
    (hg : 0 ≤ G) (hn : i + j ≠ 0)
    (hG : y ≤ L ^ i * G)
    (ha : ∀ r ∈ Ioc 0 L, r ^ i * x ≤ C * (b + r ^ (i + j) * G))
    (hd : ∀ r ∈ Ioc 0 L, r ^ j * y ≤ C * (b + r ^ (i + j) * G)) :
    x * y ≤ 4 * C ^ 2 * b * G := by
  have ht : Tendsto (fun t => 4 * C ^ 2 * t * G) (𝓝[>] b) (𝓝 (4 * C ^ 2 * b * G)) :=
    (show Continuous (fun t => 4 * C ^ 2 * t * G) by fun_prop).continuousWithinAt
  refine ge_of_tendsto ht ?_
  have hc' : 0 ≤ C := by linarith
  filter_upwards [self_mem_nhdsWithin] with t (htb : b < t)
  apply split_product_pos hx hy hc hl (hb.trans_lt htb) hg hn hG
  · intro r hr
    exact (ha r hr).trans (by gcongr)
  · intro r hr
    exact (hd r hr).trans (by gcongr)


end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
