module

public import TruthMines.Results.WilsonThermalResponse.Deficit

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonThermalResponse

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (P : ThermalTransfer H)

private theorem clip_step {x y d w c : ℝ} (hy : y ≤ x)
    (hc : 0 ≤ c) (hle : c ≤ 2 * (x-y)) (hw' : w ≤ 1)
    (hs : d < x → w = 0) :
    w*c ≤ 2*min x d - 2*min y d := by
  by_cases h : d < x
  · rw [hs h, zero_mul]
    linarith only [min_le_min_right d hy]
  have hx := not_lt.mp h
  rw [min_eq_left hx, min_eq_left (hy.trans hx)]
  nlinarith only [hle, mul_le_of_le_one_left hc hw']

private theorem drop_sum (f : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) :
    ∑ t ∈ Finset.Ico k n, (f t - f (t + 1)) = f k - f n := by
  have he : (fun t => f t - f (t + 1)) = (fun t => (-f (t + 1)) - (-f t)) := by
    funext t
    ring
  rw [Finset.sum_Ico_eq_sub _ h, he, Finset.sum_range_sub (fun i => -f i),
    Finset.sum_range_sub (fun i => -f i)]
  ring

/-- Total weighted loss of all modes, with no cardinality or gap assumptions. -/
theorem deficit_budget {v : P.Index} (hv : 0 < P.value v) (hmax : ∀ i, P.value i ≤ P.value v)
    {k n m : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hn : n ≤ m)
    {δ : ℝ} (hd : 0 ≤ δ) (χ : ℝ → ℝ) (hc : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ x, δ < x → χ x = 0) :
    ∑ t ∈ Finset.Ico k n, χ (contrast P m t) * normalizedCost P v t ≤ 2 * δ := by
  have hm : 0 < m := by omega
  let f := fun t => 2 * min (contrast P m t) δ
  calc
    _ ≤ ∑ t ∈ Finset.Ico k n, (f t - f (t + 1)) := by
      apply Finset.sum_le_sum
      intro t ht
      have h := hk.trans_le (Finset.mem_Ico.mp ht).1
      exact clip_step (cost_anti hv hmax h hm) (normalizedCost_nonneg hv hmax h)
        (cost_le_twice hv h hm) (hc _).2 (hs _)
    _ = f k - f n := drop_sum f hkn
    _ ≤ _ := by
      have h := le_min (contrast_nonneg hv hmax (hk.trans_le hkn) hn) hd
      unfold f
      linarith only [h, min_le_right (contrast P m k) δ]

end TruthMines.Results.WilsonThermalResponse
