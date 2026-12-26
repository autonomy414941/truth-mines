module

public import TruthMines.Results.WilsonThermalResponse.Frame

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonThermalResponse

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

namespace Pool

open Finset Real

/-- Full derivative and gradient norms of mixed derivatives over separated subsets.
The first index counts the powers of the generator, the second counts links. -/
structure Bounds where
  rate : ℝ
  shift : ℝ
  rate_nonneg : 0 ≤ rate
  shift_nonneg : 0 ≤ shift
  B : ℕ → ℕ → ℝ
  C : ℕ → ℕ → ℝ
  bpos : ∀ n k, 0 ≤ B n k
  cpos : ∀ n k, 0 ≤ C n k
  spectral : ∀ n, B (n+1) 0 ≤ rate ^ 2 * B n 0
  count : ∀ n k : ℕ, (k+1 : ℝ) * C n (k+1) ≤ B n k
  pairing : ∀ n k, B n (k+1) ≤ √(C n (k+1) * C (n+1) (k+1)) +
    shift * √(((k+1 : ℝ) * C n (k+1)) * B n k)

namespace Bounds

variable (w : Bounds)

def cost : ℝ := w.rate + w.shift

theorem nonneg_cost : 0 ≤ w.cost := add_nonneg w.rate_nonneg w.shift_nonneg

theorem subset_sum (n k : ℕ) : w.B n k ≤ w.cost ^ k * w.B n 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hc : ∀ j, w.C j (k+1) ≤ w.cost ^ k * w.B j 0 := by
      intro j
      refine le_trans ?_ ((w.count j k).trans (ih j))
      exact le_mul_of_one_le_left (w.cpos _ _) (by norm_num)
    have h : 0 ≤ w.cost ^ k * w.B n 0 :=
      mul_nonneg (pow_nonneg w.nonneg_cost _) (w.bpos n 0)
    have h₁ : √(w.C n (k+1) * w.C (n+1) (k+1)) ≤ w.rate * (w.cost ^ k * w.B n 0) := by
      apply sqrt_le_iff.mpr
      refine ⟨mul_nonneg w.rate_nonneg h, ?_⟩
      calc
        _ ≤ (w.cost ^ k * w.B n 0) * (w.cost ^ k * (w.rate ^ 2 * w.B n 0)) := by
          refine mul_le_mul (hc n) ((hc (n+1)).trans ?_) (w.cpos _ _) h
          exact mul_le_mul_of_nonneg_left (w.spectral n) (pow_nonneg w.nonneg_cost _)
        _ = _ := by ring
    have h₂ : √(((k+1 : ℝ) * w.C n (k+1)) * w.B n k) ≤ w.cost ^ k * w.B n 0 := by
      refine sqrt_le_iff.mpr ⟨h, ?_⟩
      rw [sq]
      exact mul_le_mul ((w.count n k).trans (ih n)) (ih n) (w.bpos _ _) h
    refine le_trans (w.pairing n k) (le_trans
      (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ w.shift_nonneg)) ?_)
    rw [pow_succ, ← add_mul]
    unfold cost
    exact le_of_eq (by ring)

theorem weighted (N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hc : δ * w.cost ≤ 1) :
    ∑ k ∈ range N, (δ/2)^k * w.B 0 k ≤ 2 * w.B 0 0 := by
  have h : ∀ k : ℕ, (δ / 2)^k * w.B 0 k ≤ (1 / 2 : ℝ)^k * w.B 0 0 := by
    intro k
    calc
      _ ≤ (δ/2)^k * (w.cost^k * w.B 0 0) :=
        mul_le_mul_of_nonneg_left (w.subset_sum 0 k) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, ← mul_pow]
        have := w.nonneg_cost
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by linarith only [hc]) _) (w.bpos _ _)
  refine le_trans (sum_le_sum (fun k (_ : k ∈ range N) => h k)) ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (w.bpos _ _)
  have hq := geom_sum_mul (1/2 : ℝ) N
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) N]

end Bounds

/-- A hold loses at least a fraction a times δ on an event of positive probability.
W is the squared norm on this event, V the fluctuation, N the full squared norm. -/
theorem hold_cost {N V W A a δ : ℝ}
    (hv : 0 ≤ V) (hle : V ≤ N) (hw : 0 ≤ W)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (he : N ≤ 5 * V + 4 * W) (hA : A ≤ N - a * δ * W) :
    A ≤ (1 - a * δ / 10) * (N + δ * V) := by
  have hm : N + δ * V ≤ 10 * (V + W) := by
    have := mul_le_of_le_one_left hv hδ'
    linarith only [he, hle, hw, this]
  have h := mul_le_mul_of_nonneg_left hm (mul_nonneg ha hδ)
  have ht := mul_le_mul_of_nonneg_right ha' (mul_nonneg hδ hv)
  nlinarith only [ht, h, hA]

end Pool

end TruthMines.Results.WilsonThermalResponse
