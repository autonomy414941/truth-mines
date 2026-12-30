module
public import TruthMines.Results.DistributedReadoutBarrier.ReportPair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Symmetry survives every positive scale in the two-sector vertex filter.
Tilting toward ones can only increase the weight of a rejecting partner. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {G : Op α} {s k : ℕ} {w : α → ℕ}
  {r a : ℝ} {D : Decoder α}


private theorem filter_sum (p : α → Bool) (w : α → ℕ) (r : ℝ) (u : α → ℂ) (f : ℕ → ℝ) :
    reportSum w f (vertexFilter p r u) =
    r^2 * reportSum w f u + (1-r^2) * reportSum w f (keepClean p u) := by
  unfold reportSum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases h : p x <;> simp [vertexFilter,keepClean,h, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] <;> ring

public theorem filter_pair {p : α → Bool} (h : terminalChart G w s id)
    (h' : terminalChart G w s (keepClean p)) {u : α → ℂ} (hu : G *ᵥ u = 0)
    (r : ℝ) (f : ℕ → ℝ) :
    reportSum w f (vertexFilter p r u) =
    reportSum w (fun n => f (s-n)) (vertexFilter p r u) := by
  rw [filter_sum, filter_sum, chart_pair h' hu f]
  have he := chart_pair h hu f
  simp only [id_eq] at he
  rw [he]

private def score (a : ℝ) (k n : ℕ) : ℝ := if k < n then (a^n)^2 else -(a^n)^2

private theorem score_nonneg (ha : 1 ≤ a) (hk : 2*k < s) (n : ℕ) :
    0 ≤ score a k n + score a k (s-n) := by
  have le (i j : ℕ) (h : i ≤ j) : (a^i)^2 ≤ (a^j)^2 := by
    have ha' : 0 ≤ a := by linarith
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ ha h) _
  unfold score
  split <;> split
  · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · linarith [le (s-n) n (by omega)]
  · linarith [le n (s-n) (by omega)]
  · omega

private theorem tilt_score (w : α → ℕ) (a : ℝ) (k : ℕ) (u : α → ℂ) :
    reportSum w (score a k) u = 2 * (∑ x, if k < w x then ‖readFilter w a u x‖^2 else 0) -
      vectorNormSq (readFilter w a u) := by
  unfold reportSum vectorNormSq
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have he : ‖readFilter w a u x‖^2 = (a^(w x))^2 * ‖u x‖^2 := by
    rw [readFilter, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← abs_pow,
      mul_pow, sq_abs]
  rw [he]
  unfold score
  split <;> ring

public theorem tilted_kernel (hD : D.valid) {v : α → ℂ} (hv : D.vertex *ᵥ v = 0) :
    vectorNormSq v ≤ 2 * (∑ x, if D.threshold < D.weight x then ‖v x‖^2 else 0) := by
  obtain ⟨_,_,_,_,hk,_,ha,hker,h0,h1⟩ := hD
  obtain ⟨u,hu,rfl⟩ := (hker v).mp hv
  apply sub_nonneg.mp
  rw [← tilt_score]
  let f := score D.bias D.threshold
  let z := vertexFilter D.clean D.relative u
  have hn : 0 ≤ reportSum D.weight f z + reportSum D.weight (fun n => f (D.size-n)) z := by
    unfold reportSum
    rw [← sum_add_distrib]
    apply sum_nonneg
    intro i _
    rw [← add_mul]
    exact mul_nonneg (score_nonneg ha hk _) (sq_nonneg _)
  rw [← filter_pair h0 h1 hu D.relative f] at hn
  change 0 ≤ reportSum D.weight f z
  change 0 ≤ reportSum D.weight f z + reportSum D.weight f z at hn
  linarith

end
end TruthMines.Results.DistributedReadoutBarrier
