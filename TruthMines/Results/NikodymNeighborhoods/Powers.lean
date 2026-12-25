module

public import TruthMines.Results.NikodymNeighborhoods.AllScales
public import Mathlib.Analysis.PSeries

/-!
# Shrinking truncations and explicit powers of the iterated logarithm
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

variable {α : ℝ}

private lemma summable_speed (hα : α < 1) :
    Summable (fun k : ℕ => ((64:ℝ) * 4^k)^α / 4^k) := by
  have hr : (4:ℝ)^α / 4 < 1 := by
    rw [div_lt_iff₀ (by norm_num)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<4) hα
  apply ((summable_geometric_of_lt_one (by positivity) hr).mul_left ((64:ℝ)^α)).congr
  intro k
  rw [div_pow,Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul
    (by norm_num : (0:ℝ) ≤ 4),mul_comm (k:ℝ),Real.rpow_mul_natCast (by norm_num)]
  ring

theorem shrinking (hα : 0 ≤ α) (hα' : α < 1) {G : ℝ → ℝ}
    (hg : ∀ t ≥ 0, 0 < G t) (hm : MonotoneOn G (Ici 0))
    (hs : Summable (fun k : ℕ => (G k)⁻¹)) :
    ∃ z : Plane → ℝ, IsNikodym z ∧ Measurable z ∧ (∀ p, |z p| ≤ 4) ∧ volume (whole z) = 0 ∧
      ∀ ε > 0, ∀ R ≥ 0, Tendsto (fun δ => scaledLines z (ε / log (1/δ)^α) R δ /
        ENNReal.ofReal (log (1/δ)^α * G (log (log (1/δ))))) (𝓝[>] 0) (𝓝 0) := by
  let U := fun x : ℝ => x^α
  let F := fun x : ℝ => x^α * G (log x)
  have hu : ∀ x ≥ 1, 1 ≤ U x := fun _ h => Real.one_le_rpow h hα
  have hf : ∀ x ≥ 1, 0 < F x := fun _ h =>
    mul_pos (zero_lt_one.trans_le (hu _ h)) (hg _ (Real.log_nonneg h))
  have hU : MonotoneOn U (Ici 1) :=
    fun _ hx _ _ h => Real.rpow_le_rpow (zero_le_one.trans hx) h hα
  have hF : MonotoneOn F (Ici 1) := by
    intro x hx y hy h
    exact mul_le_mul (hU hx hy h) (hm (Real.log_nonneg hx) (Real.log_nonneg hy)
      (Real.log_le_log (zero_lt_one.trans_le hx) h)) (hg _ (Real.log_nonneg hx)).le
      (zero_le_one.trans (hu y hy))
  apply all_scales hu hf hU hF _ (summable_speed hα')
  apply (hs.mul_left ((64:ℝ)^α)).of_nonneg_of_le
  · intro k
    exact div_nonneg (zero_le_one.trans (hu _ (by simpa [size] using one_le_range k)))
      (hf _ (by simpa [size] using one_le_size k)).le
  intro k
  have hp : 0 < ((4:ℝ)^k)^α := by positivity
  have hh := log_size k
  have h := (Nat.cast_nonneg (α := ℝ) k).trans hh
  change ((64:ℝ)*4^k)^α / (((4:ℝ)^k)^α * G (log ((4:ℝ)^k))) ≤ 64^α * (G k)⁻¹
  rw [Real.mul_rpow (by norm_num) (by positivity),mul_comm (((4:ℝ)^k)^α),
    mul_div_mul_right _ _ hp.ne',div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (hg _ h) (hg _ (Nat.cast_nonneg k))).2
    (hm (Nat.cast_nonneg _) h hh)) (by positivity)

/-- Explicit rates for the Euclidean neighborhoods of the two-sided truncations.
Taking α = 0 gives the fixed-truncation bound for all sufficiently small radii. -/
theorem powers (hα : 0 ≤ α) (hα' : α < 1) {q : ℝ} (hq : 1 < q) :
    ∃ z : Plane → ℝ, IsNikodym z ∧ Measurable z ∧ (∀ p, |z p| ≤ 4) ∧ volume (whole z) = 0 ∧
      ∀ ε > 0, ∀ R ≥ 0, Tendsto (fun δ => scaledLines z (ε / log (1/δ)^α) R δ /
        ENNReal.ofReal (log (1/δ)^α * (max 1 (log (log (1/δ))))^q))
          (𝓝[>] 0) (𝓝 0) := by
  apply shrinking hα hα' (G := fun x => (max 1 x)^q)
  · intro x _
    exact Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  · intro x _ y _ h
    exact Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _))
      (max_le_max le_rfl h) (by linarith)
  apply (Real.summable_nat_rpow_inv.mpr hq).congr_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  simp only [max_eq_right (Nat.one_le_cast.mpr hk : 1 ≤ (k:ℝ))]

end TruthMines.Results.NikodymNeighborhoods.Uniform
