module

public import TruthMines.PlanarSlicing.Comparison

/-!
# The planar critical endpoint for quadratic sliced Wasserstein distance

For arbitrary probability measures on the closed unit disk, the fourth
power of the two-Wasserstein distance is bounded by an absolute constant
times the mean squared two-Wasserstein distance on the projected lines.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

variable (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma full_nonneg : 0 ≤ full μ ν := cost_nonneg μ ν continuous_id disk_diam

lemma full_le : full μ ν ≤ 4 := ciSup_le (payoff_le μ ν continuous_id disk_diam)

def denominator := 4 + 2*remainderCost/mass

lemma denominator_four : 4 ≤ denominator := by
  have := mass_pos
  have := remainderCost_pos
  exact le_add_of_nonneg_right (by positivity)

def endpointCost := 2 * denominator * lineCost / mass

lemma endpointCost_pos : 0 < endpointCost := by
  have := mass_pos
  have := lineCost_pos
  have hd : 0 < denominator := lt_of_lt_of_le (by norm_num) denominator_four
  unfold endpointCost
  positivity

/-- The two costs are squared distances. Equivalently, W₂² ≤ C SW₂
for an absolute C. No logarithmic factor and no density hypothesis. -/
theorem endpoint : full μ ν ^ 2 ≤ endpointCost * sliced μ ν := by
  have hd : 0 < denominator := lt_of_lt_of_le (by norm_num) denominator_four
  have hm := mass_pos
  rcases (full_nonneg μ ν).eq_or_lt with h|h
  · rw [← h, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg endpointCost_pos.le (sliced_nonneg μ ν)
  let t := full μ ν / denominator
  have ht : 0 < t := div_pos h hd
  have ht' : t ≤ 1 := (div_le_one hd).mpr ((full_le μ ν).trans denominator_four)
  have he : full μ ν = denominator * t := (mul_div_cancel₀ _ hd.ne').symm
  have H := comparison μ ν ht ht'
  rw [he] at H ⊢
  have hr : 2*remainderCost ≤ denominator*mass := by
    rw [denominator, add_mul, div_mul_cancel₀ _ hm.ne']
    linarith
  have hq : denominator*mass*t^2 ≤ 2*lineCost*sliced μ ν := by
    linarith only [H, mul_le_mul_of_nonneg_right hr (sq_nonneg t)]
  rw [endpointCost, div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith only [mul_le_mul_of_nonneg_left hq hd.le]

end TruthMines.PlanarSlicing
