module

public import TruthMines.Results.OddCycleCapacity.Statement
public import TruthMines.Results.OddCycleCapacity.Capacity
public import TruthMines.Results.OddCycleCapacity.Construct

/-!
# A polynomial factor in the capacity excess for odd-cycle complements

For the complement of the (2k+1)-cycle we keep Zhu's full length r,
but use different numbers of fixed letters on different branches.
-/

@[expose] public noncomputable section

open SimpleGraph TruthMines.Core.Combinatorics
namespace TruthMines.Results.OddCycleCapacity

variable {k : ℕ}

/-- An explicit lower bound with r the leaf count in Zhu's original construction. -/
theorem capacity_lower_proof (hk : 5 ≤ k) :
    let r := IntegerCapacity.dimension 2 k 1
    2 + (k : ℝ)^((320 : ℝ)⁻¹) / (2 * (r : ℝ) * 2^r) ≤
      shannonCapacity (cycleGraph (2*k+1))ᶜ := by
  change 2 + root k / (2 * size k 1 * 2^(width k 1)) ≤ shannonCapacity (graph k)
  obtain ⟨A,hA⟩ := construct hk
  have hk' : 0 < k := by omega
  have hr := root_pos hk'
  have hs := size_pos k 1
  have hC : 1 ≤ 2 * size k 1 / root k := by
    have h : k ≤ width k 1 := by have := width_lower k 1 Nat.one_pos; omega
    have hh : (k : ℝ) ≤ size k 1 := by unfold size; exact_mod_cast h
    exact (one_le_div hr).mpr (by linarith [root_upper hk'])
  have hz : 2 < 2 + root k / (2 * size k 1 * 2^(width k 1)) := by
    exact lt_add_of_pos_right _ (by positivity)
  apply capacity_of_characteristic hk' A (by linarith)
  apply characteristic hA hC hz
  field_simp
  ring

/-- Bernoulli's inequality controls the excess from one extra word at length r. -/
private theorem one_extra {r : ℕ} (hr : 0 < r) :
    ((2 : ℝ)^r + 1)^((r : ℝ)⁻¹) - 2 ≤ 2 / ((r : ℝ) * 2^r) := by
  let x := ((2 : ℝ)^r + 1)^((r : ℝ)⁻¹)
  have hx : 0 < x := by unfold x; positivity
  have he : x^r = (2 : ℝ)^r + 1 := Real.rpow_inv_natCast_pow (by positivity) hr.ne'
  have h := one_add_mul_le_pow (a := x/2 - 1) (by linarith) r
  rw [show 1 + (x/2 - 1) = x/2 by ring, div_pow, he, le_div_iff₀ (by positivity)] at h
  change x - 2 ≤ _
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The factor on the excess over two tends to infinity as a power of k. -/
theorem capacity_comparison_proof (hk : 5 ≤ k) :
    let r := IntegerCapacity.dimension 2 k 1
    (k : ℝ)^((320 : ℝ)⁻¹) / 4 * (((2 : ℝ)^r + 1)^((r : ℝ)⁻¹) - 2) ≤
      shannonCapacity (cycleGraph (2*k+1))ᶜ - 2 := by
  have h := one_extra (IntegerCapacity.dimension_pos 2 k 1)
  have hc := capacity_lower_proof hk
  dsimp only at hc ⊢
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k : ℝ)^((320 : ℝ)⁻¹) / 4)).trans
  apply le_sub_iff_add_le.mpr
  rw [add_comm]
  convert hc using 1
  ring

end TruthMines.Results.OddCycleCapacity
