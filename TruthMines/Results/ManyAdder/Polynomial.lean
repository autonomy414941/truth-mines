module

public import TruthMines.Results.ManyAdder.Comparison
public import TruthMines.Results.ManyAdder.Scalar

/-!
# A fractional power bound from a homogeneous polynomial test
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ManyAdder

open Finset Function Real
open scoped Classical

open Filter Topology

variable {h : ℕ} {a p : ℝ} {z : Count h → ℝ}

/-- The bound extends to p = 0 and p = 1 by adding a small amount to both
coefficients of the linear form and normalizing again. -/
theorem polynomial_bound (hh : 0 < h) (ha : 0 < a) (hu : a < 1)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hz : ∀ k, 0 ≤ z k)
    (hb : ∀ x y, 0 < x → 0 < y → ∑ k, z k * term k x y ≤ (p*x + (1-p)*y) ^ h) :
    ∑ k, z k ^ a ≤ binPowers h a (1/2) := by
  let f (ε : ℝ) := ∑ k, (z k / (1 + 2*ε)^h) ^ a
  have hc : ContinuousAt f 0 := by
    unfold f
    apply tendsto_finsetSum
    intro k _
    apply Filter.Tendsto.rpow_const _ (.inr ha.le)
    exact tendsto_const_nhds.div (show ContinuousAt (fun t : ℝ ↦ (1+2*t)^h) 0 by fun_prop) (by norm_num)
  have he : f 0 = ∑ k, z k ^ a := by simp [f]
  rw [← he]
  apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with ε he
  have he' : 0 < ε := he
  let r := 1 + 2 * ε
  have hr : 0 < r := by unfold r; positivity
  have h1 : 0 < (p + ε) / r := by positivity
  have h2 : (p + ε) / r < 1 := (div_lt_one hr).mpr (by unfold r; linarith)
  refine (compare_powers (z := fun k ↦ z k / r^h)
    (fun k ↦ div_nonneg (hz k) (pow_pos hr _).le) ?_ ha hu h1 h2).trans
    (scalar_max hh ha hu h1.le h2.le)
  intro x y hx hy
  have hmul : (p+ε)/r*x + (1-(p+ε)/r)*y = ((p+ε)*x + (1-p+ε)*y) / r := by
    field_simp
    unfold r
    ring
  rw [hmul, div_pow]
  simp only [div_eq_mul_inv, mul_right_comm (z _) (r ^ h)⁻¹, ← sum_mul]
  have hs := sub_nonneg.mpr hq
  exact mul_le_mul_of_nonneg_right ((hb x y hx hy).trans (pow_le_pow_left₀ (by positivity)
    (by nlinarith [mul_pos he' hx, mul_pos he' hy]) _)) (by positivity)

end TruthMines.Results.ManyAdder
