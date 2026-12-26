module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.LinearCombination

/-!
# Supporting lines for pairs of power masses

For any positive integer k the dual exponent of 1+1/k is k+1.
The resulting support inequality can be checked using only
integer powers after clearing denominators.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter Real
open scoped Classical

private theorem tangent {k : ℕ} (hk : 0 < k) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    (k+1 : ℝ) * x ≤ k * (a * x ^ (((k:ℝ)+1)/k)) + (a⁻¹)^k := by
  have hn : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let d := ((k : ℝ) + 1)/k
  let w := (k : ℝ) / (k+1)
  let v := 1/((k : ℝ)+1)
  have he : w + v = 1 := by unfold w v; field_simp
  have hw : d * w = 1 := by unfold d w; field_simp
  have hv : (k : ℝ) * v = w := by unfold v w; ring
  have h := Real.geom_mean_le_arith_mean2_weighted
    (by unfold w; positivity : 0 ≤ w) (by unfold v; positivity : 0 ≤ v)
    (mul_nonneg ha.le (Real.rpow_nonneg hx d)) (by positivity : 0 ≤ (a⁻¹)^k) he
  rw [Real.mul_rpow ha.le (Real.rpow_nonneg hx d), ← Real.rpow_mul hx,hw,rpow_one,
    ← Real.rpow_natCast_mul (inv_nonneg.mpr ha.le),hv,Real.inv_rpow ha.le,
    mul_right_comm,mul_inv_cancel₀ (by positivity),one_mul] at h
  unfold w v d at h
  field_simp at h
  rw [one_div] at h
  linarith only [h]

theorem power_support {k : ℕ} (hk : 0 < k) {x D C M Q : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hd : 0 < D) (hc : 0 < C) (hm : 0 < M) (hq : 0 < Q)
    (h : M^k * (D^k + C^k) ≤ (D * C * Q)^k) :
    M ≤ D * (Q * (1-x) ^ (((k:ℝ)+1)/k)) + C * (Q * x ^ (((k:ℝ)+1)/k)) := by
  have he : ((D * Q / M)⁻¹)^k + ((C * Q / M)⁻¹)^k ≤ 1 := by
    rw [inv_div,inv_div,div_pow,div_pow,div_add_div _ _ (by positivity) (by positivity),
      div_le_iff₀ (by positivity)]
    simp only [mul_pow] at h ⊢
    linear_combination Q^k * h
  have h₁ := tangent hk (sub_nonneg.mpr hx') (show 0 < D * Q / M by positivity)
  have h₂ := tangent hk hx (show 0 < C * Q / M by positivity)
  have h₃ : 1 ≤ D * Q / M * (1-x) ^ (((k:ℝ)+1)/k) + C * Q / M * x ^ (((k:ℝ)+1)/k) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)
    linarith only [h₁,h₂,he]
  field_simp at h₃
  linarith only [h₃]


end TruthMines.BMC
