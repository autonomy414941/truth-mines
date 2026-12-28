module

public import TruthMines.Results.ThreeOrbits.Simple

/-!
# Separability on the curve

The critical points of X³ - 3X + 2 are ±1 and the extra finite
branch points lie among ±2. The pencil is nonzero at all four.
-/

@[expose] public section

open Polynomial Finset
open scoped Classical

noncomputable section

namespace ThreeOrbits

lemma ends_simple (g : ℕ) : (overQ (ends g)).Separable := by
  rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℚ) K]
  intro x
  apply or_iff_not_imp_right.mpr
  unfold ends
  split
  · norm_num [overQ,map_ofNat]
  norm_num [overQ,map_ofNat,derivative_pow]
  intro hx
  norm_num [hx]

lemma cubic_simple {m : ℕ} (hm : 0 < m) : (overQ (cubic^m+1)).Separable := by
  rw [← one_pow (M := ℤ[X]) m]
  apply pencil hm
  · simp [valAt,overQ]
  intro x _ h
  norm_num [valAt,overQ,map_ofNat,cubic,derivative_mul,derivative_pow] at h
  have hz : (x-1)*(x+1) = 0 := by linear_combination h/3
  rcases mul_eq_zero.mp hz with hx|hx
  · exact ⟨1,by norm_num; linear_combination hx,by norm_num [overQ,cubic],by norm_num [overQ]⟩
  exact ⟨-1,by norm_num; linear_combination hx,by norm_num [overQ,cubic],by norm_num [overQ]⟩

lemma curve_simple {g : ℕ} (hg : 2 ≤ g) : (overQ (curve g)).Separable := by
  rw [curve,overQ,Polynomial.map_mul]
  apply (ends_simple g).mul (cubic_simple (k_pos hg))
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℚ) K]
  intro x
  apply or_iff_not_imp_left.mpr
  rw [not_ne_iff]
  intro hx
  have hz : (x-2)*(x+2) = 0 := by
    unfold ends at hx
    split at hx
    · norm_num [overQ,map_ofNat] at hx
      linear_combination -(x+2)*hx
    norm_num [overQ,map_ofNat] at hx
    linear_combination -hx
  have hr : ∃ t : ℚ, x = t ∧ 0 ≤ (overQ cubic).eval t := by
    rcases mul_eq_zero.mp hz with h|h
    · exact ⟨2,by norm_num; linear_combination h,by norm_num [overQ,cubic]⟩
    exact ⟨-2,by norm_num; linear_combination h,by norm_num [overQ,cubic]⟩
  obtain ⟨t,rfl,ht⟩ := hr
  have h := power_sum_ne (k g) ht (show 0 < (overQ 1).eval t by norm_num [overQ])
  simpa [valAt,overQ] using h

end ThreeOrbits
