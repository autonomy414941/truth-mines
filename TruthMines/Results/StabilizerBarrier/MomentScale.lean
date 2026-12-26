module

public import TruthMines.Results.StabilizerBarrier.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A scalar majorant for the resulting binomial recurrence
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

theorem series_third (n : ℕ) :
    ∑ r ∈ range n, ((1 : ℝ)/3)^(r+1) ≤ 1/2 := by
  simp only [pow_succ,← sum_mul]
  rw [geom_sum_eq (by norm_num : (1 : ℝ)/3 ≠ 1)]
  have h (x : ℝ) : (x - 1) / (1/3 - 1) * (1/3) = 1/2 - x/2 := by ring
  rw [h]
  exact sub_le_self _ (by positivity)

theorem recurrence (X : ℕ → ℝ) {R : ℝ} (hr : 0 ≤ R) (h₀ : 0 ≤ X 0)
    (hb : ∀ q, X (q+1) ≤ R * X q +
      ∑ r ∈ range (q+1), ((q+1).choose (r+1) : ℝ) * (R^(r+1) * X (q+1-(r+1))))
    (t : ℕ) : X t ≤ (3 * t * R)^t * X 0 := by
  let C : ℝ := 3 * t * R
  have hc : 0 ≤ C := by unfold C; positivity
  suffices ∀ j ≤ t, X j ≤ C^j * X 0 from this t le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => simp
    | succ q =>
      have ht : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
      have he : R ≤ C/3 := by
        unfold C
        linarith only [mul_le_mul_of_nonneg_right ht hr]
      let z := C ^ (q+1) * X 0
      have hz : 0 ≤ z := by unfold z; positivity
      have h1 : R * X q ≤ z / 3 := by
        refine (mul_le_mul_of_nonneg_left (ih q (by omega) (by omega)) hr).trans ?_
        refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ C^q * X 0)).trans (le_of_eq ?_)
        unfold z
        ring
      have h2 (r : ℕ) (h : r ∈ range (q+1)) :
          ((q+1).choose (r+1) : ℝ) * (R^(r+1) * X (q+1-(r+1))) ≤ ((1:ℝ)/3)^(r+1) * z := by
        have hr' := mem_range.mp h
        have hle := ih (q+1-(r+1)) (by omega) (by omega)
        have hch : ((q+1).choose (r+1) : ℝ) ≤ (t : ℝ)^(r+1) := by
          exact_mod_cast (Nat.choose_le_pow (q+1) (r+1)).trans (Nat.pow_le_pow_left hj _)
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle
          (pow_nonneg hr _)) (Nat.cast_nonneg _)).trans ?_
        refine (mul_le_mul_of_nonneg_right hch (by positivity :
          0 ≤ R^(r+1) * (C^(q+1-(r+1)) * X 0))).trans (le_of_eq ?_)
        have hh : (t : ℝ) * R = (1:ℝ)/3 * C := by unfold C; ring
        unfold z
        rw [← mul_assoc, ← mul_pow,hh,mul_pow]
        have hg : C^(r+1) * C^(q+1-(r+1)) = C^(q+1) := by
          rw [← pow_add,Nat.add_sub_of_le (by omega : r+1 ≤ q+1)]
        rw [← mul_assoc, mul_assoc (((1:ℝ)/3)^(r+1)), hg]
        ring
      refine (hb q).trans ((add_le_add h1 (sum_le_sum h2)).trans ?_)
      rw [← sum_mul]
      change _ ≤ z
      linarith only [hz,mul_le_mul_of_nonneg_right (series_third (q+1)) hz]

end TruthMines.Results.StabilizerBarrier
