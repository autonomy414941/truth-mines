module

public import TruthMines.Core.InformationTheory.SubsetSumFourier

/-!
# Correlation comparison between slots of like and unlike signs
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.EvenSums

open Finset Function Real
open scoped Classical
open TruthMines.Core.InformationTheory.SubsetSum

open scoped ComplexConjugate

variable {A : Type} [Fintype A] {a s : ℕ} {i j : Slots s}

def sign (d : Bool) : ℝ := if d then 1 else -1

theorem sign_sq (d : Bool) : sign d * sign d = 1 := by cases d <;> norm_num [sign]

theorem sign_sum (s : ℕ) : ∑ i : Slots s, sign i.1 = 0 := by
  simp [Fintype.sum_prod_type, sign]

theorem unlike (hd : i.1 ≠ j.1) (z : ℂ) :
    phase i.1 z * phase j.1 z = (‖z‖ : ℂ)^2 := by
  rw [← conj_pair]
  generalize i.1 = d at *
  generalize j.1 = e at *
  cases d <;> cases e <;> simp_all [phase, mul_comm]

theorem remaining_real (hs : 2 ≤ s) (h : i ≠ j) (hd : i.1 ≠ j.1) (z : ℂ) :
    remaining i j z = (‖z‖ : ℂ)^(2*s-2) := by
  by_cases hz : ‖z‖ = 0
  · have hh := remaining_norm h z
    rw [hz, zero_pow (by omega : 2*s-2 ≠ 0), norm_eq_zero] at hh
    rw [hz, hh, Complex.ofReal_zero, zero_pow (by omega : 2*s-2 ≠ 0)]
  have he := prod_phase s z
  rw [split_prod h, unlike hd] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz))
  rw [← pow_add, show 2 + (2*s-2) = 2*s by omega]
  exact he

theorem compare (hs : 2 ≤ s) (h : i ≠ j) (z w : ℂ) :
    sign i.1 * sign j.1 * (phase i.1 w * phase j.1 w * remaining i j z).re ≤
    sign i.1 * sign j.1 * (‖w‖^2 * ‖z‖^(2*s-2)) := by
  by_cases hd : i.1 = j.1
  · rw [hd, sign_sq, one_mul, one_mul]
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_phase, remaining_norm h, sq]
  · rw [unlike hd, remaining_real hs h hd, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]

def correlation (s : ℕ) (f : A → Word a) (w : A → ℝ) :=
  (∑ t : Points s a, ‖marked f w t‖^2 * ‖amp f t‖^(2*s-2)) / volume s a

theorem correlation_nonneg (s : ℕ) (f : A → Word a) (w : A → ℝ) :
    0 ≤ correlation s f w :=
  div_nonneg (sum_nonneg (fun _ _ ↦ by positivity)) (volume_pos _ _).le

theorem off_diagonal (hs : 2 ≤ s) (h : i ≠ j) (f : A → Word a) (w : A → ℝ) :
    ∑ u ∈ hits s f, (sign i.1 * w (u i)) * (sign j.1 * w (u j)) ≤
      sign i.1 * sign j.1 * correlation s f w := by
  have he (u : Tuple s A) : (sign i.1 * w (u i)) * (sign j.1 * w (u j)) =
      sign i.1 * sign j.1 * (w (u i)*w (u j)) := by ring
  simp_rw [he, ← mul_sum]
  apply le_of_mul_le_mul_left _ (volume_pos s a)
  rw [mul_left_comm, pair_formula h, correlation, mul_left_comm (volume s a),
    mul_div_cancel₀ _ (volume_pos _ _).ne', mul_sum, mul_sum]
  exact sum_le_sum (fun _ _ ↦ compare hs h _ _)

end TruthMines.Results.EvenSums
