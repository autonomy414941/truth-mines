module

public import TruthMines.Results.SquarefulTriples.PrimitiveDoubling

/-!
# Comparing a count with its limiting density

Compare with the count at 2ⁿ times the radius. The discrepancy paid
at each step contracts by a factor at most 3/4 after normalization.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

variable {F : ℝ → ℝ} {a K X ε : ℝ}

private lemma contraction (hε : ε ≤ 1/2) : (2:ℝ)^(1+ε) ≤ 3 := by
  refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show 1+ε ≤ 3/2 by linarith)).trans ?_
  rw [← sq_le_sq₀ (by positivity) (by norm_num),← rpow_mul_natCast (by positivity),
    show (3:ℝ)/2*↑(2:ℕ) = ↑(3:ℕ) by norm_num,rpow_natCast]
  norm_num

lemma dyadic_iterate (hε : ε ≤ 1/2) (hK : 0 ≤ K) (hX : 0 < X)
    (h : ∀ Y : ℝ, 0 < Y → |F (2*Y)-4*F Y| ≤ K * Y^(1+ε)) (n : ℕ) :
    |F X - F (2^n * X) / ((2:ℝ)^n)^2| ≤ K * X^(1+ε) := by
  induction n generalizing X with
  | zero =>
    simp only [pow_zero,one_mul,one_pow,div_one,sub_self,abs_zero]
    positivity
  | succ n ih =>
    have he := ih (X := 2*X) (by positivity)
    rw [mul_rpow (by norm_num) hX.le] at he
    have hu : K * (2^(1+ε) * X^(1+ε)) ≤ 3*(K * X^(1+ε)) := by
      linarith [mul_le_mul_of_nonneg_right (contraction hε) (by positivity : 0 ≤ K * X^(1+ε))]
    have ht := he.trans hu
    have h₀ := h X hX
    rw [pow_succ,mul_assoc,mul_pow,div_mul_eq_div_div]
    rw [abs_le] at ht h₀ ⊢
    constructor <;> linarith

theorem dyadic_limit (hε : ε ≤ 1/2) (hK : 0 ≤ K) (hX : 0 < X)
    (h : ∀ Y : ℝ, 0 < Y → |F (2*Y)-4*F Y| ≤ K * Y^(1+ε))
    (hl : Tendsto (fun Y => F Y / Y^2) atTop (𝓝 a)) :
    |F X - a * X^2| ≤ K * X^(1+ε) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).atTop_mul_const hX
  have he := ((tendsto_const_nhds (x := F X)).sub ((hl.comp ht).mul_const (X^2))).abs
  refine le_of_tendsto' he fun n => ?_
  change |F X - F (2^n * X)/(2^n * X)^2 * X^2| ≤ _
  rw [mul_pow,div_mul_eq_div_div,div_mul_cancel₀ _ (by positivity : X^2 ≠ 0)]
  exact dyadic_iterate hε hK hX h n

end SquarefulTriples
