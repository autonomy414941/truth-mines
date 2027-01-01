module

public import TruthMines.Results.GraphMean.Model
public import TruthMines.Results.AverageTrace.Initial

/-!
# A degree-independent arc estimate for the first nonzero row

Precomposition makes a fourth-order factor sufficient for a uniform bound
on the entire circle, while keeping the eventual evaluation point close
enough to it. This avoids paying for the length of the row in the arc estimate.
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

/-- The order of contact with the unit circle at 1 is four.
Consequently shifting by any exponent up to the fourth power of the
reciprocal arc width has bounded cost. -/
def bend (z : ℂ) := z*(2+8*z-z^2)/9

lemma bend_sq (hz : ‖z‖ = 1) :
    1-‖bend z‖^2 = 2/81*‖1-z‖^4 := by
  have he : bend z = z^2*(2*conj z+8-z)/9 := by
    unfold bend
    have hu : z * conj z = 1 := by
      rw [Complex.mul_conj', hz]
      norm_num
    rw [show z^2*(2*conj z+8-z) = z*(2*(z*conj z)+8*z-z^2) by ring, hu, mul_one]
  have hu : z.re*z.re+z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
  rw [he,norm_div,norm_mul,norm_pow,hz,one_pow,one_mul,div_pow,
    show ‖(9:ℂ)‖ = 9 by norm_num,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    show ‖1-z‖^4 = (‖1-z‖^2)^2 by ring,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_one,Complex.normSq_eq_norm_sq,hz,one_pow,one_mul]
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.re_ofNat,Complex.im_ofNat]
  linarith

lemma bend_dist (hz : ‖z‖ = 1) : ‖1-bend z‖ ≤ 3*‖1-z‖ := by
  have he : 1-bend z = (9+7*z-z^2)*(1-z)/9 := by unfold bend; ring
  have ht := norm_sub_le (9+7*z) (z^2)
  have hu := norm_add_le (9:ℂ) (7*z)
  norm_num [norm_mul,norm_pow,hz] at ht hu
  rw [he,norm_div,norm_mul,show ‖(9:ℂ)‖ = 9 by norm_num]
  linarith [mul_le_mul_of_nonneg_right (show ‖9+7*z-z^2‖ ≤ 27 by linarith)
    (norm_nonneg (1-z))]

lemma bend_bounds (hz : ‖z‖ = 1) :
    ‖bend z‖ ≤ 1 ∧ ‖1-z‖^4 ≤ 81*(1-‖bend z‖) ∧ 1-‖bend z‖ ≤ ‖1-z‖^4 := by
  have he := bend_sq hz
  have ht := sq_nonneg (1-‖bend z‖)
  have hu : ‖bend z‖ ≤ 1 := by nlinarith [show 0 ≤ ‖1-z‖^4 by positivity]
  exact ⟨hu,by linarith,by nlinarith [norm_nonneg (bend z)]⟩

lemma bend_series {D : Row} (hD : ∀ i, ‖D i‖ ≤ 1) (n j : ℕ) (hz : ‖z‖ = 1) :
    ‖(1-z)^4*series n j D (bend z)‖ ≤ 81 := by
  have hh : ‖series n j D (bend z)‖ ≤ ∑ i ∈ range (n-j), ‖bend z‖^i := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (by positivity) (hD _)
  rw [norm_mul,norm_pow]
  refine (mul_le_mul (bend_bounds hz).2.1 hh (norm_nonneg _)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (bend_bounds hz).1))).trans ?_
  rw [mul_assoc,mul_neg_geom_sum]
  linarith [show 0 ≤ ‖bend z‖^(n-j) by positivity]

open Polynomial in
lemma bend_poly (D : Row) (n j : ℕ) :
    ∃ Q : Polynomial ℂ, ∀ z, Q.eval z = (1-z)^4*series n j D (bend z) := by
  obtain ⟨P,hP⟩ := series_polynomial n j D 1
  let W : Polynomial ℂ := X*(C 2+C 8*X-X^2)*C (1/9)
  refine ⟨(1-X)^4*P.comp W,fun z => ?_⟩
  have hw : W.eval z = bend z := by simp [W,bend]; ring
  simp [hw,hP,eval_comp]

end

end TruthMines.Results.GraphMean
