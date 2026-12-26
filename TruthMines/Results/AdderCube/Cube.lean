module

public import TruthMines.Results.AdderCube.Evaluation
public import TruthMines.Results.AdderCube.Rows

/-!
# The transform of the triple sum and its mean-square lower bound
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder

namespace Sample

variable (s : Sample) {n : ℕ}

private theorem digit_product (x y z : Bool) (k : Fin 3) (d : Fin 4)
    (hd : d.val = x.toNat+y.toNat+z.toNat) :
    s.bit k x * s.bit k y * s.bit k z = s.phase k d := by
  cases x <;> cases y <;> cases z <;> fin_cases d <;> norm_num [phase, pow_succ] at * <;> ring

private theorem product (u : Inputs 3 n) (w : Draws n) :
    (∏ i, ∏ j, s.bit (w j) (u i j)) = ∏ j, s.phase (w j) (output u j) := by
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  rw [Fin.prod_univ_three]
  exact s.digit_product _ _ _ _ _ ((output_val u j).trans (Fin.sum_univ_three _))

private theorem sum_fibers (p : Word n → ℝ) (f : Sums n → ℂ) :
    ∑ d, (mass (h := 3) (fun _ ↦ p) d : ℂ)*f d =
      ∑ u : Inputs 3 n, (∏ i, (p (u i) : ℂ))*f (output u) := by
  simp only [mass, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_prod,
    Complex.ofReal_zero, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem cube (p : Word n → ℝ) (w : Draws n) :
    evaluate s.bit p w ^ 3 = evaluate s.phase (mass (h := 3) (fun _ ↦ p)) w := by
  have he : evaluate s.bit p w ^ 3 = ∏ _i : Fin 3, evaluate s.bit p w := by simp
  rw [he, evaluate, Fintype.prod_sum, evaluate, sum_fibers]
  apply sum_congr rfl
  intro u _
  rw [prod_mul_distrib, product]

private theorem mean_word (x : Word n) :
    ∑ w : Draws n, ((s.draws n).w w : ℂ) * ∏ j, s.bit (w j) (x j) = 1 := by
  simp only [draws, Complex.ofReal_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j k ↦ (s.prob k : ℂ)*s.bit k (x j))]
  simp [s.bit_mean]

private theorem mean_input (p : Word n → ℝ) (hp : ∑ x, p x = 1) :
    (s.draws n).mean (fun w ↦ (evaluate s.bit p w).re) = 1 := by
  have he : ∑ w, ((s.draws n).w w : ℂ) * evaluate s.bit p w = 1 := by
    simp only [evaluate, mul_sum]
    rw [sum_comm]
    have ht (x : Word n) :
        ∑ w, ((s.draws n).w w : ℂ) * ((p x:ℂ)*∏ j, s.bit (w j) (x j)) = (p x:ℂ) := by
      simp only [mul_left_comm _ (p x:ℂ), ← mul_sum, s.mean_word, mul_one]
    simp only [ht, ← Complex.ofReal_sum, hp, Complex.ofReal_one]
  simpa [Law.mean, Complex.re_sum, Complex.mul_re] using congrArg Complex.re he

private theorem support (z : ℂ) : 6*z.re-5 ≤ ‖z^3‖^2 := by
  have hn : 2*z.re-1 ≤ ‖z‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re-1), sq_nonneg z.im]
  rw [norm_pow]
  linarith only [hn, mul_nonneg (sq_nonneg (‖z‖^2-1))
    (by positivity : 0 ≤ ‖z‖^2+2)]

/-- A supporting line to the sixth power suffices since the mean of the input
transform is exactly the total input weight. -/
theorem lower (p : Word n → ℝ) (hp : ∑ x, p x = 1) :
    1 ≤ (s.draws n).mean
      (fun w ↦ ‖evaluate s.phase (mass (h := 3) (fun _ ↦ p)) w‖^2) := by
  have hh := (s.draws n).mono (f := fun w ↦ 6*(evaluate s.bit p w).re-5)
    (g := fun w ↦ ‖evaluate s.bit p w ^ 3‖^2) (fun w _ ↦ support _)
  rw [(s.draws n).sub, (s.draws n).mul, mean_input s p hp, (s.draws n).const] at hh
  norm_num only [s.cube, mul_one, show (6:ℝ)-5 = 1 by norm_num] at hh
  exact hh

end Sample

end TruthMines.Results.AdderCube
