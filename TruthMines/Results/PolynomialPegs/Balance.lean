module

public import TruthMines.Results.PolynomialPegs.Bands

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open Set Finset
namespace Weights
variable (B : Weights ι) {δ T k μ : ℝ} {f : ℝ → ℝ} (τ : B.Tolerance δ)
  (P : Pattern f B.p B.q τ.ρ T k μ)

omit [DecidableEq ι] in
theorem maximal {z a : ℝ} (hz : 0 < z) (h : τ.ρ^2 * a ≤ z) :
    a/z - 1 ≤ τ.η := by
  apply sub_le_iff_le_add.mpr
  rw [div_le_iff₀ hz]
  apply le_of_mul_le_mul_left _ (pow_pos τ.low 2)
  linarith only [h, mul_lt_mul_of_pos_right τ.tight hz]

omit [DecidableEq ι] in
theorem minimal {z a : ℝ} (hz : 0 < z) (h : τ.ρ^2 * z ≤ a) :
    -(a/z - 1) ≤ τ.η := by
  rw [neg_sub,sub_le_comm, le_div_iff₀ hz]
  have h1 : τ.ρ ^2 < 1 := by nlinarith [τ.high, τ.low]
  have h2 := mul_lt_mul_of_pos_right h1 τ.pos
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [τ.tight]) hz.le) h

theorem balanced_close (hf : Slow f) (hu : 0 < μ) (hu' : μ < 1) (hk : 0 < k) {t : ℝ} (ht : t ∈ uIcc P.x P.y)
    (y : ι → ℝ) (hy : B.InBands τ P t y) (hz : B.value y = 0) :
    ∀ i, |y i / f t - 1| ≤ δ := by
  apply B.close_of_balance τ
  · unfold value at *
    simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul, hz, zero_mul]
  have hlo : 0 < f t := hf.pos _
  have hs (x y : ℝ) (hxy : x ≤ y) : μ*f y ≤ f x :=
    (mul_le_of_le_one_left (hf.pos y).le hu'.le).trans (hf.anti hxy)
  have hn := (P.safe t ht).2
  rcases hn with h|h
  · left
    intro i
    have hi := hy i
    rcases (B.full i).lt_or_gt with he|he
    · simp [offset,pick,he.not_gt] at hi
      have h1 := mul_le_mul_of_nonneg_left
        (hf.anti (show t-P.a-k ≤ t by linarith [P.outer])) (sq_nonneg τ.ρ)
      have h2 := B.minimal τ hlo ((h1.trans h).trans hi.1)
      rw [abs_of_neg he]
      nlinarith only [mul_le_mul_of_nonpos_left h2 he.le]
    · have h1 := (B.offset_bounds τ P hk i).1
      have h2 := mul_le_mul_of_nonneg_left
        (hi.2.trans (hf.anti (show t-P.a-k ≤ t+B.offset τ P i-k by linarith))) (sq_nonneg τ.ρ)
      rw [abs_of_pos he]
      exact mul_le_mul_of_nonneg_left (B.maximal τ hlo
        ((h2.trans h).trans (hs _ _ (by linarith)))) he.le
  · right
    intro i
    have hi := hy i
    rcases (B.full i).lt_or_gt with he|he
    · simp [offset,pick,he.not_gt] at hi
      have h1 := mul_le_mul_of_nonneg_left hi.2 (sq_nonneg τ.ρ)
      have h2 := B.maximal τ hlo
        ((h1.trans h).trans (hs _ _ (by linarith [P.inner])))
      rw [abs_of_neg he]
      nlinarith only [mul_le_mul_of_nonpos_left h2 he.le]
    · have h1 := (B.offset_bounds τ P hk i).2
      have h2 := mul_le_mul_of_nonneg_left
        (hf.anti (show t-k ≤ t by linarith)) (sq_nonneg τ.ρ)
      rw [abs_of_pos he, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (B.minimal τ hlo
        ((h2.trans h).trans ((mul_le_mul_of_nonneg_left (hf.anti (by linarith)) hu.le).trans hi.1))) he.le

end Weights

end TruthMines.PolynomialPegs
