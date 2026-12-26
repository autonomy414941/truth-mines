module

public import TruthMines.Results.CuspidalDensity.InverseMean

/-! # Average the shifted errors before estimating the reciprocal -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Results.HybridDensity
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {ι : Type} {B : Family ι} {T p e X Y δ H σ A : ℝ} {M k : ℕ}
  {S : Finset (ι × ℂ)}

def shiftedMean (B : Family ι) (S : Finset (ι × ℂ)) (X Y : ℝ) (k : ℕ) : ℝ :=
  ∑ z ∈ S, B.order z * ‖B.detect X Y k z.1 z.2 + (cutoff k X 1 : ℂ)‖

def factor (Y T e δ σ : ℝ) (k : ℕ) : ℝ := 4 * Y ^ (δ - σ) * T ^ (e/2+δ) * decay δ k

def shiftCost (Y T e δ σ : ℝ) (k : ℕ) : ℝ := (intBound * factor Y T e δ σ k)^2

theorem shifted_mean (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e) (hA : e ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hk : M + 3 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hσ : 1 / 2 ≤ σ) (hs : Box S H σ) :
    shiftedMean B S X Y k ^ 2 ≤
      shiftCost Y T e δ σ k * invSize (massSum B S) X T p A δ M k := by
  let C := invSize (massSum B S) X T p A δ M k
  let G (z : ι × ℂ) (w : ℂ) := (B.order z : ℂ) * smoothRow B X Y k z w
  let x := fun z : ι × ℂ => δ - z.2.re
  have hc : 0 ≤ C := (sq_nonneg _).trans (inverse_mean h hT he hA hδ hδ' hk hX hσ hs 0)
  have hY := hX.trans hXY
  have hf : 0 ≤ factor Y T e δ σ k := by
    have := decay_pos hδ k
    unfold factor
    positivity
  have hh (z : ι × ℂ) (hz : z ∈ S) :
      Integrable (fun t : ℝ => G z (line (x z) t)) ∧
        ‖verticalIntegral (G z) (x z)‖ =
          B.order z * ‖B.detect X Y k z.1 z.2 + (cutoff k X 1 : ℂ)‖ := by
    by_cases h0 : B.f z.1 z.2 = 0
    · obtain ⟨h1,h2,h3⟩ := hs z hz
      obtain ⟨hint,hv⟩ := detect_shift h hT hδ hδ' hX hXY (by omega : M+2 ≤ k)
        (hσ.trans h2) h3 h1 h0
      refine ⟨hint.const_mul _, ?_⟩
      have hi : verticalIntegral (G z) (x z) =
          (B.order z : ℂ) * verticalIntegral (smoothRow B X Y k (z.1,z.2)) (δ - z.2.re) := by
        unfold G x verticalIntegral
        rw [integral_const_mul, mul_left_comm]
      rw [hi, hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (B.order_nonneg z)]
    simp [G, B.order_zero h0, verticalIntegral]
  have hb (t : ℝ) :
      ∑ z ∈ S, ‖G z (line (x z) t)‖ ≤ factor Y T e δ σ k * Real.sqrt C / (1 + |t|)^2 := by
    have hm : ∑ z ∈ S, B.order z * ‖invValue B X δ t z‖ ≤ Real.sqrt C :=
      Real.le_sqrt_of_sq_le (inverse_mean h hT he hA hδ hδ' hk hX hσ hs t)
    rw [mul_div_right_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
    rw [Finset.mul_sum]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨h1,h2,h3⟩ := hs z hz
    unfold G
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (B.order_nonneg z),
      mul_left_comm (factor Y T e δ σ k / _)]
    exact mul_le_mul_of_nonneg_left (smoothRow_bound h hT hδ hδ' X hY
      (by omega : M+2 ≤ k) hσ h2 h3 h1 t) (B.order_nonneg z)
  have hi := sum_norm_vertical_le (H := G) (x := x) (fun z hz => (hh z hz).1) hb
  have heq : shiftedMean B S X Y k = ∑ z ∈ S, ‖verticalIntegral (G z) (x z)‖ :=
    sum_congr rfl fun z hz => (hh z hz).2.symm
  rw [heq]
  apply (pow_le_pow_left₀ (sum_nonneg fun z _ => norm_nonneg _) hi 2).trans
  rw [← mul_assoc, mul_pow, Real.sq_sqrt hc]
  exact le_rfl

theorem separate_means (B : Family ι) (S : Finset (ι × ℂ)) (hX : 1 ≤ X)
    (hXk : 4 * (k:ℝ) ≤ X) (Y : ℝ) :
    (massSum B S)^2 / 4 ≤ detectMean B S X Y k ^ 2 + shiftedMean B S X Y k ^ 2 := by
  have h : massSum B S * (3/4) ≤ detectMean B S X Y k + shiftedMean B S X Y k := by
    unfold massSum detectMean shiftedMean
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (B.order_nonneg z)
    let a := B.detect X Y k z.1 z.2
    have hn := norm_sub_le (a + (cutoff k X 1 : ℂ)) a
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (cutoff_nonneg _ _ _)] at hn
    exact (cutoff_main hX hXk).trans (hn.trans_eq (add_comm _ _))
  have hm := massSum_nonneg B S
  have hh := pow_le_pow_left₀ (by positivity) h 2
  nlinarith [sq_nonneg (detectMean B S X Y k - shiftedMean B S X Y k)]

end TruthMines.Results.CuspidalDensity
