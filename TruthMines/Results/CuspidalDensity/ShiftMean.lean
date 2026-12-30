module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.CuspidalDensity.TargetMean

/-! # Average the shifted product on the line of symmetry -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (cutoff cutoff_nonneg)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line intBound sum_norm_vertical_le)

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {ι : Type} {B : Family ι} {T p e X Y δ H σ A R : ℝ} {M k : ℕ}
  {S : Finset (ι × ℂ)}

def shiftedMean (B : Family ι) (S : Finset (ι × ℂ)) (X Y : ℝ) (k : ℕ) : ℝ :=
  ∑ z ∈ S, B.order z * ‖B.detect X Y k z.1 z.2 + (cutoff k X 1 : ℂ)‖

def factor (Y T e δ σ : ℝ) (k : ℕ) : ℝ :=
  (Y ^ (1/2 - σ) * (decay δ k / δ)) * (6 * intBound / δ * T ^ (e/2*δ+δ))

def shiftCost (Y T e δ σ : ℝ) (k : ℕ) : ℝ := (intBound * factor Y T e δ σ k)^2

theorem shifted_mean (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e) (hA : e ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hk : M + 3 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hσ : 1 / 2 + δ ≤ σ) (hs : Box S H σ)
    (hR : 2 ≤ R) (hc : e/2 + 3*δ ≤ δ*R) (hf : B.Reflects T e δ R H M) :
    shiftedMean B S X Y k ^ 2 ≤
      shiftCost Y T e δ σ k * invSize (massSum B S) (X*rootLength T e δ) T p A δ M k := by
  let C := invSize (massSum B S) (X*rootLength T e δ) T p A δ M k
  let G (z : ι × ℂ) (w : ℂ) := (B.order z : ℂ) * smoothRow B X Y k z w
  let x := fun z : ι × ℂ => 1/2 - z.2.re
  have hN : X ≤ X * rootLength T e δ :=
    le_mul_of_one_le_right (by linarith) (rootLength_ge hT he hδ)
  have hC : 0 ≤ C := (sq_nonneg _).trans
    (critical_inverse h hT he hA hδ hδ' hk hX hN (by linarith) hs 0)
  have hY := hX.trans hXY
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
          (B.order z : ℂ) * verticalIntegral (smoothRow B X Y k (z.1,z.2)) (1/2 - z.2.re) := by
        unfold G x verticalIntegral
        rw [integral_const_mul, mul_left_comm]
      rw [hi, hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (B.order_nonneg z)]
    simp [G, B.order_zero h0, verticalIntegral]
  have hb (t : ℝ) :
      ∑ z ∈ S, ‖G z (line (x z) t)‖ ≤ factor Y T e δ σ k * Real.sqrt C / (1 + |t|)^2 := by
    have hm := target_mean h hT he hA hδ hδ' hk hX (by linarith) hs t hR hc hf
    have hdec := decay_pos hδ k
    let W := Y ^ (1/2 - σ) * (decay δ k / δ) / (1 + |t|)^(M+2)
    have hw : 0 ≤ W := by unfold W; positivity
    have h1 := mul_le_mul_of_nonneg_left hm hw
    refine le_trans ?_ (h1.trans (le_of_eq ?_))
    · rw [Finset.mul_sum]
      refine sum_le_sum fun z hz => ?_
      obtain ⟨_,h2,h3⟩ := hs z hz
      unfold G
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (B.order_nonneg z),
        mul_left_comm W]
      exact mul_le_mul_of_nonneg_left (smoothRow_bound B hδ hδ' X hY
        (by omega : M+2 ≤ k) hσ h2 h3 t) (B.order_nonneg z)
    · have hr : 0 < 1 + |t| := by positivity
      unfold W factor C
      rw [pow_add]
      field_simp
  have hi := sum_norm_vertical_le (H := G) (x := x) (fun z hz => (hh z hz).1) hb
  have heq : shiftedMean B S X Y k = ∑ z ∈ S, ‖verticalIntegral (G z) (x z)‖ :=
    sum_congr rfl fun z hz => (hh z hz).2.symm
  rw [heq]
  apply (pow_le_pow_left₀ (sum_nonneg fun z _ => norm_nonneg _) hi 2).trans
  rw [← mul_assoc, mul_pow, Real.sq_sqrt hC]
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
