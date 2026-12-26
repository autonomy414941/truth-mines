module

public import TruthMines.Results.CMLehmer.Proportion
public import TruthMines.Results.RelativeLehmer.Infinity

/-!
# A radial pair gives extra archimedean energy

For z off the unit circle its reflected partner is distinct, and the
normalized distance is 1 − exp(−2 |log |z||). Use the tangent line
to the logarithm at exp(−L).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CMLehmer

open RelativeLehmer Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Emb Real
open scoped Classical
open scoped ComplexConjugate

variable {x y : A}

private lemma radial {a : ℝ} (ha : 0 < a) :
    |a^2-1| / a / (max 1 a * max 1 a⁻¹) ≤
      2 * (log (max 1 a) + log (max 1 a⁻¹)) := by
  rcases le_total a 1 with h|h
  · rw [max_eq_left h,max_eq_right ((one_le_inv₀ ha).mpr h),one_mul,div_inv_eq_mul,
      div_mul_cancel₀ _ ha.ne',log_one,log_inv,
      abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ ha.le h))]
    have H := log_le_sub_one_of_pos (show 0 < a^2 by positivity)
    rw [log_pow] at H
    push_cast at H
    linarith
  · rw [max_eq_right h,max_eq_left (inv_le_one_of_one_le₀ h),mul_one,
      abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ h)),log_one,
      show (a^2-1)/a/a=1-(a^2)⁻¹ by field_simp]
    have H := log_le_sub_one_of_pos (show 0 < (a^2)⁻¹ by positivity)
    rw [log_inv,log_pow] at H
    push_cast at H
    linarith

private lemma radial_dist {a : ℂ} (ha : a ≠ 0) :
    ‖a-(conj a)⁻¹‖ = |‖a‖^2-1| / ‖a‖ := by
  have hn := (map_ne_zero (starRingEnd ℂ)).mpr ha
  have he : a-(conj a)⁻¹ = (a * conj a - 1) / conj a := by
    rw [sub_div,mul_div_cancel_right₀ _ hn,one_div]
  rw [he,norm_div,Complex.norm_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

lemma reflect_ne (σ : A →+* ℂ) (hx : x ≠ 0) (h : ‖σ x‖ ≠ 1) (he : σ y = (conj (σ x))⁻¹) : x ≠ y := by
  rintro rfl
  have H := congrArg norm he
  rw [norm_inv,Complex.norm_conj] at H
  have hn := norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)
  have H' : ‖σ x‖^2 = 1 := by rw [sq]; exact (congrArg (‖σ x‖ * ·) H).trans (mul_inv_cancel₀ hn.ne')
  exact h (by nlinarith)

lemma reflect_gain (σ : A →+* ℂ) (hx : x ≠ 0) (hne : x ≠ y)
    (he : σ y = (conj (σ x))⁻¹) (L : ℝ) :
    L ≤ pair x y ⟨none,σ⟩ + 2*exp L *
      (localHeight x ⟨none,σ⟩ + localHeight x⁻¹ ⟨none,σ⟩) := by
  let d := ‖σ x - σ y‖ / (max 1 ‖σ x‖ * max 1 ‖σ y‖)
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (σ.injective.ne hne))
  have hd : 0 < d := div_pos hn (by positivity)
  have H := log_le_sub_one_of_pos (mul_pos (exp_pos L) hd)
  rw [log_mul (by positivity) hd.ne',log_exp] at H
  have hσ := (map_ne_zero σ).mpr hx
  have hb : d ≤ 2 * (log (max 1 ‖σ x‖) + log (max 1 ‖σ x‖⁻¹)) := by
    unfold d
    rw [he,radial_dist hσ,norm_inv,Complex.norm_conj]
    exact radial (norm_pos_iff.mpr hσ)
  have hi := mul_le_mul_of_nonneg_left hb (exp_pos L).le
  rw [pair,local_eq,local_eq,local_eq]
  change L ≤ log (max 1 ‖σ x‖) + log (max 1 ‖σ y‖) - log ‖σ (x-y)‖ +
    2*exp L*(log (max 1 ‖σ x‖)+log (max 1 ‖σ x⁻¹‖))
  rw [map_sub,map_inv₀,norm_inv]
  unfold d at H
  rw [log_div hn.ne' (by positivity),log_mul (by positivity) (by positivity)] at H
  unfold d at hi
  linarith

end TruthMines.Results.CMLehmer
