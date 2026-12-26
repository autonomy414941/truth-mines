module

public import TruthMines.Results.TwistPatterns.Local.Roots
public import TruthMines.Results.TwistPatterns.Local.Polynomial
public import TruthMines.Results.TwistPatterns.Arch.Construction

/-! # The first three coefficients and a uniform higher-power estimate -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.LocalTheory

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open Polynomial Arch
open scoped PowerSeries

def poly (m : ℕ) (t : ℝ) : ℂ[X] := twistPoly m 1 t

variable {m : ℕ} (hm : 5 ≤ m)

include hm in
lemma poly_eval (t : ℝ) (z : ℂ) : (poly m t).eval z = block m t z := by
  rw [poly, twistPoly_eq (by omega)]
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, pow_one, conj_ofReal, one_mul]
  unfold block
  ring

include hm in
lemma poly_unit {t : ℝ} (ht : |t| < 1) : UnitPoly (poly m t) := by
  refine ⟨twistPoly_coeff_zero (by omega) _ _, ?_⟩
  intro z hz
  rw [IsRoot, poly_eval hm] at hz
  exact norm_root (by omega) ht hz

include hm in
lemma poly_deg (t : ℝ) : (poly m t).natDegree = m :=
  natDegree_twistPoly (by omega) one_ne_zero _

lemma poly_real (m : ℕ) (t : ℝ) (k : ℕ) :
    conj (recipPowerSum (poly m t) k) = recipPowerSum (poly m t) k := by
  apply recipPowerSum_conj
  rw [← (IsAlgClosed.splits _).roots_map_of_injective (RingHom.injective _), poly,
    twistPoly_conj, map_one, conj_ofReal]

include hm in
lemma poly_change (t v : ℝ) (j : ℕ) :
    ‖(poly m v).coeff j - (poly m t).coeff j‖ ≤ |t - v| := by
  have h : 3 ≤ m := by omega
  simp only [poly, twistPoly_coeff h, one_mul, conj_ofReal]
  have hval : ‖(t : ℂ) - v‖ = |t - v| := by
    rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  by_cases h₁ : j = 1
  · simp only [h₁, show (1 : ℕ) ≠ m - 1 by omega, ite_true, ite_false]
    refine le_of_eq (Eq.trans ?_ hval); congr 1; ring
  · by_cases h₂ : j = m - 1
    · simp only [ite_eq_right h₁, ite_eq_left h₂]
      refine le_of_eq (Eq.trans ?_ hval); congr 1; ring
    · simp only [ite_eq_right h₁, ite_eq_right h₂, sub_self, norm_zero, abs_nonneg]

include hm in
lemma poly_low (t : ℝ) {k : ℕ} (hk : 1 ≤ k) (hk3 : k ≤ 3) :
    recipPowerSum (poly m t) k = (t : ℂ) ^ k := by
  let f := linearFactors [t]
  have h0 : (poly m t).coeff 0 = 1 := twistPoly_coeff_zero (by omega) _ _
  have hc : PowerSeries.constantCoeff (poly m t : ℂ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, h0]
  have hf : PowerSeries.constantCoeff (f : ℂ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, linearFactors_coeff_zero]
  have he : (poly m t : ℂ⟦X⟧) = (f : ℂ⟦X⟧) +
      PowerSeries.X ^ (m - 2 + 1) * ((X - C (t : ℂ) : ℂ[X]) : ℂ⟦X⟧) := by
    have h : f = 1 - C (t : ℂ) * X := by simp [f, linearFactors]
    rw [h, poly, twistPoly, conj_ofReal, C_1, one_mul, Polynomial.coe_add,
      Polynomial.coe_mul _ (X - _), Polynomial.coe_pow, Polynomial.coe_X,
      show m - 2 + 1 = m - 1 by omega]
  rw [recipPowerSum_eq_coeff h0 hk, logderiv_low hc hf he (by omega)]
  unfold f
  rw [coeff_logderiv_linearFactors _ hk, neg_neg]
  simp

def threshold (m : ℕ) := max ((2 : ℝ) ^ m + 1) (2 * (m : ℝ) + 3)

def traces {B : ℝ} (hB : threshold m ≤ B) : Local (parameters B) where
  s _ k t := (recipPowerSum (poly m t) k).re
  s_low _ k t hk hk3 _ := by rw [poly_low hm t hk hk3, ← ofReal_pow, ofReal_re]
  s_bound _ k t _ ht := by
    have ht' : |t| < 1 := ht.trans_lt (by change (1 : ℝ) / 1000 < 1; norm_num)
    have h := norm_recipPowerSum_le (poly_unit hm ht') k
    rw [poly_deg hm] at h
    refine (Complex.abs_re_le_norm _).trans (h.trans (le_trans ?_ (le_max_right 1 B)))
    unfold threshold at hB
    linarith [le_max_right ((2 : ℝ) ^ m + 1) (2 * (m : ℝ) + 3), Nat.cast_nonneg (α := ℝ) m]
  s_lip _ k t v hk ht hv := by
    have ht' : |t| < 1 := ht.trans_lt (by change (1 : ℝ) / 1000 < 1; norm_num)
    have hv' : |v| < 1 := hv.trans_lt (by change (1 : ℝ) / 1000 < 1; norm_num)
    rw [← sub_re]
    refine (abs_re_le_norm _).trans ((powerSum_lip (poly_unit hm ht') (poly_unit hm hv')
      (poly_deg hm t) (poly_deg hm v) (by omega) (by omega : 1 ≤ k) (abs_nonneg _)
      (poly_change hm t v)).trans ?_)
    have hc : threshold m ≤ (parameters B).CL := hB.trans (le_max_right _ _)
    have h1 : (2 : ℝ) ^ m + 1 ≤ (parameters B).CL := (le_max_left _ _).trans hc
    refine mul_le_mul_of_nonneg_right (mul_le_mul h1 ?_ (by positivity)
      (zero_le_one.trans (parameters B).CL_ge)) (abs_nonneg _)
    refine (pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ)) (by linarith : (k : ℝ) ≤ k + 1) _).trans ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) ?_
    push_cast
    exact (le_max_right _ _).trans hc

end TruthMines.Results.TwistPatterns.LocalTheory
