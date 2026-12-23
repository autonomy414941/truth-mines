import EqualRankBalancedConvergenceScratch
import TruthMines.Core.NumberTheory.Arith.Thesis.LocalUnitHaar

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open NumberField Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "qv" => (v.asIdeal.absNorm : ℝ)

private theorem residue_card_gt_one : 1 < qv := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

/-- The equal-rank parameter is the genuine local Haar module at exponent
`s`, with no adjacent-rank half shift and no use of the raw metric norm. -/
theorem equalRank_detModule_parameter (s : ℂ) (a : Fvˣ) :
    Complex.exp (-((Real.log qv) : ℂ) * s) ^ v.ord a =
      Complex.exp (((Real.log ((Place.fin v).moduleCharacter (a : Fv))) : ℂ) * s) := by
  rw [← Complex.exp_int_mul, finitePlace_moduleCharacter_eq_zpow, Real.log_zpow, Complex.ofReal_mul]
  congr 1
  push_cast
  ring

theorem equalRankGroupTest_detModule (n : ℕ) (A B : FinitePlaceGL (n + 1) v → ℂ)
    (s : ℂ) (g : FinitePlaceGL (n + 1) v) :
    equalRankGroupTest v n A B (Complex.exp (-((Real.log qv) : ℂ) * s)) g =
      A g * B g * sphericalRowTest v n (g (Fin.last n)) *
        Complex.exp (((Real.log ((Place.fin v).moduleCharacter (Gn.det g : Fv))) : ℂ) * s) := by
  rw [equalRankGroupTest, equalRank_detModule_parameter]

private theorem eulerArgument_abs (s : ℂ) :
    ‖Complex.exp (-((Real.log qv) : ℂ) * s)‖ = Real.exp (-(Real.log qv) * s.re) := by
  simp only [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]

theorem norm_crossEulerArgument_lt_one_iff (a b : ℂˣ) (s : ℂ) :
    ‖(a : ℂ) * (b : ℂ) * Complex.exp (-((Real.log qv) : ℂ) * s)‖ < 1 ↔
      Real.log (‖(a : ℂ)‖ * ‖(b : ℂ)‖) < Real.log qv * s.re := by
  have hpos : 0 < ‖(a : ℂ)‖ * ‖(b : ℂ)‖ :=
    mul_pos (norm_pos_iff.2 (Units.ne_zero _)) (norm_pos_iff.2 (Units.ne_zero _))
  rw [norm_mul, norm_mul, eulerArgument_abs v, ← Real.exp_log hpos, ← Real.exp_add,
    ← Real.exp_zero, Real.exp_lt_exp]
  simp only [Real.log_exp]
  constructor <;> intro h <;> linarith

/-- Exact abscissa of the Euler-factor disk for two spherical alphabets. -/
def equalRankEulerAbscissa {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (a : ι → ℂˣ) (b : κ → ℂˣ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty
      (fun p : ι × κ => Real.log (‖(a p.1 : ℂ)‖ * ‖(b p.2 : ℂ)‖))) / Real.log qv

theorem equalRankEulerAbscissa_iff_crossDisk
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (a : ι → ℂˣ) (b : κ → ℂˣ) (s : ℂ) :
    equalRankEulerAbscissa v a b < s.re ↔
      ∀ i j, ‖(a i : ℂ) * (b j : ℂ) * Complex.exp (-((Real.log qv) : ℂ) * s)‖ < 1 := by
  have hq : 0 < Real.log qv := Real.log_pos (residue_card_gt_one v)
  rw [equalRankEulerAbscissa, div_lt_iff₀ hq, mul_comm s.re,
    Finset.sup'_lt_iff Finset.univ_nonempty]
  constructor
  · intro h i j
    exact (norm_crossEulerArgument_lt_one_iff v (a i) (b j) s).2 (h (i, j) (Finset.mem_univ _))
  · intro h p _
    exact (norm_crossEulerArgument_lt_one_iff v (a p.1) (b p.2) s).1 (h p.1 p.2)

/-- The two equal-rank half-moduli multiply to the positive real mass
written by the normalized Weil formula. -/
theorem borelHalfModulus_sq_eq_normSq (n : ℕ) (b : finitePlaceBorel n v) :
    (borelHalfModulus v n b : ℂ) ^ 2 =
      (↑(‖(borelHalfModulus v n b : ℂ)‖ ^ 2) : ℂ) := by
  let d := positiveRootOrderSum (fun i => v.ord (upperBorelDiagonal n b i))
  have h : (borelHalfModulus v n b : ℂ) = (↑(Real.sqrt qv ^ d) : ℂ) := by
    rw [borelHalfModulus_eq_zpow, Units.val_zpow_eq_zpow_val, Complex.ofReal_zpow]
    rfl
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zpow_nonneg (Real.sqrt_nonneg _) _),
    Complex.ofReal_pow]

/-- The inverse quotient density cancels the two identical positive
half-moduli; there is no residual determinant half-shift. -/
theorem equalRank_inverseDensity_cancels_halfModuli (n : ℕ) (b : finitePlaceBorel n v) :
    ((ENNReal.ofReal (‖(borelHalfModulus v n b : ℂ)‖ ^ 2))⁻¹).toReal •
      ((borelHalfModulus v n b : ℂ) ^ 2) = 1 := by
  let x : ℝ := ‖(borelHalfModulus v n b : ℂ)‖ ^ 2
  have hx : x ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (Units.ne_zero _))
  rw [borelHalfModulus_sq_eq_normSq v n b, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  change (↑(x⁻¹) : ℂ) * (↑x : ℂ) = 1
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ hx, Complex.ofReal_one]

#print axioms equalRankGroupTest_detModule
#print axioms equalRankEulerAbscissa_iff_crossDisk
#print axioms equalRank_inverseDensity_cancels_halfModuli

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
