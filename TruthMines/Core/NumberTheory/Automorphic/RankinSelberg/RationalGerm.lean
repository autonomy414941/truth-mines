/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.EqualRankLaurent
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.LaurentIdeal
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Uniqueness of rational continuation of local zeta integrals

Restriction to the sufficiently positive real axis determines a
rational function of the true parameter q^(-s) uniquely. The field of
rational functions embeds into the ring of eventual germs, since every
nonzero polynomial avoids its finitely many roots along that axis.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix NumberField Polynomial Filter
open TruthMines.Core.NumberTheory.Arith
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "q" => (v.asIdeal.absNorm : ℝ)
local notation "𝒢" => Filter.Germ (atTop : Filter ℝ) ℂ

theorem finitePlaceLaurentParameter_norm (s : ℂ) :
    ‖(finitePlaceLaurentParameter v s : ℂ)‖ = q ^ (-s.re) := by
  have hq : 0 < q := by
    exact_mod_cast Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  change ‖(v.asIdeal.absNorm : ℂ) ^ (-s)‖ = _
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re]

/-- Every positive convergence radius corresponds to an actual right
half-plane in the complex local exponent. -/
theorem exists_right_halfPlane_parameter_norm_lt (r : ℝ) (hr : 0 < r) :
    ∃ R : ℝ, ∀ s : ℂ, R < s.re → ‖(finitePlaceLaurentParameter v s : ℂ)‖ < r := by
  have hq : 1 < q := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  let R := -Real.log r / Real.log q
  refine ⟨R, fun s hs => ?_⟩
  rw [finitePlaceLaurentParameter_norm, Real.rpow_def_of_pos (zero_lt_one.trans hq),
    ← Real.exp_log hr, Real.exp_lt_exp]
  have h := (div_lt_iff₀ (Real.log_pos hq)).mp hs
  linarith [mul_comm s.re (Real.log q)]

private theorem eventually_parameter_ne_root (a : ℂ) :
    ∀ᶠ r : ℝ in atTop, (finitePlaceLaurentParameter v (r : ℂ) : ℂ) ≠ a := by
  by_cases ha : a = 0
  · exact Eventually.of_forall fun r => ha.symm ▸ Units.ne_zero _
  obtain ⟨R, hR⟩ := exists_right_halfPlane_parameter_norm_lt v ‖a‖ (norm_pos_iff.mpr ha)
  filter_upwards [eventually_gt_atTop R] with r hr
  intro he
  have h := hR (r : ℂ) (by simpa using hr)
  rw [he] at h
  exact (lt_irrefl _ h)

theorem eventually_polynomial_eval_parameter_ne_zero (P : Polynomial ℂ) (hP : P ≠ 0) :
    ∀ᶠ r : ℝ in atTop, P.eval (finitePlaceLaurentParameter v (r : ℂ) : ℂ) ≠ 0 := by
  classical
  have h := (eventually_all_finset P.roots.toFinset).2
    (fun a _ => eventually_parameter_ne_root v a)
  filter_upwards [h] with r hr
  intro he
  exact hr _ (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 he)) rfl

/-- A germ of a function that is eventually nonzero is a unit, with
the pointwise inverse as a representative. -/
private theorem germ_isUnit_of_eventually_ne_zero {f : ℝ → ℂ}
    (hf : ∀ᶠ r in atTop, f r ≠ 0) : IsUnit (f : 𝒢) := by
  let g : ℝ → ℂ := fun r => (f r)⁻¹
  refine ⟨⟨(f : 𝒢), (g : 𝒢), ?_, ?_⟩, rfl⟩
  · change ((f * g : ℝ → ℂ) : 𝒢) = ((1 : ℝ → ℂ) : 𝒢)
    exact Germ.coe_eq.2 (hf.mono fun r hr => mul_inv_cancel₀ hr)
  · change ((g * f : ℝ → ℂ) : 𝒢) = ((1 : ℝ → ℂ) : 𝒢)
    exact Germ.coe_eq.2 (hf.mono fun r hr => inv_mul_cancel₀ hr)

/-- Actual polynomial evaluation on the local parameter as an eventual
germ of functions of the real exponent. -/
noncomputable def finitePlacePolynomialGerm : Polynomial ℂ →+* 𝒢 where
  toFun P := ((fun r : ℝ => P.eval (finitePlaceLaurentParameter v (r : ℂ) : ℂ)) : 𝒢)
  map_one' := Germ.coe_eq.2 (Eventually.of_forall fun _ => Polynomial.eval_one)
  map_mul' _ _ := Germ.coe_eq.2 (Eventually.of_forall fun _ => Polynomial.eval_mul)
  map_zero' := Germ.coe_eq.2 (Eventually.of_forall fun _ => Polynomial.eval_zero)
  map_add' _ _ := Germ.coe_eq.2 (Eventually.of_forall fun _ => Polynomial.eval_add)

/-- Every nonzero polynomial gives an invertible eventual parameter germ. -/
theorem finitePlacePolynomialGerm_isUnit (P : Polynomial ℂ) (hP : P ≠ 0) :
    IsUnit (finitePlacePolynomialGerm v P) :=
  germ_isUnit_of_eventually_ne_zero (eventually_polynomial_eval_parameter_ne_zero v P hP)

/-- Rational continuation in the true local variable embeds into
eventual germs on the positive real exponent axis. -/
noncomputable def finitePlaceRationalGerm : RatFunc ℂ →+* 𝒢 :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial ℂ))
    (g := finitePlacePolynomialGerm v) (fun P =>
      finitePlacePolynomialGerm_isUnit v P.val (nonZeroDivisors.ne_zero P.property))

theorem finitePlaceRationalGerm_injective : Function.Injective (finitePlaceRationalGerm v) :=
  (finitePlaceRationalGerm v).injective

@[simp] theorem finitePlaceRationalGerm_polynomial (P : Polynomial ℂ) :
    finitePlaceRationalGerm v (P : RatFunc ℂ) = finitePlacePolynomialGerm v P := by
  rw [RatFunc.coePolynomial_eq_algebraMap, finitePlaceRationalGerm, IsLocalization.lift_eq]

/-- The Laurent evaluation in the rational field has exactly the
eventual values given by the existing local Laurent evaluation. -/
theorem finitePlaceRationalGerm_laurent (a : LaurentPolynomial ℂ) :
    finitePlaceRationalGerm v (laurentToRatFunc a) =
      ((fun r : ℝ => finitePlaceLaurentEvaluate v a (r : ℂ)) : 𝒢) := by
  obtain ⟨n, P, hP⟩ := LaurentPolynomial.exists_T_pow a
  let f : ℝ → ℂ := fun r => (finitePlaceLaurentParameter v (r : ℂ) : ℂ) ^ n
  have hu : IsUnit (f : 𝒢) := germ_isUnit_of_eventually_ne_zero <|
    Eventually.of_forall fun r => pow_ne_zero _ (Units.ne_zero _)
  have hT : finitePlaceRationalGerm v (laurentToRatFunc (LaurentPolynomial.T n)) =
      (f : 𝒢) := by
    rw [← Polynomial.toLaurent_X_pow, laurentToRatFunc_toLaurent,
      finitePlaceRationalGerm_polynomial]
    exact Germ.coe_eq.2 (Eventually.of_forall fun _ => Polynomial.eval_X_pow n)
  have hmul := congrArg (fun b => finitePlaceRationalGerm v (laurentToRatFunc b)) hP
  rw [laurentToRatFunc_toLaurent, finitePlaceRationalGerm_polynomial, map_mul, map_mul, hT] at hmul
  apply hu.mul_right_cancel
  rw [← hmul]
  exact Germ.coe_eq.2 (Eventually.of_forall fun r => by
    have h := congrArg (fun b => finitePlaceLaurentEvaluate v b (r : ℂ)) hP
    simp only [finitePlaceLaurentEvaluate, LaurentPolynomial.eval₂_toLaurent,
      map_mul, LaurentPolynomial.eval₂_T_n] at h
    exact h)

theorem finitePlaceRationalGerm_fraction (a : LaurentPolynomial ℂ) (D : Polynomial ℂ) (hD : D ≠ 0) :
    finitePlaceRationalGerm v (laurentToRatFunc a / (D : RatFunc ℂ)) =
      ((fun r : ℝ => finitePlaceLaurentEvaluate v a (r : ℂ) /
        D.eval (finitePlaceLaurentParameter v (r : ℂ) : ℂ)) : 𝒢) := by
  have hu := finitePlacePolynomialGerm_isUnit v D hD
  have hD0 : (D : RatFunc ℂ) ≠ 0 := RatFunc.algebraMap_ne_zero hD
  apply hu.mul_right_cancel
  rw [← finitePlaceRationalGerm_polynomial, ← map_mul, div_mul_cancel₀ _
      hD0, finitePlaceRationalGerm_laurent,
      finitePlaceRationalGerm_polynomial]
  exact Germ.coe_eq.2 ((eventually_polynomial_eval_parameter_ne_zero v D hD).mono
    fun r hr => (div_mul_cancel₀ _ hr).symm)

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
