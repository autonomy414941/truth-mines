import EqualRankDegreeTransportScratch
import TruthMines.Core.NumberTheory.Automorphic.BaseChange
import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Specification

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open NumberField Arith Polynomial
open scoped BigOperators

private theorem prod_map_cartesian {A B R : Type*} [CommMonoid R]
    (S : Multiset A) (T : Multiset B) (f : A × B → R) :
    ((S ×ˢ T).map f).prod =
      (S.map fun a => (T.map fun b => f (a, b)).prod).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [ih, Multiset.map_map]

/-- No Hermitian conjugation is applied to the second Satake alphabet:
the actual project tensor parameter is the standard Euler polynomial. -/
theorem equalRank_tensorEulerPolynomial {n : ℕ} (a b : Fin n → ℂˣ) :
    ((SatakeParameter.ofInducingValues a).tensor
      (SatakeParameter.ofInducingValues b)).eulerPolynomial =
      ∏ i, ∏ j, (1 - C ((a i : ℂ) * (b j : ℂ)) * X) := by
  unfold SatakeParameter.eulerPolynomial SatakeParameter.tensor SatakeParameter.eigenvalues
  dsimp only
  rw [Multiset.map_map, prod_map_cartesian]
  simp [Function.comp_apply, SatakeParameter.ofInducingValues, List.map_ofFn, List.prod_ofFn]

variable {K : Type*} [Field K] [NumberField K]

theorem equalRank_tensorEulerFactor (v : FinPlace K) {n : ℕ}
    (a b : Fin n → ℂˣ) (s : ℂ) :
    (((SatakeParameter.ofInducingValues a).tensor
      (SatakeParameter.ofInducingValues b)).eulerDen v s)⁻¹ =
      ∏ i, ∏ j, (1 - (a i : ℂ) * (b j : ℂ) *
        Complex.exp (-((Real.log (v.asIdeal.absNorm : ℝ)) : ℂ) * s))⁻¹ := by
  have hp : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    have h : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    linarith
  have ht :
      (v.asIdeal.absNorm : ℂ) ^ (-s) =
        Complex.exp (-((Real.log (v.asIdeal.absNorm : ℝ)) : ℂ) * s) := by
    rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
      ← Complex.ofReal_log hp.le, mul_neg, neg_mul]
  simp [SatakeParameter.eulerDen, equalRank_tensorEulerPolynomial, ht, eval_prod, Finset.prod_inv_distrib]

#print axioms equalRank_tensorEulerPolynomial
#print axioms equalRank_tensorEulerFactor

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
