/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.TraceMoments
public import TruthMines.Core.Probability.ComplexGaussian
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Mixed polynomial tests for unitary trace fluctuations

The actual finite-dimensional product normal has the same mixed polynomial
expectations as Haar trace powers once the matrix rank is sufficiently large.
This is the moment step in the Diaconis–Shahshahani joint limit theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Matrix Finset MeasureTheory Filter
open TruthMines.Core.Probability.ComplexGaussian
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

variable {k N : ℕ}

/-- Variance of the Gaussian limit of the (j+1)-st trace power. -/
def gaussianVariance (j : Fin k) : ℝ := (j.val+1:ℕ)

theorem gaussianVariance_pos (j : Fin k) : 0 < gaussianVariance j := by
  unfold gaussianVariance; positivity

instance (j : Fin k) : IsProbabilityMeasure (cGaussian (gaussianVariance j)) :=
  cGaussian_probability (gaussianVariance_pos j)

/-- Independent centered complex normals of variances 1,…,k. -/
def gaussianProduct (k : ℕ) : Measure (Fin k → ℂ) :=
  Measure.pi fun j : Fin k => cGaussian (gaussianVariance j)

instance : IsProbabilityMeasure (gaussianProduct k) := by
  unfold gaussianProduct; infer_instance

def traceVector (U : UN N) : Fin k → ℂ := fun j => tracePower U j

theorem continuous_traceVector : Continuous (traceVector (N:=N) (k:=k)) := by
  apply continuous_pi
  intro j
  unfold traceVector tracePower Matrix.trace
  fun_prop

def mixedMonomial (a b : Fin k → ℕ) (z : Fin k → ℂ) : ℂ :=
  (∏ j, z j ^ a j) * star (∏ j, z j ^ b j)

private theorem mixedMonomial_prod (a b : Fin k → ℕ) (z : Fin k → ℂ) :
    mixedMonomial a b z = ∏ j, z j ^ a j * star (z j ^ b j) := by
  unfold mixedMonomial
  rw [star_prod,Finset.prod_mul_distrib]

theorem gaussianProduct_monomial_integrable (a b : Fin k → ℕ) :
    Integrable (mixedMonomial a b) (gaussianProduct k) := by
  rw [show mixedMonomial a b = (fun z => ∏ j, z j ^ a j * star (z j ^ b j)) from funext (mixedMonomial_prod a b)]
  simp only [star_pow]
  exact Integrable.fintype_prod (fun j => gaussianMixed_integrable (gaussianVariance_pos j) (a j) (b j))

theorem gaussianProduct_monomial (a b : Fin k → ℕ) :
    (∫ z, mixedMonomial a b z ∂gaussianProduct k) =
      if a=b then ∏ j, ((j.val+1:ℕ):ℂ)^a j * ((a j).factorial:ℂ) else 0 := by
  classical
  simp_rw [mixedMonomial_prod]
  unfold gaussianProduct
  rw [integral_fintype_prod_eq_prod (fun (j : Fin k) (z : ℂ) => z ^ a j * star (z ^ b j))]
  simp_rw [star_pow,gaussianMixed (gaussianVariance_pos _)]
  by_cases hab : a=b
  · subst b
    simp only [ite_true,gaussianVariance,Complex.ofReal_natCast,mul_comm]
  · rw [ite_eq_right hab]
    have h : ∃ j, a j≠b j := by
      by_contra! he; exact hab (funext he)
    obtain ⟨j,hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- Evaluate a polynomial in k complex variables and their conjugates. -/
def evalMixed (p : MvPolynomial (Fin k ⊕ Fin k) ℂ) (z : Fin k → ℂ) : ℂ :=
  MvPolynomial.eval (Sum.elim z (fun j => star (z j))) p

theorem evalMixed_add (p q : MvPolynomial (Fin k ⊕ Fin k) ℂ) (z : Fin k → ℂ) :
    evalMixed (p+q) z = evalMixed p z + evalMixed q z :=
  map_add _ _ _

theorem continuous_evalMixed (p : MvPolynomial (Fin k ⊕ Fin k) ℂ) :
    Continuous (evalMixed p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    unfold evalMixed
    simp_rw [MvPolynomial.eval_monomial,Finsupp.prod]
    apply continuous_const.mul
    apply continuous_finsetProd
    intro i hi
    cases i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  | add p q hp hq =>
    rw [show evalMixed (p+q) = evalMixed p + evalMixed q from funext (evalMixed_add p q)]
    exact hp.add hq

private theorem evalMixed_monomial (u : (Fin k ⊕ Fin k) →₀ ℕ) (c : ℂ) (z : Fin k → ℂ) :
    evalMixed (MvPolynomial.monomial u c) z =
      c * mixedMonomial (fun j => u (.inl j)) (fun j => u (.inr j)) z := by
  classical
  unfold evalMixed mixedMonomial
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type,star_prod]
  simp [star_pow]

theorem gaussianProduct_polynomial_integrable (p : MvPolynomial (Fin k ⊕ Fin k) ℂ) :
    Integrable (evalMixed p) (gaussianProduct k) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [show evalMixed (MvPolynomial.monomial u c) = (fun z => c * mixedMonomial (fun j => u (.inl j)) (fun j => u (.inr j)) z) from funext (evalMixed_monomial u c)]
    exact (gaussianProduct_monomial_integrable _ _).const_mul c
  | add p q hp hq =>
    rw [show evalMixed (p+q) = evalMixed p + evalMixed q from funext (evalMixed_add p q)]
    exact hp.add hq

theorem trace_polynomial_integrable [NeZero N] (p : MvPolynomial (Fin k ⊕ Fin k) ℂ) :
    Integrable (fun U : UN N => evalMixed p (traceVector U)) (unHaar N) :=
  ((continuous_evalMixed p).comp continuous_traceVector).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Every fixed mixed polynomial has eventually exactly the Gaussian expectation. -/
theorem eventual_trace_polynomial (p : MvPolynomial (Fin k ⊕ Fin k) ℂ) :
    ∀ᶠ n : ℕ in atTop,
      (∫ U : UN (n+1), evalMixed p (traceVector U) ∂unHaar (n+1)) =
        ∫ z, evalMixed p z ∂gaussianProduct k := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    let a : Fin k → ℕ := fun j => u (.inl j)
    let b : Fin k → ℕ := fun j => u (.inr j)
    filter_upwards [eventually_ge_atTop (max (∑ j,(j.val+1)*a j) (∑ j,(j.val+1)*b j))] with n hn
    have ha : (∑ j,(j.val+1)*a j) ≤ n+1 := (le_max_left _ _).trans (hn.trans (by omega))
    have hb : (∑ j,(j.val+1)*b j) ≤ n+1 := (le_max_right _ _).trans (hn.trans (by omega))
    simp_rw [evalMixed_monomial,integral_const_mul]
    congr 1
    rw [gaussianProduct_monomial]
    exact tracePower_mixed_moment a b ha hb
  | add p q hp hq =>
    filter_upwards [hp,hq] with n hp' hq'
    simp only [evalMixed_add]
    rw [integral_add (trace_polynomial_integrable p) (trace_polynomial_integrable q),
      integral_add (gaussianProduct_polynomial_integrable p) (gaussianProduct_polynomial_integrable q),
      hp',hq']

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
