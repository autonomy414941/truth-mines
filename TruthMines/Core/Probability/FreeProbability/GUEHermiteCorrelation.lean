/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GUEHermiteKernel
public import TruthMines.Core.Probability.PointProcess.ProjectionWeighted

/-! # Christoffel–Darboux and the Lebesgue factorial correlation measures -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix Polynomial MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal ENNReal ComplexOrder
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.ProjectionKernel
variable {N k : ℕ}

abbrev hermiteValue (n : ℕ) (x : ℝ) : ℂ := aeval (x:ℂ) (hermite n)

theorem hermiteValue_recurrence (n : ℕ) (x : ℝ) :
    hermiteValue (n+2) x=(x:ℂ)*hermiteValue (n+1) x-(n+1:ℂ)*hermiteValue n x := by
  simp_rw [← complexHermite_eval_aeval]
  rw [show n+2=n+1+1 by omega,complexHermite_succ,eval_sub,eval_mul,eval_X,
    complexHermite_derivative,eval_mul,eval_C]

theorem gueKernel_sum (N : ℕ) (x y : ℝ) :
    gueKernel N x y=∑ j : Fin N, hermiteValue j.val x*hermiteValue j.val y/(j.val.factorial:ℂ) := by
  unfold gueKernel featureKernel gueFeatures
  apply sum_congr rfl
  intro j _
  rw [normalizedHermite_star]
  simp only [normalizedHermite,normalizedHermitePolynomial,eval_mul,eval_C,complexHermite_eval_aeval]
  calc
    _ = ((Real.sqrt (j.val.factorial:ℝ):ℂ)⁻¹)^2*(hermiteValue j.val x*hermiteValue j.val y) := by ring
    _ = _ := by
      rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
      ring

theorem gueKernel_succ (n : ℕ) (x y : ℝ) :
    gueKernel (n+1) x y=gueKernel n x y+hermiteValue n x*hermiteValue n y/(n.factorial:ℂ) := by
  rw [gueKernel_sum,gueKernel_sum,Fin.sum_univ_castSucc]
  rfl

/-- Denominator-free Christoffel–Darboux formula, valid at coincident
points as a polynomial identity. Away from the diagonal it is the
standard quotient of two adjacent Hermite polynomials. -/
theorem gueKernel_christoffelDarboux (n : ℕ) (x y : ℝ) :
    ((x:ℂ)-(y:ℂ))*gueKernel (n+1) x y=
      (hermiteValue (n+1) x*hermiteValue n y-hermiteValue n x*hermiteValue (n+1) y)/(n.factorial:ℂ) := by
  induction n with
  | zero => simp [gueKernel_sum,hermiteValue,hermite_zero]
  | succ n ih =>
    rw [gueKernel_succ (n+1),mul_add,ih,hermiteValue_recurrence n x,hermiteValue_recurrence n y,
      Nat.factorial_succ,Nat.cast_mul]
    have hf : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn : (n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp
    ring

theorem gueKernel_christoffelDarboux_div (n : ℕ) {x y : ℝ} (h : x≠y) :
    gueKernel (n+1) x y=
      (hermiteValue (n+1) x*hermiteValue n y-hermiteValue n x*hermiteValue (n+1) y)/
        ((n.factorial:ℂ)*((x:ℂ)-(y:ℂ))) := by
  have hn : ((x:ℂ)-(y:ℂ))≠0 := sub_ne_zero.mpr (fun he=>h (Complex.ofReal_injective he))
  rw [← div_div]
  apply (eq_div_iff hn).2
  rw [mul_comm]
  exact gueKernel_christoffelDarboux n x y

/-- The standard Lebesgue Hermite kernel: the one-coordinate Gaussian
density is split into a square-root factor on each side. -/
def gueLebesgueKernel (N : ℕ) (x y : ℝ) : ℂ :=
  weightedKernel (gaussianPDFReal 0 1) (gueKernel N) x y

def gueLebesgueCorrelation (N : ℕ) (x : Fin k→ℝ) : ℂ :=
  correlationDeterminant (gueLebesgueKernel N) x

theorem gueLebesgueCorrelation_eq (x : Fin k→ℝ) :
    gueLebesgueCorrelation N x=
      ((∏ i,gaussianPDFReal 0 1 (x i):ℝ):ℂ)*gueCorrelation N x :=
  weightedCorrelation_eq _ (gaussianPDFReal_nonneg 0 1) _ x

theorem gueLebesgueCorrelation_re (x : Fin k→ℝ) :
    (gueLebesgueCorrelation N x).re=(∏ i,gaussianPDFReal 0 1 (x i))*(gueCorrelation N x).re :=
  weightedCorrelation_re _ (gaussianPDFReal_nonneg 0 1) _ x

theorem gueLebesgueCorrelation_re_nonneg (x : Fin k→ℝ) : 0≤(gueLebesgueCorrelation N x).re := by
  rw [gueLebesgueCorrelation_re]
  exact mul_nonneg (prod_nonneg fun i _=>gaussianPDFReal_nonneg 0 1 _) (Complex.nonneg_iff.mp (gueCorrelation_nonneg x)).1

theorem gueEigenvalueLaw_marginal_lebesgue (m k : ℕ) [NeZero (m+k)] :
    Measure.map (fun z : Fin (m+k)→ℝ=>z∘Fin.natAdd m) (gueEigenvalueLaw (m+k))=
      (volume : Measure (Fin k→ℝ)).withDensity (fun z=>
        ENNReal.ofReal ((m.factorial:ℝ)*(gueLebesgueCorrelation (m+k) z).re/(m+k).factorial)) := by
  rw [gueEigenvalueLaw_eq_projection]
  exact law_marginal_weighted standardNormal volume (gaussianPDFReal 0 1)
    (gaussianPDFReal_nonneg 0 1) (measurable_gaussianPDFReal 0 1)
    (gaussianReal_of_var_ne_zero 0 one_ne_zero) m k (gueFeatures (m+k))
    gueFeatures_measurable gueFeatures_pair_integrable gueFeatures_orthonormal

/-- The k-point factorial correlation measure of the actual size m+k
GUE, with the classical Hermite determinant as its Lebesgue density. -/
theorem gue_factorial_correlation_lebesgue (m k : ℕ) [NeZero (m+k)] :
    ((m+k).descFactorial k:ℝ≥0∞) • Measure.map
      (fun z : Fin (m+k)→ℝ=>z∘Fin.natAdd m) (gueEigenvalueLaw (m+k))=
      (volume : Measure (Fin k→ℝ)).withDensity
        (fun z=>ENNReal.ofReal (gueLebesgueCorrelation (m+k) z).re) := by
  rw [gueEigenvalueLaw_eq_projection]
  exact law_factorial_correlation_weighted standardNormal volume (gaussianPDFReal 0 1)
    (gaussianPDFReal_nonneg 0 1) (measurable_gaussianPDFReal 0 1)
    (gaussianReal_of_var_ne_zero 0 one_ne_zero) m k (gueFeatures (m+k))
    gueFeatures_measurable gueFeatures_pair_integrable gueFeatures_orthonormal

/-- Literal factorial moment measure: sum over all injective selections
of k labels from the actual native GUE's unordered eigenvalue law. -/
theorem gue_factorialMeasure_lebesgue (m k : ℕ) [NeZero (m+k)] :
    factorialMeasure (gueEigenvalueLaw (m+k)) k=
      (volume : Measure (Fin k→ℝ)).withDensity
        (fun z=>ENNReal.ofReal (gueLebesgueCorrelation (m+k) z).re) := by
  rw [gueEigenvalueLaw_eq_projection]
  exact law_factorialMeasure_weighted standardNormal volume (gaussianPDFReal 0 1)
    (gaussianPDFReal_nonneg 0 1) (measurable_gaussianPDFReal 0 1)
    (gaussianReal_of_var_ne_zero 0 one_ne_zero) m k (gueFeatures (m+k))
    gueFeatures_measurable gueFeatures_pair_integrable gueFeatures_orthonormal

theorem gue_factorialMeasure_zero (N k : ℕ) [NeZero N] (h : N<k) :
    factorialMeasure (gueEigenvalueLaw N) k=0 :=
  factorialMeasure_zero_of_rank_lt _ h

end TruthMines.Core.Probability.GaussianSpectral
