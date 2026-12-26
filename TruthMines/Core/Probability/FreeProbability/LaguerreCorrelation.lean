/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.LaguerreKernel
public import TruthMines.Core.Probability.PointProcess.ProjectionWeighted
public import TruthMines.Core.Probability.PointProcess.ProjectionGap

/-! # Laguerre Christoffel–Darboux, factorial measures, and gap probabilities -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix Polynomial MeasureTheory ProbabilityTheory Complex
open scoped BigOperators ENNReal ComplexOrder
namespace TruthMines.Core.Probability.GaussianSpectral

open TruthMines.Core.Probability.ProjectionKernel
variable {N k : ℕ}
local instance (α : ℕ) : IsProbabilityMeasure (gammaBase α) := gammaBase_probability α

abbrev laguerreValue (α n : ℕ) (x : ℝ) : ℂ := (laguerrePoly ℂ α n).eval (x:ℂ)

theorem laguerreValue_recurrence (α n : ℕ) (x : ℝ) :
    laguerreValue α (n+2) x=((x:ℂ)-(2*(n:ℂ)+(α:ℂ)+3))*laguerreValue α (n+1) x-
      ((n:ℂ)+1)*((n:ℂ)+(α:ℂ)+1)*laguerreValue α n x := by
  have h := congrArg (Polynomial.eval (x:ℂ)) (laguerrePoly_recur (R:=ℂ) α n)
  simp only [eval_mul,eval_X,eval_add,eval_C] at h
  change (x:ℂ)*laguerreValue α (n+1) x=laguerreValue α (n+2) x+_+_ at h
  linear_combination -h

theorem laguerreNorm_recur (α n : ℕ) :
    laguerreNorm α (n+1)=((n:ℂ)+1)*((n:ℂ)+(α:ℂ)+1)*laguerreNorm α n := by
  unfold laguerreNorm
  rw [show α+(n+1)=α+n+1 by omega,Nat.factorial_succ n,Nat.factorial_succ (α+n),
    Nat.cast_mul,Nat.cast_mul,Nat.cast_succ,Nat.cast_succ,Nat.cast_add]
  ring

theorem laguerreNorm_ne_zero (α n : ℕ) : laguerreNorm α n≠0 := by
  rw [← laguerreNorm_ofReal]; exact_mod_cast (laguerreNormReal_pos α n).ne'

theorem laguerreKernel_sum (α N : ℕ) (x y : ℝ) :
    laguerreKernel α N x y=∑ j : Fin N,laguerreValue α j.val x*laguerreValue α j.val y/laguerreNorm α j.val := by
  unfold laguerreKernel featureKernel laguerreFeatures
  apply sum_congr rfl
  intro j _
  rw [normalizedLaguerre_star]
  simp only [normalizedLaguerre,normalizedLaguerrePolynomial,eval_mul,eval_C]
  calc
    _ = ((Real.sqrt (laguerreNormReal α j.val):ℂ)⁻¹)^2*(laguerreValue α j.val x*laguerreValue α j.val y) := by ring
    _ = _ := by
      rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (laguerreNormReal_pos _ _).le,laguerreNorm_ofReal]
      ring

theorem laguerreKernel_succ (α n : ℕ) (x y : ℝ) :
    laguerreKernel α (n+1) x y=laguerreKernel α n x y+laguerreValue α n x*laguerreValue α n y/laguerreNorm α n := by
  rw [laguerreKernel_sum,laguerreKernel_sum,Fin.sum_univ_castSucc]
  rfl

/-- Christoffel–Darboux without a division by x−y, including the diagonal. -/
theorem laguerreKernel_CD (α n : ℕ) (x y : ℝ) :
    ((x:ℂ)-(y:ℂ))*laguerreKernel α (n+1) x y=
      (laguerreValue α (n+1) x*laguerreValue α n y-laguerreValue α n x*laguerreValue α (n+1) y)/laguerreNorm α n := by
  induction n with
  | zero =>
    simp [laguerreKernel_sum,laguerreValue,laguerrePoly,laguerreNorm,show (α.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero α]
  | succ n ih =>
    rw [laguerreKernel_succ α (n+1),mul_add,ih,laguerreValue_recurrence α n x,laguerreValue_recurrence α n y,
      laguerreNorm_recur]
    have h1 : ((n:ℂ)+1)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2 : ((n:ℂ)+(α:ℂ)+1)≠0 := by exact_mod_cast Nat.succ_ne_zero (n+α)
    field_simp [h1,h2,laguerreNorm_ne_zero]
    ring
def laguerreLebesgueKernel (α N : ℕ) (x y : ℝ) : ℂ :=
  weightedKernel (gammaPDFReal ((α:ℝ)+1) 1) (laguerreKernel α N) x y

def laguerreLebesgueCorrelation (α N : ℕ) (x : Fin k→ℝ) : ℂ :=
  correlationDeterminant (laguerreLebesgueKernel α N) x

/-- The genuine factorial correlation measures of the accepted complex
Wishart eigenvalue law, with their classical Laguerre determinant. -/
theorem laguerre_factorialMeasure_lebesgue (α m k : ℕ) [NeZero (m+k)] :
    factorialMeasure (laguerreEigenvalueLaw α (m+k)) k=
      (volume : Measure (Fin k→ℝ)).withDensity (fun z=>ENNReal.ofReal (laguerreLebesgueCorrelation α (m+k) z).re) := by
  rw [laguerreEigenvalueLaw_eq_projection]
  exact law_factorialMeasure_weighted (gammaBase α) volume (gammaPDFReal ((α:ℝ)+1) 1)
    (gammaPDFReal_nonneg (by positivity) zero_lt_one) (measurable_gammaPDFReal _ _) rfl m k
    (laguerreFeatures α (m+k)) (laguerreFeatures_measurable α)
    (laguerreFeatures_pair_integrable α) (laguerreFeatures_orthonormal α)

theorem laguerre_factorialMeasure_zero (α N k : ℕ) [NeZero N] (h : N<k) :
    factorialMeasure (laguerreEigenvalueLaw α N) k=0 :=
  factorialMeasure_zero_of_rank_lt _ h

theorem laguerreEigenvalueLaw_gap (α N : ℕ) [NeZero N] {A : Set ℝ} (hA : MeasurableSet A) :
    ((laguerreEigenvalueLaw α N) (gapSet (r:=N) A)).toReal=
      (Matrix.of fun i j : Fin N=>∫ x in Aᶜ,normalizedLaguerre α i.val x*normalizedLaguerre α j.val x
        ∂gammaBase α).det.re := by
  rw [laguerreEigenvalueLaw_eq_projection,law_gap (laguerreFeatures α N) (laguerreFeatures_pair_integrable α) hA]
  simp only [laguerreFeatures,normalizedLaguerre_star]
theorem laguerreLebesgueCorrelation_eq (α : ℕ) (x : Fin k→ℝ) :
    laguerreLebesgueCorrelation α N x=((∏ i,gammaPDFReal ((α:ℝ)+1) 1 (x i):ℝ):ℂ)*laguerreCorrelation α N x :=
  weightedCorrelation_eq _ (gammaPDFReal_nonneg (by positivity) zero_lt_one) _ x

theorem laguerreLebesgueCorrelation_zero_of_rank_lt (α : ℕ) (h : N<k) (x : Fin k→ℝ) :
    laguerreLebesgueCorrelation α N x=0 := by
  rw [laguerreLebesgueCorrelation_eq,laguerreCorrelation_zero_of_rank_lt α h,mul_zero]

theorem laguerreLebesgueCorrelation_nonneg (α : ℕ) (x : Fin k→ℝ) :
    0≤(laguerreLebesgueCorrelation α N x).re := by
  rw [laguerreLebesgueCorrelation_eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (prod_nonneg fun i _=>gammaPDFReal_nonneg (by positivity) zero_lt_one _)
    (Complex.nonneg_iff.mp (laguerreCorrelation_nonneg α x)).1

theorem laguerreKernel_CD_div (α n : ℕ) {x y : ℝ} (h : x≠y) :
    laguerreKernel α (n+1) x y=
      (laguerreValue α (n+1) x*laguerreValue α n y-laguerreValue α n x*laguerreValue α (n+1) y)/
        (laguerreNorm α n*((x:ℂ)-(y:ℂ))) := by
  have hn : ((x:ℂ)-(y:ℂ))≠0 := sub_ne_zero.mpr (fun he=>h (Complex.ofReal_injective he))
  rw [← div_div]
  apply (eq_div_iff hn).2
  rw [mul_comm]
  exact laguerreKernel_CD α n x y

theorem laguerreLebesgueKernel_CD (α n : ℕ) (x y : ℝ) :
    ((x:ℂ)-(y:ℂ))*laguerreLebesgueKernel α (n+1) x y=
      (Real.sqrt (gammaPDFReal ((α:ℝ)+1) 1 x):ℂ)*
      ((laguerreValue α (n+1) x*laguerreValue α n y-laguerreValue α n x*laguerreValue α (n+1) y)/laguerreNorm α n)*
      (Real.sqrt (gammaPDFReal ((α:ℝ)+1) 1 y):ℂ) := by
  unfold laguerreLebesgueKernel weightedKernel
  rw [← laguerreKernel_CD α n x y]
  ring

theorem laguerreEigenvalueLaw_marginal_lebesgue (α m k : ℕ) [NeZero (m+k)] :
    Measure.map (fun z : Fin (m+k)→ℝ=>z∘Fin.natAdd m) (laguerreEigenvalueLaw α (m+k))=
      (volume : Measure (Fin k→ℝ)).withDensity (fun z=>
        ENNReal.ofReal ((m.factorial:ℝ)*(laguerreLebesgueCorrelation α (m+k) z).re/(m+k).factorial)) := by
  rw [laguerreEigenvalueLaw_eq_projection]
  exact law_marginal_weighted (gammaBase α) volume (gammaPDFReal ((α:ℝ)+1) 1)
    (gammaPDFReal_nonneg (by positivity) zero_lt_one) (measurable_gammaPDFReal _ _) rfl m k
    (laguerreFeatures α (m+k)) (laguerreFeatures_measurable α)
    (laguerreFeatures_pair_integrable α) (laguerreFeatures_orthonormal α)

end TruthMines.Core.Probability.GaussianSpectral
