module

public import TruthMines.Results.NegativeSimplex.Pair

/-!
# The first two centered Gaussian moment tensors
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

theorem projection_lp (a : E) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x => ⟪a,x⟫) p γ :=
  (IsGaussian.memLp_id γ p hp).const_inner a

theorem projection_int (a : E) : Integrable (fun x => ⟪a,x⟫) γ :=
  (projection_lp a (p := 2) (by norm_num)).integrable (by norm_num)

theorem projection_mean (a : E) : (∫ x, ⟪a,x⟫ ∂γ) = 0 :=
  integral_strongDual_stdGaussian (innerSL ℝ a)

theorem pair_int (a b : E) : Integrable (fun x => ⟪a,x⟫ * ⟪b,x⟫) γ :=
  (projection_lp a (p := 2) (by norm_num)).integrable_mul
    (projection_lp b (p := 2) (by norm_num))

theorem pair_mean (a b : E) : (∫ x, ⟪a,x⟫ * ⟪b,x⟫ ∂γ) = ⟪a,b⟫ := by
  have he := covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := γ)) a b
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply, covariance] at he
  simpa [projection_mean] using he.symm

def hess (a b x : E) := ⟪a,x⟫ * ⟪b,x⟫ - ⟪a,b⟫

theorem four_four_two : ENNReal.HolderTriple 4 4 2 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem pair_lp (a b : E) : MemLp (fun x => ⟪a,x⟫ * ⟪b,x⟫) 2 γ := by
  have := four_four_two
  exact (projection_lp a (p := 4) (by norm_num)).fun_mul (projection_lp b (p := 4) (by norm_num))

theorem hess_lp (a b : E) : MemLp (hess a b) 2 γ :=
  (pair_lp a b).sub (memLp_const _)

def zeroTest : Space E := (memLp_const (μ := γ) (p := 2) (1 : ℝ)).toLp _
def firstTest (a : E) : Space E := (projection_lp a (p := 2) (by norm_num)).toLp _
def secondTest (a b : E) : Space E := (hess_lp a b).toLp _

omit [BorelSpace E] in
theorem zeroTest_ae : (zeroTest : E → ℝ) =ᵐ[γ] fun _ => 1 :=
  (memLp_const (μ := γ) (p := 2) (1 : ℝ)).coeFn_toLp

theorem firstTest_ae (a : E) : (firstTest a : E → ℝ) =ᵐ[γ] fun x => ⟪a,x⟫ :=
  (projection_lp a (p := 2) (by norm_num)).coeFn_toLp

theorem secondTest_ae (a b : E) : (secondTest a b : E → ℝ) =ᵐ[γ] hess a b :=
  (hess_lp a b).coeFn_toLp

theorem wick_zero (u : E) : ⟪coherent u,zeroTest⟫ = 1 := by
  rw [dot_eq _ _ (coherent_ae u) zeroTest_ae]
  simpa using wick_mean u

theorem wick_first (u a : E) : ⟪coherent u,firstTest a⟫ = ⟪a,u⟫ := by
  rw [dot_eq _ _ (coherent_ae u) (firstTest_ae a),
    wick_translate u _ (by fun_prop)]
  simp_rw [inner_add_right]
  rw [integral_add (projection_int a) (integrable_const _)]
  simp [projection_mean]

theorem wick_second (u a b : E) : ⟪coherent u,secondTest a b⟫ = ⟪a,u⟫ * ⟪b,u⟫ := by
  rw [dot_eq _ _ (coherent_ae u) (secondTest_ae a b),
    wick_translate u _ (by unfold hess; fun_prop)]
  have he (x : E) : hess a b (x+u) = ⟪a,x⟫ * ⟪b,x⟫ - ⟪a,b⟫ +
      ⟪a,u⟫ * ⟪b,x⟫ + ⟪b,u⟫ * ⟪a,x⟫ + ⟪a,u⟫ * ⟪b,u⟫ := by
    simp only [hess, inner_add_right]
    ring
  have ht : Integrable (fun x => ⟪a,x⟫ * ⟪b,x⟫ - ⟪a,b⟫) γ := (pair_int a b).sub (integrable_const ⟪a,b⟫)
  have ha := (projection_int a).const_mul ⟪b,u⟫
  have hb := (projection_int b).const_mul ⟪a,u⟫
  simp_rw [he]
  rw [integral_add ((ht.fun_add hb).fun_add ha) (integrable_const _), integral_add (ht.fun_add hb) ha,
    integral_add ht hb, integral_sub (pair_int a b) (integrable_const _)]
  simp [pair_mean, integral_const_mul, projection_mean]
