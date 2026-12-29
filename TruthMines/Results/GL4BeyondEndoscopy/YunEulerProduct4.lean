-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalYunDirichlet4
public import TruthMines.Results.GL4BeyondEndoscopy.DedekindRationalEulerFibers4
public import TruthMines.Core.Analysis.FinsuppEuler
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The fixed-order global Euler expansion

This is the actual fixed monogenic-order zeta series, not the averaged
coefficient theorem. The correction is an entire finite product of
the actual local conductor polynomials. -/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Polynomial Filter Set
open scoped Classical BigOperators Polynomial Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory
open TruthMines.Results.HigherRankBeyondEndoscopy TruthMines.Core.Analysis

namespace TruthMines.Results.GL4BeyondEndoscopy

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)]

local notation "E₀" => monogenicRationalAlgebra4 P

/-- The actual finite exceptional set for the conductor polynomials. -/
def localYunBadPrimes4 (hP : P.Monic) : Finset (FinPlace ℚ) :=
  (Filter.eventually_cofinite.mp
    (monogenicLocalOrderEulerNumerator4_cofinite_eq_one P hP)).toFinset

theorem mem_localYunBadPrimes4 (hP : P.Monic) (v : FinPlace ℚ) :
    v ∈ localYunBadPrimes4 P hP ↔ localOrderEulerNumerator4 P v hP ≠ 1 := by
  simp [localYunBadPrimes4]

/-- The finite actual conductor correction to the maximal-order Euler
product. -/
def globalYunConductorCorrection4 (hP : P.Monic) (s : ℂ) : ℂ :=
  ∏ v ∈ localYunBadPrimes4 P hP,
    (localOrderEulerNumerator4 P v hP).eval (localYunVariable4 v s)

theorem globalYunConductorCorrection4_differentiable (hP : P.Monic) :
    Differentiable ℂ (globalYunConductorCorrection4 P hP) := by
  apply Differentiable.fun_finsetProd
  intro v _
  refine (localOrderEulerNumerator4 P v hP).differentiable.comp ?_
  unfold localYunVariable4
  have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (rationalLocalAbsNorm_prime4 v).ne_zero
  simp_rw [Complex.cpow_def_of_ne_zero hq]
  fun_prop

theorem globalYunConductorCorrection4_hasProd (hP : P.Monic) (s : ℂ) :
    HasProd (fun v : FinPlace ℚ =>
      (localOrderEulerNumerator4 P v hP).eval (localYunVariable4 v s))
        (globalYunConductorCorrection4 P hP s) := by
  apply hasProd_prod_of_ne_finset_one
  intro v hv
  have he : localOrderEulerNumerator4 P v hP = 1 := by
    by_contra! hn
    exact hv ((mem_localYunBadPrimes4 P hP v).mpr hn)
  rw [he,Polynomial.eval_one]

/-- The true norm of a place above the rational prime gives exactly the
Euler variable raised to its actual inertia degree. -/
theorem localYunVariable4_weight_above (v : FinPlace ℚ) (s : ℂ)
    (w : FinPlace.Above (algebraMap ℚ E₀) v) :
    Artin.Dedekind.weight E₀ s w.val.asIdeal =
      localYunVariable4 v s ^ localProductInertiaDegree4 P v
        (FinPlace.aboveEquiv (algebraMap ℚ E₀) v w) := by
  rw [Artin.Dedekind.weight,FinPlace.absNorm_relF (i := algebraMap ℚ E₀)
      (v := v) (w := w.val) w.property,Nat.cast_pow,
      ←Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]
  rw [localProductInertiaDegree4,Equiv.symm_apply_apply]
  rfl

/-- The actual maximal-order denominator gives precisely the factors
at the places of the number field above the rational prime. -/
theorem localYunMaximalFactor4_eq (v : FinPlace ℚ) (s : ℂ) :
    (localOrderEulerDenominator4 P v (localYunVariable4 v s))⁻¹ =
      ∏' w : FinPlace.Above (algebraMap ℚ E₀) v,
        (1-Artin.Dedekind.weight E₀ s w.val.asIdeal)⁻¹ := by
  rw [tprod_fintype,Finset.prod_inv_distrib]
  apply congrArg Inv.inv
  unfold localOrderEulerDenominator4
  symm
  exact Fintype.prod_equiv (FinPlace.aboveEquiv (algebraMap ℚ E₀) v) _ _
    (fun w => by rw [localYunVariable4_weight_above P v s w])

/-- The product of the true maximal-order local factors is precisely
the actual Dedekind zeta function of the quartic number field. -/
theorem localYunMaximalFactors4_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : FinPlace ℚ =>
      (localOrderEulerDenominator4 P v (localYunVariable4 v s))⁻¹)
      (dedekindZeta E₀ s) :=
  by
    refine (dedekindZeta_groupedRational4 E₀ hs).congr_fun ?_
    intro v
    let e : ((FinPlace.comap (algebraMap ℚ E₀)) ⁻¹' ({v} : Set (FinPlace ℚ))) ≃
        FinPlace.Above (algebraMap ℚ E₀) v :=
      { toFun := fun w => ⟨w.val,w.property⟩
        invFun := fun w => ⟨w.val,w.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (localYunMaximalFactor4_eq P v s).trans
      (e.tprod_eq (fun w => (1-Artin.Dedekind.weight E₀ s w.val.asIdeal)⁻¹)).symm

/-- The global Euler product of the actual ideal coefficients is the
genuine Dedekind zeta times the finite conductor polynomial product. -/
theorem globalYunIdealFactors4_hasProd (hP : P.Monic) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : FinPlace ℚ => ∑' k,localYunDirichletTerm4 P v s k)
      (globalYunConductorCorrection4 P hP s*dedekindZeta E₀ s) := by
  refine ((globalYunConductorCorrection4_hasProd P hP s).mul
    (localYunMaximalFactors4_hasProd P hs)).congr_fun ?_
  intro v
  have h := localYunDirichletTerm4_euler P hP v (zero_lt_one.trans hs)
  apply (eq_mul_inv_iff_mul_eq₀ (localYunEulerDenominator4_ne_zero P v
    (zero_lt_one.trans hs))).mpr
  rwa [mul_comm]

/-- Absolute convergence of the genuine full exponent-indexed series,
not merely convergence of the Euler product. -/
theorem globalYunExponentSeries4_hasSum (hP : P.Monic) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun e : FinPlace ℚ →₀ ℕ => e.prod fun v k => localYunDirichletTerm4 P v s k)
      (globalYunConductorCorrection4 P hP s*dedekindZeta E₀ s) :=
  hasSum_finsupp_euler (fun v k => localYunDirichletTerm4 P v s k)
    (fun v => localYunDirichletTerm4_zero P v s)
    (fun v => (localYunDirichletTerm4_summable P hP v (zero_lt_one.trans hs)).norm)
    (localYunDirichletTail4_summable P hP hs)
    (globalYunIdealFactors4_hasProd P hP hs)

end TruthMines.Results.GL4BeyondEndoscopy
