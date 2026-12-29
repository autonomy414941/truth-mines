-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderFunctionalEquation4
public import TruthMines.Results.GL4BeyondEndoscopy.YunEulerProduct4

/-! # Global conductor correction and reciprocity -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Filter NumberField
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Results.GL4BeyondEndoscopy

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)]

/-- An Euler numerator equal to the constant polynomial one forces
the colength of the actual local order to vanish. -/
theorem localOrderEulerNumerator4_one_colength_zero (hP : P.Monic) (v : FinPlace ℚ)
    (h : localOrderEulerNumerator4 P v hP=1) :
    monogenicLocalOrderColength4 P v hP=0 := by
  let n := monogenicLocalOrderColength4 P v hP
  have he := localOrderEulerNumerator4_functional P v hP 1 one_ne_zero
  rw [h,Polynomial.eval_one,Polynomial.eval_one,one_pow,mul_one,mul_one] at he
  have hn : v.asIdeal.absNorm^n=1 := by exact_mod_cast he.symm
  exact (Nat.pow_right_injective (rationalLocalAbsNorm_prime4 v).one_lt) (hn.trans (pow_zero _).symm)

/-- The product of the actual local indices, including every
non-maximal-order prime; omitted places have index one. -/
def globalYunIndex4 (hP : P.Monic) : ℕ :=
  ∏ v ∈ localYunBadPrimes4 P hP,
    v.asIdeal.absNorm ^ monogenicLocalOrderColength4 P v hP

theorem globalYunIndex4_pos (hP : P.Monic) : 0 < globalYunIndex4 P hP := by
  unfold globalYunIndex4
  exact Finset.prod_pos (fun v _ => pow_pos (rationalLocalAbsNorm_prime4 v).pos _)

private theorem localYunVariable4_reflect (v : FinPlace ℚ) (s : ℂ) :
    localYunVariable4 v (1-s) = ((v.asIdeal.absNorm : ℂ)*localYunVariable4 v s)⁻¹ := by
  unfold localYunVariable4
  have hq : (v.asIdeal.absNorm : ℂ)≠0 :=
    Nat.cast_ne_zero.mpr (rationalLocalAbsNorm_prime4 v).ne_zero
  rw [show -(1-s)=-(1+(-s)) by ring,Complex.cpow_neg,
    Complex.cpow_add _ _ hq,Complex.cpow_one]

private theorem localYunCorrectionFactor4_functional (hP : P.Monic) (v : FinPlace ℚ) (s : ℂ) :
    (localOrderEulerNumerator4 P v hP).eval (localYunVariable4 v s) =
      ((v.asIdeal.absNorm^monogenicLocalOrderColength4 P v hP : ℕ) : ℂ)^(1-2*s) *
      (localOrderEulerNumerator4 P v hP).eval (localYunVariable4 v (1-s)) := by
  rw [localOrderEulerNumerator4_functional P v hP _ (localYunVariable4_ne_zero v s),
    ←localYunVariable4_reflect,localYunVariable4]
  congr 1
  have hq : (v.asIdeal.absNorm : ℂ)≠0 :=
    Nat.cast_ne_zero.mpr (rationalLocalAbsNorm_prime4 v).ne_zero
  let n := monogenicLocalOrderColength4 P v hP
  change (v.asIdeal.absNorm : ℂ)^n * ((v.asIdeal.absNorm : ℂ)^(-s))^(2*n) = _
  rw [← Complex.cpow_nat_mul, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hq,
      Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
  congr 1
  push_cast
  ring

private theorem finiteNatProductCpow4 {ι : Type*} (S : Finset ι) (a : ι → ℕ) (s : ℂ) :
    ((∏ i ∈ S,a i : ℕ) : ℂ)^s = ∏ i ∈ S,(a i : ℂ)^s := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,ih]

/-- The finite genuine correction factor has the exact index
reflection, including wildly ramified primes. -/
theorem globalYunConductorCorrection4_functional (hP : P.Monic) (s : ℂ) :
    globalYunConductorCorrection4 P hP s =
      ((globalYunIndex4 P hP : ℕ) : ℂ)^(1-2*s) *
        globalYunConductorCorrection4 P hP (1-s) := by
  unfold globalYunConductorCorrection4 globalYunIndex4
  rw [finiteNatProductCpow4,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  exact localYunCorrectionFactor4_functional P hP v s

end TruthMines.Results.GL4BeyondEndoscopy
