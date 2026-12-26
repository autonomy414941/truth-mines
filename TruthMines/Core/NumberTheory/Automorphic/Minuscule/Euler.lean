/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Specification
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# From the counted minuscule cells to the native Euler coefficient
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open scoped BigOperators

noncomputable section

variable {n : ℕ}

theorem eulerPolynomial_ofInducingValues (α : Fin n → ℂˣ) :
    (SatakeParameter.ofInducingValues α).eulerPolynomial =
       ∏ i, (1 - Polynomial.C (α i : ℂ) * Polynomial.X) := by
  simp [SatakeParameter.ofInducingValues,SatakeParameter.eulerPolynomial,
    SatakeParameter.eigenvalues,List.map_ofFn,List.prod_ofFn]

private theorem product_minuscule_factors (α : Fin n → ℂˣ) (t : Finset (Fin n)) :
    (∏ i ∈ t, -(Polynomial.C (α i : ℂ) * Polynomial.X)) =
      Polynomial.C ((-1 : ℂ)^t.card * ∏ i ∈ t, (α i : ℂ)) * Polynomial.X^t.card := by
  have hneg : (∏ i ∈ t, (-(α i : ℂ))) = (-1 : ℂ)^t.card * ∏ i ∈ t, (α i : ℂ) := by
    calc
      _ = ∏ i ∈ t, (-1 : ℂ) * (α i : ℂ) := Finset.prod_congr rfl fun i _ => (neg_one_mul _).symm
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  calc
    _ = ∏ i ∈ t, Polynomial.C (-(α i : ℂ)) * Polynomial.X := by simp
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← map_prod, hneg]
      simp

/-- The signed coefficient of the native inverse Euler polynomial is the
ordinary square-free subset sum, even with repeated inducing values. -/
theorem minusculeEulerCoefficient_eq_sum (α : Fin n → ℂˣ) (r : ℕ) :
    minusculeEulerCoefficient α r =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ t, (α i : ℂ) := by
  classical
  let U : Finset (Fin n) := Finset.univ
  have hpoly : (SatakeParameter.ofInducingValues α).eulerPolynomial =
      ∑ t ∈ U.powerset, ∏ i ∈ t, -(Polynomial.C (α i : ℂ) * Polynomial.X) := by
    rw [eulerPolynomial_ofInducingValues]
    calc
      _ = ∏ i ∈ U, (-(Polynomial.C (α i : ℂ) * Polynomial.X) + 1) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [sub_eq_add_neg,add_comm]
      _ = _ := by
        rw [Finset.prod_add _ _ U]
        apply Finset.sum_congr rfl
        intro t _
        have h1 : (∏ _ ∈ U \ t, (1 : Polynomial ℂ)) = 1 := by
          rw [Finset.prod_const,one_pow]
        rw [h1,mul_one]
  rw [minusculeEulerCoefficient,hpoly]
  simp only [product_minuscule_factors, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hfilter : (∑ t ∈ U.powerset, if t.card = r then
      (-1 : ℂ)^t.card * ∏ i ∈ t, (α i : ℂ) else 0) =
      ∑ t ∈ U.powersetCard r, (-1 : ℂ)^t.card * ∏ i ∈ t, (α i : ℂ) := by
    rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  simp only [eq_comm (a := r)] at *
  rw [hfilter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hcard := (Finset.mem_powersetCard.mp ht).2
  rw [hcard, ← mul_assoc, ← mul_pow]
  simp

theorem minusculeEulerCoefficient_top (α : Fin n → ℂˣ) :
    minusculeEulerCoefficient α n = ∏ i, (α i : ℂ) := by
  have hp : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [minusculeEulerCoefficient_eq_sum,hp,Finset.sum_singleton]


end

end TruthMines.Core.NumberTheory.Automorphic
