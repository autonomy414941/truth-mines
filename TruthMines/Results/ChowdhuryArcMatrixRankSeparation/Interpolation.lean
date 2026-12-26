module

public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# An interpolation functional on subsets of a finite node set

For distinct nodes, the product of differences from a subset to its complement
is nonzero. Its reciprocal gives a full-support annihilator of the polynomial
inclusion columns when the number of nodes reaches the interpolation threshold.
-/

@[expose] public section

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

open Finset Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] {m : ℕ}

/-- Reciprocal resultant of the two monic polynomials on a subset and its complement. -/
noncomputable def interpolationWeight (t : Fin m → F) (C : Finset (Fin m)) : F :=
  (∏ x ∈ C, ∏ y ∈ Cᶜ, (t x - t y))⁻¹

theorem interpolationWeight_ne_zero {t : Fin m → F} (ht : Function.Injective t)
    (C : Finset (Fin m)) : interpolationWeight t C ≠ 0 := by
  classical
  apply inv_ne_zero
  refine prod_ne_zero_iff.mpr fun x hx ↦ prod_ne_zero_iff.mpr fun y hy ↦ ?_
  exact sub_ne_zero.mpr (ht.ne (ne_of_mem_of_not_mem hx (mem_compl.mp hy)))

private theorem weight_insert {t : Fin m → F} (ht : Function.Injective t)
    (S : Finset (Fin m)) {i : Fin m} (hi : i ∈ Sᶜ) :
    interpolationWeight t (insert i S) =
      interpolationWeight t S * (∏ s ∈ S, (t s - t i)) /
        ∏ j ∈ Sᶜ.erase i, (t i - t j) := by
  classical
  have hprod : (∏ s ∈ S, ∏ j ∈ Sᶜ, (t s - t j)) =
      (∏ s ∈ S, (t s - t i)) * ∏ s ∈ S, ∏ j ∈ Sᶜ.erase i, (t s - t j) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun s _ ↦ (mul_prod_erase Sᶜ (fun j ↦ t s - t j) hi).symm
  have hne : (∏ s ∈ S, (t s - t i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun s hs ↦ sub_ne_zero.mpr
      (ht.ne (ne_of_mem_of_not_mem hs (mem_compl.mp hi)))
  simp only [interpolationWeight, compl_insert, prod_insert (mem_compl.mp hi), hprod,
    mul_inv_rev, div_eq_mul_inv]
  simp only [mul_assoc, inv_mul_cancel_left₀ hne]

/-- The reciprocal resultant annihilates polynomial columns supported on the one-element
extensions of `S`. This holds in every characteristic, including at the threshold. -/
theorem interpolationWeight_annihilates {t : Fin m → F} (ht : Function.Injective t)
    (S : Finset (Fin m)) (f : F[X]) (hdeg : f.natDegree + 2 * S.card + 2 ≤ m) :
    ∑ i ∈ Sᶜ, interpolationWeight t (insert i S) * f.eval (t i) = 0 := by
  classical
  let g : F[X] := f * ∏ s ∈ S, (Polynomial.C (t s) - X)
  have hfactor : (∏ s ∈ S, (Polynomial.C (t s) - X)).natDegree ≤ S.card := by
    refine (natDegree_prod_le _ _).trans ?_
    calc
      ∑ s ∈ S, (Polynomial.C (t s) - X).natDegree ≤ ∑ _s ∈ S, 1 := by
        apply sum_le_sum
        intro s _
        simpa using (natDegree_sub_le (Polynomial.C (t s)) X)
      _ = S.card := by simp
  have hcard : Sᶜ.card = m - S.card := by simp [card_compl]
  have hg : g.natDegree < Sᶜ.card - 1 := by
    have hbound : g.natDegree ≤ f.natDegree + S.card :=
      natDegree_mul_le.trans (Nat.add_le_add_left hfactor _)
    omega
  have hsum := Lagrange.coeff_eq_sum (s := Sᶜ) ht.injOn (P := g)
    (degree_le_natDegree.trans_lt (by exact_mod_cast (show g.natDegree < Sᶜ.card by omega)))
  rw [coeff_eq_zero_of_natDegree_lt hg] at hsum
  calc
    _ = interpolationWeight t S *
        ∑ i ∈ Sᶜ, g.eval (t i) / ∏ j ∈ Sᶜ.erase i, (t i - t j) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [weight_insert ht S hi]
      simp only [g, eval_mul, eval_prod, eval_sub, eval_C, eval_X]
      ring
    _ = 0 := by rw [← hsum, mul_zero]

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
