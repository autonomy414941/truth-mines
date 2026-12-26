-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Prescription/UnitCircle.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Statement
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

open Finset Polynomial
open scoped PowerSeries ComplexConjugate

namespace TruthMines.Results.TwistPatterns.LocalTheory

def linearFactors (α : List ℂ) : ℂ[X] :=
  (α.map fun a => 1 - C a * X).prod

structure UnitPoly (P : ℂ[X]) : Prop where
  coeff_zero : P.coeff 0 = 1
  unit_root : ∀ z, P.IsRoot z → ‖z‖ = 1

theorem UnitPoly.ne_zero {P : ℂ[X]} (hP : UnitPoly P) : P ≠ 0 := by
  intro h
  have hc := hP.coeff_zero
  simp [h] at hc

@[simp] theorem linearFactors_coeff_zero (α : List ℂ) : (linearFactors α).coeff 0 = 1 := by
  induction α with
  | nil => simp [linearFactors]
  | cons a α ih =>
    change ((1 - C a * X) * linearFactors α).coeff 0 = 1
    simp [ih, coeff_one]

theorem linearFactors_cons (a : ℂ) (α : List ℂ) :
    linearFactors (a :: α) = (1 - C a * X) * linearFactors α := rfl

private theorem normalized_root_product (α : List ℂ) (hα : ∀ a ∈ α, a ≠ 0) :
    (α.map fun a => X - C a).prod =
      C ((α.map fun a => -a).prod) * linearFactors (α.map Inv.inv) := by
  induction α with
  | nil => simp [linearFactors]
  | cons a α ih =>
    have ha := hα a (by simp)
    have he : X - C a = C (-a) * (1 - C a⁻¹ * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ ha]
      simp
      ring
    simp only [List.map_cons, List.prod_cons, linearFactors] at *
    rw [ih (fun b hb => hα b (List.mem_cons_of_mem _ hb)), he, map_mul]
    ring

theorem UnitPoly.factorization {P : ℂ[X]} (hP : UnitPoly P) :
    ∃ α : List ℂ, α.length = P.natDegree ∧ (∀ a ∈ α, ‖a‖ = 1) ∧ P = linearFactors α := by
  let roots := P.roots.toList
  have hmem (a : ℂ) (ha : a ∈ roots) : ‖a‖ = 1 :=
    hP.unit_root a ((Polynomial.mem_roots hP.ne_zero).mp (by simpa [roots] using ha))
  have hnz (a : ℂ) (ha : a ∈ roots) : a ≠ 0 := by
    intro h
    simpa [h] using hmem a ha
  have hsplit := IsAlgClosed.splits P
  have hprod : P = C P.leadingCoeff * (roots.map fun a => X - C a).prod := by
    simpa [roots] using hsplit.eq_prod_roots
  rw [normalized_root_product roots hnz, ← mul_assoc, ← C_mul] at hprod
  refine ⟨roots.map Inv.inv, by simpa [roots] using hsplit.natDegree_eq_card_roots.symm, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    rw [norm_inv, hmem b hb, inv_one]
  · have hzero := hP.coeff_zero
    rw [coeff_zero_eq_eval_zero] at hzero
    have he (xs : List ℂ) : (linearFactors xs).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, linearFactors_coeff_zero]
    have hc := congrArg (eval 0) hprod
    simp only [eval_mul, eval_C, he, mul_one] at hc
    rw [← hc, hzero, map_one, one_mul] at hprod
    exact hprod

def geometricFactor (a : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => a ^ n

theorem geometricFactor_mul (a : ℂ) :
    geometricFactor a * ((1 - C a * X : ℂ[X]) : ℂ⟦X⟧) = 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [geometricFactor, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, mul_sub, mul_one, ← mul_assoc, map_sub, ← pow_one PowerSeries.X,
      PowerSeries.coeff_mul_X_pow']
    simp [geometricFactor, pow_succ', mul_comm]

def inverseFactors (α : List ℂ) : ℂ⟦X⟧ :=
  (α.map geometricFactor).prod

theorem inverseFactors_mul (α : List ℂ) :
    inverseFactors α * (linearFactors α : ℂ⟦X⟧) = 1 := by
  induction α with
  | nil => simp [inverseFactors, linearFactors]
  | cons a α ih =>
    change (geometricFactor a * inverseFactors α) *
      (((1 - C a * X) * linearFactors α : ℂ[X]) : ℂ⟦X⟧) = 1
    rw [Polynomial.coe_mul, mul_mul_mul_comm, geometricFactor_mul, ih, mul_one]

theorem inv_eq_of_mul_eq_one {f g : ℂ⟦X⟧} (h : g * f = 1) : f⁻¹ = g := by
  have hc : PowerSeries.constantCoeff f ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h
    rw [map_mul, h0, mul_zero, map_one] at this
    exact zero_ne_one this
  calc f⁻¹ = (g * f) * f⁻¹ := by rw [h, one_mul]
    _ = g := by rw [mul_assoc, PowerSeries.mul_inv_cancel f hc, mul_one]

theorem inv_linearFactors (α : List ℂ) :
    ((linearFactors α : ℂ[X]) : ℂ⟦X⟧)⁻¹ = inverseFactors α :=
  inv_eq_of_mul_eq_one (inverseFactors_mul α)

theorem inverseFactors_bound (α : List ℂ) (hα : ∀ a ∈ α, ‖a‖ = 1) (n : ℕ) :
    ‖PowerSeries.coeff n (inverseFactors α)‖ ≤ (α.length.multichoose n : ℝ) := by
  induction α generalizing n with
  | nil =>
    cases n <;> simp [inverseFactors]
  | cons a α ih =>
    have ha := hα a (by simp)
    have hα' (b : ℂ) (hb : b ∈ α) := hα b (List.mem_cons_of_mem _ hb)
    change ‖PowerSeries.coeff n (geometricFactor a * inverseFactors α)‖ ≤ _
    rw [PowerSeries.coeff_mul]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ ij ∈ antidiagonal n, (α.length.multichoose ij.2 : ℝ) := by
        apply sum_le_sum
        intro ij _
        simpa [norm_mul, geometricFactor, norm_pow, ha] using ih hα' ij.2
      _ = _ := by
        rw [← Nat.sum_antidiagonal_swap]
        change (∑ ij ∈ antidiagonal n, (α.length.multichoose ij.1 : ℝ)) = _
        rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => (α.length.multichoose i : ℝ))]
        rw [← Nat.cast_sum, Nat.sum_range_multichoose]
        simp only [List.length_cons, Nat.multichoose_eq]
        rw [show α.length + 1 + n - 1 = n + α.length by omega,
          Nat.choose_symm_of_eq_add (add_comm n α.length)]

theorem UnitPoly.inverse_bound {P : ℂ[X]} (hP : UnitPoly P) (n : ℕ) :
    ‖PowerSeries.coeff n ((P : ℂ⟦X⟧)⁻¹)‖ ≤ (P.natDegree.multichoose n : ℝ) := by
  obtain ⟨α, hn, hu, he⟩ := hP.factorization
  subst he
  rw [inv_linearFactors, ← hn]
  exact inverseFactors_bound α hu n

end TruthMines.Results.TwistPatterns.LocalTheory
