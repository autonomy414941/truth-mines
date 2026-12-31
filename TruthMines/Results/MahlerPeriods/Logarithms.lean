module

public import TruthMines.Results.MahlerPeriods.Subseries
import TruthMines.Core.NumberTheory.Transcendence.Proofs.IndependentLogarithms
import TruthMines.Core.NumberTheory.Transcendence.Fields.Linear
import TruthMines.Core.NumberTheory.Transcendence.Fields.Core
import TruthMines.Core.NumberTheory.Transcendence.Shared.PrimeLogs
import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodBasic
import Mathlib.Analysis.Complex.IsIntegral
public import TruthMines.Core.FieldTheory.LinearDisjointIndependence

/-!
# Logarithms over all three classes of values

One side of the disjointness theorem can include every integer base
and every algebraic argument at once, arbitrary subseries, and all
real numbers at logarithmic prefix distance from linear complexity.
The logarithms on the other side can be taken with arbitrary branches.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open Core.NumberTheory.Transcendence

local notation "M" => combinedField

/-- Rationally independent logarithms of algebraic numbers are
algebraically independent over the compositum of all three fields. -/
theorem logs_over_compositum {I : Type} {ℓ : I → ℂ}
    (hm : ∀ i, Complex.exp (ℓ i) ∈ qbar) (hi : LinearIndependent ℚ ℓ) :
    AlgebraicIndependent M ℓ :=
  TruthMines.Core.FieldTheory.algebraicIndependent_of_disjoint combinedField_linearDisjoint.symm
    (fun i => Curves.log_mem_periodField (hm i)) (Exponential.LogAI.assembled I ℓ hm hi)

/-- Mixed independence splits into rational independence of the logarithms
and algebraic independence of the values. -/
theorem logs_and_values {I J : Type} {ℓ : I → ℂ} {y : J → ℂ}
    (hm : ∀ i, Complex.exp (ℓ i) ∈ qbar) (hy : ∀ j, y j ∈ M) :
    AlgebraicIndependent qbar (Sum.elim ℓ y) ↔
      LinearIndependent ℚ ℓ ∧ AlgebraicIndependent qbar y := by
  constructor
  · intro h
    have hl := (IntermediateField.ai_sum_iff.mp h).1.linearIndependent
    exact ⟨hl.restrict_scalars (smul_left_injective ℚ (one_ne_zero : (1 : qbar) ≠ 0)),
      (AlgebraicIndependent.sumElim_iff.mp h).1⟩
  · rintro ⟨hl, hv⟩
    exact hv.sumElim_of_tower (S := M)
      (by rintro _ ⟨j, rfl⟩; exact ⟨⟨y j, hy j⟩, rfl⟩) (logs_over_compositum hm hl)

/-- π and the real logarithms of all primes, simultaneously. -/
theorem pi_primeLogs_over_compositum :
    AlgebraicIndependent M (fun i : Option Nat.Primes =>
      i.elim (Real.pi : ℂ) fun p => (Real.log (p.val : ℝ) : ℂ)) := by
  let l := fun i : Option Nat.Primes => i.elim tatePeriod primeLog
  have he : ∀ i, Complex.exp (l i) ∈ qbar := by
    rintro (_ | p)
    · simp [l]
    · exact primeLog_mem_logSpace p
  have ha := logs_over_compositum he linearIndependent_tatePeriod_primeLog
  have hi : Complex.I ∈ qbar :=
    mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic
  let c : M :=
    ⟨(2 * Complex.I)⁻¹, (M).inv_mem ((M).mul_mem (by simp)
      ((M).algebraMap_mem (⟨Complex.I, hi⟩ : qbar)))⟩
  have hc : c ≠ 0 := by
    intro heq
    have := congrArg (fun x : M => (x : ℂ)) heq
    simp [c, Complex.I_ne_zero] at this
  let u := fun i : Option Nat.Primes => i.elim (Units.mk0 c hc) (fun _ => 1)
  have heq : (fun i : Option Nat.Primes =>
      i.elim (Real.pi : ℂ) fun p => (Real.log (p.val : ℝ) : ℂ)) = u • l := by
    funext i
    rw [Pi.smul_apply']
    cases i with
    | none =>
      change (Real.pi : ℂ) = Units.mk0 c hc • tatePeriod
      rw [Units.smul_def, Units.val_mk0, IntermediateField.smul_def, smul_eq_mul]
      change (Real.pi : ℂ) = (2 * Complex.I)⁻¹ * tatePeriod
      rw [tatePeriod]
      field_simp [Complex.I_ne_zero]
    | some p => simp [u, l, primeLog]
  rw [heq]
  apply ha.of_linearIndependent (ha.linearIndependent.units_smul u)
  intro i
  rw [Pi.smul_apply', Units.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

end TruthMines.MahlerPeriods
