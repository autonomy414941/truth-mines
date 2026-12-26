module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.MazurTatePrimitiveReduction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoPStabilization
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Analytic reduction of all finite Mazur–Tate character evaluations

A finite theta evaluation of a weight-two cusp form at an arbitrary
Dirichlet character is the primitive Gauss factor times the critical
value of an actual cusp form in the analytic Hecke span of the original
one. The same Hecke transformation works for all cusp forms at that level.
This combines the classical conductor norm identities and Birch's formula,
using the actual good and ramified Hecke actions on both sides of the
period pairing.

The theorem does not identify the value with the imprimitive twist of the
untransformed cusp form or normalize its complex period algebraically.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CongruenceSubgroup
open scoped MatrixGroups

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate

open HeckePeriods PStabilization ComplexPeriodSymbols WeightTwoPrimitiveTwist

/-- The analytic prime operator corresponding to the same integral-symbol
prime operator, with the ramified branch at a prime dividing the level. -/
def cuspFormPrimeOperator (N p : ℕ) [NeZero N] [Fact p.Prime] :
    Module.End ℂ (CuspForm (Gamma0 N) 2) :=
  if h : p ∣ N then
    cuspFormUpₗ N p h
  else
    cuspFormHeckeₗ N p (Fact.out : p.Prime).pos
      (((Fact.out : p.Prime).coprime_iff_not_dvd).mpr h).symm

/-- The complex algebra of the actual analytic prime operators. -/
def cuspFormPrimeAlgebra (N : ℕ) [NeZero N] :
    Subalgebra ℂ (Module.End ℂ (CuspForm (Gamma0 N) 2)) :=
  Algebra.adjoin ℂ {B | ∃ p : ℕ, ∃ hp : p.Prime, B = @cuspFormPrimeOperator N p _ ⟨hp⟩}

theorem cuspFormPrimeOperator_mem (N p : ℕ) [NeZero N] [Fact p.Prime] :
    cuspFormPrimeOperator N p ∈ cuspFormPrimeAlgebra N :=
  Algebra.subset_adjoin ⟨p, Fact.out, rfl⟩

theorem complexPeriodMap_cuspFormPrimeOperator (N p : ℕ) [NeZero N] [Fact p.Prime]
    (f : CuspForm (Gamma0 N) 2) :
    complexPeriodMap N (cuspFormPrimeOperator N p f) =
      primeSymbolOperator N p (complexPeriodMap N f) := by
  unfold cuspFormPrimeOperator primeSymbolOperator
  split_ifs with hpN
  · rw [cuspFormUpₗ_apply]
    exact complexPeriodMap_cuspFormUp N p hpN f
  · rw [cuspFormHeckeₗ_apply]
    exact complexPeriodMap_cuspFormHecke N p (Fact.out : p.Prime).pos
      (((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hpN).symm f

/-- A Hecke-algebra operator on the symbol dual is realized on all
periods by an operator in the actual analytic Hecke algebra. -/
theorem exists_analytic_primeAlgebra_lift (N : ℕ) [NeZero N] {A : Module.End ℂ (SymbolDual N)}
    (hA : A ∈ symbolPrimeAlgebra N) :
    ∃ B ∈ cuspFormPrimeAlgebra N, ∀ f : CuspForm (Gamma0 N) 2,
      complexPeriodMap N (B f) = A (complexPeriodMap N f) := by
  unfold symbolPrimeAlgebra at hA
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨p, hp, rfl⟩ := hA
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨cuspFormPrimeOperator N p, cuspFormPrimeOperator_mem N p, complexPeriodMap_cuspFormPrimeOperator N p⟩
  | algebraMap a =>
    refine ⟨algebraMap ℂ _ a, (cuspFormPrimeAlgebra N).algebraMap_mem a, ?_⟩
    intro f
    simp [Algebra.algebraMap_eq_smul_one]
  | add A C _ _ hA hC =>
    obtain ⟨B, hB, hAB⟩ := hA
    obtain ⟨D, hD, hCD⟩ := hC
    refine ⟨B + D, (cuspFormPrimeAlgebra N).add_mem hB hD, ?_⟩
    intro f
    simp only [LinearMap.add_apply, map_add, hAB, hCD]
  | mul A C _ _ hA hC =>
    obtain ⟨B, hB, hAB⟩ := hA
    obtain ⟨D, hD, hCD⟩ := hC
    refine ⟨B * D, (cuspFormPrimeAlgebra N).mul_mem hB hD, ?_⟩
    intro f
    simp only [Module.End.mul_apply, hAB, hCD]

/-- The Mazur–Tate evaluation at any finite character is the central primitive
inverse twist of an actual Hecke transform of the cusp form. The archimedean
factor converts the existing completed central value to the usual period
normalization. One transform works uniformly for all forms at that level. -/
theorem complexCharacterEvaluation_theta_eq_primitive_twist_of_analytic_transform
    (N M : ℕ) [NeZero N] [NeZero M] (χ : DirichletCharacter ℂ M) :
    ∃ B ∈ cuspFormPrimeAlgebra N, ∀ f : CuspForm (Gamma0 N) 2,
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      complexCharacterEvaluation χ (thetaAtConductor ℂ N M (complexPeriodSymbol N f)) =
        (2 * (Real.pi : ℂ)) * gaussSum χ.primitiveCharacter ZMod.stdAddChar *
          normalizedCompletion (B f) χ.primitiveCharacter⁻¹ 1 := by
  obtain ⟨A, hA, hred⟩ := exists_symbolPrimeAlgebra_reduce_to_conductor N M χ
  obtain ⟨B, hB, hAB⟩ := exists_analytic_primeAlgebra_lift N hA
  refine ⟨B, hB, fun f ↦ ?_⟩
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  change thetaDualEvaluation N M χ (complexPeriodMap N f) = _
  rw [hred, ← hAB, thetaDualEvaluation_apply]
  exact complexCharacterEvaluation_thetaAtConductor_eq_gauss_mul N χ.conductor (B f)
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive

end TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate
