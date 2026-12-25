module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.MazurTateCharacterFunctorial
import Mathlib.Tactic.Ring

/-!
# Imprimitive Mazur–Tate evaluation under adjoining a prime

These are the exact finite-character recurrences obtained by applying
characters to the integral conductor norm laws. They apply to any complex
functional on the weight-two integral symbols. At a good prime already in
the modulus, the transfer vanishes unless the lower character descends,
and otherwise contributes the size of the conductor kernel. At a level
prime there is no transfer term. No eigensymbol assertion is assumed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate

open HeckeMatrix

variable (p m : ℕ) [Fact p.Prime] [NeZero m]

private instance imprimitiveProductNeZero : NeZero (p * m) :=
  ⟨Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero (NeZero.ne m)⟩

/-- At a good prime absent from the modulus, both unit translates contribute. -/
theorem complexCharacterEvaluation_theta_good_coprimeConductor (N : ℕ)
    (hNp : Nat.Coprime N p) (hpm : Nat.Coprime p m)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℂ) (ψ : DirichletCharacter ℂ m) :
    complexCharacterEvaluation (DirichletCharacter.changeLevel (dvd_mul_left m p) ψ)
        (thetaAtConductor ℂ N (p * m) φ) =
      complexCharacterEvaluation ψ
        (thetaAtConductor ℂ N m (φ.comp (weightTwoHecke N p (Fact.out : p.Prime).pos hNp))) -
      (ψ (ZMod.unitOfCoprime p hpm : (ZMod m)ˣ) + ψ ((ZMod.unitOfCoprime p hpm)⁻¹ : (ZMod m)ˣ)) *
        complexCharacterEvaluation ψ (thetaAtConductor ℂ N m φ) := by
  rw [← complexCharacterEvaluation_projectConductor, projectTheta_good_coprimeConductor ℂ p m N hNp hpm]
  simp only [map_sub, map_mul, complexCharacterEvaluation_single, one_mul]
  ring

omit [NeZero m] in
/-- At a good prime already in the modulus, the lower contribution is exactly a transfer. -/
theorem complexCharacterEvaluation_theta_good_dvdConductor (N k : ℕ) [NeZero k]
    (hNp : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℂ) (ψ : DirichletCharacter ℂ (p * k)) :
    complexCharacterEvaluation (DirichletCharacter.changeLevel (dvd_mul_left (p * k) p) ψ)
        (thetaAtConductor ℂ N (p * (p * k)) φ) =
      complexCharacterEvaluation ψ (thetaAtConductor ℂ N (p * k)
        (φ.comp (weightTwoHecke N p (Fact.out : p.Prime).pos hNp))) -
      complexCharacterEvaluation ψ
        (transferConductor ℂ (dvd_mul_left k p) (thetaAtConductor ℂ N k φ)) := by
  rw [← complexCharacterEvaluation_projectConductor, projectTheta_good_dvdConductor ℂ p N k hNp, map_sub]

omit [NeZero m] in
/-- The lower contribution vanishes if the character cannot be presented at
the next smaller modulus. -/
theorem complexCharacterEvaluation_theta_good_dvdConductor_of_not_factorsThrough
    (N k : ℕ) [NeZero k] (hNp : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℂ) (ψ : DirichletCharacter ℂ (p * k))
    (hψ : ¬ψ.FactorsThrough k) :
    complexCharacterEvaluation (DirichletCharacter.changeLevel (dvd_mul_left (p * k) p) ψ)
        (thetaAtConductor ℂ N (p * (p * k)) φ) =
      complexCharacterEvaluation ψ (thetaAtConductor ℂ N (p * k)
        (φ.comp (weightTwoHecke N p (Fact.out : p.Prime).pos hNp))) := by
  rw [complexCharacterEvaluation_theta_good_dvdConductor p N k hNp,
    complexCharacterEvaluation_transferConductor_eq_zero_of_not_factorsThrough _ _ hψ, sub_zero]

omit [NeZero m] in
/-- When the character is already pulled back from the smaller modulus,
the lower correction is calculated with its exact conductor kernel. -/
theorem complexCharacterEvaluation_theta_good_dvdConductor_changeLevel
    (N k : ℕ) [NeZero k] (hNp : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℂ) (ψ : DirichletCharacter ℂ k) :
    complexCharacterEvaluation
        (DirichletCharacter.changeLevel (dvd_mul_left (p * k) p)
          (DirichletCharacter.changeLevel (dvd_mul_left k p) ψ))
        (thetaAtConductor ℂ N (p * (p * k)) φ) =
      complexCharacterEvaluation (DirichletCharacter.changeLevel (dvd_mul_left k p) ψ)
        (thetaAtConductor ℂ N (p * k) (φ.comp (weightTwoHecke N p (Fact.out : p.Prime).pos hNp))) -
      (Nat.card (reduceConductor (dvd_mul_left k p)).ker : ℂ) *
        complexCharacterEvaluation ψ (thetaAtConductor ℂ N k φ) := by
  rw [complexCharacterEvaluation_theta_good_dvdConductor p N k hNp,
    complexCharacterEvaluation_transferConductor_changeLevel]

/-- At a level prime absent from the modulus, just one unit translate contributes. -/
theorem complexCharacterEvaluation_theta_ramified_coprimeConductor (N : ℕ)
    (hpN : p ∣ N) (hpm : Nat.Coprime p m)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℂ) (ψ : DirichletCharacter ℂ m) :
    complexCharacterEvaluation (DirichletCharacter.changeLevel (dvd_mul_left m p) ψ)
        (thetaAtConductor ℂ N (p * m) φ) =
      complexCharacterEvaluation ψ (thetaAtConductor ℂ N m (φ.comp (weightTwoUp N p hpN))) -
      ψ (ZMod.unitOfCoprime p hpm : (ZMod m)ˣ) * complexCharacterEvaluation ψ (thetaAtConductor ℂ N m φ) := by
  rw [← complexCharacterEvaluation_projectConductor, projectTheta_ramified_coprimeConductor ℂ p m N hpN hpm]
  simp only [map_sub, map_mul, complexCharacterEvaluation_single, one_mul]

/-- A level prime already in the modulus contributes no extra lower term. -/
theorem complexCharacterEvaluation_theta_ramified_dvdConductor (N : ℕ)
    (hpN : p ∣ N) (hpm : p ∣ m)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℂ) (ψ : DirichletCharacter ℂ m) :
    complexCharacterEvaluation (DirichletCharacter.changeLevel (dvd_mul_left m p) ψ)
        (thetaAtConductor ℂ N (p * m) φ) =
      complexCharacterEvaluation ψ (thetaAtConductor ℂ N m (φ.comp (weightTwoUp N p hpN))) := by
  rw [← complexCharacterEvaluation_projectConductor, projectTheta_ramified_dvdConductor ℂ p m N hpN hpm]

end TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate
