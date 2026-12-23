module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Singular coordinates and the special-fiber unit test

The local Euler factor and the explicit local heights use the same
translated special fiber and the same unit test for its $c_4$.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open WeierstrassCurve IsLocalRing IsDedekindDomain.HeightOneSpectrum

/-- Translating a singular point of the Weierstrass equation to the origin
kills the linear and constant terms. -/
theorem singularTranslation_coefficients {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) {x y : R} (he : W.toAffine.Equation x y)
    (hs : ¬ W.toAffine.Nonsingular x y) :
    let T : VariableChange R := ⟨1, x, 0, y⟩
    (T • W).a₃ = 0 ∧ (T • W).a₄ = 0 ∧ (T • W).a₆ = 0 := by
  let T : VariableChange R := ⟨1, x, 0, y⟩
  have hz : (T • W).a₆ = 0 :=
    Affine.equation_zero.mp ((Affine.equation_iff_variableChange x y).mp he)
  have hns : ¬ (T • W).toAffine.Nonsingular 0 0 :=
    fun h ↦ hs ((Affine.nonsingular_iff_variableChange x y).mpr h)
  have h34 : (T • W).a₃ = 0 ∧ (T • W).a₄ = 0 := by
    simpa only [Affine.nonsingular_zero, hz, true_and, not_or, not_ne_iff] using hns
  exact ⟨h34.1, h34.2, hz⟩

/-- The prime-power map on a finite field is surjective when the prime
vanishes in that field. This applies to the square and cube steps in
the singular special fiber. -/
theorem surjective_pow_of_prime_cast_zero {F : Type*} [Field F] [Finite F] {p : ℕ}
    (hp : p.Prime) (hzero : (p : F) = 0) :
    Function.Surjective (fun x : F ↦ x ^ p) := by
  have : CharP F p := (CharP.charP_iff_prime_eq_zero (R := F) hp).mpr hzero
  have : Fact p.Prime := ⟨hp⟩
  exact surjective_frobenius F p

/-- The tangent quadratic at a centered singular point has a repeated root
over a finite field when its discriminant vanishes, including in characteristic
two. The other root, obtained by the sum-of-roots formula, is the same root. -/
theorem exists_repeated_tangent_root {F : Type*} [Field F] [Finite F] {a b : F}
    (hd : a ^ 2 + 4 * b = 0) : ∃ t, t ^ 2 + a * t - b = 0 ∧ -a - t = t := by
  by_cases h2 : (2 : F) = 0
  · have ha2 : a ^ 2 = 0 := by linear_combination hd - 2 * b * h2
    have ha : a = 0 := by
      by_contra h
      exact pow_ne_zero 2 h ha2
    obtain ⟨t, ht⟩ := surjective_pow_of_prime_cast_zero Nat.prime_two h2 b
    refine ⟨t, ?_, ?_⟩
    · change t ^ 2 = b at ht
      simp [ha, ht]
    · rw [ha]
      linear_combination -t * h2
  · refine ⟨-a / 2, ?_, ?_⟩
    · field_simp
      linear_combination -hd
    · field_simp
      ring

/-- The integral special fiber has nonzero $c_4$ exactly when the
discrete valuation of the fraction-field $c_4$ is one. -/
theorem integralModel_residue_c4_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsIntegral R] :
    residue R (W.integralModel R).c₄ ≠ 0 ↔
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ = 1 := by
  let I := IsDiscreteValuationRing.maximalIdeal R
  let c := (W.integralModel R).c₄
  rw [← integralModel_c₄_eq R W]
  have hle := valuation_le_one (K := K) I c
  have hlt : I.valuation K (algebraMap R K c) < 1 ↔ residue R c = 0 :=
    (valuation_lt_one_iff_mem I c).trans (residue_eq_zero_iff c).symm
  exact ⟨fun h ↦ le_antisymm hle (le_of_not_gt fun t ↦ h (hlt.mp t)),
    fun h hc ↦ ((hlt.mpr hc).ne h)⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
