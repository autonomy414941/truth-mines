/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.SerreUniformityAndTorsionBarriers.AbelianTorsionAndGaloisBarriers

/-!
# Named Questions and Frontier for Serre Uniformity and Abelian Torsion Barriers

This module registers the open conjectures and proved pure-kernel theorems for
`TruthMines.SerreUniformityAndTorsionBarriers`:

* `SerreUniformityConjecture` (**open**): Alpöge's formalization of Serre's uniformity
  conjecture (`LargeImageAbove`, `StrongUniformity`, `SerreUniformity`,
  `SerreUniformityRatAbove`).
* `AbelianTorsionConjecture` (**open**): Alpöge's formalization of the uniform torsion
  conjecture for abelian varieties and CM-field properties (`Torsion`, `CMFieldProperties`).
* `SL2GaloisTorsionIsogenyAndPerfectionBarriers` (**proved**): `SL(2, ZMod p)` has no nonzero
  fixed vector (`p ≥ 2`) and no invariant 1-dimensional subspace (`p` prime), excluding
  `F`-rational `p`-torsion and cyclic `p`-isogenies under `ContainsSpecialLinear W p`;
  and `SL(2, ZMod p)` equals its commutator subgroup for all primes `p ≥ 5`.
* `GaussianLatticeCMObstructionAndJ1728Family` (**proved**): every lattice endomorphism of a
  `PeriodPair` satisfies a monic quadratic equation over `ℤ` with negative discriminant when
  non-real; `gaussianPeriodPair` (`ℤ + ℤ i`) satisfies `g₃ = 0` and `g₂.re > 0` via 4-fold
  symmetry and axial/off-axis domination (`4 > 49/16`); and every curve `y² = x³ + a x`
  (`a : ℚ`, `a ≠ 0`) is elliptic and fails `WithoutComplexMultiplication`.
* `SerreRationalSpecializationAndPrimeExclusion` (**proved**): `StrongUniformity` and
  `SerreUniformity` specialize unconditionally at `F = ℚ` to `SerreUniformityRatAbove`, and
  `LargeImageAbove c` excludes `F`-rational `p`-torsion and cyclic `p`-isogenies for all
  primes `p > c * [F : ℚ]^4`.
* `AbelianEffectiveEpiTorsionCMReductionAndCyclotomicCM` (**proved**): `torsionCM_second_conjunct_of_first`
  unconditionally reduces `TorsionCM`'s `K`-rational torsion bound to its CM-fixed geometric
  torsion bound, and `cmFieldProperties_cyclotomic` proves the first conjunct of
  `CMFieldProperties` (`∀ ζ : Algebraic, IsOfFinOrder ζ → IsCM ζ`).
-/

set_option autoImplicit false

namespace TruthMines.SerreUniformityAndTorsionBarriers

open CategoryTheory AlgebraicGeometry MonObj NumberField Module WeierstrassCurve

open scoped Classical

/-! ## Open frontier questions -/

/-- Open frontier statement: Serre's uniformity conjecture across `ℚ` and number fields
(`SerreUniformityQuestion.Statement`). -/
@[open_question, search_keys "Serre uniformity" "elliptic curve" "Galois representation" "GL(2, F_p)"]
def SerreUniformityConjecture : Prop :=
  SerreUniformityQuestion.Statement

/-- Open frontier statement: uniform torsion conjecture for abelian varieties and CM-field
properties (`TorsionConjecture.Statement`). -/
@[open_question, search_keys "uniform torsion" "abelian variety" "CM field" "torsion conjecture"]
def AbelianTorsionConjecture : Prop :=
  TorsionConjecture.Statement

/-! ## Settled questions -/

/-- Proved theorem package: `SL(2, ZMod p)` Galois-action torsion/isogeny exclusions
and perfection for primes `p ≥ 5`. -/
@[open_question, search_keys "SL(2, ZMod p)" "ContainsSpecialLinear" "p-isogeny" "commutator subgroup"]
def SL2GaloisTorsionIsogenyAndPerfectionBarriers : Prop :=
  (∀ {F : Type} [Field F] (W : WeierstrassCurve F) {p : ℕ}, 2 ≤ p →
    SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear W p →
    ∀ P : SerreUniformityQuestion.GaloisImages.Points W, p • P = 0 →
      (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        SerreUniformityQuestion.GaloisImages.arithmeticAction W σ P = P) → P = 0) ∧
  (∀ {F : Type} [Field F] (W : WeierstrassCurve F) {p : ℕ} [Fact p.Prime],
    SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear W p →
    ∀ P : SerreUniformityQuestion.GaloisImages.Points W, P ≠ 0 → p • P = 0 →
      ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        ∀ c : ZMod p, SerreUniformityQuestion.GaloisImages.arithmeticAction W σ P ≠ c.val • P) ∧
  (∀ {p : ℕ} [Fact p.Prime], 5 ≤ p →
    ⁅(⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))),
      (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)))⁆ = ⊤)

theorem sl2GaloisTorsionIsogenyAndPerfectionBarriers_proved :
    SL2GaloisTorsionIsogenyAndPerfectionBarriers :=
  ⟨fun W _ hp hSL => containsSpecialLinear_implies_no_rational_p_torsion W hp hSL,
   fun W _ _ hSL => containsSpecialLinear_implies_no_rational_p_isogeny W hSL,
   fun hp => sl2_perfect_of_prime_five_le hp⟩

/-- Proved theorem package: quadratic-order CM multiplier obstruction, `g₃ = 0` and
`g₂.re > 0` for `gaussianPeriodPair`, and the infinite `j = 1728` non-CM failure family. -/
@[open_question, search_keys "gaussianPeriodPair" "j = 1728" "WithoutComplexMultiplication" "PeriodPair"]
def GaussianLatticeCMObstructionAndJ1728Family : Prop :=
  (∀ (L : PeriodPair) (α : ℂ), (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) →
    ∃ t n : ℤ, α ^ 2 - (t : ℂ) * α + (n : ℂ) = 0 ∧
      (α.im ≠ 0 → (t : ℝ) ^ 2 - 4 * (n : ℝ) < 0)) ∧
  gaussianPeriodPair.g₃ = 0 ∧
  0 < gaussianPeriodPair.g₂.re ∧
  (∀ a : ℚ, a ≠ 0 →
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, a, 0⟩
    W.IsElliptic ∧ ¬ SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication W)

theorem gaussianLatticeCMObstructionAndJ1728Family_proved :
    GaussianLatticeCMObstructionAndJ1728Family :=
  ⟨cm_multiplier_quadratic_order,
   gaussianPeriodPair_g₃_eq_zero,
   gaussianPeriodPair_g₂_re_pos,
   j1728_family_fails_withoutComplexMultiplication⟩

/-- Proved theorem package: rational specialization of `StrongUniformity` and `SerreUniformity`,
and explicit torsion-prime / isogeny-prime exclusion from `LargeImageAbove`. -/
@[open_question, search_keys "StrongUniformity" "SerreUniformityRatAbove" "LargeImageAbove"]
def SerreRationalSpecializationAndPrimeExclusion : Prop :=
  (SerreUniformityQuestion.StrongUniformity →
    SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 2 ^ 373)) ∧
  (SerreUniformityQuestion.SerreUniformity →
    SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 505008 * 2 ^ 120)) ∧
  (∀ {c : ℕ}, SerreUniformityQuestion.LargeImageAbove c →
    ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
      SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication W →
      ∀ p : ℕ, p.Prime → c * finrank ℚ F ^ 4 < p →
        (∀ P : SerreUniformityQuestion.GaloisImages.Points W, p • P = 0 →
          (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
            SerreUniformityQuestion.GaloisImages.arithmeticAction W σ P = P) → P = 0) ∧
        (∀ P : SerreUniformityQuestion.GaloisImages.Points W, P ≠ 0 → p • P = 0 →
          ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
            ∀ k : ZMod p,
              SerreUniformityQuestion.GaloisImages.arithmeticAction W σ P ≠ k.val • P))

theorem serreRationalSpecializationAndPrimeExclusion_proved :
    SerreRationalSpecializationAndPrimeExclusion :=
  ⟨strongUniformity_implies_serreUniformityRatAbove,
   serreUniformity_implies_serreUniformityRatAbove,
   fun hLarge => largeImageAbove_implies_rational_torsion_prime_bound hLarge⟩

/-- Proved theorem package: unconditional reduction of `TorsionCM`'s rational torsion bound
to its CM-fixed geometric torsion bound, and unconditional proof of `CMFieldProperties.1`. -/
@[open_question, search_keys "TorsionCM" "CMFieldProperties" "IsCM" "IsOfFinOrder"]
def AbelianEffectiveEpiTorsionCMReductionAndCyclotomicCM : Prop :=
  (∀ (K : TorsionConjecture.AbelianSetting.Ground) (X : ℕ)
      (A : TorsionConjecture.AbelianSetting.AbelianVariety K),
    {P : TorsionConjecture.TorsionPoints.GeometricPoint A | IsOfFinOrder P ∧
      ∀ s, (∀ x, TorsionConjecture.TorsionPoints.IsCM x → s x = x) →
        TorsionConjecture.TorsionPoints.arithmeticAction s P = P}.encard ≤ X →
    {P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ X) ∧
  (∀ ζ : TorsionConjecture.AbelianSetting.Algebraic,
    IsOfFinOrder ζ → TorsionConjecture.TorsionPoints.IsCM ζ)

theorem abelianEffectiveEpiTorsionCMReductionAndCyclotomicCM_proved :
    AbelianEffectiveEpiTorsionCMReductionAndCyclotomicCM :=
  ⟨fun _ X A hCM => torsionCM_second_conjunct_of_first X A hCM,
   cmFieldProperties_cyclotomic⟩

end TruthMines.SerreUniformityAndTorsionBarriers
