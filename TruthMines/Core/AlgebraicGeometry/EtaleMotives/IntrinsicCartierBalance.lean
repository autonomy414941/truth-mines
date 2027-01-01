/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SupportedSurfaceBalance
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SurfaceFractionModels

/-! # Horizontal Cartier multiplicities balanced by vertical functions on singular algebraic surfaces -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
attribute [local instance] FractionRing.liftAlgebra
set_option backward.isDefEq.respectTransparency false
universe u
variable {A B K L : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsDomain A] [IsDomain B]
  [FaithfulSMul A B] [Module.Finite A B] [IsNoetherianRing B] [IsIntegrallyClosed B]
  [Field K] [Algebra B K] [IsFractionRing B K] [Field L] [Algebra B L] [IsFractionRing B L]

/-- Changing the common rational field model preserves the full downstairs residue. -/
theorem symbol_fraction_model (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1)
    (e : K ≃ₐ[B] L) (x y : Kˣ) :
    symbol (B := B) p hp (Units.map e.toMonoidHom x) (Units.map e.toMonoidHom y) =
      symbol (B := B) p hp x y := by
  simp only [symbol,DivisorTame.symbol_fraction_model]

variable [IsLocalRing A] [IsNoetherianRing A]
/-- The length order on the curve also sees the same tame function after field-model change. -/
theorem flag_fraction_model (hd : ringKrullDim A = 2) (p : PrimeSpectrum A)
    (e : K ≃ₐ[B] L) (x y : Kˣ) :
    flag (B := B) hd p (Units.map e.toMonoidHom x) (Units.map e.toMonoidHom y) =
      flag (B := B) hd p x y := by
  by_cases hp : p.asIdeal.height = 1
  · simp only [flag,dif_pos hp]
    exact congrArg (DivisorTame.residueOrder p hp hd) (symbol_fraction_model p hp e x y)
  · simp [flag,hp]

variable [Algebra A K] [IsFractionRing A K] [IsScalarTower A B K]

/-- Exact local divisor identity for a finite birational normal model and the
*same* rational function on both schemes: there is no extraneous norm degree on the left. -/
theorem birational_principal_balance (hd : ringKrullDim A = 2) (a : A) (g x : Kˣ)
    (hg : (g : K) = algebraMap A K a) :
    (∑ᶠ p : PrimeSpectrum A, if p.asIdeal.height = 1 ∧ a ∉ p.asIdeal then
      ((Spec (CommRingCat.of A)).ord (ChowPush.affineRatFunction (CommRingCat.of A)
        ((FractionRing.algEquiv A K).symm (x : K))) p) *
      ((Ring.ord (A ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal a)).toNat : ℤ) else 0) =
    -(∑ᶠ p : PrimeSpectrum A, if a ∈ p.asIdeal then flag (B := B) hd p g x else 0) := by
  classical
  let e := (FractionRing.algEquiv B K).symm
  let J := Units.map e.toMonoidHom
  have hg' : (J g : FractionRing B) = algebraMap B (FractionRing B) (algebraMap A B a) := by
    change e (g : K) = _
    rw [hg,IsScalarTower.algebraMap_apply A B K,e.commutes]
  have H := supported_principal_balance (B := B) hd a (J g) (J x) hg'
  have hn : Algebra.norm (FractionRing A) (J x : FractionRing B) =
      (FractionRing.algEquiv A K).symm (x : K) := norm_in_common_fraction_field (B := B) (x : K)
  rw [hn] at H
  simpa only [J,flag_fraction_model] using H


open TruthMines.Core.RingTheory.FiniteNormalization

/-- For a genuinely algebraic local surface this balance is intrinsic. The vertical
terms use its canonical normalized residue, and the rational function on the
horizontal branches belongs to the original fraction field. -/
theorem intrinsic_principal_balance (k R F : Type u) [Field k] [CommRing R] [IsDomain R]
    [IsLocalRing R] [Algebra k R] [Algebra.EssFiniteType k R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (hd : ringKrullDim R = 2) (a : R) (z : Fˣ) (ha : a ≠ 0) :
    let g := Units.mk0 (algebraMap R F a) ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr ha)
    letI : IsNoetherianRing R := Algebra.EssFiniteType.isNoetherianRing k R
    (∑ᶠ p : PrimeSpectrum R, if p.asIdeal.height = 1 ∧ a ∉ p.asIdeal then
      ((Spec (CommRingCat.of R)).ord (ChowPush.affineRatFunction (CommRingCat.of R)
        ((FractionRing.algEquiv R F).symm (z : F))) p) *
      ((Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal a)).toNat : ℤ) else 0) =
    -(∑ᶠ p : PrimeSpectrum R, if a ∈ p.asIdeal then surfaceFlag k R hd p g z else 0) := by
  let D := integralClosure R F
  letI : Module.Finite R D := finite_normalization_essentiallyFiniteType k R F F
  letI : IsNoetherianRing R := Algebra.EssFiniteType.isNoetherianRing k R
  letI : IsNoetherianRing D := IsNoetherianRing.of_finite R D
  letI : IsIntegrallyClosed D := integralClosure.isIntegrallyClosedOfFiniteExtension F
  letI : IsFractionRing D F := integralClosure.isFractionRing_of_finite_extension F F
  exact birational_principal_balance (B := D) hd a _ z rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
