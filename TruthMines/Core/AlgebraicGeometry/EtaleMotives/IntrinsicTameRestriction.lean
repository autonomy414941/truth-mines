/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SurfaceTameOpenRestriction
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SurfaceTameReciprocity
public import Mathlib.RingTheory.Localization.Integral

/-! # Canonical normalization and tame residues commute with arbitrary open restriction -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
open TruthMines.Core.RingTheory.FiniteNormalization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k A S K : Type u} [Field k] [CommRing A] [CommRing S] [IsDomain A] [IsDomain S]
  [Algebra A S] [Algebra k A] [Algebra k S] [Algebra.EssFiniteType k A] [Algebra.EssFiniteType k S]
  [Field K] [Algebra A K] [IsFractionRing A K] [Algebra S K] [IsFractionRing S K] [IsScalarTower A S K]
variable (M : Submonoid A) [IsLocalization M S]

/-- The first boundary of the *canonical* normalization agrees under localization,
including all branches and inseparability. Neither side is supplied with a normal model. -/
theorem intrinsic_symbol_localization (p : PrimeSpectrum S) (hp : p.asIdeal.height = 1) (x y : Kˣ) :
    let q := p.comap (algebraMap A S)
    let hq : q.asIdeal.height = 1 := (IsLocalization.height_under M p.asIdeal).trans hp
    Units.map (DivisorTame.modelResidueEquiv M p).toMonoidHom
      (surfaceSymbol k A q hq x y) = surfaceSymbol k S p hp x y := by
  let B := integralClosure A K
  let T := integralClosure S K
  let j : B →+* T := {
    toFun := fun x ↦ ⟨x.val, x.property.tower_top⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl }
  letI : Algebra B T := j.toAlgebra
  have hj (a : A) : algebraMap B T (algebraMap A B a) = algebraMap S T (algebraMap A S a) := by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply A S K a
  letI : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq fun a ↦ by
    apply Subtype.ext
    change algebraMap T K (algebraMap A T a) = algebraMap A K a
    exact (IsScalarTower.algebraMap_apply A T K a).symm
  letI : IsScalarTower B T K := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsLocalization (Algebra.algebraMapSubmonoid K M) K := IsLocalization.self (by
    rintro _ ⟨a,ha,rfl⟩
    rw [IsScalarTower.algebraMap_apply A S K]
    exact (IsLocalization.map_units S ⟨a,ha⟩).map (algebraMap S K))
  letI : IsLocalization (Algebra.algebraMapSubmonoid B M) T :=
    IsLocalization.integralClosure (S := K) (Rf := S) (Sf := K) M
  letI : Module.Finite A B := finite_normalization_essentiallyFiniteType k A K K
  letI : Module.Finite S T := finite_normalization_essentiallyFiniteType k S K K
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing k A
  letI : IsNoetherianRing S := Algebra.EssFiniteType.isNoetherianRing k S
  letI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  letI : IsNoetherianRing T := IsNoetherianRing.of_finite S T
  letI : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension K
  letI : IsIntegrallyClosed T := integralClosure.isIntegrallyClosedOfFiniteExtension K
  letI : IsFractionRing B K := integralClosure.isFractionRing_of_finite_extension K K
  letI : IsFractionRing T K := integralClosure.isFractionRing_of_finite_extension K K
  exact localization_symbol (B := B) (T := T) M hj p hp x y

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
