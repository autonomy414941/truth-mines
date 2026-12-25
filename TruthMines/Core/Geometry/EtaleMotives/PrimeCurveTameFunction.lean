/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.IntrinsicTameRestriction
public import TruthMines.Core.Geometry.EtaleMotives.GeometricSurfaceBalance

/-! # A single rational tame function on each geometric prime curve -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing Order
namespace TruthMines.Core.Geometry.EtaleMotives.SingularTame
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The residue field of the maximal *prime* in a local ring is its own ordinary residue field. -/
def closedResidueModel (S : Type*) [CommRing S] [IsLocalRing S] :
    (maximalIdeal S).ResidueField ≃+* ResidueField S :=
  (RingEquiv.ofBijective (algebraMap (S ⧸ maximalIdeal S) (maximalIdeal S).ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField _)).symm

theorem closedResidueModel_map {S : Type*} [CommRing S] [IsLocalRing S] (a : S) :
    closedResidueModel S (algebraMap S (maximalIdeal S).ResidueField a) = residue S a := by
  apply (closedResidueModel S).symm.injective
  rw [RingEquiv.symm_apply_apply]
  exact IsScalarTower.algebraMap_apply S (S ⧸ maximalIdeal S) (maximalIdeal S).ResidueField a

variable (k : Type u) {A S K : Type u} [Field k] [CommRing A] [CommRing S] [IsDomain A] [IsDomain S]
  [IsLocalRing S] [Algebra A S] [Algebra k A] [Algebra k S] [Algebra.EssFiniteType k A] [Algebra.EssFiniteType k S]
  [Field K] [Algebra A K] [IsFractionRing A K] [Algebra S K] [IsFractionRing S K] [IsScalarTower A S K]

def closedTameFunction (S K : Type u) [CommRing S] [IsDomain S] [IsLocalRing S]
    [Algebra k S] [Algebra.EssFiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K]
    (h : (maximalIdeal S).height = 1) (x y : Kˣ) : (ResidueField S)ˣ :=
  Units.map (closedResidueModel S).toMonoidHom (surfaceSymbol k S ⟨maximalIdeal S,inferInstance⟩ h x y)

/-- The canonical diagram at a prime of the original local surface. In particular the
right-hand side only refers to the single height-one local ring. -/
theorem prime_restriction_to_closed_function (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1)
    [IsLocalization.AtPrime S p.asIdeal] (x y : Kˣ) (hS : (maximalIdeal S).height = 1) :
    ∃ e : p.asIdeal.ResidueField ≃+* ResidueField S,
      (∀ a : A, e (algebraMap A p.asIdeal.ResidueField a) = residue S (algebraMap A S a)) ∧
      Units.map e.toMonoidHom (surfaceSymbol k A p hp x y) = closedTameFunction k S K hS x y := by
  let m : PrimeSpectrum S := ⟨maximalIdeal S,inferInstance⟩
  let p₀ := m.comap (algebraMap A S)
  have he : p₀ = p := PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal S p.asIdeal)
  have H (q : PrimeSpectrum A) (h : p₀ = q) (hq : q.asIdeal.height = 1) :
      ∃ e : q.asIdeal.ResidueField ≃+* ResidueField S,
        (∀ a : A, e (algebraMap A q.asIdeal.ResidueField a) = residue S (algebraMap A S a)) ∧
        Units.map e.toMonoidHom (surfaceSymbol k A q hq x y) = closedTameFunction k S K hS x y := by
    subst q
    let e := DivisorTame.modelResidueEquiv p.asIdeal.primeCompl m
    refine ⟨e.trans (closedResidueModel S),?_,?_⟩
    · intro a
      change closedResidueModel S (e (algebraMap A p₀.asIdeal.ResidueField a)) = _
      rw [show e (algebraMap A p₀.asIdeal.ResidueField a) = _ from DivisorTame.modelResidueEquiv_map _ m a]
      exact closedResidueModel_map _
    · exact congrArg (Units.map (closedResidueModel S).toMonoidHom)
        (intrinsic_symbol_localization (k := k) (A := A) p.asIdeal.primeCompl m hS x y)
  exact H p he hp

end TruthMines.Core.Geometry.EtaleMotives.SingularTame
