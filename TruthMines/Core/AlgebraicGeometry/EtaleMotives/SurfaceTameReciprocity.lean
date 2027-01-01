/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteSurfaceTameReciprocity
public import TruthMines.Core.RingTheory.FiniteNormalization.LocalNormalization

/-! # Two-dimensional tame residue reciprocity on an arbitrary algebraic surface

For a two-dimensional local domain essentially of finite type over any field,
normalize in its genuine fraction field and take the product of the branch
residue norms at each divisor. Then the sum of the orders on the singular
divisors vanishes. Finite normalization, finite residue degrees and
normality of the upstairs rings are *conclusions*, not inputs. This gives
the local-domain case of Stacks 0EAX in this setting; the first boundary is
defined by the finite-normalization formula of 0EAT. -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
open TruthMines.Core.RingTheory.FiniteNormalization
set_option backward.isDefEq.respectTransparency false
universe u
variable (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.EssFiniteType k A]
variable {K : Type u} [Field K] [Algebra A K] [IsFractionRing A K]

/-- The native tame residue on an algebraic prime curve. This uses the full
canonical integral closure rather than a supplied finite normal model. -/
def surfaceSymbol (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1) (x y : Kˣ) :
    p.asIdeal.ResidueFieldˣ := by
  let B := integralClosure A K
  letI : Module.Finite A B := finite_normalization_essentiallyFiniteType k A K K
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing k A
  letI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  letI : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension K
  letI : IsFractionRing B K := integralClosure.isFractionRing_of_finite_extension K K
  exact symbol (B := B) p hp x y

variable [IsLocalRing A]

/-- The successive residue at one prime divisor of a possibly singular surface,
zero by convention at points of other codimensions. -/
def surfaceFlag (hd : ringKrullDim A = 2) (p : PrimeSpectrum A) (x y : Kˣ) : ℤ := by
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing k A
  exact if h : p.asIdeal.height = 1 then DivisorTame.residueOrder p h hd (surfaceSymbol k A p h x y) else 0

/-- Only finitely many prime divisors contribute to the canonical reciprocity sum. -/
theorem surfaceFlag_finite (hd : ringKrullDim A = 2) (x y : Kˣ) :
    (Function.support (fun p ↦ surfaceFlag k A hd p x y)).Finite := by
  let B := integralClosure A K
  letI : Module.Finite A B := finite_normalization_essentiallyFiniteType k A K K
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing k A
  letI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  letI : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension K
  letI : IsFractionRing B K := integralClosure.isFractionRing_of_finite_extension K K
  exact finite_flag_support (B := B) hd x y

/-- Kato's two-dimensional reciprocity for local domains essentially of finite
type over a field: no excellence witness, finite normalization instance,
separability of the residue extensions, or resolution of singularities required. -/
theorem surface_reciprocity (hd : ringKrullDim A = 2) (x y : Kˣ) :
    (∑ᶠ p : PrimeSpectrum A, surfaceFlag k A hd p x y) = 0 := by
  let B := integralClosure A K
  letI : Module.Finite A B := finite_normalization_essentiallyFiniteType k A K K
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing k A
  letI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  letI : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension K
  letI : IsFractionRing B K := integralClosure.isFractionRing_of_finite_extension K K
  exact finsum_normed_orders_eq_zero (B := B) hd x y

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
