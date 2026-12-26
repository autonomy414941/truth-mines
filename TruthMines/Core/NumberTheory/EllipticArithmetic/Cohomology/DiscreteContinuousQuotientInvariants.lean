/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteContinuousDerived
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.QuotientDerivedInvariants
public import TruthMines.Core.CategoryTheory.RestrictedAdjunction

/-! The genuine restriction, inflation, and quotient invariant functors
on the abelian categories of discrete continuous representations. -/

@[expose] public noncomputable section

open CategoryTheory Limits Representation
open TruthMines.Core.CategoryTheory.RestrictedAdjunction
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

theorem discreteContinuous_restrict_prop (f : H →ₜ* G) (A : Rep.{0} ℤ G)
    (h : discreteContinuousRepProperty G A) :
    discreteContinuousRepProperty H ((Rep.resFunctor f.toMonoidHom).obj A) := by
  intro a
  exact (h a).comp_continuous f.continuous

/-- Restriction of an actual continuous discrete representation along
a continuous group homomorphism, retaining its underlying module. -/
abbrev discreteContinuousRestrict (f : H →ₜ* G) :
    DiscreteContinuousRep G ⥤ DiscreteContinuousRep H :=
  restrictedFunctor (discreteContinuousRepProperty G) (discreteContinuousRepProperty H)
    (Rep.resFunctor f.toMonoidHom) (discreteContinuous_restrict_prop f)

instance discreteContinuousRestrictAdditive (f : H →ₜ* G) : (discreteContinuousRestrict f).Additive where
  map_add := by
    intros
    apply ObjectProperty.hom_ext
    exact (Rep.resFunctor f.toMonoidHom).map_add

instance discreteContinuousRestrictPreservesFiniteLimits (f : H →ₜ* G) : PreservesFiniteLimits (discreteContinuousRestrict f) := by
  let I := discreteContinuousInclusion H
  let _ : PreservesFiniteLimits (discreteContinuousRestrict f ⋙ I) :=
    inferInstanceAs (PreservesFiniteLimits (discreteContinuousInclusion G ⋙
      Rep.resFunctor f.toMonoidHom))
  exact preservesFiniteLimits_of_reflects_of_preserves _ I

instance discreteContinuousRestrictPreservesFiniteColimits (f : H →ₜ* G) : PreservesFiniteColimits (discreteContinuousRestrict f) := by
  let I := discreteContinuousInclusion H
  let _ : PreservesFiniteColimits (discreteContinuousRestrict f ⋙ I) :=
    inferInstanceAs (PreservesFiniteColimits (discreteContinuousInclusion G ⋙
      Rep.resFunctor f.toMonoidHom))
  exact preservesFiniteColimits_of_reflects_of_preserves _ I

section Normal

variable (N : Subgroup G) [N.Normal]

abbrev discreteContinuousSubgroupRestrict :
    DiscreteContinuousRep G ⥤ DiscreteContinuousRep N :=
  discreteContinuousRestrict ⟨N.subtype, continuous_subtype_val⟩

abbrev discreteContinuousInflation :
    DiscreteContinuousRep (G ⧸ N) ⥤ DiscreteContinuousRep G :=
  discreteContinuousRestrict ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩

/-- The actual normal-subgroup invariants with the native quotient
action. The orbit maps factor through the topological quotient. -/
abbrev discreteContinuousQuotientInvariants :
    DiscreteContinuousRep G ⥤ DiscreteContinuousRep (G ⧸ N) :=
  restrictedFunctor (discreteContinuousRepProperty G)
    (discreteContinuousRepProperty (G ⧸ N))
    (Rep.quotientToInvariantsFunctor ℤ N)
    (fun A h => quotient_orbit_locallyConstant A N h)

instance discreteContinuousQuotientInvariantsAdditive : (discreteContinuousQuotientInvariants N).Additive where
  map_add := by
    intros
    apply ObjectProperty.hom_ext
    exact (Rep.quotientToInvariantsFunctor ℤ N).map_add

/-- Inflation and quotient invariants retain the classical adjunction
in the full discrete continuous coefficient categories. -/
def discreteContinuousQuotientInvariantsAdjunction :
    discreteContinuousInflation N ⊣ discreteContinuousQuotientInvariants N :=
  restrictedAdjunction _ _ (quotientInvariantsAdjunction (k := ℤ) N)
    (discreteContinuous_restrict_prop ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩)
    (fun A h => quotient_orbit_locallyConstant A N h)

instance discreteContinuousQuotientInvariantsRightAdjoint : (discreteContinuousQuotientInvariants N).IsRightAdjoint :=
  (discreteContinuousQuotientInvariantsAdjunction N).isRightAdjoint

/-- Exact inflation implies that quotient invariants preserve injectives. -/
instance discreteContinuousQuotientInvariantsPreservesInjectives : (discreteContinuousQuotientInvariants N).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (discreteContinuousQuotientInvariantsAdjunction N)

/-- Forgetting the quotient action gives the genuine invariants of
the restricted module. -/
def discreteContinuousQuotientInvariantsForgetIso :
    discreteContinuousQuotientInvariants N ⋙ discreteContinuousForget (G ⧸ N) ≅
      discreteContinuousSubgroupRestrict N ⋙ discreteContinuousInvariants N :=
  Iso.refl _

/-- Taking invariants twice is precisely the original invariants
functor, by the adopted native algebraic comparison. -/
def discreteContinuousTotalInvariantsIso :
    discreteContinuousQuotientInvariants N ⋙ discreteContinuousInvariants (G ⧸ N) ≅
      discreteContinuousInvariants G :=
  Functor.isoWhiskerLeft (discreteContinuousInclusion G) (totalInvariantsIso (k := ℤ) N)

end Normal

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
