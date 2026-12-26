/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.InductionCosetDecomposition
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import TruthMines.Core.CategoryTheory.DerivedExactPostcomposition

/-! The ordinary quotient-invariants functor of a normal subgroup
is the right adjoint of inflation. Its derived objects carry the
actual quotient-group action; on underlying modules they compute
the derived subgroup-invariant functors. -/

@[expose] public noncomputable section

open CategoryTheory Limits Representation

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] (N : Subgroup G) [N.Normal]

set_option backward.isDefEq.respectTransparency false

/-- Modules over the actual group algebra have enough injectives;
transport this along Mathlib's representation equivalence. -/
instance nativeRepEnoughInjectives : EnoughInjectives (Rep.{u} k G) :=
  EnoughInjectives.of_equivalence (Rep.equivalenceModuleMonoidAlgebra (k := k) (G := G)).functor

instance quotientInvariantsAdditive :
    (Rep.quotientToInvariantsFunctor.{u} k N).Additive where
  map_add := by
    intro X Y f g
    ext x
    rfl

/-- Inflation of a quotient representation has trivial action by
the normal subgroup. Thus its entire underlying module maps to
the native subgroup-invariant submodule. -/
def quotientInvariantsUnit (A : Rep.{u} k (G ⧸ N)) :
    A ⟶ (Rep.quotientToInvariantsFunctor.{u} k N).obj
      ((Rep.resFunctor (k := k) (QuotientGroup.mk' N)).obj A) :=
  Rep.ofHom ⟨LinearMap.id.codRestrict _ (fun a s => by
    change A.ρ (QuotientGroup.mk' N (s : G)) a = a
    have hs : QuotientGroup.mk' N (s : G) = 1 := (QuotientGroup.eq_one_iff (s : G)).2 s.property
    rw [hs, map_one]
    rfl), fun q => QuotientGroup.induction_on q fun g => by
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      rfl⟩

/-- Inflation is left adjoint to the existing quotient-invariants
functor, with counit the actual subgroup-invariant inclusion. -/
def quotientInvariantsAdjunction :
    Rep.resFunctor (k := k) (QuotientGroup.mk' N) ⊣ Rep.quotientToInvariantsFunctor.{u} k N where
  unit :=
    { app := fun A => quotientInvariantsUnit N A
      naturality := by intro A B f; ext a; apply Subtype.ext; rfl }
  counit :=
    { app := fun A => Rep.ofHom (A.ρ.quotientToInvariants_lift N)
      naturality := by intro A B f; ext a; rfl }
  left_triangle_components := by intro A; ext a; rfl
  right_triangle_components := by intro A; ext a; apply Subtype.ext; rfl

instance quotientInvariantsRightAdjoint :
    (Rep.quotientToInvariantsFunctor.{u} k N).IsRightAdjoint :=
  (quotientInvariantsAdjunction (k := k) N).isRightAdjoint

instance quotientInvariantsPreservesInjectives :
    (Rep.quotientToInvariantsFunctor.{u} k N).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (quotientInvariantsAdjunction (k := k) N)

/-- Forgetting the quotient action returns exactly the invariant
module of the restricted representation. -/
def quotientInvariantsForgetIso :
    Rep.quotientToInvariantsFunctor.{u} k N ⋙ forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat k) ≅
      Rep.resFunctor N.subtype ⋙ Rep.invariantsFunctor k N :=
  Iso.refl _

/-- Taking invariants twice is exactly taking G-invariants: the
native quotient action on subgroup-invariants is used here. -/
def totalInvariantsIso :
    Rep.quotientToInvariantsFunctor.{u} k N ⋙ Rep.invariantsFunctor k (G ⧸ N) ≅
      Rep.invariantsFunctor k G :=
  NatIso.ofComponents (fun A => {
    hom := ModuleCat.ofHom {
      toFun := fun a => ⟨a.val.val, fun g => by
        have h := a.property (QuotientGroup.mk' N g)
        exact congrArg Subtype.val h⟩
      map_add' := by intro a b; rfl
      map_smul' := by intro c a; rfl }
    inv := ModuleCat.ofHom {
      toFun := fun a => ⟨⟨a.val, fun s => a.property s⟩, fun q =>
        QuotientGroup.induction_on q fun g => Subtype.ext (a.property g)⟩
      map_add' := by intro a b; rfl
      map_smul' := by intro c a; rfl }
    hom_inv_id := by ext a; rfl
    inv_hom_id := by ext a; rfl }) (by intro A B f; ext a; rfl)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
