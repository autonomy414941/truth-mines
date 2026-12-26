/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Order.Filter.Finite

/-! Discrete continuous representations form the full subcategory
of genuine integral representations with locally constant orbit maps.
It is abelian, with exact inclusion and exact forgetful functor. -/

@[expose] public noncomputable section

open CategoryTheory Limits Filter Representation

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable (G : Type u) [Group G] [TopologicalSpace G]

set_option backward.isDefEq.respectTransparency false

/-- The actual discrete-continuous object property: continuity is
locally constant orbit maps into the underlying discrete modules. -/
abbrev discreteContinuousRepProperty : ObjectProperty (Rep.{u} ℤ G) :=
  fun A => ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)

/-- The full category of discrete continuous integral G-modules. -/
abbrev DiscreteContinuousRep := (discreteContinuousRepProperty G).FullSubcategory

instance discreteContinuousContainsZero : (discreteContinuousRepProperty G).ContainsZero where
  exists_zero := by
    let Z : Rep.{u} ℤ G := Rep.of (Representation.trivial ℤ G (PUnit.{u+1}))
    have hz : IsZero Z := (Rep.isZero_iff Z).2 inferInstance
    letI : Subsingleton Z.V := (Rep.isZero_iff Z).1 hz
    refine ⟨Z,hz,fun a => ?_⟩
    have he : (fun g : G => Z.ρ g a) = fun _ => a := funext (fun _ => Subsingleton.elim _ _)
    rw [he]
    exact IsLocallyConstant.const _

instance discreteContinuousClosedSubobjects : (discreteContinuousRepProperty G).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f hf hY := by
    intro a
    let l := Function.invFun (f.hom : X → Y)
    have hl := Function.leftInverse_invFun ((Rep.mono_iff_injective f).1 hf)
    have he : (fun g : G => X.ρ g a) = l ∘ (fun g : G => Y.ρ g (f.hom a)) := by
      funext g
      change X.ρ g a = l (Y.ρ g (f.hom a))
      rw [← Rep.hom_comm_apply f]
      exact (hl _).symm
    rw [he]
    exact (hY (f.hom a)).comp l

instance discreteContinuousClosedQuotients : (discreteContinuousRepProperty G).IsClosedUnderQuotients where
  prop_of_epi {X Y} f hf hX := by
    intro b
    obtain ⟨a,rfl⟩ := (Rep.epi_iff_surjective f).1 hf b
    have he : (fun g : G => Y.ρ g (f.hom a)) = f.hom ∘ (fun g : G => X.ρ g a) := by
      funext g
      exact (Rep.hom_comm_apply f g a).symm
    rw [he]
    exact (hX a).comp f.hom

instance discreteContinuousClosedFiniteLimits : (discreteContinuousRepProperty G).IsClosedUnderFiniteLimits where
  isClosedUnderLimitsOfShape J := {
    limitsOfShape_le := by
      rintro X ⟨p⟩ a
      apply (IsLocallyConstant.iff_eventually_eq _).2
      intro g
      have h : ∀ j : J, ∀ᶠ t in nhds g,
        (p.π.app j).hom (X.ρ t a) = (p.π.app j).hom (X.ρ g a) := by
        intro j
        have hj := p.prop_diag_obj j ((p.π.app j).hom a)
        filter_upwards [hj.eventually_eq g] with t ht
        exact (Rep.hom_comm_apply (p.π.app j) t a).trans
          (ht.trans (Rep.hom_comm_apply (p.π.app j) g a).symm)
      have h' := (Filter.eventually_all.2 h)
      filter_upwards [h'] with t ht
      let U := forget₂ (Rep.{u} ℤ G) (ModuleCat.{u} ℤ) ⋙ forget (ModuleCat.{u} ℤ)
      let e := Types.isLimitEquivSections (isLimitOfPreserves U p.isLimit)
      apply e.injective
      apply Subtype.ext
      funext j
      exact ht j }

instance discreteContinuousAbelian : Abelian (DiscreteContinuousRep G) := inferInstance

/-- The actual fully faithful inclusion of the continuous modules. -/
abbrev discreteContinuousInclusion : DiscreteContinuousRep G ⥤ Rep.{u} ℤ G :=
  (discreteContinuousRepProperty G).ι

instance discreteContinuousInclusionPreservesMonos :
    (discreteContinuousInclusion G).PreservesMonomorphisms :=
  (discreteContinuousRepProperty G).preservesMonomorphisms_ι_of_isNormalEpiCategory

instance discreteContinuousInclusionPreservesEpis :
    (discreteContinuousInclusion G).PreservesEpimorphisms :=
  (discreteContinuousRepProperty G).preservesEpimorphisms_ι_of_isNormalMonoCategory

instance discreteContinuousInclusionPreservesHomology :
    (discreteContinuousInclusion G).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

instance discreteContinuousInclusionPreservesFiniteColimits :
    PreservesFiniteColimits (discreteContinuousInclusion G) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- Forget the action, retaining the actual underlying integral module. -/
abbrev discreteContinuousForget : DiscreteContinuousRep G ⥤ ModuleCat.{u} ℤ :=
  discreteContinuousInclusion G ⋙ forget₂ (Rep.{u} ℤ G) (ModuleCat.{u} ℤ)

instance discreteContinuousForgetPreservesEpis :
    (discreteContinuousForget G).PreservesEpimorphisms := inferInstance

/-- The exact, faithful inclusion and the actual underlying module
detect monomorphisms as injective maps. -/
theorem discreteContinuous_mono_iff {A B : DiscreteContinuousRep G} (f : A ⟶ B) :
    Mono f ↔ Function.Injective f.hom.hom :=
  ⟨fun _ => (Rep.mono_iff_injective f.hom).1 (inferInstanceAs (Mono ((discreteContinuousInclusion G).map f))),
    fun h => (discreteContinuousInclusion G).mono_of_mono_map ((Rep.mono_iff_injective f.hom).2 h)⟩

theorem discreteContinuous_epi_iff {A B : DiscreteContinuousRep G} (f : A ⟶ B) :
    Epi f ↔ Function.Surjective f.hom.hom :=
  ⟨fun _ => (Rep.epi_iff_surjective f.hom).1 (inferInstanceAs (Epi ((discreteContinuousInclusion G).map f))),
    fun h => (discreteContinuousInclusion G).epi_of_epi_map ((Rep.epi_iff_surjective f.hom).2 h)⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
