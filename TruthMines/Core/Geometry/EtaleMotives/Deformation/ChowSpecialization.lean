/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.PrincipalSupportChow
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.SupportedTimeSpecialization
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.Finiteness
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.TorusChowDimension

/-! # Specialization from the punctured deformation to the actual normal cone
The Chow groups below are integral and the time-zero pullback kills rational equivalence
on the punctured family, not only cycles pushed from time zero. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
section Open
variable {F : Type u} [Field F] {X U : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian U]
  (base : X ⟶ Spec (CommRingCat.of F)) [LocallyOfFiniteType base] (j : U ⟶ X) [IsOpenImmersion j]
  (t : Γ(X,⊤))
local notation "hO" => scalarLineRankOne (X := X)
local notation "v" => scalarLineSection t
local notation "ι" => sectionZeroImmersion hO v

/-- The localization construction on a punctured family has an integral source Chow group,
and is determined on every lift across the open complement. -/
def openPrincipalChowSpecialization (hc : Set.range (ι) = (Set.range j)ᶜ)
    (δ : CycleDimensionFunction X) (n : ℤ) :
    ChowGroup (δ.onOpen j) (n+1) →+ ChowGroup (δ.onClosed (ι)) n :=
  ChowGroup.lift (δ.onOpen j) (n+1) (openSectionCycleSpecialization j hO v δ n) (by
    intro W hw f hf
    let c := W.divisorInDegree (δ.onOpen j) (n+1) hw f
    have h : IsRationalGenerator (δ.onOpen j) (n+1) c := ⟨W,hw,f,hf,rfl⟩
    obtain ⟨d,⟨V,hv,g,hg,e⟩,hr⟩ := openGradedRestrict_lift_generator j δ (n+1) h
    change openSectionCycleSpecialization j hO v δ n c = 0
    rw [← hr,openSectionCycleSpecialization_restrict j hO v hc (schemeUnitPullback (ι)).symm,e]
    exact SingularTame.scalarSupportCap_principal t base δ n V hv (Units.mk0 g hg))

@[simp] theorem openPrincipalChowSpecialization_mk (hc : Set.range (ι) = (Set.range j)ᶜ)
    (δ : CycleDimensionFunction X) (n : ℤ) (c : degreeCycles (δ.onOpen j) (n+1)) :
    openPrincipalChowSpecialization base j t hc δ n (QuotientAddGroup.mk c) = openSectionCycleSpecialization j hO v δ n c := rfl

theorem openPrincipalChowSpecialization_restrict (hc : Set.range (ι) = (Set.range j)ᶜ)
    (δ : CycleDimensionFunction X) (n : ℤ) (c : ChowGroup δ (n+1)) :
    openPrincipalChowSpecialization base j t hc δ n (openChowRestrict j δ (n+1) c) =
      SingularTame.principalSupportChowCap t base δ n c := by
  induction c using QuotientAddGroup.induction_on with
  | _ c => exact openSectionCycleSpecialization_restrict j hO v hc (schemeUnitPullback (ι)).symm δ n c
end Open

namespace NormalDeformation
variable {F : Type u} [Field F] {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
  (base : X ⟶ Spec (CommRingCat.of F)) [LocallyOfFiniteType base] (I : X.IdealSheafData)
local notation "T" => globalDeformation I
local notation "C" => globalNormalCone I
local notation "ιC" => globalConeInclusion I
local notation "U" => pullback base (torusBase F)
local notation "j" => productInclusion I base
local notation "s" => scalarLineSection (timeSection I)
local notation "hO" => scalarLineRankOne (X := T)
local notation "ιD" => sectionZeroImmersion hO s

local instance totalNoeth : AlgebraicGeometry.IsNoetherian T := by
  have := LocallyOfFiniteType.isLocallyNoetherian (globalToOriginal I)
  have : CompactSpace T := (quasiCompact_iff_compactSpace (globalToOriginal I)).mp inferInstance
  exact {}

local instance : AlgebraicGeometry.IsNoetherian C := noetherian_of_immersion (ιC)
local instance productNoeth : AlgebraicGeometry.IsNoetherian U := productNoetherian (⊥ : X.IdealSheafData) base

omit [LocallyOfFiniteType base] in
theorem zero_range_product : Set.range (ιD) = (Set.range (j))ᶜ := by
  rw [← coneTimeZeroIso_inv_fac I]
  change Set.range (((ιC) : _ → _) ∘ ((coneTimeZeroIso I).inv : _ → _)) = _
  rw [Set.range_comp,(coneTimeZeroIso I).inv.surjective.range_eq,Set.image_univ]
  exact cone_range_product_complement I base

/-- Integral specialization from the actual punctured product to the actual global normal
cone of an arbitrary closed subscheme of a finite-type scheme over any field. -/
def productChowSpecialization (δ : CycleDimensionFunction T) (n : ℤ) :
    ChowGroup (δ.onOpen (j)) (n+1) →+ ChowGroup (δ.onClosed (ιC)) n :=
  (toConeChow I δ n).comp (openPrincipalChowSpecialization (globalToOriginal I ≫ base) (j)
    (timeSection I) (zero_range_product base I) δ n)

@[simp] theorem productChowSpecialization_mk (δ : CycleDimensionFunction T) (n : ℤ)
    (c : degreeCycles (δ.onOpen (j)) (n+1)) :
    productChowSpecialization base I δ n (QuotientAddGroup.mk c) = productCycleSpecialization I base δ n c := rfl

/-- Any Chow lift on the whole deformation computes the specialization, with equality
in the normal cone itself. -/
theorem productChowSpecialization_restrict (δ : CycleDimensionFunction T) (n : ℤ) (c : ChowGroup δ (n+1)) :
    productChowSpecialization base I δ n (openChowRestrict (j) δ (n+1) c) =
      toConeChow I δ n (SingularTame.principalSupportChowCap (timeSection I) (globalToOriginal I ≫ base) δ n c) := by
  apply congrArg ((toConeChow I δ n) : _ → _)
  exact openPrincipalChowSpecialization_restrict _ _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem productInclusion_toOriginal : (j) ≫ globalToOriginal I = pullback.fst base (torusBase F) := by
  change ((puncturedProductIso base I).inv ≫ _) ≫ _ = _
  rw [Category.assoc]
  change (puncturedProductIso base I).inv ≫ puncturedToX base I = _
  rw [← puncturedProductIso_fst, Iso.inv_hom_id_assoc]

local notation "sT" => globalToOriginal I ≫ base
local notation "Δ" => CycleDimensionFunction.ofField (sT)
local notation "π" => pullback.fst base (torusBase F)

/-- Pull the class on the original scheme back to the actual product with the torus;
in particular this is the ordinary flat Chow pullback, with no dimension hypothesis. -/
def pullToPunctured (n : ℤ) :
    ChowGroup (.ofField base) n →+ ChowGroup ((Δ).onOpen (j)) (n+1) := by
  rw [ofField_onOpen]
  exact fieldFlatChowPull (π) base ((j) ≫ sT) (by rw [← Category.assoc,productInclusion_toOriginal])
    (productProjection_pureOne F base) n (n+1) rfl

/-- Change only the grading presentation on the target: at every point of the cone
the dimension restricted from the deformation equals its intrinsic residue-field dimension. -/
def intrinsicConeGrading (n : ℤ) :
    ChowGroup ((Δ).onClosed (ιC)) n →+ ChowGroup (.ofField ((ιC) ≫ sT)) n := by
  rw [ofField_onClosed]
  exact AddMonoidHom.id _

/-- Fulton, Intersection Theory, §5.2. The specialization CH_n(X) → CH_n(C_Z X)
for every closed subscheme Z of a finite type scheme over a field. Neither the
center nor the ambient scheme is assumed reduced, smooth or equidimensional. -/
def specializationToNormalCone (n : ℤ) :
    ChowGroup (.ofField base) n →+ ChowGroup (.ofField ((ιC) ≫ sT)) n :=
  (intrinsicConeGrading base I n).comp ((productChowSpecialization base I (Δ) n).comp (pullToPunctured base I n))

/-- Intersect an ambient Chow class with the time-zero Cartier divisor, as a
class supported on the geometric normal cone with its intrinsic field grading. -/
def specializeAmbientClass (n : ℤ) :
    ChowGroup (Δ) (n+1) →+ ChowGroup (.ofField ((ιC) ≫ sT)) n :=
  (intrinsicConeGrading base I n).comp ((toConeChow I (Δ) n).comp
    (SingularTame.principalSupportChowCap (timeSection I) (sT) (Δ) n))

/-- Fulton's lift prescription: *every* lift of the flat pullback computes the
same specialization in the Chow group of the cone, not only its pushforward. -/
theorem specializationToNormalCone_of_lift (n : ℤ) (a : ChowGroup (.ofField base) n)
    (b : ChowGroup (Δ) (n+1))
    (hb : openChowRestrict (j) (Δ) (n+1) b = pullToPunctured base I n a) :
    specializationToNormalCone base I n a = specializeAmbientClass base I n b := by
  rw [specializationToNormalCone,specializeAmbientClass,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,← hb,
    productChowSpecialization_restrict]

/-- Existence of a lift in the integral Chow group of the *whole* deformation,
together with the value of the specialization inside the normal cone. -/
theorem specializationToNormalCone_exists_lift (n : ℤ) (a : ChowGroup (.ofField base) n) :
    ∃ b : ChowGroup (Δ) (n+1), openChowRestrict (j) (Δ) (n+1) b = pullToPunctured base I n a ∧
      specializationToNormalCone base I n a = specializeAmbientClass base I n b := by
  obtain ⟨b,hb⟩ := openChowRestrict_surjective (j) (Δ) (n+1) (pullToPunctured base I n a)
  exact ⟨b,hb,specializationToNormalCone_of_lift base I n a b hb⟩

/-- A cycle representative on the punctured product specializes by taking the
closures of its irreducible components and cutting them by the actual parameter. -/
theorem specializationToNormalCone_of_productRepresentative (n : ℤ) (a : ChowGroup (.ofField base) n)
    (b : degreeCycles ((Δ).onOpen (j)) (n+1))
    (hb : pullToPunctured base I n a = QuotientAddGroup.mk b) :
    specializationToNormalCone base I n a =
      intrinsicConeGrading base I n (productCycleSpecialization I base (Δ) n b) := by
  rw [specializationToNormalCone,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,hb,
    productChowSpecialization_mk]

end NormalDeformation
end TruthMines.Core.Geometry.EtaleMotives
