/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalSupportChow
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.SupportedTimeSpecialization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.Finiteness
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.TorusChowDimension

/-! # Specialization from the punctured deformation to the actual normal cone
The Chow groups below are integral and the time-zero pullback kills rational equivalence
on the punctured family, not only cycles pushed from time zero. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
section Open
variable {F : Type u} [Field F] {X U : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian U]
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

/-- Transport an integral Chow group along equality of dimension functions without
changing any cycle or modulus. -/
def specializationChowRegrade {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
    {δ η : CycleDimensionFunction X} (h : δ = η) (n : ℤ) : ChowGroup δ n →+ ChowGroup η n := by
  subst η
  exact AddMonoidHom.id _

theorem specializationChowRegrade_mk {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
    {δ η : CycleDimensionFunction X} (h : δ = η) (n : ℤ) (c : AlgebraicCycle X ℤ)
    (hc : c ∈ degreeCycles δ n) (hc' : c ∈ degreeCycles η n) :
    specializationChowRegrade h n (QuotientAddGroup.mk (⟨c,hc⟩ : degreeCycles δ n)) =
      QuotientAddGroup.mk (⟨c,hc'⟩ : degreeCycles η n) := by subst η; rfl

section HomLaws
variable {A B U V W G : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup U]
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup G]

/-- A specialization homomorphism together with its two evaluation rules, on
ambient lifts and on representatives of the punctured fibre. The geometric
construction supplies the maps and proves both rules, rather than taking a
specialization or a descent hypothesis as input. -/
structure SpecializationPrescription (p : A →+ U) (r : B →+ U) (m : G →+ U)
    (c : B →+ W) (d : G →+ W) where
  hom : A →+ W
  onLift : ∀ (a : A) (b : B), r b = p a → hom a = c b
  onRep : ∀ (a : A) (b : G), p a = m b → hom a = d b
  existsLift : ∀ a, ∃ b, r b = p a ∧ hom a = c b

def SpecializationPrescription.ofDescent (p : A →+ U) (r : B →+ U) (m : G →+ U)
    (σ : U →+ V) (q : B →+ V) (l : G →+ V) (i : V →+ W)
    (hr : Function.Surjective r) (hq : ∀ b, σ (r b) = q b) (hl : ∀ b, σ (m b) = l b) :
    SpecializationPrescription p r m (i.comp q) (i.comp l) where
  hom := i.comp (σ.comp p)
  onLift a b e := congrArg i ((congrArg σ e.symm).trans (hq b))
  onRep a b e := congrArg i ((congrArg σ e).trans (hl b))
  existsLift a := by
    obtain ⟨b,hb⟩ := hr (p a)
    exact ⟨b,hb,congrArg i ((congrArg σ hb.symm).trans (hq b))⟩
end HomLaws

namespace NormalDeformation
variable {F : Type u} [Field F] {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
  (base : X ⟶ Spec (CommRingCat.of F)) [LocallyOfFiniteType base] (I : X.IdealSheafData)
local notation "T" => globalDeformation I
local notation "C" => globalNormalCone I
local notation "ιC" => globalConeInclusion I
local notation "U" => pullback base (torusBase F)
local notation "j" => productInclusion I base
local notation "s" => scalarLineSection (timeSection I)
local notation "hO" => scalarLineRankOne (X := T)
local notation "ιD" => sectionZeroImmersion hO s

instance globalDeformation_noetherian : _root_.AlgebraicGeometry.IsNoetherian T := by
  have := LocallyOfFiniteType.isLocallyNoetherian (globalToOriginal I)
  have : CompactSpace T := (quasiCompact_iff_compactSpace (globalToOriginal I)).mp inferInstance
  exact {}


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

omit [_root_.AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType base] in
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
    ChowGroup (.ofField base) n →+ ChowGroup ((Δ).onOpen (j)) (n+1) :=
  (specializationChowRegrade (ofField_onOpen (j) (sT)).symm (n+1)).comp
    (fieldFlatChowPull (π) base ((j) ≫ sT) (by rw [← Category.assoc,productInclusion_toOriginal])
      (productProjection_pureOne F base) n (n+1) rfl)

/-- Change only the grading presentation on the target: at every point of the cone
the dimension restricted from the deformation equals its intrinsic residue-field dimension. -/
def intrinsicConeGrading (n : ℤ) :
    ChowGroup ((Δ).onClosed (ιC)) n →+ ChowGroup (.ofField ((ιC) ≫ sT)) n :=
  specializationChowRegrade (ofField_onClosed (ιC) (sT)) n

/-- The specialization and its evaluation rules originate from the same supported descent. -/
def normalConeSpecializationPrescription (n : ℤ) :=
  SpecializationPrescription.ofDescent (pullToPunctured base I n) (openChowRestrict (j) (Δ) (n+1))
    (QuotientAddGroup.mk' (rationalEquivalences ((Δ).onOpen (j)) (n+1)))
    (productChowSpecialization base I (Δ) n) ((toConeChow I (Δ) n).comp
      (SingularTame.principalSupportChowCap (timeSection I) (sT) (Δ) n))
    (productCycleSpecialization I base (Δ) n) (intrinsicConeGrading base I n)
    (openChowRestrict_surjective (j) (Δ) (n+1))
    (productChowSpecialization_restrict base I (Δ) n) (productChowSpecialization_mk base I (Δ) n)

/-- Fulton, Intersection Theory, §5.2. The specialization CH_n(X) → CH_n(C_Z X)
for every closed subscheme Z of a finite type scheme over a field. Neither the
center nor the ambient scheme is assumed reduced, smooth or equidimensional. -/
abbrev specializationToNormalCone (n : ℤ) :
    ChowGroup (.ofField base) n →+ ChowGroup (.ofField ((ιC) ≫ sT)) n :=
  (normalConeSpecializationPrescription base I n).hom

/-- Intersect an ambient Chow class with the time-zero Cartier divisor, as a
class supported on the geometric normal cone with its intrinsic field grading. -/
abbrev specializeAmbientClass (n : ℤ) :
    ChowGroup (Δ) (n+1) →+ ChowGroup (.ofField ((ιC) ≫ sT)) n :=
  (intrinsicConeGrading base I n).comp ((toConeChow I (Δ) n).comp
    (SingularTame.principalSupportChowCap (timeSection I) (sT) (Δ) n))

/-- Fulton's lift prescription: *every* lift of the flat pullback computes the
same specialization in the Chow group of the cone, not only its pushforward. -/
abbrev specializationToNormalCone_of_lift (n : ℤ) :=
  (normalConeSpecializationPrescription base I n).onLift

/-- A cycle representative on the punctured product specializes by taking the
closures of its irreducible components and cutting them by the actual parameter. -/
abbrev specializationToNormalCone_of_productRepresentative (n : ℤ) :=
  (normalConeSpecializationPrescription base I n).onRep

/-- Every class admits a whole-family lift that computes the supported cut. -/
abbrev specializationToNormalCone_exists_lift (n : ℤ) :=
  (normalConeSpecializationPrescription base I n).existsLift

end NormalDeformation
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
