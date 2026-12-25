/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.TimeCartierIdeal
public import TruthMines.Core.Geometry.EtaleMotives.PrincipalSectionSupport
public import TruthMines.Core.Geometry.EtaleMotives.FlatPullBaseChange

/-! # The supported intersection at time zero of the deformation to the normal cone

The target below is the Chow group of the actual global normal cone. The source is the
group of integral cycles: invariance under changing the ambient lift is distinct from
passage through rational equivalence on the punctured family. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable (k : Type u) [CommRing k]

instance : IsOpenImmersion (torusInclusion k) :=
  IsOpenImmersion.of_isLocalization (S := LaurentPolynomial k) (Polynomial.X : Polynomial k)

theorem range_origin_compl_torus :
    Set.range (originInclusion k) = (Set.range (torusInclusion k))ᶜ := by
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (originIdeal k))) =
    (Set.range (PrimeSpectrum.comap (algebraMap (Polynomial k) (LaurentPolynomial k))))ᶜ
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker,PrimeSpectrum.localization_away_comap_range (LaurentPolynomial k)
      (Polynomial.X : Polynomial k),originIdeal,PrimeSpectrum.zeroLocus_span]
  ext x
  simp [PrimeSpectrum.mem_zeroLocus,PrimeSpectrum.mem_basicOpen]

variable {X : Scheme.{u}} (I : X.IdealSheafData)
local notation "C" => globalNormalCone I
local notation "ιC" => globalConeInclusion I
local notation "T" => globalDeformation I
local notation "U" => globalPunctured X.toSpecΓ I
local notation "j" => pullback.fst (globalTime X.toSpecΓ I) (torusInclusion (X.presheaf.obj (Opposite.op ⊤)))

theorem cone_range_complement : Set.range ιC = (Set.range j)ᶜ := by
  rw [range_of_pullback_square (normalConeOriginCartesian I X.toSpecΓ),
    Scheme.Pullback.range_fst,range_origin_compl_torus]
  rfl

variable [AlgebraicGeometry.IsNoetherian (globalDeformation I)] [QuasiCompact (globalTime X.toSpecΓ I)]
local notation "s" => scalarLineSection (timeSection I)
local notation "hO" => (scalarLineRankOne (X := T))
local notation "D" => sectionZeroScheme hO s
local notation "ιD" => sectionZeroImmersion hO s

theorem coneTimeIdeal : (ιD).ker = (ιC).ker := by
  rw [Scheme.IdealSheafData.ker_subschemeι,principalSectionZeroIdeal,globalConeInclusion_kernel]

/-- Isomorphism over the total space, using the ideal of the zero subscheme with its full
scheme structure (not only an equality of supports). -/
def coneTimeZeroIso : C ≅ D := by
  have := IsClosedImmersion.isIso_lift ιD ιC (coneTimeIdeal I)
  exact asIso (IsClosedImmersion.lift ιD ιC (coneTimeIdeal I).le)

@[reassoc (attr := simp)]
theorem coneTimeZeroIso_hom_fac : (coneTimeZeroIso I).hom ≫ ιD = ιC :=
  IsClosedImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem coneTimeZeroIso_inv_fac : (coneTimeZeroIso I).inv ≫ ιC = ιD := by
  rw [← coneTimeZeroIso_hom_fac I, Iso.inv_hom_id_assoc]

local instance coneNoetherian : AlgebraicGeometry.IsNoetherian C := noetherian_of_immersion ιC
local instance puncturedNoetherian : AlgebraicGeometry.IsNoetherian U := noetherian_of_immersion j

/-- Transport from the zero-scheme presentation to the genuine normal cone, preserving
the given grading on the ambient scheme. -/
def toConeChow (δ : CycleDimensionFunction T) (k : ℤ) :
    ChowGroup (δ.onClosed ιD) k →+ ChowGroup (δ.onClosed ιC) k :=
  closedChowPushCompatible (coneTimeZeroIso I).inv _ _ k
    (fun x ↦ congrArg (fun f : D ⟶ T ↦ δ.dim (f x)) (coneTimeZeroIso_inv_fac I))

def timeCycleCap (δ : CycleDimensionFunction T) (k : ℤ) :
    degreeCycles δ (k+1) →+ ChowGroup (δ.onClosed ιC) k :=
  (toConeChow I δ k).comp (zeroSupportCycleCap hO s δ k)

def puncturedCycleSpecialization (δ : CycleDimensionFunction T) (k : ℤ) :
    degreeCycles (δ.onOpen j) (k+1) →+ ChowGroup (δ.onClosed ιC) k :=
  (toConeChow I δ k).comp (openSectionCycleSpecialization j hO s δ k)

/-- Any lift from the punctured family computes the same supported class in the
normal cone itself, even when pushforward from the cone is not injective. -/
theorem puncturedCycleSpecialization_restrict (δ : CycleDimensionFunction T) (k : ℤ)
    (a : degreeCycles δ (k+1)) :
    puncturedCycleSpecialization I δ k (openGradedRestrict j δ (k+1) a) =
      timeCycleCap I δ k a := by
  apply congrArg ((toConeChow I δ k) : _ → _)
  apply openSectionCycleSpecialization_restrict
  · rw [← coneTimeZeroIso_inv_fac I]
    change Set.range (((ιC) : _ → _) ∘ ((coneTimeZeroIso I).inv : _ → _)) = _
    rw [Set.range_comp,(coneTimeZeroIso I).inv.surjective.range_eq,Set.image_univ]
    exact cone_range_complement I
  · exact (schemeUnitPullback ιD).symm

section Product
variable {F : Type u} [CommRing F] (base : X ⟶ Spec (CommRingCat.of F))

/-- The actual open product of the original scheme with the punctured parameter line
inside the deformation, using its proven generic trivialization. -/
def productInclusion : pullback base (torusBase F) ⟶ T :=
  (puncturedProductIso base I).inv ≫ pullback.fst (globalTime base I) (torusInclusion F)

instance : IsOpenImmersion (productInclusion I base) := by
  dsimp only [productInclusion]
  infer_instance

theorem cone_range_product_complement :
    Set.range ιC = (Set.range (productInclusion I base))ᶜ := by
  rw [range_of_pullback_square (normalConeOriginCartesian I base)]
  change _ = (Set.range (((pullback.fst (globalTime base I) (torusInclusion F)) : _ → _) ∘
    ((puncturedProductIso base I).inv : _ → _)))ᶜ
  rw [Set.range_comp,(puncturedProductIso base I).inv.surjective.range_eq,Set.image_univ,
    Scheme.Pullback.range_fst,range_origin_compl_torus]
  rfl

include I in
theorem productNoetherian : AlgebraicGeometry.IsNoetherian (pullback base (torusBase F)) :=
  noetherian_of_immersion (productInclusion I base)

/-- Integral cycles on the real punctured product specialize to Chow classes on the
scheme-theoretic normal cone. The source is cycles and the target is Chow. -/
def productCycleSpecialization (δ : CycleDimensionFunction T) (n : ℤ) :
    letI := productNoetherian I base
    degreeCycles (δ.onOpen (productInclusion I base)) (n+1) →+ ChowGroup (δ.onClosed ιC) n :=
  by
    letI := productNoetherian I base
    exact (toConeChow I δ n).comp (openSectionCycleSpecialization (productInclusion I base) hO s δ n)

theorem productCycleSpecialization_restrict (δ : CycleDimensionFunction T) (n : ℤ)
    (a : degreeCycles δ (n+1)) :
    letI := productNoetherian I base
    productCycleSpecialization I base δ n (openGradedRestrict (productInclusion I base) δ (n+1) a) =
      timeCycleCap I δ n a := by
  letI := productNoetherian I base
  apply congrArg ((toConeChow I δ n) : _ → _)
  apply openSectionCycleSpecialization_restrict
  · rw [← coneTimeZeroIso_inv_fac I]
    change Set.range (((ιC) : _ → _) ∘ ((coneTimeZeroIso I).inv : _ → _)) = _
    rw [Set.range_comp,(coneTimeZeroIso I).inv.surjective.range_eq,Set.image_univ]
    exact cone_range_product_complement I base
  · exact (schemeUnitPullback ιD).symm

end Product
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
