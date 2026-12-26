/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteContinuousSubgroupAcyclic

/-! The continuous Hochschild–Serre spectral sequence, in the actual
abelian categories of discrete continuous integral modules, for every
closed normal subgroup of a profinite group.

Reference: Neukirch–Schmidt–Wingberg, Cohomology of Number Fields,
second edition, Chapter II §4, Theorem 2.4.1. The second page and
abutment are the native continuous cohomology groups, with the
canonical derived action of the topological quotient on the subgroup
cohomology. -/

@[expose] public noncomputable section

open CategoryTheory Limits Representation
open CategoryTheory.Abelian.SpectralObject
open TruthMines.Core.CategoryTheory
open TruthMines.Core.CategoryTheory.DerivedExactPostcomposition
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open _root_.ContinuousCohomology TopRep

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]
  (N : Subgroup G) [N.Normal] [hN : IsClosed (N : Set G)]

set_option backward.isDefEq.respectTransparency false

local instance closedNormalCompact : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
local instance continuousHSDerived (J : Type) [Group J] [TopologicalSpace J] :
    HasDerivedCategory (DiscreteContinuousRep J) := HasDerivedCategory.standard _
local instance continuousHSCoeffDerived : HasDerivedCategory (ModuleCat.{0} ℤ) := HasDerivedCategory.standard _

/-- The actual derived quotient-invariants object. This is a discrete
continuous G/N-module, not just an abstract integral module. -/
abbrev continuousDerivedNormalSubgroupCohomology (A : DiscreteContinuousRep G) (q : ℕ) :
    DiscreteContinuousRep (G ⧸ N) :=
  ((discreteContinuousQuotientInvariants N).rightDerived q).obj A

/-- Forget the quotient representation to obtain the actual native
continuous subgroup cohomology, for each degree. -/
def continuousNormalSubgroupForgetNativeIso (A : DiscreteContinuousRep G) (q : ℕ) :
    (discreteContinuousForget (G ⧸ N)).obj (continuousDerivedNormalSubgroupCohomology N A q) ≅
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
        (continuousCohomology q (discreteTopRep ((discreteContinuousSubgroupRestrict N).obj A).obj)) :=
  (discreteContinuousNormalSubgroupForgetIso N q).app A ≪≫
    discreteContinuousRightDerivedIso N ((discreteContinuousSubgroupRestrict N).obj A) q

/-- The actual native continuous subgroup-cohomology module carrying
the canonical derived quotient action. Transport along the canonical
linear isomorphism preserves local constancy of all orbit maps. -/
def continuousNormalSubgroupCohomologyRep (A : DiscreteContinuousRep G) (q : ℕ) :
    DiscreteContinuousRep (G ⧸ N) := by
  let B := continuousDerivedNormalSubgroupCohomology N A q
  let e := (continuousNormalSubgroupForgetNativeIso N A q).toLinearEquiv
  let R := Rep.of (e.conjRingEquiv.toMonoidHom.comp B.obj.ρ)
  refine ⟨R,fun a => ?_⟩
  change IsLocallyConstant (fun g => e (B.obj.ρ g (e.symm a)))
  exact (B.property (e.symm a)).comp e

/-- The underlying module is literally the existing continuous
cohomology group in degree q. -/
theorem continuousNormalSubgroupCohomologyRep_carrier (A : DiscreteContinuousRep G) (q : ℕ) :
    (continuousNormalSubgroupCohomologyRep N A q).obj.V =
      ↑((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
        (continuousCohomology q (discreteTopRep ((discreteContinuousSubgroupRestrict N).obj A).obj))) := rfl

set_option maxRecDepth 2048 in
/-- The action comparison is an actual isomorphism in the discrete
continuous quotient representation category. -/
def continuousNormalSubgroupCohomologyRepIso (A : DiscreteContinuousRep G) (q : ℕ) :
    continuousDerivedNormalSubgroupCohomology N A q ≅ continuousNormalSubgroupCohomologyRep N A q := by
  let B := continuousDerivedNormalSubgroupCohomology N A q
  let e := (continuousNormalSubgroupForgetNativeIso N A q).toLinearEquiv
  apply ObjectProperty.isoMk
  refine {
    hom := Rep.ofHom ⟨e.toLinearMap, fun g => ?_⟩
    inv := Rep.ofHom ⟨e.symm.toLinearMap, fun g => ?_⟩
    hom_inv_id := ?_
    inv_hom_id := ?_ }
  · apply LinearMap.ext
    intro x
    change e (B.obj.ρ g x) = e (B.obj.ρ g (e.symm (e x)))
    exact congrArg (fun t => e (B.obj.ρ g t)) (e.symm_apply_apply x).symm
  · apply LinearMap.ext
    intro x
    change e.symm (e (B.obj.ρ g (e.symm x))) = B.obj.ρ g (e.symm x)
    exact e.symm_apply_apply (B.obj.ρ g (e.symm x))
  · ext x
    exact e.symm_apply_apply x
  · ext x
    exact e.apply_symm_apply x

/-- The native-coefficient comparison is natural in the original
discrete continuous G-module, using Mathlib's actual cohomology map. -/
theorem continuousNormalSubgroupForgetNativeIso_natural {A B : DiscreteContinuousRep G}
    (f : A ⟶ B) (q : ℕ) :
    ((discreteContinuousQuotientInvariants N).rightDerived q ⋙
      discreteContinuousForget (G ⧸ N)).map f ≫
        (continuousNormalSubgroupForgetNativeIso N B q).hom =
    (continuousNormalSubgroupForgetNativeIso N A q).hom ≫
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        (_root_.ContinuousCohomology.map (ContinuousMonoidHom.id N)
          (discreteTopHom (f := MonoidHom.id N) ((discreteContinuousSubgroupRestrict N).map f).hom) q) := by
  simp only [continuousNormalSubgroupForgetNativeIso, Iso.trans_hom, Category.assoc]
  erw [reassoc_of% ((discreteContinuousNormalSubgroupForgetIso N q).hom.naturality f),
    discreteContinuousRightDerivedIso_hom_naturality N ((discreteContinuousSubgroupRestrict N).map f) q]
  rfl

/-- The actual continuous subgroup cohomology functor with its
discrete continuous quotient action, functorial in G-coefficients. -/
def continuousNormalSubgroupCohomologyFunctor (q : ℕ) :
    DiscreteContinuousRep G ⥤ DiscreteContinuousRep (G ⧸ N) where
  obj A := continuousNormalSubgroupCohomologyRep N A q
  map {A B} f := (continuousNormalSubgroupCohomologyRepIso N A q).inv ≫
    ((discreteContinuousQuotientInvariants N).rightDerived q).map f ≫
    (continuousNormalSubgroupCohomologyRepIso N B q).hom
  map_id A := by simp
  map_comp f g := by simp [Functor.map_comp, Category.assoc]

/-- The functorial quotient action agrees, as a representation, with
the canonical derived quotient-invariants object. -/
def continuousNormalSubgroupCohomologyNaturalIso (q : ℕ) :
    (discreteContinuousQuotientInvariants N).rightDerived q ≅
      continuousNormalSubgroupCohomologyFunctor N q :=
  NatIso.ofComponents (fun A => continuousNormalSubgroupCohomologyRepIso N A q)
    (fun f => by simp [continuousNormalSubgroupCohomologyFunctor])

/-- Forgetting the actual quotient action, its coefficient maps are
exactly the native continuous cohomology maps. -/
theorem continuousNormalSubgroupCohomologyFunctor_map {A B : DiscreteContinuousRep G}
    (f : A ⟶ B) (q : ℕ) :
    (discreteContinuousForget (G ⧸ N)).map
      ((continuousNormalSubgroupCohomologyFunctor N q).map f) =
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        (_root_.ContinuousCohomology.map (ContinuousMonoidHom.id N)
          (discreteTopHom (f := MonoidHom.id N) ((discreteContinuousSubgroupRestrict N).map f).hom) q) := by
  let F := discreteContinuousForget (G ⧸ N)
  let eA := continuousNormalSubgroupForgetNativeIso N A q
  let eB := continuousNormalSubgroupForgetNativeIso N B q
  have hA : F.map (continuousNormalSubgroupCohomologyRepIso N A q).inv = eA.inv := rfl
  have hB : F.map (continuousNormalSubgroupCohomologyRepIso N B q).hom = eB.hom := rfl
  change F.map ((continuousNormalSubgroupCohomologyRepIso N A q).inv ≫
      ((discreteContinuousQuotientInvariants N).rightDerived q).map f ≫
      (continuousNormalSubgroupCohomologyRepIso N B q).hom) = _
  rw [F.map_comp, F.map_comp, hA, hB]
  have h := continuousNormalSubgroupForgetNativeIso_natural N f q
  change F.map (((discreteContinuousQuotientInvariants N).rightDerived q).map f) ≫ eB.hom =
    eA.hom ≫ _ at h
  rw [h, Iso.inv_hom_id_assoc]

/-- The quotient action on native subgroup cohomology is obtained
from the actual normal-invariant subcomplex of an injective
G-resolution. Its degreewise action is that of every quotient lift. -/
def continuousNormalSubgroupResolutionIso {A : DiscreteContinuousRep G}
    (I : InjectiveResolution A) (q : ℕ) :
    (((discreteContinuousQuotientInvariants N).mapHomologicalComplex (.up ℕ)).obj
      I.cocomplex).homology q ≅ continuousNormalSubgroupCohomologyRep N A q :=
  (I.isoRightDerivedObj (discreteContinuousQuotientInvariants N) q).symm ≪≫
    continuousNormalSubgroupCohomologyRepIso N A q

/-- In the standard (not necessarily injective) genuine homogeneous
resolution, the quotient action is also the action on cohomology of
the native normal-invariant subcomplex, as in NSW Theorem 2.4.1.
The termwise action is Mathlib's Rep.quotientToInvariants. -/
def continuousNormalSubgroupStandardResolutionIso (A : DiscreteContinuousRep G) (q : ℕ) :
    (((discreteContinuousQuotientInvariants N).mapHomologicalComplex (.up ℕ)).obj
      (discreteContinuousResolution G A)).homology q ≅
      continuousNormalSubgroupCohomologyRep N A q :=
  (discreteContinuousQuotientStandardResolutionIso N A q).symm ≪≫
    continuousNormalSubgroupCohomologyRepIso N A q

variable (A : DiscreteContinuousRep G)

/-- The native first-quadrant spectral object for the two successive
invariants functors, where the inner one preserves injectives. -/
abbrev continuousHochschildSerreSpectralObject : Abelian.SpectralObject (ModuleCat ℤ) EInt :=
  derivedGrothendieckSpectralObject (discreteContinuousQuotientInvariants N)
    (discreteContinuousInvariants (G ⧸ N)) A

/-- NSW Theorem 2.4.1, all second-page bidegrees:
H^p(G/N,H^q(N,A)) with its actual continuous quotient action. -/
def continuousHochschildSerreE₂Iso (p q : ℕ) :
    ((continuousHochschildSerreSpectralObject N A).E₂SpectralSequenceNat.page 2).X (p,q) ≅
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
        (continuousCohomology p (discreteTopRep (continuousNormalSubgroupCohomologyRep N A q).obj)) :=
  derivedGrothendieckE₂Iso (discreteContinuousQuotientInvariants N)
    (discreteContinuousInvariants (G ⧸ N)) A p q ≪≫
    ((discreteContinuousInvariants (G ⧸ N)).rightDerived p).mapIso
      (continuousNormalSubgroupCohomologyRepIso N A q) ≪≫
    discreteContinuousRightDerivedIso (G ⧸ N) (continuousNormalSubgroupCohomologyRep N A q) p

/-- The spectral sequence abuts to the actual continuous cohomology
of G, in every degree, with no torsion or finite-coefficient assumption. -/
def continuousHochschildSerreAbutmentIso (n : ℕ) :
    spectralAbutment (continuousHochschildSerreSpectralObject N A) n ≅
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology n (discreteTopRep A.obj)) :=
  derivedGrothendieckAbutmentIso (discreteContinuousQuotientInvariants N)
      (discreteContinuousInvariants (G ⧸ N)) A n ≪≫
    (rightDerivedMapIso (discreteContinuousTotalInvariantsIso N) n).app A ≪≫
    discreteContinuousRightDerivedIso G A n

/-- The actual increasing finite filtration on the native abutment.
It is the standard spectral filtration with reindexed increasing stages. -/
def continuousHochschildSerreFiltration (n : ℕ) : EInt →o Subobject
    ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology n (discreteTopRep A.obj))) where
  toFun a := Subobject.mapIsoToOrderIso (continuousHochschildSerreAbutmentIso N A n)
    (spectralAbutmentFiltration (continuousHochschildSerreSpectralObject N A) n a)
  monotone' _ _ h := (Subobject.mapIsoToOrderIso (continuousHochschildSerreAbutmentIso N A n)).monotone
    ((spectralAbutmentFiltration (continuousHochschildSerreSpectralObject N A) n).monotone h)

omit [ZeroDimensionalSpace G] hN in
theorem continuousHochschildSerreFiltration_finite (n : ℕ) :
    continuousHochschildSerreFiltration N A n ((0 : ℤ) : EInt) = ⊥ ∧
    continuousHochschildSerreFiltration N A n (WithBotTop.coe ((n : ℤ)+1)) = ⊤ := by
  have h := spectralFirstQuadrantFiltration_bounds (continuousHochschildSerreSpectralObject N A) n
  constructor
  · change Subobject.mapIsoToOrderIso (continuousHochschildSerreAbutmentIso N A n)
      (spectralAbutmentFiltration (continuousHochschildSerreSpectralObject N A) n ((0 : ℤ) : EInt)) = ⊥
    rw [h.1, OrderIso.map_bot]
  · change Subobject.mapIsoToOrderIso (continuousHochschildSerreAbutmentIso N A n)
      (spectralAbutmentFiltration (continuousHochschildSerreSpectralObject N A) n (WithBotTop.coe ((n : ℤ)+1))) = ⊤
    rw [h.2, OrderIso.map_top]

def continuousHochschildSerreFiltrationMono (n : ℕ) (a : EInt) :
    spectralFiltrationObject (continuousHochschildSerreSpectralObject N A) n a ⟶
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology n (discreteTopRep A.obj)) :=
  image.ι _ ≫ (continuousHochschildSerreAbutmentIso N A n).hom

instance continuousHochschildSerreFiltrationMono_mono (n : ℕ) (a : EInt) : Mono (continuousHochschildSerreFiltrationMono N A n a) := by
  unfold continuousHochschildSerreFiltrationMono
  infer_instance

omit [ZeroDimensionalSpace G] hN in
theorem continuousHochschildSerreFiltration_eq_mk (n : ℕ) (a : EInt) :
    continuousHochschildSerreFiltration N A n a =
      Subobject.mk (continuousHochschildSerreFiltrationMono N A n a) := rfl

omit [ZeroDimensionalSpace G] hN in
theorem continuousHochschildSerreFiltrationMono_comm (n : ℕ) {a b : EInt} (h : a ≤ b) :
    spectralFiltrationInclusion (continuousHochschildSerreSpectralObject N A) n h ≫
      continuousHochschildSerreFiltrationMono N A n b =
    continuousHochschildSerreFiltrationMono N A n a := by
  unfold continuousHochschildSerreFiltrationMono
  rw [← Category.assoc, spectralFiltrationInclusion_ι]

/-- Beyond the finite first-quadrant stabilization bound, every
page is the successive quotient of this genuine abutment filtration. -/
def continuousHochschildSerrePageGradedIso (p q : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (hl : (q : ℤ)+2 ≤ r) (hu : (p : ℤ)+2 ≤ r) :
    ((continuousHochschildSerreSpectralObject N A).E₂SpectralSequenceNat.page r hr).X (p,q) ≅
      cokernel (spectralFiltrationInclusion (continuousHochschildSerreSpectralObject N A)
        ((p : ℤ)+(q : ℤ)) (coreE₂CohomologicalNat.le₁₂ (p,q))) :=
  derivedGrothendieckPageGradedIso (discreteContinuousQuotientInvariants N)
    (discreteContinuousInvariants (G ⧸ N)) A p q r hr hl hu

omit [ZeroDimensionalSpace G] hN in
theorem continuousHochschildSerreStableDifferentials (p q : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (hl : (q : ℤ)+2 ≤ r) (hu : (p : ℤ)+2 ≤ r) :
    (∀ x, ((continuousHochschildSerreSpectralObject N A).E₂SpectralSequenceNat.page r hr).d (p,q) x = 0) ∧
    (∀ x, ((continuousHochschildSerreSpectralObject N A).E₂SpectralSequenceNat.page r hr).d x (p,q) = 0) :=
  ⟨fun x => spectralFirstQuadrantPage_d_out_zero (continuousHochschildSerreSpectralObject N A) p q r hr hl x,
    fun x => spectralFirstQuadrantPage_d_in_zero (continuousHochschildSerreSpectralObject N A) p q r hr hu x⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
