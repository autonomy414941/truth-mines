/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.OrdinaryDerivedGroupCohomology
public import TruthMines.Core.CategoryTheory.DerivedExactPrecomposition
public import TruthMines.Core.CategoryTheory.DerivedGrothendieckSpectralSequence

/-! The ordinary Hochschild–Serre spectral sequence, for arbitrary
groups, normal subgroups, and integral representations. The
quotient action on the normal-subgroup cohomology is the genuine
derived quotient-invariants action transported along the natural
comparison with ordinary group cochains.

Reference: Hochschild and Serre, Cohomology of Group Extensions,
Trans. Amer. Math. Soc. 74 (1953), 110–134, Chapter I §7,
Proposition 7, p. 117. -/

@[expose] public noncomputable section

open CategoryTheory Abelian Limits Representation
open TruthMines.Core.CategoryTheory
open TruthMines.Core.CategoryTheory.DerivedExactPostcomposition
open TruthMines.Core.CategoryTheory.DerivedExactPrecomposition
open CategoryTheory.Abelian.SpectralObject

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable {G : Type} [Group G] (N : Subgroup G) [N.Normal]

set_option backward.isDefEq.respectTransparency false

/-- The genuine quotient representation on the derived normal
subgroup invariants, before comparison to the ordinary cochains. -/
abbrev derivedNormalSubgroupCohomology (A : Rep.{0} ℤ G) (q : ℕ) : Rep.{0} ℤ (G ⧸ N) :=
  ((Rep.quotientToInvariantsFunctor ℤ N).rightDerived q).obj A

/-- Forgetting the quotient action yields naturally the usual
subgroup-cochain cohomology, using injective-preserving restriction. -/
def normalSubgroupCohomologyForgetIso (q : ℕ) :
    (Rep.quotientToInvariantsFunctor.{0} ℤ N).rightDerived q ⋙
      forget₂ (Rep.{0} ℤ (G ⧸ N)) (ModuleCat ℤ) ≅
    Rep.resFunctor N.subtype ⋙ ordinaryGroupCohomologyFunctor N q :=
  (rightDerivedExactPostcompIso (Rep.quotientToInvariantsFunctor ℤ N)
    (forget₂ (Rep.{0} ℤ (G ⧸ N)) (ModuleCat ℤ)) q).symm ≪≫
    rightDerivedMapIso (quotientInvariantsForgetIso (k := ℤ) N) q ≪≫
    rightDerivedExactPrecompIso (Rep.resFunctor N.subtype) (Rep.invariantsFunctor ℤ N) q ≪≫
    Functor.isoWhiskerLeft _ (ordinaryDerivedGroupCohomologyIso N q)

/-- The derived quotient-invariants action on the *actual* module
of ordinary subgroup cohomology, via the natural comparison. -/
def normalSubgroupCohomologyRep (A : Rep.{0} ℤ G) (q : ℕ) : Rep.{0} ℤ (G ⧸ N) :=
  let e := ((normalSubgroupCohomologyForgetIso N q).app A).toLinearEquiv
  Rep.of (e.conjRingEquiv.toMonoidHom.comp (derivedNormalSubgroupCohomology N A q).ρ)

/-- The coefficient representation used on the second page has
literally the underlying ordinary subgroup-cohomology module. -/
theorem normalSubgroupCohomologyRep_carrier (A : Rep.{0} ℤ G) (q : ℕ) :
    (normalSubgroupCohomologyRep N A q).V =
      ↑(groupCohomology (Rep.res N.subtype A) q) :=
  rfl

/-- The true derived normal-subgroup invariants and the ordinary
cohomology carrying this quotient action are isomorphic as
quotient representations, not merely as underlying groups. -/
def normalSubgroupCohomologyRepIso (A : Rep.{0} ℤ G) (q : ℕ) :
    derivedNormalSubgroupCohomology N A q ≅ normalSubgroupCohomologyRep N A q := by
  let e := ((normalSubgroupCohomologyForgetIso N q).app A).toLinearEquiv
  refine {
    hom := Rep.ofHom ⟨e.toLinearMap, fun g => ?_⟩
    inv := Rep.ofHom ⟨e.symm.toLinearMap, fun g => ?_⟩
    hom_inv_id := ?_
    inv_hom_id := ?_ }
  · apply LinearMap.ext
    intro x
    change e ((derivedNormalSubgroupCohomology N A q).ρ g x) =
      e ((derivedNormalSubgroupCohomology N A q).ρ g (e.symm (e x)))
    rw [e.symm_apply_apply]
  · apply LinearMap.ext
    intro x
    change e.symm (e ((derivedNormalSubgroupCohomology N A q).ρ g (e.symm x))) =
      (derivedNormalSubgroupCohomology N A q).ρ g (e.symm x)
    rw [e.symm_apply_apply]
  · ext x
    exact e.symm_apply_apply x
  · ext x
    exact e.apply_symm_apply x

/-- A quotient action on cohomology computed from any injective
G-resolution is exactly the action on the homology of the actual
normal-subgroup invariant subcomplex, considered as a complex of
quotient representations. -/
def normalSubgroupCohomologyResolutionIso {A : Rep.{0} ℤ G}
    (I : InjectiveResolution A) (q : ℕ) :
    (((Rep.quotientToInvariantsFunctor ℤ N).mapHomologicalComplex (.up ℕ)).obj
      I.cocomplex).homology q ≅ normalSubgroupCohomologyRep N A q :=
  (I.isoRightDerivedObj (Rep.quotientToInvariantsFunctor ℤ N) q).symm ≪≫
    normalSubgroupCohomologyRepIso N A q

/-- The native quotient action on the invariant submodule is the
action of each lift in the original G-representation. In particular
this is the degreewise action in the invariant subcomplex above. -/
theorem normalSubgroupInvariants_action_mk (B : Rep.{0} ℤ G) (g : G)
    (x : (Rep.quotientToInvariantsFunctor ℤ N).obj B) :
    ((B.quotientToInvariants N).ρ (QuotientGroup.mk' N g) x).val = B.ρ g x.val :=
  rfl

local instance repStandardDerived (H : Type) [Group H] : HasDerivedCategory (Rep.{0} ℤ H) :=
  HasDerivedCategory.standard _
local instance intModuleStandardDerived : HasDerivedCategory (ModuleCat.{0} ℤ) :=
  HasDerivedCategory.standard _

variable (A : Rep.{0} ℤ G)

/-- The actual first-quadrant spectral object given by the native
Grothendieck construction for the two successive invariants functors. -/
abbrev hochschildSerreSpectralObject : Abelian.SpectralObject (ModuleCat ℤ) EInt :=
  derivedGrothendieckSpectralObject (Rep.quotientToInvariantsFunctor ℤ N)
    (Rep.invariantsFunctor ℤ (G ⧸ N)) A

/-- Hochschild–Serre E₂ page in all bidegrees, with the usual
group cohomology and the genuine quotient action on H^q(N,A). -/
def hochschildSerreE₂Iso (p q : ℕ) :
    ((hochschildSerreSpectralObject N A).E₂SpectralSequenceNat.page 2).X (p,q) ≅
      groupCohomology (normalSubgroupCohomologyRep N A q) p :=
  derivedGrothendieckE₂Iso (Rep.quotientToInvariantsFunctor ℤ N)
    (Rep.invariantsFunctor ℤ (G ⧸ N)) A p q ≪≫
    (ordinaryDerivedGroupCohomologyIso (G ⧸ N) p).app
      (derivedNormalSubgroupCohomology N A q) ≪≫
    (ordinaryGroupCohomologyFunctor (G ⧸ N) p).mapIso
      (normalSubgroupCohomologyRepIso N A q)

/-- All-degree abutment to the actual ordinary group cohomology
of the whole group. -/
def hochschildSerreAbutmentIso (n : ℕ) :
    spectralAbutment (hochschildSerreSpectralObject N A) n ≅ groupCohomology A n :=
  derivedGrothendieckAbutmentIso (Rep.quotientToInvariantsFunctor ℤ N)
      (Rep.invariantsFunctor ℤ (G ⧸ N)) A n ≪≫
    (rightDerivedMapIso (totalInvariantsIso (k := ℤ) N) n).app A ≪≫
    (ordinaryDerivedGroupCohomologyIso G n).app A

/-- The subobject filtration on actual ordinary group cohomology. -/
def hochschildSerreFiltration (n : ℕ) : EInt →o Subobject (groupCohomology A n) where
  toFun a := Subobject.mapIsoToOrderIso (hochschildSerreAbutmentIso N A n)
    (spectralAbutmentFiltration (hochschildSerreSpectralObject N A) n a)
  monotone' _ _ h := (Subobject.mapIsoToOrderIso (hochschildSerreAbutmentIso N A n)).monotone
    ((spectralAbutmentFiltration (hochschildSerreSpectralObject N A) n).monotone h)

theorem hochschildSerreFiltration_finite (n : ℕ) :
    hochschildSerreFiltration N A n ((0 : ℤ) : EInt) = ⊥ ∧
    hochschildSerreFiltration N A n (WithBotTop.coe ((n : ℤ)+1)) = ⊤ := by
  have h := spectralFirstQuadrantFiltration_bounds (hochschildSerreSpectralObject N A) n
  constructor
  · change Subobject.mapIsoToOrderIso (hochschildSerreAbutmentIso N A n)
      (spectralAbutmentFiltration (hochschildSerreSpectralObject N A) n ((0 : ℤ) : EInt)) = ⊥
    rw [h.1, OrderIso.map_bot]
  · change Subobject.mapIsoToOrderIso (hochschildSerreAbutmentIso N A n)
      (spectralAbutmentFiltration (hochschildSerreSpectralObject N A) n (WithBotTop.coe ((n : ℤ)+1))) = ⊤
    rw [h.2, OrderIso.map_top]

/-- The actual monomorphisms into group cohomology that realize
the filtration subobjects. -/
def hochschildSerreFiltrationMono (n : ℕ) (a : EInt) :
    spectralFiltrationObject (hochschildSerreSpectralObject N A) n a ⟶ groupCohomology A n :=
  image.ι _ ≫ (hochschildSerreAbutmentIso N A n).hom

instance hochschildSerreFiltrationMono_mono (n : ℕ) (a : EInt) :
    Mono (hochschildSerreFiltrationMono N A n a) := by
  unfold hochschildSerreFiltrationMono
  infer_instance

theorem hochschildSerreFiltration_eq_mk (n : ℕ) (a : EInt) :
    hochschildSerreFiltration N A n a = Subobject.mk (hochschildSerreFiltrationMono N A n a) :=
  rfl

theorem hochschildSerreFiltrationMono_comm (n : ℕ) {a b : EInt} (h : a ≤ b) :
    spectralFiltrationInclusion (hochschildSerreSpectralObject N A) n h ≫
      hochschildSerreFiltrationMono N A n b = hochschildSerreFiltrationMono N A n a := by
  unfold hochschildSerreFiltrationMono
  rw [← Category.assoc, spectralFiltrationInclusion_ι]

/-- Beyond the explicit first-quadrant bound the page gives the
successive filtration quotient. The filtration monomorphisms
above embed these image objects in H^{p+q}(G,A). -/
def hochschildSerrePageGradedIso (p q : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (hl : (q : ℤ)+2 ≤ r) (hu : (p : ℤ)+2 ≤ r) :
    ((hochschildSerreSpectralObject N A).E₂SpectralSequenceNat.page r hr).X (p,q) ≅
      cokernel (spectralFiltrationInclusion (hochschildSerreSpectralObject N A)
        ((p : ℤ)+(q : ℤ)) (coreE₂CohomologicalNat.le₁₂ (p,q))) :=
  derivedGrothendieckPageGradedIso (Rep.quotientToInvariantsFunctor ℤ N)
    (Rep.invariantsFunctor ℤ (G ⧸ N)) A p q r hr hl hu

/-- There are no incoming or outgoing differentials at a bidegree
once the explicit stable-page bound has been reached. -/
theorem hochschildSerreStableDifferentials (p q : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (hl : (q : ℤ)+2 ≤ r) (hu : (p : ℤ)+2 ≤ r) :
    (∀ x, ((hochschildSerreSpectralObject N A).E₂SpectralSequenceNat.page r hr).d (p,q) x = 0) ∧
    (∀ x, ((hochschildSerreSpectralObject N A).E₂SpectralSequenceNat.page r hr).d x (p,q) = 0) :=
  ⟨fun x => spectralFirstQuadrantPage_d_out_zero (hochschildSerreSpectralObject N A) p q r hr hl x,
    fun x => spectralFirstQuadrantPage_d_in_zero (hochschildSerreSpectralObject N A) p q r hr hu x⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
