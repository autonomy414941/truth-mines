/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteContinuousQuotientInvariants
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ClosedCoinducedAcyclic
public import TruthMines.Core.CategoryTheory.DerivedAcyclicVanishing
public import TruthMines.Core.CategoryTheory.DerivedAcyclicPrecomposition

/-! Restrictions of injective discrete continuous modules to closed
subgroups of profinite groups are acyclic for continuous invariants.
The proof uses restriction of continuous coinduction, not an assumed
continuous coset section or injectivity of all restricted modules. -/

@[expose] public noncomputable section

open CategoryTheory Limits Representation
open TruthMines.Core.CategoryTheory
open TruthMines.Core.CategoryTheory.DerivedExactPostcomposition
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open _root_.ContinuousCohomology TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.NumberTheory.PadicHodge

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [LocallyCompactSpace G] [ZeroDimensionalSpace G]
  (N : Subgroup G) [CompactSpace N] [LocallyCompactSpace N]

set_option backward.isDefEq.respectTransparency false

local instance discreteContinuousDerivedCat (J : Type) [Group J] [TopologicalSpace J] :
    HasDerivedCategory (DiscreteContinuousRep J) := HasDerivedCategory.standard _
local instance coefficientDerivedCat : HasDerivedCategory (ModuleCat.{0} ℤ) := HasDerivedCategory.standard _

/-- The actual restriction of a continuously coinduced module is
acyclic for subgroup invariants in the native derived category. -/
theorem restrictedContinuousCoinduction_acyclic (V : ModuleCat.{0} ℤ) :
    RightDerivedAcyclic (discreteContinuousInvariants N)
      ((discreteContinuousSubgroupRestrict N).obj (discreteContinuousCoinduced G V)) := by
  apply rightDerivedAcyclic_of_higher_isZero
  intro n
  let B := (discreteContinuousSubgroupRestrict N).obj (discreteContinuousCoinduced G V)
  let e := discreteContinuousRightDerivedIso N B (n+1)
  have h := restrictedNativeCoinducedH_succ_subsingleton N (Rep.trivial ℤ G V) n
  have hz : IsZero ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology (n+1) (discreteTopRep B.obj))) :=
    (ModuleCat.isZero_iff_subsingleton).2 h
  exact IsZero.of_iso hz e

/-- Every G-injective smooth discrete module restricts to a
subgroup-invariants-acyclic module. The actual coinduction unit is a
monomorphism, split by injectivity of the given object. -/
theorem discreteContinuousSubgroupRestrict_acyclicImage :
    DerivedAcyclicImage (discreteContinuousSubgroupRestrict N)
      (discreteContinuousInvariants N) := by
  intro X hX
  let _ : Injective X := hX
  let V := (discreteContinuousForget G).obj X
  let Y := discreteContinuousCoinduced G V
  let i : X ⟶ Y := discreteContinuousCoinductionUnit G X
  let _ : Mono i := (discreteContinuous_mono_iff G i).2 (by
    intro a b h
    have ha := congrArg (fun (v : Y.obj) => v 1) h
    change X.obj.ρ (1 : G)⁻¹ a = X.obj.ρ (1 : G)⁻¹ b at ha
    simpa using ha)
  let r := Injective.factorThru (𝟙 X) i
  have hi : i ≫ r = 𝟙 X := Injective.comp_factorThru _ _
  let F := discreteContinuousSubgroupRestrict N
  apply rightDerivedAcyclic_of_higher_isZero
  intro n
  let L := F ⋙ (discreteContinuousInvariants N).rightDerived (n+1)
  have hz : IsZero (L.obj Y) :=
    higher_isZero_of_rightDerivedAcyclic _ (restrictedContinuousCoinduction_acyclic N V) n
  have hid : 𝟙 (L.obj X) = 0 := by
    rw [← L.map_id, ← hi, L.map_comp, hz.eq_of_tgt (L.map i) 0, zero_comp]
  exact (IsZero.iff_id_eq_zero _).2 hid

variable [N.Normal]

/-- Forget the genuine derived quotient action to obtain the actual
subgroup continuous cohomology (right derived invariants), naturally
and in every degree. No injective-preserving restriction is assumed. -/
def discreteContinuousNormalSubgroupForgetIso (q : ℕ) :
    (discreteContinuousQuotientInvariants N).rightDerived q ⋙ discreteContinuousForget (G ⧸ N) ≅
      discreteContinuousSubgroupRestrict N ⋙ (discreteContinuousInvariants N).rightDerived q :=
  (rightDerivedExactPostcompIso (discreteContinuousQuotientInvariants N)
    (discreteContinuousForget (G ⧸ N)) q).symm ≪≫
    rightDerivedMapIso (discreteContinuousQuotientInvariantsForgetIso N) q ≪≫
    rightDerivedAcyclicExactPrecompIso (discreteContinuousSubgroupRestrict N)
      (discreteContinuousInvariants N) (discreteContinuousSubgroupRestrict_acyclicImage N) q

/-- Every term of the genuine standard continuous homogeneous
G-resolution is acyclic for normal-subgroup invariants. This realizes
the standard resolution used in NSW Theorem 2.4.1, not just an
unspecified derived object. -/
theorem discreteContinuousResolutionQuotientAcyclic (A : DiscreteContinuousRep G) (n : ℕ) :
    RightDerivedAcyclic (discreteContinuousQuotientInvariants N)
      ((discreteContinuousResolution G A).X n) := by
  let T := discreteContinuousTop G A
  let _ := resolution_discrete T n
  let hn := resolutionJointAction_continuous T (discreteTopRep_action_continuous A.obj A.property) n
  let B := (discreteContinuousResolution G A).X n
  have ha : RightDerivedAcyclic (discreteContinuousInvariants N)
      ((discreteContinuousSubgroupRestrict N).obj B) :=
    rightDerivedAcyclic_of_iso _ ((discreteContinuousSubgroupRestrict N).mapIso
      (discreteContinuousDiagonalUntwist G (resolutionX T n) hn).symm)
      (restrictedContinuousCoinduction_acyclic N (ModuleCat.of ℤ (resolutionX T n)))
  apply rightDerivedAcyclic_of_higher_isZero
  intro q
  let F := discreteContinuousForget (G ⧸ N)
  let X := ((discreteContinuousQuotientInvariants N).rightDerived (q+1)).obj B
  have hz : IsZero (F.obj X) := IsZero.of_iso
    (higher_isZero_of_rightDerivedAcyclic _ ha q)
    ((discreteContinuousNormalSubgroupForgetIso N (q+1)).app B)
  apply (IsZero.iff_id_eq_zero X).2
  apply F.map_injective
  rw [F.map_id, F.map_zero]
  exact (IsZero.iff_id_eq_zero _).1 hz

/-- The genuine standard homogeneous resolution after applying
normal-subgroup invariants computes their total right derived functor. -/
def discreteContinuousQuotientStandardResolutionPlusIso (A : DiscreteContinuousRep G) :
    (discreteContinuousQuotientInvariants N).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor (DiscreteContinuousRep G) 0).obj A) ≅
      DerivedCategory.Plus.Q.obj ((discreteContinuousQuotientInvariants N).mapCochainComplexPlus.obj
        (discreteContinuousResolutionPlus G A)) :=
  acyclicResolutionPlusIso (discreteContinuousQuotientInvariants N)
    (discreteContinuousResolutionPlus G A) (discreteContinuousResolutionPlusι G A) (fun j => by
      by_cases h : 0 ≤ j
      · exact rightDerivedAcyclic_of_iso _
          ((discreteContinuousResolution G A).extendXIso ComplexShape.embeddingUpNat
            (Int.toNat_of_nonneg h)).symm
          (discreteContinuousResolutionQuotientAcyclic N A j.toNat)
      · exact rightDerivedAcyclic_of_isZero _
          ((discreteContinuousResolution G A).isZero_extend_X ComplexShape.embeddingUpNat j (by
            intro i
            change (i : ℤ) ≠ j
            omega)))

/-- In every degree, the cohomology of the native standard
G-resolution's N-invariant subcomplex gives the actual derived object
as a discrete continuous quotient representation. -/
def discreteContinuousQuotientStandardResolutionIso (A : DiscreteContinuousRep G) (q : ℕ) :
    ((discreteContinuousQuotientInvariants N).rightDerived q).obj A ≅
      (((discreteContinuousQuotientInvariants N).mapHomologicalComplex (.up ℕ)).obj
        (discreteContinuousResolution G A)).homology q := by
  let F := discreteContinuousQuotientInvariants N
  let K := discreteContinuousResolution G A
  let E := DiscreteContinuousRep (G ⧸ N)
  exact (derivedPlusHigherIso F q A).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor E (q : ℤ)).mapIso
      (discreteContinuousQuotientStandardResolutionPlusIso N A) ≪≫
    (DerivedCategory.homologyFunctorFactors E (q : ℤ)).app
      ((F.mapHomologicalComplex (.up ℤ)).obj (K.extend ComplexShape.embeddingUpNat)) ≪≫
    (HomologicalComplex.homologyFunctor E (.up ℤ) (q : ℤ)).mapIso
      (mapExtendNatIso F K) ≪≫
    (((F.mapHomologicalComplex (.up ℕ)).obj K).extendHomologyIso
      ComplexShape.embeddingUpNat (rfl : ComplexShape.embeddingUpNat.f q = (q : ℤ)))

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
