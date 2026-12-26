/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ClosedCoinducedTupleEquiv
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousShapiro
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeEquivariantUnitTransport

/-! Continuous Shapiro's lemma for arbitrary closed subgroups of
profinite groups. The isomorphism is the native cohomology map
given by restriction followed by evaluation at the identity.
Reference: Neukirch–Schmidt–Wingberg, Cohomology of Number Fields,
Chapter I §6, Proposition 1.6.4. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open NativeBar

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (H : Subgroup G) (A : Rep.{u} k H)

/-- The actual continuous homogeneous cochain map in closed-subgroup Shapiro. -/
abbrev closedContinuousShapiroCochainMap :
    homogeneousCochains.{u,u,u} (discreteTopRep (closedCoinduced H A)) ⟶
      homogeneousCochains.{u,u,u} (discreteTopRep A) :=
  ContinuousCohomology.cochainsMap.{u,u,u} (continuousSubgroupInclusion H)
    (discreteTopHom (closedCoinducedEvaluation H A))

/-- The canonical native cohomology map: restriction and evaluation. -/
abbrev closedContinuousShapiroMap (n : ℕ) :
    continuousCohomology.{u,u,u} n (discreteTopRep (closedCoinduced H A)) ⟶
      continuousCohomology.{u,u,u} n (discreteTopRep A) :=
  ContinuousCohomology.map.{u,u,u} (continuousSubgroupInclusion H)
    (discreteTopHom (closedCoinducedEvaluation H A)) n

variable [CompactSpace G] [ZeroDimensionalSpace G] [T2Space G]
variable [hH : IsClosed (H : Set G)]

local instance closedSubgroupCompactSpace : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact

set_option backward.isDefEq.respectTransparency false

/-- The native cochain map is the composite of actual tuple
comparisons, evaluation, and restriction of the tuple arguments. -/
theorem closedContinuousShapiroCochainComparison :
    ((forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (closedContinuousShapiroCochainMap H A) ≫
      (nativeContinuousTupleComplexIso A).hom =
      (nativeContinuousTupleComplexIso (closedCoinduced H A)).hom ≫
        (closedCoinducedTupleComplexIso H A).hom ≫ closedSubgroupTupleRestriction H A := by
  ext n : 1
  ext : 1
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  funext v
  change resolutionEval (discreteTopRep A) (n+1)
    ((resolutionMap (continuousSubgroupInclusion H)
      (discreteTopHom (closedCoinducedEvaluation H A)) (n+1)).hom c.val) v =
      (resolutionEval (discreteTopRep (closedCoinduced H A)) (n+1) c.val
        (fun i => (v i : G))).val.val 1
  rw [resolutionEval_map]
  rfl

/-- NSW I §6 Proposition 1.6.4: the actual native Shapiro map is
bijective for an arbitrary closed subgroup, in every degree. -/
theorem closedContinuousShapiroMap_bijective (n : ℕ) :
    Function.Bijective (closedContinuousShapiroMap H A n) :=
  continuousCohomologyMap_bijective_of_tupleHomotopy (continuousSubgroupInclusion H)
    (closedCoinducedEvaluation H A) _ (closedCoinducedTupleComplexIso H A)
    (closedSubgroupTupleHomotopyEquiv H A hH) (closedContinuousShapiroCochainComparison H A) n

/-- Continuous Shapiro's lemma as a linear equivalence of the
actual native continuous cohomology modules. -/
def closedContinuousShapiroEquiv (n : ℕ) :
    (continuousCohomology.{u,u,u} n (discreteTopRep (closedCoinduced H A)) : Type u) ≃ₗ[k]
      (continuousCohomology.{u,u,u} n (discreteTopRep A) : Type u) :=
  LinearEquiv.ofBijective (closedContinuousShapiroMap H A n).hom.toLinearMap
    (closedContinuousShapiroMap_bijective H A n)

@[simp] theorem closedContinuousShapiroEquiv_apply (n : ℕ)
    (x : continuousCohomology.{u,u,u} n (discreteTopRep (closedCoinduced H A))) :
    closedContinuousShapiroEquiv H A n x = closedContinuousShapiroMap H A n x := rfl

/-- The native map is natural in the actual coefficient maps, so the
linear equivalence is the canonical cohomological Shapiro isomorphism. -/
theorem closedContinuousShapiro_natural {B : Rep.{u} k H} (f : A ⟶ B) (n : ℕ)
    (x : continuousCohomology.{u,u,u} n (discreteTopRep (closedCoinduced H A))) :
    closedContinuousShapiroMap H B n
      (ContinuousCohomology.map.{u,u,u} (ContinuousMonoidHom.id G)
        (discreteTopHom (closedCoinducedMap H f)) n x) =
      ContinuousCohomology.map.{u,u,u} (ContinuousMonoidHom.id H) (discreteTopHom f) n
        (closedContinuousShapiroMap H A n x) := by
  let φ := continuousSubgroupInclusion H
  let p := discreteTopHom (f := MonoidHom.id G) (X := closedCoinduced H A)
    (Y := closedCoinduced H B) (closedCoinducedMap H f)
  let ea := discreteTopHom (f := H.subtype) (X := closedCoinduced H A) (Y := A) (closedCoinducedEvaluation H A)
  let eb := discreteTopHom (f := H.subtype) (X := closedCoinduced H B) (Y := B) (closedCoinducedEvaluation H B)
  let j := discreteTopHom (f := MonoidHom.id H) (X := A) (Y := B) f
  let iG := ContinuousMonoidHom.id G
  let iH := ContinuousMonoidHom.id H
  have h₁ := ContinuousCohomology.map_comp iG φ p eb n
  have h₂ := ContinuousCohomology.map_comp φ iH ea j n
  have he : ContinuousCohomology.map.{u,u,u} (iG.comp φ)
      ((TopRep.resFunctor φ.toMonoidHom).map p ≫ eb) n =
        ContinuousCohomology.map.{u,u,u} (φ.comp iH)
          ((TopRep.resFunctor iH.toMonoidHom).map ea ≫ j) n := by
    apply nativeCohomologyMap_congr
    · rfl
    · intro a
      rfl
  exact congrArg (fun m => m x) (h₁.symm.trans (he.trans h₂))

omit [CompactSpace G] [ZeroDimensionalSpace G] [T2Space G] hH in
/-- On an open subgroup the new closed-subgroup theorem uses exactly
the existing Shapiro map, under the native coefficient isomorphism. -/
theorem closedContinuousShapiro_open_compatibility (S : OpenSubgroup G)
    (B : Rep.{u} k S) (horbit : ∀ a : B, IsLocallyConstant (fun s : S => B.ρ s a))
    (n : ℕ) (x : continuousCohomology.{u,u,u} n (discreteTopRep (closedCoinduced S.toSubgroup B))) :
    continuousShapiroMap S B n
      (ContinuousCohomology.map.{u,u,u} (ContinuousMonoidHom.id G)
        (discreteTopHom (closedCoinducedOpenIso S B horbit).hom) n x) =
      closedContinuousShapiroMap S.toSubgroup B n x := by
  let φ := openSubgroupInclusion S
  let p := discreteTopHom (f := MonoidHom.id G) (X := closedCoinduced S.toSubgroup B)
    (Y := openCoinduced S B) (closedCoinducedOpenIso S B horbit).hom
  let ev := discreteTopHom (f := S.toSubgroup.subtype) (X := openCoinduced S B) (Y := B)
    (openCoinducedEvaluation S B)
  have hm := ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) φ p ev n
  have he : ContinuousCohomology.map.{u,u,u} ((ContinuousMonoidHom.id G).comp φ)
      ((TopRep.resFunctor φ.toMonoidHom).map p ≫ ev) n =
        closedContinuousShapiroMap S.toSubgroup B n := by
    apply nativeCohomologyMap_congr
    · rfl
    · intro a
      rfl
  exact congrArg (fun m => m x) (hm.symm.trans he)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
