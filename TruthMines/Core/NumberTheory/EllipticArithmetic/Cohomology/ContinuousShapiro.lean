/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.CoinducedTupleEquiv
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousTupleComplex
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.OpenSubgroupTupleComparison

/-!
# Continuous Shapiro's lemma for open subgroups

For every degree and arbitrary discrete coefficients, the actual native
continuous cohomology map obtained by restriction and the coinduction
counit is an isomorphism. The proof is via the existing continuous tuple
resolution, the genuine coinduced module, and the simplex prism on the
continuous equivariant retract.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open NativeBar

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (S : OpenSubgroup G) (A : Rep.{u} k S)

/-- The continuous inclusion of any subgroup, with its subtype topology. -/
abbrev continuousSubgroupInclusion (K : Subgroup G) : K →ₜ* G :=
  ⟨K.subtype, continuous_subtype_val⟩

/-- Inclusion of the actual open subgroup as a continuous group homomorphism. -/
abbrev openSubgroupInclusion : S →ₜ* G :=
  continuousSubgroupInclusion S.toSubgroup

/-- Evaluation at the identity is the counit of Mathlib's restriction/coinduction adjunction. -/
abbrev openCoinducedEvaluation :
    Rep.res S.toSubgroup.subtype (openCoinduced S A) ⟶ A :=
  (Rep.resCoindAdjunction.{u,u,u,u} k S.toSubgroup.subtype).counit.app A

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] in
@[simp] theorem openCoinducedEvaluation_apply (a : openCoinduced S A) :
    (openCoinducedEvaluation S A).hom a = a.val 1 := rfl

/-- The actual native cochain map in Shapiro's lemma. -/
abbrev continuousShapiroCochainMap :
    homogeneousCochains.{u,u,u} (discreteTopRep (openCoinduced S A)) ⟶
      homogeneousCochains.{u,u,u} (discreteTopRep A) :=
  ContinuousCohomology.cochainsMap.{u,u,u} (openSubgroupInclusion S)
    (discreteTopHom (openCoinducedEvaluation S A))

/-- The actual native cohomology map: restriction followed by evaluation. -/
abbrev continuousShapiroMap (n : ℕ) :
    continuousCohomology.{u,u,u} n (discreteTopRep (openCoinduced S A)) ⟶
      continuousCohomology.{u,u,u} n (discreteTopRep A) :=
  ContinuousCohomology.map.{u,u,u} (openSubgroupInclusion S)
    (discreteTopHom (openCoinducedEvaluation S A)) n

variable [CompactSpace G] [LocallyCompactSpace G]

set_option backward.isDefEq.respectTransparency false in
/-- The native Shapiro map is the exact composite of the two tuple
comparisons and restriction along the equivariant inclusion. -/
theorem continuousShapiroCochainComparison :
    ((forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (continuousShapiroCochainMap S A) ≫
      (nativeContinuousTupleComplexIso A).hom =
      (nativeContinuousTupleComplexIso (openCoinduced S A)).hom ≫
        (coinducedTupleComplexIso S A).hom ≫ openSubgroupTupleRestriction S A := by
  ext n : 1
  ext : 1
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  funext v
  change resolutionEval (discreteTopRep A) (n+1)
    ((resolutionMap (openSubgroupInclusion S)
      (discreteTopHom (openCoinducedEvaluation S A)) (n+1)).hom c.val) v =
      (resolutionEval (discreteTopRep (openCoinduced S A)) (n+1) c.val
        (fun i => (v i : G))).val 1
  rw [resolutionEval_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual native Shapiro map is bijective. -/
theorem continuousShapiroMap_bijective (n : ℕ) :
    Function.Bijective (continuousShapiroMap S A n) := by
  let U := forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)
  let g := continuousShapiroCochainMap S A
  let h := (U.mapHomologicalComplex (ComplexShape.up ℕ)).map g
  let e0 := nativeContinuousTupleComplexIso (openCoinduced S A)
  let e1 := coinducedTupleComplexIso S A
  let e2 := openSubgroupTupleHomotopyEquiv S A
  let e3 := nativeContinuousTupleComplexIso A
  let E := (homologyMapIso e0 n) ≪≫ (homologyMapIso e1 n) ≪≫ e2.toHomologyIso n
  have hc : h ≫ e3.hom = e0.hom ≫ e1.hom ≫ e2.hom :=
    continuousShapiroCochainComparison S A
  have hh : homologyMap h n ≫ homologyMap e3.hom n = E.hom := by
    change homologyMap h n ≫ homologyMap e3.hom n =
      homologyMap e0.hom n ≫ homologyMap e1.hom n ≫ homologyMap e2.hom n
    rw [← homologyMap_comp, hc, homologyMap_comp, homologyMap_comp]
  let : IsIso (homologyMap e3.hom n) := by
    change IsIso (homologyMapIso e3 n).hom
    infer_instance
  let : IsIso (homologyMap h n ≫ homologyMap e3.hom n) := by rw [hh]; infer_instance
  let : IsIso (homologyMap h n) := IsIso.of_isIso_comp_right (homologyMap h n) (homologyMap e3.hom n)
  let iA := (((homogeneousCochains.{u,u,u} (discreteTopRep A)).sc n).mapHomologyIso U).inv
  let iC := (((homogeneousCochains.{u,u,u} (discreteTopRep (openCoinduced S A))).sc n).mapHomologyIso U).inv
  have hn : U.map (continuousShapiroMap S A n) ≫ iA = iC ≫ homologyMap h n :=
    ShortComplex.mapHomologyIso_inv_naturality (F := U)
      ((shortComplexFunctor (TopModuleCat.{u} k) (ComplexShape.up ℕ) n).map g)
  let : IsIso (U.map (continuousShapiroMap S A n) ≫ iA) := by
    rw [hn]
    infer_instance
  let : IsIso (U.map (continuousShapiroMap S A n)) :=
    IsIso.of_isIso_comp_right (U.map (continuousShapiroMap S A n)) iA
  exact ConcreteCategory.bijective_of_isIso (U.map (continuousShapiroMap S A n))

/-- Continuous Shapiro, in all degrees, with the native canonical map. -/
def continuousShapiroEquiv (n : ℕ) :
    (continuousCohomology.{u,u,u} n (discreteTopRep (openCoinduced S A)) : Type u) ≃ₗ[k]
      (continuousCohomology.{u,u,u} n (discreteTopRep A) : Type u) :=
  LinearEquiv.ofBijective (continuousShapiroMap S A n).hom.toLinearMap
    (continuousShapiroMap_bijective S A n)

@[simp] theorem continuousShapiroEquiv_apply (n : ℕ)
    (x : continuousCohomology.{u,u,u} n (discreteTopRep (openCoinduced S A))) :
    continuousShapiroEquiv S A n x = continuousShapiroMap S A n x := rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
