/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.OpenCoinducedTrace
public import Mathlib.Algebra.Homology.Additive

/-!
# Continuous corestriction for open subgroups

The actual finite coefficient trace, following the inverse of continuous
Shapiro, gives corestriction in every degree. Its composite with the native
restriction map is multiplication by the subgroup index.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open NativeBar

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (S : OpenSubgroup G) (A : Rep.{u,u,u} k G)

/-- The native restriction to any subgroup, with its subtype topology. -/
abbrev nativeSubgroupRestriction (K : Subgroup G) (n : ℕ) :
    continuousCohomology.{u,u,u} n (discreteTopRep A) ⟶
      continuousCohomology.{u,u,u} n (discreteTopRep (Rep.res K.subtype A)) :=
  ContinuousCohomology.map.{u,u,u} (continuousSubgroupInclusion K)
    (discreteTopHom (𝟙 (Rep.res K.subtype A))) n

abbrev nativeOpenSubgroupRestriction (n : ℕ) :
    continuousCohomology.{u,u,u} n (discreteTopRep A) ⟶
      continuousCohomology.{u,u,u} n (discreteTopRep (openSubgroupRestricted S A)) :=
  nativeSubgroupRestriction A S.toSubgroup n

abbrev continuousCoinducedUnitMap (n : ℕ) :
    continuousCohomology.{u,u,u} n (discreteTopRep A) ⟶
      continuousCohomology.{u,u,u} n (discreteTopRep (openCoinduced S (openSubgroupRestricted S A))) :=
  ContinuousCohomology.map.{u,u,u} (ContinuousMonoidHom.id G)
    (discreteTopHom (openCoinducedUnit S A)) n

/-- The adjunction unit followed by the canonical Shapiro map is the
actual native restriction map. -/
theorem continuousCoinducedUnit_Shapiro (n : ℕ) :
    continuousCoinducedUnitMap S A n ≫ continuousShapiroMap S (openSubgroupRestricted S A) n =
      nativeOpenSubgroupRestriction S A n := by
  let f := discreteTopHom (f := MonoidHom.id G) (X := A)
    (Y := openCoinduced S (openSubgroupRestricted S A)) (openCoinducedUnit S A)
  let g := discreteTopHom (openCoinducedEvaluation S (openSubgroupRestricted S A))
  have he : ((TopRep.resFunctor (openSubgroupInclusion S : S →* G)).map f) ≫ g =
      discreteTopHom (𝟙 (openSubgroupRestricted S A)) := by
    ext x
    change A.ρ (1 : G) x = x
    rw [map_one]
    rfl
  have h := ContinuousCohomology.map_comp.{u,u,u} (ContinuousMonoidHom.id G)
    (openSubgroupInclusion S) f g n
  change ContinuousCohomology.map.{u,u,u} (openSubgroupInclusion S)
    (((TopRep.resFunctor (openSubgroupInclusion S : S →* G)).map f) ≫ g) n = _ at h
  rw [he] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by a natural number on the coefficient module induces
that same multiplication on actual continuous cohomology. -/
theorem nativeContinuousMap_nsmul_id (r n : ℕ) :
    ContinuousCohomology.map.{u,u,u} (X := discreteTopRep A) (Y := discreteTopRep A)
      (ContinuousMonoidHom.id G) (r • 𝟙 (discreteTopRep A)) n = r • 𝟙 _ := by
  let T := discreteTopRep A
  have h : ContinuousCohomology.cochainsMap.{u,u,u} (X := T) (Y := T) (ContinuousMonoidHom.id G)
      (r • 𝟙 T) = r • 𝟙 _ := by
    ext m : 1
    ext : 1
    apply ContinuousLinearMap.ext
    intro c
    apply Subtype.ext
    apply resolutionEval_injective
    funext v
    change resolutionEval T (m+1)
      ((resolutionMap (X := T) (Y := T) (ContinuousMonoidHom.id G) (r • 𝟙 T) (m+1)).hom c.val) v =
        resolutionEval T (m+1) (r • c.val) v
    have h_eval := resolutionEval_map (A := T) (B := T)
      (ContinuousMonoidHom.id G) (r • 𝟙 T) (m+1) c.val v
    rw [h_eval]
    change r • resolutionEval T (m+1) c.val v = _
    simpa only [Nat.cast_smul_eq_nsmul] using
      (resolutionEval_smul T (m+1) (r : k) c.val v).symm
  change homologyMap (ContinuousCohomology.cochainsMap.{u,u,u} (X := T) (Y := T)
    (ContinuousMonoidHom.id G) (r • 𝟙 T)) n = _
  rw [h]
  change (homologyFunctor (TopModuleCat.{u} k) (ComplexShape.up ℕ) n).map (r • 𝟙 _) = _
  rw [Functor.map_nsmul]
  exact congrArg (r • ·) ((homologyFunctor (TopModuleCat.{u} k) (ComplexShape.up ℕ) n).map_id
    (TopRep.homogeneousCochains T))

variable [CompactSpace G]

abbrev continuousCoinducedTraceMap (n : ℕ) :
    continuousCohomology.{u,u,u} n (discreteTopRep (openCoinduced S (openSubgroupRestricted S A))) ⟶
      continuousCohomology.{u,u,u} n (discreteTopRep A) :=
  ContinuousCohomology.map.{u,u,u} (ContinuousMonoidHom.id G)
    (discreteTopHom (openCoinducedTrace S A)) n

set_option backward.isDefEq.respectTransparency false in
/-- On native cohomology the trace after the unit is multiplication by
the actual subgroup index. -/
theorem continuousCoinducedTrace_Unit (n : ℕ) :
    continuousCoinducedUnitMap S A n ≫ continuousCoinducedTraceMap S A n =
      S.toSubgroup.index • 𝟙 _ := by
  let f := discreteTopHom (f := MonoidHom.id G) (X := A)
    (Y := openCoinduced S (openSubgroupRestricted S A)) (openCoinducedUnit S A)
  let g := discreteTopHom (f := MonoidHom.id G)
    (X := openCoinduced S (openSubgroupRestricted S A)) (Y := A) (openCoinducedTrace S A)
  have he : ((TopRep.resFunctor (MonoidHom.id G)).map f) ≫ g =
      S.toSubgroup.index • 𝟙 (discreteTopRep A) := by
    ext x
    exact openCoinducedTrace_unit S A x
  have h := ContinuousCohomology.map_comp.{u,u,u} (ContinuousMonoidHom.id G)
    (ContinuousMonoidHom.id G) f g n
  change ContinuousCohomology.map.{u,u,u} (ContinuousMonoidHom.id G)
    (((TopRep.resFunctor (MonoidHom.id G)).map f) ≫ g) n = _ at h
  calc
    _ = ContinuousCohomology.map.{u,u,u} (X := discreteTopRep A) (Y := discreteTopRep A)
        (ContinuousMonoidHom.id G) (((TopRep.resFunctor (MonoidHom.id G)).map f) ≫ g) n := h.symm
    _ = ContinuousCohomology.map.{u,u,u} (X := discreteTopRep A) (Y := discreteTopRep A)
        (ContinuousMonoidHom.id G) (S.toSubgroup.index • 𝟙 (discreteTopRep A)) n :=
      congrArg (fun t => ContinuousCohomology.map.{u,u,u} (X := discreteTopRep A)
        (Y := discreteTopRep A) (ContinuousMonoidHom.id G) t n) he
    _ = _ := nativeContinuousMap_nsmul_id A _ n

variable [LocallyCompactSpace G]

/-- The ordinary corestriction on actual native continuous cohomology,
the finite coefficient trace after the inverse Shapiro isomorphism. -/
def continuousCorestriction (n : ℕ) :
    (continuousCohomology.{u,u,u} n (discreteTopRep (openSubgroupRestricted S A)) : Type u) →ₗ[k]
      (continuousCohomology.{u,u,u} n (discreteTopRep A) : Type u) :=
  (continuousCoinducedTraceMap S A n).hom.toLinearMap ∘ₗ
    (continuousShapiroEquiv S (openSubgroupRestricted S A) n).symm.toLinearMap

/-- The classical transfer identity in every degree with arbitrary
discrete continuous coefficients: corestriction after restriction is
multiplication by the index of the open subgroup. -/
theorem continuousCorestriction_restriction (n : ℕ)
    (x : continuousCohomology.{u,u,u} n (discreteTopRep A)) :
    continuousCorestriction S A n (nativeOpenSubgroupRestriction S A n x) =
      S.toSubgroup.index • x := by
  let E := continuousShapiroEquiv S (openSubgroupRestricted S A) n
  have h : E (continuousCoinducedUnitMap S A n x) = nativeOpenSubgroupRestriction S A n x :=
    congrArg (fun f => f x) (continuousCoinducedUnit_Shapiro S A n)
  change continuousCoinducedTraceMap S A n
    (E.symm (nativeOpenSubgroupRestriction S A n x)) = _
  rw [← h, LinearEquiv.symm_apply_apply]
  exact congrArg (fun f => f x) (continuousCoinducedTrace_Unit S A n)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
