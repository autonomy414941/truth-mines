/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteContinuousResolution
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteContinuousCoinduction
public import TruthMines.Core.CategoryTheory.DerivedAcyclicResolutionComparison

/-! Untwisting the diagonal action on the genuine continuous
homogeneous resolution identifies every positive term with
continuous coinduction from the underlying discrete module.
Exact coinduction and its invariant identification imply
acyclicity for the derived invariants functor. -/

@[expose] public noncomputable section

open CategoryTheory Limits TopRep ContRepresentation
open _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.CategoryTheory

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [LocallyCompactSpace G]

set_option backward.isDefEq.respectTransparency false

/-- The actual first diagonal coinduced term of a given discrete
topological representation. -/
abbrev discreteContinuousDiagonalCoinduced (T : TopRep.{0} ℤ G)
    [DiscreteTopology (T : Type)] (hT : Continuous (fun z : G × T => T.ρ z.1 z.2)) :
    DiscreteContinuousRep G := by
  letI := resolution_discrete T 1
  exact discreteContinuousOfTop G (resolutionX T 1) (resolutionJointAction_continuous T hT 1)

/-- Untwist the diagonal action by applying the inverse action of
the evaluation argument. The inverse applies the forward action.
Both maps are continuous-function maps, not maps of all set functions. -/
def discreteContinuousDiagonalUntwist (T : TopRep.{0} ℤ G)
    [DiscreteTopology (T : Type)] (hT : Continuous (fun z : G × T => T.ρ z.1 z.2)) :
    discreteContinuousDiagonalCoinduced G T hT ≅
      discreteContinuousCoinduced G (ModuleCat.of ℤ T) := by
  let S := discreteContinuousDiagonalCoinduced G T hT
  let W := ModuleCat.of ℤ T
  let V := discreteContinuousCoinduced G W
  letI : AddCommGroup (T : Type) := T.hV1
  letI : Module ℤ (T : Type) := T.hV2
  let ρ : Representation ℤ G T := ContRepresentation.toRepresentation ℤ G T T.ρ
  let U := discreteTopRep (Rep.trivial ℤ G W)
  letI : AddCommGroup (S.obj : Type) := S.obj.hV1
  letI : Module ℤ (S.obj : Type) := S.obj.hV2
  letI : AddCommGroup (V.obj : Type) := V.obj.hV1
  letI : Module ℤ (V.obj : Type) := V.obj.hV2
  let e₀ : (S.obj : Type) ≃+ (V.obj : Type) :=
    { toFun := fun x => ⟨fun t => T.ρ t⁻¹ (x t), by
        have h := hT.comp (continuous_inv.prodMk x.continuous)
        exact (continuous_of_discreteTopology (f := fun y : T => show U from y)).comp h⟩
      invFun := fun x => ⟨fun t => T.ρ t (x t), by
        have hx := (continuous_of_discreteTopology (f := fun y : U => show T from y)).comp x.continuous
        exact hT.comp (continuous_id.prodMk hx)⟩
      left_inv := by
        intro x
        apply ContinuousMap.ext
        intro t
        change ρ t (ρ t⁻¹ (x t)) = x t
        rw [← Module.End.mul_apply, ← map_mul]
        simp
      right_inv := by
        intro x
        apply ContinuousMap.ext
        intro t
        change ρ t⁻¹ (ρ t (x t)) = x t
        rw [← Module.End.mul_apply, ← map_mul]
        simp
      map_add' := by
        intro x y
        apply ContinuousMap.ext
        intro t
        change T.ρ t⁻¹ (x t + y t) = T.ρ t⁻¹ (x t) + T.ρ t⁻¹ (y t)
        exact map_add _ _ _ }
  let e := e₀.toIntLinearEquiv (modM := S.obj.hV2) (modM₂ := V.obj.hV2)
  change S ≅ V
  refine ObjectProperty.isoMk _ {
    hom := Rep.ofHom ⟨e.toLinearMap, fun g => ?_⟩
    inv := Rep.ofHom ⟨e.symm.toLinearMap, fun g => ?_⟩
    hom_inv_id := ?_
    inv_hom_id := ?_ }
  · apply LinearMap.ext
    intro x
    apply ContinuousMap.ext
    intro t
    change ρ t⁻¹ (ρ g (x (g⁻¹*t))) =
      ρ (g⁻¹*t)⁻¹ (x (g⁻¹*t))
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv]
  · apply LinearMap.ext
    intro x
    apply ContinuousMap.ext
    intro t
    change ρ t (x (g⁻¹*t)) =
      ρ g (ρ (g⁻¹*t) (x (g⁻¹*t)))
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  · apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply x
  · apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact e.apply_symm_apply x

local instance continuousRepStandardDerived : HasDerivedCategory (DiscreteContinuousRep G) :=
  HasDerivedCategory.standard _
local instance continuousCoeffStandardDerived : HasDerivedCategory (ModuleCat.{0} ℤ) :=
  HasDerivedCategory.standard _

/-- A genuine continuously coinduced module is acyclic for the
canonical right derived invariants functor. -/
theorem discreteContinuousCoinducedAcyclic (V : ModuleCat.{0} ℤ) :
    RightDerivedAcyclic (discreteContinuousInvariants G) (discreteContinuousCoinduced G V) := by
  letI : PreservesFiniteLimits (discreteContinuousCoinduction G ⋙ discreteContinuousInvariants G) :=
    preservesFiniteLimits_of_natIso (discreteContinuousCoinductionInvariantsIso G).symm
  letI : PreservesFiniteColimits (discreteContinuousCoinduction G ⋙ discreteContinuousInvariants G) :=
    preservesFiniteColimits_of_natIso (discreteContinuousCoinductionInvariantsIso G).symm
  exact rightDerivedAcyclic_of_exactComposite
    (discreteContinuousCoinduction G) (discreteContinuousInvariants G) V

/-- Every unaugmented homogeneous resolution term is acyclic for
the true right derived invariants functor. -/
theorem discreteContinuousResolutionAcyclic (A : DiscreteContinuousRep G) (n : ℕ) :
    RightDerivedAcyclic (discreteContinuousInvariants G) ((discreteContinuousResolution G A).X n) := by
  let T := discreteContinuousTop G A
  letI := resolution_discrete T n
  let hn := resolutionJointAction_continuous T (discreteTopRep_action_continuous A.obj A.property) n
  exact rightDerivedAcyclic_of_iso (discreteContinuousInvariants G)
    (discreteContinuousDiagonalUntwist G (resolutionX T n) hn).symm
    (discreteContinuousCoinducedAcyclic G (ModuleCat.of ℤ (resolutionX T n)))

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
