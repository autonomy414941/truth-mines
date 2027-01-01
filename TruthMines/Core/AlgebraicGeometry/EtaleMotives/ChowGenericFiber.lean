/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperChowDegree
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProductFiberMultiplicity
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiberCycleDimension

/-! # Local rings of the generic fiber
The scheme-theoretic fiber above the generic point of an integral base is a
flat preimmersion into the total space. Thus all local rings, not merely their
residue fields, are unchanged. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false

theorem generic_fiber_stalk_iso (f : X ⟶ Y) [IsIntegral Y] (x : f.fiber (genericPoint Y)) :
    IsIso ((f.fiberι (genericPoint Y)).stalkMap x) := by
  have : Flat (f.fiberι (genericPoint Y)) := MorphismProperty.pullback_fst _ _ (generic_residue_flat Y)
  exact isIso_stalkMap_flat_preimmersion _ _

/-- The generic fiber of a dominant morphism of integral schemes is integral. -/
theorem generic_fiber_integral (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    IsIntegral (f.fiber (genericPoint Y)) := by
  let y := genericPoint Y
  let i := f.fiberι y
  let g := (f.fiberHomeo y).symm ⟨genericPoint X,map_generic_of_dominant f⟩
  have hg : i g = genericPoint X := f.fiberι_fiberHomeo_symm _ _
  have hgen : IsGenericPoint g Set.univ := by
    refine isGenericPoint_iff_specializes.mpr fun t ↦ ⟨fun _ ↦ Set.mem_univ _,fun _ ↦ ?_⟩
    apply i.isEmbedding.isInducing.specializes_iff.mp
    rw [hg]
    exact (genericPoint_spec X).specializes (Set.mem_univ _)
  have : IrreducibleSpace (f.fiber y) := (irreducibleSpace_def _).mpr hgen.isIrreducible
  have (x : f.fiber y) : _root_.IsReduced ((f.fiber y).presheaf.stalk x) := by
    let := generic_fiber_stalk_iso f x
    let e := asIso (i.stalkMap x)
    exact isReduced_of_injective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).1
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨inferInstance,isReduced_of_isReduced_stalk _⟩

/-- Residue field degrees on a scheme-theoretic fiber agree with those on
the original morphism, including inseparable extensions. -/
theorem fiber_residueDegree (f : X ⟶ Y) (y : Y) (x : f.fiber y) :
    (f.fiberToSpecResidueField y).residueDegree x = f.residueDegree (f.fiberι y x) := by
  have h := congrArg (fun k : f.fiber y ⟶ Y ↦ k.residueDegree x) (f.fiber_fac y)
  simpa only [scheme_residueDegree_comp,residueDegree_of_surjective_stalk,one_mul,mul_one] using h.symm

/-- On the generic fiber the length-valued order is the actual order on
the total space; neither normality nor smoothness of the fiber is assumed. -/
theorem generic_fiber_order (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f]
    [IsLocallyNoetherian X] [IsLocallyNoetherian (f.fiber (genericPoint Y))]
    [IsIntegral (f.fiber (genericPoint Y))] (z : X.functionField) (x : f.fiber (genericPoint Y)) :
    let i := f.fiberι (genericPoint Y)
    ∃ h : i (genericPoint (f.fiber (genericPoint Y))) = genericPoint X,
      (f.fiber (genericPoint Y)).ord (functionFieldMapOfGeneric i h z) x = X.ord z (i x) := by
  let y := genericPoint Y
  let i := f.fiberι y
  let g := (f.fiberHomeo y).symm ⟨genericPoint X,map_generic_of_dominant f⟩
  have h : i g = genericPoint X := f.fiberι_fiberHomeo_symm _ _
  have : IsDominant i := dominant_of_hits_generic i h
  have := generic_fiber_stalk_iso f x
  exact ⟨map_generic_of_dominant i,order_restrict_isoStalk i (map_generic_of_dominant i) z x⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
