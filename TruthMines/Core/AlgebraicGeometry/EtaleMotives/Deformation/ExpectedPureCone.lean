/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedGysin
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RegularTestCone
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.CenterRestrictions

/-! # An integral test centre in its expected dimension
The ambient test need not be integral or even reduced. The fundamental cycle
of its actual normal cone has the same pure dimension as the test. If the
pulled normal bundle is integral of that dimension, the cone contains its
generic point; a closed subscheme of a reduced scheme with full support is
the whole scheme. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open Projectivization
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] centerNoetherian bundleNoetherian
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  (f : Y ⟶ X) (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
  (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  [_root_.AlgebraicGeometry.IsNoetherian Y]
local notation "J" => I.comap f
local notation "C" => globalNormalCone (J)
local notation "sZ" => Scheme.IdealSheafData.subschemeι (J) ≫ s
local notation "sC" => globalConeInclusion (J) ≫ globalToOriginal (J) ≫ s
local notation "V" => pulledNormalBundle f I c h
local notation "sV" => pulledNormalProjection f I c h ≫ (sZ)
local notation "j" => refinedConeEmbedding f I c h

/-- An integral schematic inverse image in expected dimension implies
cone transversality for a pure test scheme; no flatness or regularity of
the test morphism is required. -/
theorem coneEmbedding_iso_of_integral_expected_dimension [IsIntegral (J).subscheme]
    (p : ℤ) (hy : fundamentalCycle Y ∈ degreeCycles (.ofField s) (p+c))
    (hz : (CycleDimensionFunction.ofField (sZ)).dim (genericPoint (J).subscheme) = p) :
    IsIso (j) := by
  let := totalIntegral (pulledConormal f I) c (pulledFrames f I c h)
  obtain ⟨hc,_⟩ := specializationToNormalCone_fundamental_pure s (J) (p+c) hy
  let x : (C) := normalZeroSection (J) s (genericPoint (J).subscheme)
  let η := genericPoints.ofComponent (α := C)
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  have hn : fundamentalCycle (C) η.val ≠ 0 := by
    rw [fundamentalCycle_apply, if_pos η.prop]
    exact_mod_cast (genericMultiplicity_pos η.prop).ne'
  have hη := (mem_degreeCycles _ _ _).mp hc η.val hn
  have hg : (CycleDimensionFunction.ofField (sV)).dim (genericPoint (V)) = p+c := by
    rw [generic_dimension_flat_pure (pulledNormalProjection f I c h) (sZ)
      (VectorTotalSpace.pureFibers _ c (pulledFrames f I c h)), hz]
  have heq : (j) η.val = genericPoint (V) := by
    by_contra hne
    have hlt := (CycleDimensionFunction.ofField (sV)).dim_lt_generic ((j) η.val) hne
    have he : (CycleDimensionFunction.ofField (sV)).onClosed (j) = .ofField (sC) := by
      rw [ofField_onClosed, ofField_congr (refinedConeEmbedding_over_field f I c h s)]
    rw [← he] at hη
    change (CycleDimensionFunction.ofField (sV)).dim ((j) η.val) = p+c at hη
    exact (ne_of_lt hlt) (hη.trans hg.symm)
  have : Surjective (j) := ⟨fun y ↦ ((genericPoint_spec (V)).specializes (Set.mem_univ y)).mem_closed
    (j).isClosedEmbedding.isClosed_range ⟨η.val,heq⟩⟩
  exact isIso_of_isClosedImmersion_of_surjective (j)
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
