/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ParameterRegularity

/-! # The full fundamental class specializes correctly through nonreduced cones

A scalar which is regular in the stalk at a generic point is a unit in that
Artinian local ring. Thus the torus meets every component of the deformation;
its weighted fundamental cycle determines their dimensions. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
  (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (I : X.IdealSheafData)
local notation "T" => globalDeformation I
local notation "C" => globalNormalCone I
local notation "p" => globalToOriginal I
local notation "i" => globalConeInclusion I
local notation "t" => timeSection I
local notation "j" => productInclusion I s
local notation "sT" => (p) ≫ s
local notation "Δ" => CycleDimensionFunction.ofField (sT)

theorem time_generic_in_basicOpen (η : genericPoints (T)) : η.val ∈ (T).basicOpen (t) := by
  have hz := coheight_eq_zero_of_component_generic η.prop
  letI : Ring.KrullDimLE 0 ((T).presheaf.stalk η.val) :=
    krullDimLE_of_coheight_le (by simpa using hz.le)
  letI : IsArtinianRing ((T).presheaf.stalk η.val) := isArtinianRing_iff_krullDimLE_zero.mpr ‹_›
  exact ((T).mem_basicOpen (t) η.val trivial).2
    (IsArtinianRing.isUnit_of_mem_nonZeroDivisors (timeSection_germ_regular I η.val))

theorem time_generic_component_ne (η : genericPoints (T)) : (pointClosure (T) η.val).inclusion.appTop (t) ≠ 0 := by
  let W := pointClosure (T) η.val
  have hy : W.inclusion (genericPoint W.carrier) ∈ (T).basicOpen (t) := by
    rw [pointClosure_generic]
    exact time_generic_in_basicOpen I η
  have hy' : genericPoint W.carrier ∈ W.carrier.basicOpen (W.inclusion.appTop (t)) := by
    rw [←Scheme.preimage_basicOpen_top]
    exact hy
  intro h
  rw [h,Scheme.basicOpen_zero] at hy'
  exact hy'

theorem deformation_generic_degree (n : ℤ) (hx : fundamentalCycle X ∈ degreeCycles (.ofField s) n)
    (η : genericPoints (T)) : (Δ).dim η.val = n+1 := by
  obtain ⟨hu,_⟩ := fundamental_flatPull_product s I n hx
  have hr : ((T).basicOpen (t) : Set T) = Set.range (j) := by
    apply compl_injective
    exact (scalarZero_range (t)).symm.trans (zero_range_product s I)
  have hη : η.val ∈ Set.range (j) := by rw [←hr]; exact time_generic_in_basicOpen I η
  obtain ⟨y,hy⟩ := hη
  have hc : fundamentalCycle (T) η.val ≠ 0 := by
    rw [fundamentalCycle_apply,if_pos η.prop]
    exact_mod_cast (genericMultiplicity_pos η.prop).ne'
  have hy' : fundamentalCycle (pullback s (torusBase k)) y ≠ 0 := by
    have h := (fiberPullCycle_apply_open (j) (fundamentalCycle (T)) y).symm.trans
      (congrArg (fun g : AlgebraicCycle _ ℤ ↦ g y) (fiberPullCycle_fundamental (j)))
    rw [←h,hy]
    exact hc
  have h := (mem_degreeCycles _ _ _).mp hu y hy'
  change (Δ).dim ((j) y) = _ at h
  rwa [hy] at h

/-- No reducedness of the intermediate input is needed. All cone coefficients
are the intrinsic lengths of their generic local rings. -/
theorem specializationToNormalCone_fundamental_pure (n : ℤ)
    (hx : fundamentalCycle X ∈ degreeCycles (.ofField s) n) :
    ∃ hc : fundamentalCycle C ∈ degreeCycles (.ofField ((i) ≫ (sT))) n,
      specializationToNormalCone s I n (QuotientAddGroup.mk (⟨fundamentalCycle X,hx⟩ : degreeCycles (.ofField s) n)) =
        QuotientAddGroup.mk (⟨fundamentalCycle C,hc⟩ : degreeCycles (.ofField ((i) ≫ (sT))) n) := by
  have hd := deformation_generic_degree s I n hx
  have hp : PureFieldDimension (sT) (n+1).toNat := by
    intro η
    have hn : 0 ≤ (Δ).dim η.val := Int.natCast_nonneg _
    rw [hd η] at hn ⊢
    exact (Int.toNat_of_nonneg hn).symm
  exact specializationToNormalCone_fundamental_of_cut s I n hx
    (fundamentalCycle_mem_of_genericDegree Δ (n+1) hd)
    (scalarCut_fundamental_of_regular (sT) hp (t) (time_generic_component_ne I) (timeSection_germ_regular I))

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation