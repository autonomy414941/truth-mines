/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ParameterRegularity

/-! # The full fundamental class specializes correctly through nonreduced cones

A scalar which is regular in the stalk at a generic point is a unit in that
Artinian local ring. Thus the torus meets every component of the deformation;
its weighted fundamental cycle determines their dimensions. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
  (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (I : X.IdealSheafData)
local notation "T" => globalDeformation I
local notation "C" => globalNormalCone I
local notation "p" => globalToOriginal I
local notation "i" => globalConeInclusion I
local notation "t" => timeSection I
local notation "j" => productInclusion I s
local notation "sT" => (p) ≫ s
local notation "Δ" => CycleDimensionFunction.ofField (sT)

theorem time_generic_in_basicOpen (η : genericPoints (T)) : η.val ∈ (T).basicOpen (t) :=
  regular_mem_basicOpen_generic (t) η (timeSection_germ_regular I η.val)

theorem time_generic_component_ne (η : genericPoints (T)) : (pointClosure (T) η.val).inclusion.appTop (t) ≠ 0 :=
  regular_component_ne (t) η (timeSection_germ_regular I η.val)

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
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation