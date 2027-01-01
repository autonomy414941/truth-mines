/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalCycle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowGroups

/-! # The integral cycle of a point as an actual closed subscheme

A point is represented by the schematic image of its own residue field. The
resulting closed subscheme has no arbitrary choice of component or equation.
In particular every integral closed presentation of a cycle is recovered, not
just a selection of smooth or normal subschemes.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Set
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Z : Scheme.{u}}

/-- The reduced integral closure of a point in its ambient scheme. -/
def pointClosure (X : Scheme.{u}) (x : X) : IntegralSubscheme X where
  carrier := (X.fromSpecResidueField x).image
  inclusion := (X.fromSpecResidueField x).imageι
  integral := integral_scheme_image _

@[simp] theorem pointClosure_range (x : X) :
    Set.range (pointClosure X x).inclusion = closure {x} := by
  change Set.range (X.fromSpecResidueField x).imageι = _
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι,
    Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField]

private theorem closure_generic_image (W : IntegralSubscheme X) :
    closure {W.inclusion (genericPoint W.carrier)} = Set.range W.inclusion := by
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨_,rfl⟩)
      W.inclusion.isClosedEmbedding.isClosed_range
  · rintro _ ⟨w,rfl⟩
    exact (((genericPoint_spec W.carrier).specializes (Set.mem_univ w)).map
      W.inclusion.continuous).mem_closure

@[simp] theorem pointClosure_generic (x : X) :
    (pointClosure X x).inclusion (genericPoint (pointClosure X x).carrier) = x := by
  apply ((inseparable_iff_closure_eq).mpr ?_).eq
  rw [closure_generic_image,pointClosure_range]

theorem reducedSource_radical_ker (f : Z ⟶ X) [QuasiCompact f]
    [_root_.AlgebraicGeometry.IsReduced Z] : f.ker.radical = f.ker := by
  ext U : 2
  rw [Scheme.IdealSheafData.radical_ideal,Scheme.Hom.ker_apply,RingHom.ker_eq_comap_bot]
  exact Ideal.radical_eq_iff.mpr (Ideal.isRadical_bot.comap _)

private theorem kernel_eq_of_equal_support {Z' : Scheme.{u}} (i : Z ⟶ X) (j : Z' ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j] [_root_.AlgebraicGeometry.IsReduced Z]
    [_root_.AlgebraicGeometry.IsReduced Z'] (hs : Set.range i = Set.range j) : i.ker = j.ker := by
  have h : i.ker.support = j.ker.support := by
    apply SetLike.coe_injective
    simp only [Scheme.Hom.support_ker,hs]
  calc i.ker = i.ker.radical := (reducedSource_radical_ker i).symm
       _ = Scheme.IdealSheafData.vanishingIdeal i.ker.support :=
         Scheme.IdealSheafData.vanishingIdeal_support.symm
       _ = Scheme.IdealSheafData.vanishingIdeal j.ker.support := congrArg _ h
       _ = _ := Scheme.IdealSheafData.vanishingIdeal_support.trans (reducedSource_radical_ker j)

theorem pointClosure_kernel (W : IntegralSubscheme X) :
    W.inclusion.ker = (pointClosure X (W.inclusion (genericPoint W.carrier))).inclusion.ker := by
  apply kernel_eq_of_equal_support
  rw [pointClosure_range,closure_generic_image]

/-- The comparison isomorphism over the ambient scheme. -/
def pointClosureIso (W : IntegralSubscheme X) :
    W.carrier ≅ (pointClosure X (W.inclusion (genericPoint W.carrier))).carrier := by
  let i := (pointClosure X (W.inclusion (genericPoint W.carrier))).inclusion
  have he := (pointClosure_kernel W).symm
  let f := IsClosedImmersion.lift i W.inclusion he.le
  let : IsIso f := IsClosedImmersion.isIso_lift i W.inclusion he
  exact asIso f

@[reassoc (attr := simp)] theorem pointClosureIso_over (W : IntegralSubscheme X) :
    (pointClosureIso W).hom ≫ (pointClosure X (W.inclusion (genericPoint W.carrier))).inclusion =
      W.inclusion := IsClosedImmersion.lift_fac _ _ _

/-- The actual fundamental cycle of a point closure pushes to the corresponding
point basis vector of the native cycle space. -/
theorem pointClosure_fundamentalCycle [_root_.AlgebraicGeometry.IsNoetherian X] (x y : X) :
    let W := pointClosure X x
    cycleExtend (X := W.carrier) (Y := X) ⟨W.inclusion, W.inclusion.isClosedEmbedding.injective⟩
      (fundamentalCycle W.carrier) y = if y = x then 1 else 0 := by
  let W := pointClosure X x
  change cycleExtend _ _ _ = _
  by_cases hy : y ∈ Set.range W.inclusion
  · obtain ⟨z,rfl⟩ := hy
    have e := cycleExtend_apply_image (X := W.carrier) (Y := X)
      ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩ (fundamentalCycle W.carrier) z
    calc _ = fundamentalCycle W.carrier z := e
         _ = _ := ?_
    rw [fundamentalCycle_of_integral]
    have h : W.inclusion z = x ↔ z = genericPoint W.carrier := by
      rw [← pointClosure_generic x]
      exact W.inclusion.isClosedEmbedding.injective.eq_iff
    exact if_congr h.symm rfl rfl
  · have hne : y ≠ x := fun h ↦ hy (h ▸ ⟨genericPoint W.carrier,pointClosure_generic x⟩)
    calc _ = 0 := cycleExtend_apply_outside (X := W.carrier) (Y := X)
                    ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩ (fundamentalCycle W.carrier) hy
         _ = _ := by simp [hne]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
