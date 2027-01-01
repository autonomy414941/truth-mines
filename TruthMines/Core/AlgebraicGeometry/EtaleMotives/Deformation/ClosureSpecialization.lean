/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConeFundamental

/-! # The closure-and-intersect formula on every punctured irreducible cycle -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {F : Type u} [Field F] {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
  (base : X ⟶ Spec (CommRingCat.of F)) [LocallyOfFiniteType base] (I : X.IdealSheafData)
local notation "T" => globalDeformation I
local notation "C" => globalNormalCone I
local notation "G" => pullback base (torusBase F)
local notation "j" => productInclusion I base
local notation "i" => globalConeInclusion I
local notation "t" => timeSection I
local notation "hO" => scalarLineRankOne (X := T)
local notation "v" => scalarLineSection (t)
local notation "D" => sectionZeroScheme (hO) (v)
local notation "ι" => sectionZeroImmersion (hO) (v)
local notation "e" => coneTimeZeroIso I
variable (y : ↑(pullback base (torusBase F) : Scheme.{u}))
include y
attribute [local instance] SingularTame.topOpenNonempty
local notation "W" => pointClosure T ((j) y)
local notation "w" => IntegralSubscheme.inclusion W
local notation "E" => IntegralSubscheme.carrier W

/-- The actual principal zero subscheme of the irreducible closure in the total
deformation, not the reduced support of that intersection. -/
def closureTimeIdeal : (E).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {(w).appTop (t)})

/-- View the full cycle of the time-zero intersection of the closure as a cycle
on the normal cone. Each generic coefficient is the length of the local ring. -/
def closureTimeCycle : AlgebraicCycle C ℤ :=
  cycleRestrict ⟨(i),(i).isClosedEmbedding.injective⟩
    (cycleExtend ⟨(w),(w).isClosedEmbedding.injective⟩ (closedSubschemeCycle (closureTimeIdeal base I y)))

private theorem closure_time_nonzero : (w).appTop (t) ≠ 0 := by
  have h := zero_range_product base I
  rw [SingularTame.scalarZero_range] at h
  have er : Set.range (j) = ((T).basicOpen (t) : Set T) := by
    simpa using congrArg (fun S : Set T ↦ Sᶜ) h.symm
  have hy : (w) (genericPoint (E)) ∈ (T).basicOpen (t) := by
    rw [pointClosure_generic]
    exact (congrArg (fun A : Set T ↦ (j) y ∈ A) er).mp ⟨y,rfl⟩
  change genericPoint (E) ∈ (w) ⁻¹ᵁ ((T).basicOpen (t)) at hy
  rw [(w).preimage_basicOpen_top] at hy
  intro h0
  simpa [h0] using hy

private theorem pointCut_eq_closure :
    SingularTame.scalarCut (t) (pointBasisOne T ((j) y)) =
      cycleExtend ⟨(w),(w).isClosedEmbedding.injective⟩ (closedSubschemeCycle (closureTimeIdeal base I y)) := by
  rw [SingularTame.scalarCut_point]
  have p := SingularTame.scalarBranchCycle_eq_presentation (W) (t)
  rw [pointClosure_generic] at p
  rw [p]
  change cycleExtend _ (principalCycle ((E).germToFunctionField ⊤ ((w).appTop (t)))) = _
  rw [← SingularTame.scalar_closedFundamental _ (closure_time_nonzero base I y)]
  rfl

omit y in
private theorem coneTimeZero_transferRestrict (z : AlgebraicCycle T ℤ) :
    cycleExtend (X := D) (Y := C) ⟨(e).inv,(e).inv.isClosedEmbedding.injective⟩
      (cycleRestrict ⟨(ι),(ι).isClosedEmbedding.injective⟩ z) =
    cycleRestrict ⟨(i),(i).isClosedEmbedding.injective⟩ z := by
  ext x
  obtain ⟨d,rfl⟩ := (e).inv.surjective x
  rw [show cycleExtend _ _ ((e).inv d) = _ from cycleExtend_apply_image (X := D) (Y := C)
    ⟨(e).inv,(e).inv.isClosedEmbedding.injective⟩ (cycleRestrict ⟨(ι),(ι).isClosedEmbedding.injective⟩ z) d]
  exact congrArg (fun f : D ⟶ T ↦ z (f d)) (coneTimeZeroIso_inv_fac I).symm

omit y in
theorem timeCycleCap_mk_cycle (Δ : CycleDimensionFunction T) (n : ℤ) (d : degreeCycles Δ (n+1)) :
    ∃ h : cycleRestrict ⟨(i),(i).isClosedEmbedding.injective⟩
      (SingularTame.scalarCut (t) d.val) ∈ degreeCycles (Δ.onClosed (i)) n,
    timeCycleCap I Δ n d = QuotientAddGroup.mk (⟨_,h⟩ : degreeCycles (Δ.onClosed (i)) n) := by
  let z := restrictGraded (Δ.onClosed (ι)) Δ n ⟨(ι),(ι).isClosedEmbedding.injective⟩
    (fun _ ↦ rfl) (SingularTame.gradedScalarCut (t) Δ n d)
  let c := extendGraded (Δ.onClosed (ι)) (Δ.onClosed (i)) n ⟨(e).inv,(e).inv.isClosedEmbedding.injective⟩
    (fun x ↦ congrArg (fun f : D ⟶ T ↦ (Δ).dim (f x)) (coneTimeZeroIso_inv_fac I)) z
  have he : c.val = cycleRestrict ⟨(i),(i).isClosedEmbedding.injective⟩
      (SingularTame.scalarCut (t) d.val) :=
    coneTimeZero_transferRestrict I _
  have hc := c.prop
  rw [he] at hc
  refine ⟨hc,?_⟩
  change toConeChow I Δ n (zeroSupportCycleCap (hO) (v) Δ n d) = _
  rw [SingularTame.scalarSupportCap_representation]
  exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext he)

/-- On every integral generator of the punctured family, the integral Chow map
is the cycle of the entire scheme-theoretic zero locus on the irreducible
closure inside the deformation. The equality holds inside the cone, not only
after pushforward to the total space. -/
theorem productChowSpecialization_point (δ : CycleDimensionFunction T) (n : ℤ)
    (hy : (δ.onOpen (j)).dim y = n+1) :
    ∃ hc : closureTimeCycle base I y ∈ degreeCycles (δ.onClosed (i)) n,
      productChowSpecialization base I δ n (QuotientAddGroup.mk (⟨pointBasisOne (G) y,
        pointBasisOne_mem_degree _ _ _ hy⟩ : degreeCycles (δ.onOpen (j)) (n+1))) =
        QuotientAddGroup.mk (⟨closureTimeCycle base I y,hc⟩ : degreeCycles (δ.onClosed (i)) n) := by
  let d := extendGraded (δ.onOpen (j)) δ (n+1) ⟨(j),(j).isOpenEmbedding.injective⟩ (fun _ ↦ rfl)
    ⟨pointBasisOne (G) y,pointBasisOne_mem_degree _ _ _ hy⟩
  have hd : d.val = pointBasisOne T ((j) y) := cycleExtend_pointBasisOne _ y
  obtain ⟨hr,hv⟩ := timeCycleCap_mk_cycle I δ n d
  have he : cycleRestrict ⟨(i),(i).isClosedEmbedding.injective⟩
      (SingularTame.scalarCut (t) d.val) = closureTimeCycle base I y := by
    rw [hd,pointCut_eq_closure]; rfl
  refine ⟨he ▸ hr,?_⟩
  rw [productChowSpecialization_mk]
  exact hv.trans (congrArg (QuotientAddGroup.mk' _) (Subtype.ext he))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
