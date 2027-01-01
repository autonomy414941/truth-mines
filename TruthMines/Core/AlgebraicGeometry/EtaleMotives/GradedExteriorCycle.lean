/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProductCycleGrading
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorCycle

/-! # Exterior product of actual homogeneous cycle groups
Over an arbitrary field, integer-graded cycles on the two factors map
bilinearly to the sum of their degrees. This uses all generic components
of each scheme product with their actual scheme-theoretic multiplicities.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

private theorem field_degree_closed {V T : Scheme.{u}} (i : V ⟶ T) [IsClosedImmersion i]
    (h : T ⟶ Spec (.of K)) [LocallyOfFiniteType h] (v : V) :
    (CycleDimensionFunction.ofField h).dim (i v) =
      (CycleDimensionFunction.ofField (i ≫ h)).dim v :=
  congrArg (fun δ : CycleDimensionFunction V ↦ δ.dim v) (ofField_onClosed i h)

theorem integralExteriorCycle_degree (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)]
    (A : IntegralSubscheme X) (B : IntegralSubscheme Y) :
    integralExteriorCycle f g A B ∈ degreeCycles (.ofField (pullback.fst f g ≫ f))
      ((CycleDimensionFunction.ofField f).dim (A.inclusion (genericPoint A.carrier)) +
       (CycleDimensionFunction.ofField g).dim (B.inclusion (genericPoint B.carrier))) := by
  intro p hp
  let i := subschemeProductInclusion f g A B
  by_cases hr : p ∈ Set.range i
  · obtain ⟨w,rfl⟩ := hr
    have hw : w ∈ genericPoints _ := by
      by_contra hn
      exact hp ((integralExteriorCycle_coefficient f g A B w).trans (ite_eq_right hn))
    change (CycleDimensionFunction.ofField (pullback.fst f g ≫ f)).dim (i w) = _
    rw [field_degree_closed i,field_degree_closed A.inclusion,field_degree_closed B.inclusion]
    have hsq : i ≫ pullback.fst f g ≫ f =
        pullback.fst (A.inclusion ≫ f) (B.inclusion ≫ g) ≫ A.inclusion ≫ f := by
      rw [← Category.assoc,show i ≫ pullback.fst f g = _ from pullback.lift_fst ..,Category.assoc]
    change ((pointTranscendenceDegree (i ≫ pullback.fst f g ≫ f) w).toNat : ℤ) = _
    rw [hsq,product_component_pointTranscendenceDegree _ _ w hw,
      Cardinal.toNat_add (pointTranscendenceDegree_lt_aleph0 _ _) (pointTranscendenceDegree_lt_aleph0 _ _),
      Nat.cast_add]
    rfl
  · exact False.elim (hp (integralExteriorCycle_outside f g A B p hr))

private theorem extendPointCycles_mem {T : Scheme.{u}} [CompactSpace T] {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) (v : T → G) (a : AlgebraicCycle T ℤ) (h : ∀ t, a t ≠ 0 → v t ∈ H) :
    extendPointCycles v a ∈ H := by
  classical
  change (∑ t ∈ ((cycleFiniteEquiv T) a).support, ((cycleFiniteEquiv T) a) t • v t) ∈ H
  exact H.sum_mem fun t ht ↦ H.zsmul_mem (h t (Finsupp.mem_support_iff.mp ht)) _

/-- Exterior multiplication of native cycles respects the actual field dimension
grading, on all cycles and not just generators. -/
theorem exteriorCycle_mem_degree (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] [CompactSpace X] [CompactSpace Y]
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] (i j : ℤ)
    (a : degreeCycles (.ofField f) i) (b : degreeCycles (.ofField g) j) :
    exteriorCycle f g a b ∈ degreeCycles (.ofField (pullback.fst f g ≫ f)) (i+j) := by
  let H := degreeCycles (.ofField (pullback.fst f g ≫ f)) (i+j)
  let ev := AddMonoidHom.eval (b : AlgebraicCycle Y ℤ) (N := AlgebraicCycle (pullback f g) ℤ)
  apply extendPointCycles_mem (H.comap ev) _ a.val
  intro x hx
  apply extendPointCycles_mem H _ b.val
  intro y hy
  have e := integralExteriorCycle_degree f g (pointClosure X x) (pointClosure Y y)
  rw [pointClosure_generic,pointClosure_generic,(mem_degreeCycles _ _ _).mp a.property x hx,(mem_degreeCycles _ _ _).mp b.property y hy] at e
  exact e

/-- The actual degree-adding exterior pairing, before rational equivalence. -/
def gradedExteriorCycle (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] [CompactSpace X] [CompactSpace Y]
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] (i j : ℤ) :
    degreeCycles (.ofField f) i →+ degreeCycles (.ofField g) j →+
      degreeCycles (.ofField (pullback.fst f g ≫ f)) (i+j) where
  toFun a := {
    toFun b := ⟨exteriorCycle f g a b, exteriorCycle_mem_degree f g i j a b⟩
    map_zero' := Subtype.ext ((exteriorCycle f g a).map_zero)
    map_add' b c := Subtype.ext ((exteriorCycle f g a).map_add b c) }
  map_zero' := by apply AddMonoidHom.ext; intro b; apply Subtype.ext; exact congrArg (fun h : AlgebraicCycle Y ℤ →+ _ ↦ h b.val) (exteriorCycle f g).map_zero
  map_add' a b := by apply AddMonoidHom.ext; intro c; apply Subtype.ext; exact congrArg (fun h : AlgebraicCycle Y ℤ →+ _ ↦ h c.val) ((exteriorCycle f g).map_add a b)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
