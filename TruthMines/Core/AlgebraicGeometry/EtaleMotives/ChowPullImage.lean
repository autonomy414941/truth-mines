/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowFlatPull

/-! # Representing Chow classes by pulled-back cycles
These auxiliary statements work with the unaltered finite-support cycles
and the actual rational equivalences. Membership in the represented subgroup
on all elements in a degree is equivalent to surjectivity on Chow.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}

theorem pointBasisOne_apply [CompactSpace X] (x y : X) :
    pointBasisOne X x y = if x = y then (1 : ℤ) else 0 := Finsupp.single_apply

theorem pointBasisOne_mem_degree [CompactSpace X] (δ : CycleDimensionFunction X) (p : ℤ)
    (x : X) (h : δ.dim x = p) : pointBasisOne X x ∈ degreeCycles δ p := by
  apply (mem_degreeCycles _ _ _).mpr
  intro y hy
  have he : x = y := by
    by_contra hn
    exact hy ((pointBasisOne_apply x y).trans (ite_eq_right hn))
  exact he ▸ h

/-- Finite cycle induction on the actual geometric support. -/
theorem cycle_mem_of_pointBasisOne [CompactSpace X] (H : AddSubgroup (AlgebraicCycle X ℤ))
    (a : AlgebraicCycle X ℤ) (h : ∀ x, a x ≠ 0 → pointBasisOne X x ∈ H) : a ∈ H := by
  let v := (cycleFiniteEquiv X) a
  have he : a = ∑ x ∈ v.support, v x • pointBasisOne X x := by
    apply (cycleFiniteEquiv X).injective
    rw [map_sum]
    change v = _
    refine v.sum_single.symm.trans ?_
    change ∑ x ∈ v.support, Finsupp.single x (v x) = _
    apply Finset.sum_congr rfl
    intro x _
    rw [map_zsmul]
    simp [pointBasisOne, Finsupp.smul_single]
  rw [he]
  exact H.sum_mem (fun x hx ↦ H.zsmul_mem (h x (Finsupp.mem_support_iff.mp hx)) _)

theorem principalCycle_mem_relation [_root_.AlgebraicGeometry.IsNoetherian X] [IsIntegral X]
    (δ : CycleDimensionFunction X) (p : ℤ) (h : δ.dim (genericPoint X) = p+1)
    (q : X.functionField) (hq : q ≠ 0) : principalCycle q ∈ relationCycles δ p := by
  let W := IntegralSubscheme.whole X
  let a := W.divisorInDegree δ p h q
  have ha : a ∈ rationalEquivalences δ p := AddSubgroup.subset_closure ⟨W,h,q,hq,rfl⟩
  refine ⟨a,ha,?_⟩
  ext x
  exact cycleExtend_apply_image (X := X) (Y := X) ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩
    (principalCycle q) x

variable (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j]
  (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]

/-- Those underlying cycles represented by the inverse image of a homogeneous
base cycle plus rational equivalence in the target degree. -/
def pullImageCycles (p t : ℤ) : AddSubgroup (AlgebraicCycle X ℤ) :=
  ((fiberPullCycle j).comp (degreeCycles (.ofField f) p).subtype).range ⊔
    relationCycles (.ofField (j ≫ f)) t

theorem fiberPull_mem_image (p t : ℤ) (a : degreeCycles (.ofField f) p) :
    fiberPullCycle j a.val ∈ pullImageCycles j f p t := by
  apply (show _ ≤ pullImageCycles j f p t from le_sup_left) (show _ ∈
      ((fiberPullCycle j).comp (degreeCycles (.ofField f) p).subtype).range from ⟨a,rfl⟩)

theorem relation_mem_pullImage (p t : ℤ) {a : AlgebraicCycle X ℤ}
    (ha : a ∈ relationCycles (.ofField (j ≫ f)) t) : a ∈ pullImageCycles j f p t := by
  exact (show relationCycles (.ofField (j ≫ f)) t ≤ pullImageCycles j f p t from le_sup_right) ha

/-- If every point cycle of the target degree has a representative from
the base, the actual quotient pullback is surjective. -/
theorem chowFlatPull_surjective_of_pointBasisOne [_root_.AlgebraicGeometry.Flat j]
    {r : ℕ} (hr : FibersOfPureDimension j r) (p : ℤ)
    (h : ∀ x, (CycleDimensionFunction.ofField (j ≫ f)).dim x = p+r →
      pointBasisOne X x ∈ pullImageCycles j f p (p+r)) :
    Function.Surjective (chowFlatPull j f hr p) := by
  intro c
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ c
  have ha := cycle_mem_of_pointBasisOne (pullImageCycles j f p (p+r)) a.val
    (fun x hx ↦ h x ((mem_degreeCycles _ _ _).mp a.property x hx))
  obtain ⟨_,⟨b,rfl⟩,v,hv,he⟩ := AddSubgroup.mem_sup.mp ha
  refine ⟨QuotientAddGroup.mk' _ b,?_⟩
  rw [chowFlatPull_mk]
  rw [← sub_eq_zero, ← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr

  apply (mem_relationCycles_iff _ _ _).mp
  have hv' : (fiberPullGraded j f hr p b).val - a.val = -v := by
    change fiberPullCycle j b.val + v = a.val at he
    change fiberPullCycle j b.val - a.val = -v
    rw [← he]; abel
  change (fiberPullGraded j f hr p b).val - a.val ∈ _
  rw [hv']; exact (relationCycles _ _).neg_mem hv

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
