/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.PrincipalDoubleCutSupport
public import TruthMines.Core.Geometry.EtaleMotives.PrincipalSupportChow

/-! # Supported two-cut commutation on each integral cycle generator -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
attribute [local instance] topOpenNonempty

private theorem scalarPrincipal_zero (W : Scheme.{u}) [IsIntegral W] [AlgebraicGeometry.IsNoetherian W] :
    principalCycle (0 : W.functionField) = 0 := by ext z; simp

variable {k : Type u} [Field k]
private theorem pair_on_integral {W D : Scheme.{u}} [IsIntegral W] [AlgebraicGeometry.IsNoetherian W]
    [AlgebraicGeometry.IsNoetherian D] (s : W ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (a b : Γ(W,⊤)) (i : D ⟶ W) [IsClosedImmersion i]
    (h : ∀ y : W, y ∉ W.basicOpen a → y ∉ W.basicOpen b → y ∈ Set.range i)
    (δ : CycleDimensionFunction W) :
    ∃ c ∈ rationalEquivalences (δ.onClosed i) (δ.dim (genericPoint W)-2), c.val =
      cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩
        (scalarCut a (principalCycle (W.germToFunctionField ⊤ b)) -
          scalarCut b (principalCycle (W.germToFunctionField ⊤ a))) := by
  by_cases ha : a = 0
  · subst a
    refine ⟨0,AddSubgroup.zero_mem _,?_⟩
    simp [scalarCut_zero,scalarPrincipal_zero]
  by_cases hb : b = 0
  · subst b
    refine ⟨0,AddSubgroup.zero_mem _,?_⟩
    simp [scalarCut_zero,scalarPrincipal_zero]
  have hmeet (y) (hy : y ∈ verticalPoints a ha ∩ verticalPoints b hb) : y ∈ Set.range i :=
    h y ((mem_verticalPoints a ha y).mp (Finset.mem_inter.mp hy).1).1
      ((mem_verticalPoints b hb y).mp (Finset.mem_inter.mp hy).2).1
  simpa only [←scalarCut_principal,regularFunctionUnit,Units.val_mk0] using
    principalCut_commutator_supported s a b ha hb i hmeet δ

private theorem restrict_closed_fiber {W X D : Scheme.{u}} (f : W ⟶ X) (i : D ⟶ X)
    [IsClosedImmersion f] [IsClosedImmersion i] [CompactSpace X] [CompactSpace W] [CompactSpace D] [CompactSpace (pullback f i : Scheme.{u})] (C : AlgebraicCycle W ℤ) :
    cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩ (cycleExtend ⟨f,f.isClosedEmbedding.injective⟩ C) =
    cycleExtend ⟨pullback.snd f i,(pullback.snd f i).isClosedEmbedding.injective⟩
      (cycleRestrict ⟨pullback.fst f i,(pullback.fst f i).isClosedEmbedding.injective⟩ C) := by
  ext z
  by_cases h : z ∈ Set.range (pullback.snd f i)
  · obtain ⟨w,rfl⟩ := h
    change cycleExtend _ C (i (pullback.snd f i w)) = cycleExtend _ _ (pullback.snd f i w)
    rw [←show f (pullback.fst f i w) = i (pullback.snd f i w) from congrArg (fun g : pullback f i ⟶ X ↦ g w) pullback.condition]
    exact (cycleExtend_apply_image (X:=W) (Y:=X) _ C _).trans
      (cycleExtend_apply_image (X:=pullback f i) (Y:=D) ⟨_,(pullback.snd f i).isClosedEmbedding.injective⟩
        (cycleRestrict ⟨_,(pullback.fst f i).isClosedEmbedding.injective⟩ C) w).symm
  · change cycleExtend _ C (i z) = cycleExtend _ _ z
    rw [Scheme.Pullback.range_snd] at h
    exact (cycleExtend_apply_outside (X:=W) (Y:=X) _ _ h).trans
      (cycleExtend_apply_outside (X:=pullback f i) (Y:=D) _ _ (by change z ∉ Set.range (pullback.snd f i); rw [Scheme.Pullback.range_snd]; exact h)).symm

variable {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
variable (a b : Γ(X,⊤))
local notation "j" => Scheme.IdealSheafData.subschemeι (jointZeroIdeal a b)

private theorem in_joint_zero (y : X) (ha : y ∉ X.basicOpen a) (hb : y ∉ X.basicOpen b) :
    y ∈ Set.range (j) := by
  rw [Scheme.IdealSheafData.range_subschemeι,jointZeroIdeal,Scheme.IdealSheafData.support_sup]
  change y ∈ X.zeroLocus (U:=⊤) (Ideal.span {a} : Ideal Γ(X,⊤)) ∩ X.zeroLocus (U:=⊤) (Ideal.span {b} : Ideal Γ(X,⊤))
  rw [X.zeroLocus_span,X.zeroLocus_span,X.zeroLocus_singleton,X.zeroLocus_singleton]
  exact ⟨ha,hb⟩

include s in
theorem scalarCut_pair_supported_point (δ : CycleDimensionFunction X) (x : X) :
    letI := noetherian_of_immersion (j)
    ∃ c ∈ rationalEquivalences (δ.onClosed (j)) (δ.dim x-2), c.val =
      cycleRestrict ⟨(j),(j).isClosedEmbedding.injective⟩
        (scalarCut a (scalarCut b (pointBasisOne X x)) - scalarCut b (scalarCut a (pointBasisOne X x))) := by
  let W := pointClosure X x
  let f := W.inclusion
  let i := pullback.fst f (j)
  let l := pullback.snd f (j)
  let δW := δ.onClosed f
  letI := noetherian_of_immersion (j)
  letI := noetherian_of_immersion i
  have hmeet (y : W.carrier) (hA : y ∉ W.carrier.basicOpen (f.appTop a)) (hB : y ∉ W.carrier.basicOpen (f.appTop b)) :
      y ∈ Set.range i := by
    change y ∈ Set.range (pullback.fst f (j))
    rw [Scheme.Pullback.range_fst]
    rw [←Scheme.preimage_basicOpen_top] at hA hB
    exact in_joint_zero a b _ hA hB
  have he := pair_on_integral (f ≫ s) (f.appTop a) (f.appTop b) i hmeet δW
  have hedim : δW.dim (genericPoint W.carrier) = δ.dim x := congrArg δ.dim (pointClosure_generic x)
  rw [hedim] at he
  obtain ⟨c,hc,hval⟩ := he
  have hg : ∀ y, (δ.onClosed (j)).dim (l y) = (δW.onClosed i).dim y := fun y ↦
    congrArg δ.dim (congrArg (fun g : pullback f (j) ⟶ X ↦ g y) pullback.condition.symm)
  let ext := extendGraded (δW.onClosed i) (δ.onClosed (j)) (δ.dim x-2) ⟨l,l.isClosedEmbedding.injective⟩ hg
  refine ⟨ext c,?_,?_⟩
  · apply (QuotientAddGroup.eq_zero_iff _).mp
    let push := closedChowPushCompatible l (δW.onClosed i) (δ.onClosed (j)) (δ.dim x-2) hg
    exact (congrArg push ((QuotientAddGroup.eq_zero_iff _).mpr hc)).trans (map_zero _)
  · change cycleExtend ⟨l,l.isClosedEmbedding.injective⟩ c.val = _
    rw [hval,←restrict_closed_fiber,map_sub,scalarCut_point,scalarCut_point]
    unfold scalarBranchCycle IntegralSubscheme.divisor
    rw [scalarCut_closed,scalarCut_closed]
end
end TruthMines.Core.Geometry.EtaleMotives.SingularTame
