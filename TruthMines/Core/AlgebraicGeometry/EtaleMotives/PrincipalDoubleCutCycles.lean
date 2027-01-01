/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalDoubleCutSupport
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalSupportChow
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedSquareCycleRestriction

/-! # Supported two-cut commutation on each integral cycle generator -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
attribute [local instance] topOpenNonempty

private theorem scalarPrincipal_zero (W : Scheme.{u}) [IsIntegral W] [_root_.AlgebraicGeometry.IsNoetherian W] :
    principalCycle (0 : W.functionField) = 0 := by ext z; simp

variable {k : Type u} [Field k]
private theorem pair_on_integral {W D : Scheme.{u}} [IsIntegral W] [_root_.AlgebraicGeometry.IsNoetherian W]
    [_root_.AlgebraicGeometry.IsNoetherian D] (s : W ⟶ Spec (.of k)) [LocallyOfFiniteType s]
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


variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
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
    rw [hval,←cycleRestrict_extend_closed_square (IsPullback.of_hasPullback f (j)),map_sub,scalarCut_point,scalarCut_point]
    unfold scalarBranchCycle IntegralSubscheme.divisor
    rw [scalarCut_closed,scalarCut_closed]
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
