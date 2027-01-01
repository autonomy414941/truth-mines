/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullPrincipal
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowRelationCycles

/-! # Flat pullback on genuine homogeneous Chow groups

For every flat finite type morphism of pure relative dimension r the
scheme-theoretic fibre pullback descends to CH_p → CH_(p+r). The proof
takes a rational function on every integral closed subscheme, not merely
on the maximal components or on a regular locus.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {k : Type u} [Field k] {T X : Scheme.{u}}
variable (j : T ⟶ X) [LocallyOfFiniteType j] [QuasiCompact j] [_root_.AlgebraicGeometry.Flat j]
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian T]
  {r : ℕ} (hr : FibersOfPureDimension j r) (p : ℤ)

include hr in
/-- The flat inverse image of an arbitrary rational-equivalence generator is
a sum of genuine principal divisors in the shifted degree. -/
theorem flatPull_generator_relation (W : IntegralSubscheme X)
    (hd : (CycleDimensionFunction.ofField f).dim (W.inclusion (genericPoint W.carrier)) = p + 1)
    (q : W.carrier.functionField) (hq : q ≠ 0) :
    fiberPullCycle j (W.divisor q) ∈ relationCycles (.ofField (j ≫ f)) (p + r) := by
  let i := W.inclusion
  let l := pullback.fst j i
  let s := pullback.snd j i
  let g := i ≫ f
  have hN : _root_.AlgebraicGeometry.IsNoetherian (pullback j i) := noetherian_of_immersion l
  have hs : FibersOfPureDimension s r :=
    FibersOfPureDimension.of_closed_square (IsPullback.of_hasPullback j i) hr
  have hp := pureFieldDimension_flat_integral s g hs
  have hw : (genericFieldDimension g : ℤ) = p+1 :=
    (congrArg (fun d : CycleDimensionFunction W.carrier ↦ d.dim (genericPoint W.carrier))
      (ofField_onClosed i f)).symm.trans hd
  have hdim (η : genericPoints (pullback j i : Scheme.{u})) :
      (CycleDimensionFunction.ofField (s ≫ g)).dim η.val = (p+r)+1 := by
    rw [hp η,Nat.cast_add,hw]
    omega
  obtain ⟨c,hc,hcr⟩ := flatComponentDivisor_is_relation s (.ofField (s ≫ g)) (p+r) hdim q hq
  have hc' : fiberPullCycle s (principalCycle q) ∈ relationCycles (.ofField (s ≫ g)) (p+r) :=
    ⟨c,hcr,hc.trans (fiberPullCycle_principal s g hs q hq).symm⟩
  have hsq : l ≫ j ≫ f = s ≫ g := by
    rw [← Category.assoc, show l ≫ j = s ≫ i from pullback.condition, Category.assoc]
  have hδ : (CycleDimensionFunction.ofField (j ≫ f)).onClosed l = .ofField (s ≫ g) :=
    (ofField_onClosed l (j ≫ f)).trans (ofField_congr hsq)
  change fiberPullCycle j (cycleExtend (X := W.carrier) (Y := X) ⟨i,i.isClosedEmbedding.injective⟩
    (principalCycle q)) ∈ _
  rw [fiberPullCycle_closed j i]
  exact relationCycles_closed l _ _ _ hδ _ hc'

/-- The actual graded cycle homomorphism underlying flat pullback. -/
def fiberPullGraded : degreeCycles (.ofField f) p →+ degreeCycles (.ofField (j ≫ f)) (p+r) where
  toFun a := ⟨fiberPullCycle j a.val,fiberPullCycle_mem_degree j f hr p a⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.val b.val)

/-- Flat inverse image on integral-coefficient Chow groups. -/
def chowFlatPull : ChowGroup (.ofField f) p →+ ChowGroup (.ofField (j ≫ f)) (p+r) :=
  ChowGroup.lift _ _ ((QuotientAddGroup.mk' _).comp (fiberPullGraded j f hr p)) (by
    intro W h q hq
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact (mem_relationCycles_iff _ _ _).mp (flatPull_generator_relation j f hr p W h q hq))

@[simp] theorem chowFlatPull_mk (a : degreeCycles (.ofField f) p) :
    chowFlatPull j f hr p ((QuotientAddGroup.mk' _) a) =
      (QuotientAddGroup.mk' _) (fiberPullGraded j f hr p a) := rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
