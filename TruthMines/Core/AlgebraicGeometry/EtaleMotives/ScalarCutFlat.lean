/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ScalarCutProper
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatCapProjection

/-! # Flat covariance of the cycle of a scalar cut, with schematic multiplicities -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X T : Scheme.{u}}
attribute [local instance] topOpenNonempty
local instance gFin [_root_.AlgebraicGeometry.IsNoetherian T] : Fintype (genericPoints T) :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype

variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian T]
private theorem flat_scalar_fund [IsIntegral X] (j : T ⟶ X) [LocallyOfFiniteType j] [QuasiCompact j] [Flat j]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {r : ℕ} (hr : FibersOfPureDimension j r)
    (t : Γ(X,⊤)) :
    fiberPullCycle j (principalCycle (X.germToFunctionField ⊤ t)) =
      scalarCut (j.appTop t) (fundamentalCycle T) := by
  let q := X.germToFunctionField ⊤ t
  have branch (η : genericPoints T) : componentPrincipalCycle j η q = scalarBranchCycle (j.appTop t) η.val := by
    let W := pointClosure T η.val
    change W.divisor (functionFieldMapOfGeneric (W.inclusion ≫ j) _ q) =
      W.divisor (W.carrier.germToFunctionField ⊤ (W.inclusion.appTop (j.appTop t)))
    let h := W.inclusion ≫ j
    letI : Nonempty (h ⁻¹ᵁ (⊤ : X.Opens)) := ⟨⟨genericPoint W.carrier,trivial⟩⟩
    exact congrArg W.divisor (ChowPush.fraction_pull_section h (flat_component_generic j η) ⊤ t)
  have all : flatComponentDivisor j q = scalarCut (j.appTop t) (fundamentalCycle T) := by
    rw [fundamentalCycle_eq_sum_pointBasisOne]
    simp only [flatComponentDivisor,map_sum,map_zsmul,scalarCut_point,branch]
  refine Eq.trans ?_ all
  by_cases hq : q = 0
  · change fiberPullCycle j (principalCycle q) = _
    rw [hq]
    have zero (Y : Scheme.{u}) [IsIntegral Y] [_root_.AlgebraicGeometry.IsNoetherian Y] :
        principalCycle (0 : Y.functionField) = 0 := by ext y; simp
    rw [zero,map_zero]
    unfold flatComponentDivisor
    symm
    apply Finset.sum_eq_zero
    intro η _
    let W := pointClosure T η.val
    let φ := functionFieldMapOfGeneric (W.inclusion ≫ j) (flat_component_generic j η)
    change _ • W.divisor (φ.hom 0) = _
    rw [φ.hom.map_zero]
    change _ • cycleExtend _ (principalCycle (0 : (pointClosure T η.val).carrier.functionField)) = _
    rw [zero,map_zero,smul_zero]
  · exact fiberPullCycle_principal j s hr q hq

/-- Commutation already holds for actual integral cycles before passing to rational equivalence,
even for a class with components entirely contained in the zero locus. -/
theorem scalarCut_flat (j : T ⟶ X) [LocallyOfFiniteType j] [QuasiCompact j] [Flat j]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {r : ℕ} (hr : FibersOfPureDimension j r)
    (t : Γ(X,⊤)) (a : AlgebraicCycle X ℤ) :
    fiberPullCycle j (scalarCut t a) = scalarCut (j.appTop t) (fiberPullCycle j a) := by
  let L := (fiberPullCycle j).comp (scalarCut t)
  let R := (scalarCut (j.appTop t)).comp (fiberPullCycle j)
  have e : a ∈ (L-R).ker := cycle_mem_of_pointBasisOne _ a (by
    intro x _
    apply sub_eq_zero.mpr
    change fiberPullCycle j (scalarCut t (pointBasisOne X x)) = scalarCut (j.appTop t) (fiberPullCycle j (pointBasisOne X x))
    let W := pointClosure X x
    let i := W.inclusion
    let l := pullback.fst j i
    let g := pullback.snd j i
    let sq := IsPullback.of_hasPullback j i
    letI : _root_.AlgebraicGeometry.IsNoetherian (pullback j i) := noetherian_of_immersion l
    let incl : W.carrier ↪ X := ⟨i,i.isClosedEmbedding.injective⟩
    have rep : cycleExtend incl (fundamentalCycle W.carrier) = pointBasisOne X x := by
      rw [fundamentalCycle_eq_pointBasisOne,cycleExtend_pointBasisOne]
      exact congrArg (pointBasisOne X) (pointClosure_generic x)
    have ht : g.appTop (i.appTop t) = l.appTop (j.appTop t) := by
      change (g ≫ i).appTop t = (l ≫ j).appTop t
      rw [sq.w]
    have hp := flat_scalar_fund g (i ≫ s) (ChowPush.pureDimension_of_cartesian sq hr) (i.appTop t)
    rw [ht] at hp
    rw [scalarCut_point,←rep, fiberPullCycle_closed_square sq,fiberPullCycle_fundamental,scalarCut_closed]
    change fiberPullCycle j (cycleExtend incl (principalCycle (W.carrier.germToFunctionField ⊤ (i.appTop t)))) = _
    rw [fiberPullCycle_closed_square sq,hp])
  exact sub_eq_zero.mp e

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
