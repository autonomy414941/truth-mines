/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalSupportBalance
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GradedPointOperations
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineVerticalCycle

/-! # Closed-immersion covariance of the cycle representing a scalar intersection -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
attribute [local instance] topOpenNonempty

theorem scalar_global_open_field [IsIntegral X] [IsIntegral Y] (j : Y ⟶ X) [IsOpenImmersion j] (t : Γ(X,⊤)) :
    (openFunctionFieldIso j).hom (X.germToFunctionField ⊤ t) = Y.germToFunctionField ⊤ (j.appTop t) := by
  let y := genericPoint Y
  rw [← X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := j y) trivial t,
    ← Y.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := y) trivial (j.appTop t), openFunctionFieldIso_algebraMap]
  apply congrArg (@algebraMap (Y.presheaf.stalk y) Y.functionField _ _ (stalkFunctionFieldAlgebra Y y))
  exact congr($(CommRingCat.hom_ext_iff.mp (j.germ_stalkMap ⊤ y trivial)) t)

theorem scalarBranchCycle_eq_presentation (W : IntegralSubscheme X) (t : Γ(X,⊤)) :
    scalarBranchCycle t (W.inclusion (genericPoint W.carrier)) =
      W.divisor (W.carrier.germToFunctionField ⊤ (W.inclusion.appTop t)) := by
  let B := pointClosure X (W.inclusion (genericPoint W.carrier))
  let e := pointClosureIso W
  let j : W.carrier ↪ B.carrier := ⟨e.hom,e.hom.injective⟩
  let i : B.carrier ↪ X := ⟨B.inclusion,B.inclusion.isClosedEmbedding.injective⟩
  let l : W.carrier ↪ X := ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩
  have h : j.trans i = l := by ext x; exact congrArg (fun m : W.carrier ⟶ X ↦ m x) (pointClosureIso_over W)
  let v := B.carrier.germToFunctionField ⊤ (B.inclusion.appTop t)
  let u := W.carrier.germToFunctionField ⊤ (W.inclusion.appTop t)
  have hf : (openFunctionFieldIso e.hom).hom v = u := by
    rw [show (openFunctionFieldIso e.hom).hom v = _ from scalar_global_open_field e.hom (B.inclusion.appTop t)]
    change W.carrier.germToFunctionField ⊤ ((e.hom ≫ B.inclusion).appTop t) = _
    rw [pointClosureIso_over]
  have hp : principalCycle v = cycleExtend j (principalCycle u) := by
    ext z
    obtain ⟨y,rfl⟩ := e.hom.surjective z
    rw [show cycleExtend j (principalCycle u) (e.hom y) = _ from cycleExtend_apply_image j _ y, ← hf]
    exact (principalCycle_restrict_open e.hom v y).symm
  change cycleExtend i (principalCycle v) = cycleExtend l (principalCycle u)
  rw [hp,cycleExtend_comp,h]

theorem scalarBranchCycle_closed (j : Y ⟶ X) [IsClosedImmersion j] (t : Γ(X,⊤)) (y : Y) :
    scalarBranchCycle t (j y) =
      cycleExtend ⟨j,j.isClosedEmbedding.injective⟩ (scalarBranchCycle (j.appTop t) y) := by
  let W := pointClosure Y y
  let B := W.compClosed j
  have h : B.inclusion (genericPoint B.carrier) = j y := congrArg j (pointClosure_generic y)
  rw [← h,scalarBranchCycle_eq_presentation B t]
  symm
  exact W.extend_divisor_compClosed j _

/-- The honest cycle-level operation before restricting the result to the zero support. -/
def scalarCut (t : Γ(X,⊤)) : AlgebraicCycle X ℤ →+ AlgebraicCycle X ℤ :=
  extendPointCycles (scalarBranchCycle t)

theorem scalarCut_point (t : Γ(X,⊤)) (x : X) : scalarCut t (pointBasisOne X x) = scalarBranchCycle t x := by
  simp [scalarCut,extendPointCycles,pointBasisOne]

theorem scalarCut_principal [IsIntegral X] (t : Γ(X,⊤)) (f : X.functionFieldˣ) :
    scalarCut t (principalCycle f.val) = horizontalCycle t f := by
  classical
  change (((cycleFiniteEquiv X) (principalCycle f.val)).sum (fun x n ↦ n • scalarBranchCycle t x)) = _
  let S := ((cycleFiniteEquiv X) (principalCycle f.val)).support
  have h : S = (finite_support_order f.val).toFinset := by
    ext x
    exact Finsupp.mem_support_iff.trans (Set.Finite.mem_toFinset (finite_support_order f.val)).symm
  unfold Finsupp.sum horizontalCycle
  rw [← h]
  rfl

theorem scalarCut_closed (j : Y ⟶ X) [IsClosedImmersion j] (t : Γ(X,⊤)) (c : AlgebraicCycle Y ℤ) :
    scalarCut t (cycleExtend ⟨j,j.isClosedEmbedding.injective⟩ c) =
      cycleExtend ⟨j,j.isClosedEmbedding.injective⟩ (scalarCut (j.appTop t) c) := by
  let e : Y ↪ X := ⟨j,j.isClosedEmbedding.injective⟩
  let α := (scalarCut t).comp (cycleExtend e)
  let β := (cycleExtend e).comp (scalarCut (j.appTop t))
  have h : c ∈ (α-β).ker := cycle_mem_of_pointBasisOne _ c (by
    intro y _
    apply sub_eq_zero.mpr
    change scalarCut t (cycleExtend e (pointBasisOne Y y)) =
      cycleExtend e (scalarCut (j.appTop t) (pointBasisOne Y y))
    rw [cycleExtend_pointBasisOne,scalarCut_point,scalarCut_point]
    exact scalarBranchCycle_closed j t y)
  exact sub_eq_zero.mp h

theorem scalarCut_zero (c : AlgebraicCycle X ℤ) : scalarCut (0 : Γ(X,⊤)) c = 0 := by
  apply cycle_mem_of_pointBasisOne (scalarCut (0 : Γ(X,⊤))).ker c
  intro x _
  rw [AddMonoidHom.mem_ker,scalarCut_point]
  unfold scalarBranchCycle IntegralSubscheme.divisor
  simp only [map_zero]
  have h : principalCycle (0 : (pointClosure X x).carrier.functionField) = 0 := by ext z; simp
  rw [h,map_zero]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
