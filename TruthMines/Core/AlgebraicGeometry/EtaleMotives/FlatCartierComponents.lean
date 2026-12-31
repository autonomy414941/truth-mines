/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperCartierProjection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullPrincipal

/-! # Flat pullback of a Cartier divisor with all generic multiplicities

For an integral target the pulled-back Weil cycle need not live on an
integral scheme. The Cartier divisor on each reduced component contributes
its Weil cycle with the scheme-theoretic multiplicity of that component.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {k : Type u} [Field k] {T X : Scheme.{u}} [IsIntegral X]
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian T]
variable (j : T ⟶ X) [_root_.AlgebraicGeometry.Flat j] [LocallyOfFiniteType j] [QuasiCompact j]
local instance : Fintype (genericPoints T) :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype

/-- The Weil cycle of a Cartier divisor restricted to one reduced component
of the flat source, viewed as a cycle on the entire source. -/
def componentCartierWeil (η : genericPoints T) (D : cartierDivisors X) : AlgebraicCycle T ℤ :=
  let W := pointClosure T η.val
  cycleExtend ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩
    (cartierWeilCycle W.carrier (pullCartierDivisor (W.inclusion ≫ j) (flat_component_generic j η) D))

set_option backward.isDefEq.respectTransparency false in
/-- The cycle identity behind Stacks, Lemma 42.26.1, over an arbitrary field.
Pullback is the flat pullback with fibre lengths; the component formula
uses the lengths at all generic points even in the presence of nilpotents. -/
theorem flat_cartierWeil_components (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    {r : ℕ} (hr : FibersOfPureDimension j r) (D : cartierDivisors X) :
    fiberPullCycle j (cartierWeilCycle X D) =
      ∑ η : genericPoints T, (genericMultiplicity T η.val : ℤ) • componentCartierWeil j η D := by
  ext z
  obtain ⟨U,hz,q,hq⟩ := D.property (j z)
  have hX : cartierWeilCycle X D (j z) = principalCycle q.val (j z) := by
    change (cartierGermOrder X (j z) (D.val (j z))).toAdd = _
    rw [hq (j z) hz,cartierGermOrder_principal]; rfl
  have hT (η : genericPoints T) :
      componentPrincipalCycle j η q.val z = componentCartierWeil j η D z := by
    let W := pointClosure T η.val
    let i : W.carrier ↪ T := ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩
    let g := W.inclusion ≫ j
    let hg := flat_component_generic j η
    change cycleExtend i (principalCycle (functionFieldMapOfGeneric g hg q.val)) z =
      cycleExtend i (cartierWeilCycle W.carrier (pullCartierDivisor g hg D)) z
    by_cases h : z ∈ Set.range i
    · obtain ⟨w,rfl⟩ := h
      rw [cycleExtend_apply_image,cycleExtend_apply_image]
      change _ = (cartierGermOrder W.carrier w (cartierGermPull g hg w (D.val (g w)))).toAdd
      rw [hq (g w) hz,cartierGermPull_principal,cartierGermOrder_principal]; rfl
    · rw [cycleExtend_apply_outside i _ h,cycleExtend_apply_outside i _ h]
  rw [fiberPullCycle_at,hX,← fiberPullCycle_at,fiberPullCycle_principal j s hr q.val q.ne_zero]
  simp only [flatComponentDivisor,Function.locallyFinsuppWithin.coe_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun η _ ↦ congrArg (fun n : ℤ ↦ (genericMultiplicity T η.val : ℤ) • n) (hT η)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
