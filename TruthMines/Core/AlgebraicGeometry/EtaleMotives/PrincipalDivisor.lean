module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Topology.KrullDimension

/-!
# Principal cycles of rational functions

A nonzero rational function on an integral Noetherian scheme is a unit on some
nonempty open. Its orders can therefore be nonzero only at the codimension-one
points of a proper closed subset. Encoding those orders directly in the ambient
algebraic cycle group keeps the multiplicities from the actual local rings,
including at singular points.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry TopologicalSpace Order Set Filter
open scoped Topology

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]

/-- Only finitely many ambient codimension-one points can lie outside one
nonempty open of an integral Noetherian scheme. -/
theorem finite_codimensionOne_outside (U : X.Opens) (hU : Nonempty U) :
    {x : X | x ∉ U ∧ coheight x = 1}.Finite := by
  let F : Set X := (U : Set X)ᶜ
  have hc : IsClosed F := U.isOpen.isClosed_compl
  let : QuasiSober F := hc.isClosedEmbedding_subtypeVal.quasiSober
  have hproper : closure F ≠ univ := by
    rw [hc.closure_eq]
    intro h
    obtain ⟨x⟩ := hU
    have hx : x.1 ∈ F := h.symm ▸ Set.mem_univ x.1
    exact hx x.2
  exact NoetherianSpace.finite_coheight_one_of_closure_ne_univ (p := F) hproper

/-- Finiteness of the support of the divisor of a rational function on a
Noetherian integral scheme. -/
theorem finite_support_order (f : X.functionField) : (Function.support (X.ord f)).Finite := by
  classical
  by_cases hf : f = 0
  · subst f
    simp
  obtain ⟨U, _, a, hU, ha, hua⟩ := exists_isUnit_germ_eq X f hf
  let : Nonempty U := hU
  apply (finite_codimensionOne_outside U hU).subset
  intro z hz
  have hn : X.ord f z ≠ 0 := hz
  refine ⟨?_, by_contra fun h ↦ hn (X.ord_eq_zero_of_coheight_neq_one h f)⟩
  intro hzU
  exact hn (ha ▸ X.ord_of_isUnit hua hzU)

/-- The principal algebraic cycle. Its multiplicity at a point is the local
order, which vanishes away from codimension one. -/
def principalCycle (f : X.functionField) : AlgebraicCycle X ℤ where
  toFun := X.ord f
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' x _ :=
    ⟨Set.univ, Filter.univ_mem, by simpa using finite_support_order f⟩

@[simp] theorem principalCycle_apply (f : X.functionField) (x : X) :
    principalCycle f x = X.ord f x := rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
