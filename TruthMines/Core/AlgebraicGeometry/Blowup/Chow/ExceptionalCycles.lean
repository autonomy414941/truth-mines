/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.ProperCycleRestriction
public import TruthMines.Core.Geometry.EtaleMotives.ChowEnvelopeDescent
public import TruthMines.Core.Geometry.EtaleMotives.FieldChowLocalization

/-! # The exceptional part of the push along a proper modification

Restriction of cycle coefficients is used before taking rational equivalence.
In particular the argument never cancels a closed push on Chow groups. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.Geometry.EtaleMotives TruthMines.Core.Geometry.EtaleMotives.ChowPush
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
variable {K : Type u} [Field K] {X B Z E U V : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem overPush_closed_injective {A T : Scheme.{u}} [CompactSpace A] [CompactSpace T]
    (i : A ⟶ T) [IsClosedImmersion i] (s : T ⟶ Spec (.of K)) [LocallyOfFiniteType s] :
    Function.Injective (overPush i s) := by
  intro a b h
  change AlgebraicCycle.map i (CycleDimensionFunction.ofField (i ≫ s)).dim _ a =
    AlgebraicCycle.map i (CycleDimensionFunction.ofField (i ≫ s)).dim _ b at h
  rw [← ofField_onClosed i s] at h
  change AlgebraicCycle.map i ((CycleDimensionFunction.ofField s).dim ∘ i) _ a =
    AlgebraicCycle.map i ((CycleDimensionFunction.ofField s).dim ∘ i) _ b at h
  rw [closedCyclePush_eq_extend,closedCyclePush_eq_extend] at h
  exact (cycleRestrict_extend _ a).symm.trans
    ((congrArg (cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩) h).trans (cycleRestrict_extend _ b))

variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian B]
  [AlgebraicGeometry.IsNoetherian Z] [AlgebraicGeometry.IsNoetherian E]
  [AlgebraicGeometry.IsNoetherian U] [AlgebraicGeometry.IsNoetherian V]
variable (b : B ⟶ X) [IsProper b] (i : Z ⟶ X) [IsClosedImmersion i]
    (j : E ⟶ B) [IsClosedImmersion j] (g : E ⟶ Z) [IsProper g]
    (sq : IsPullback j g b i) (u : U ⟶ X) [IsOpenImmersion u] (v : V ⟶ B) [IsOpenImmersion v]
    (w : V ⟶ U) [IsIso w] (off : IsPullback v w b u) (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]

include sq off in
/-- On integral cycles, a class in the kernel of the proper push comes from
the closed inverse image and its coefficient restriction pushes to zero
already as a cycle on the center. -/
theorem exceptional_cycle_of_kernel (cover : Set.range i = (Set.range u)ᶜ)
    (a : AlgebraicCycle B ℤ) (ha : overPush b s a = 0) :
    let e : E ↪ B := ⟨j,j.isClosedEmbedding.injective⟩
    cycleExtend e (cycleRestrict e a) = a ∧ overPush g (i ≫ s) (cycleRestrict e a) = 0 := by
  let e : E ↪ B := ⟨j,j.isClosedEmbedding.injective⟩
  let ev : V ↪ B := ⟨v,v.isOpenEmbedding.injective⟩
  change cycleExtend e (cycleRestrict e a) = a ∧ overPush g (i ≫ s) (cycleRestrict e a) = 0
  have hg := cycleRestrict_overPush_immersion j g b i sq s a
  have hw := cycleRestrict_overPush_immersion v w b u off s a
  rw [ha,map_zero] at hg hw
  have hv : cycleRestrict ev a = 0 :=
    overPush_closed_injective w (u ≫ s) (hw.symm.trans (map_zero _).symm)
  refine ⟨cycleExtend_restrict_of_support e a ?_,hg.symm⟩
  have hc : Set.range j = (Set.range v)ᶜ := by
    rw [range_of_pullback_square sq,range_of_pullback_square off,cover]
    rfl
  intro x hx
  change x ∈ Set.range j
  rw [hc]
  rintro ⟨y,rfl⟩
  exact hx (congrArg (fun z : AlgebraicCycle V ℤ ↦ z y) hv)

end TruthMines.Core.AlgebraicGeometry.Blowup
end
