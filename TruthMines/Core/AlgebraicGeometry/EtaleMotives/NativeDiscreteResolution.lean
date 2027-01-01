/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousCochainSurjectivity

/-!
# Discreteness and exactness of the native homogeneous resolution

The general compact-source and discrete-target facts are independent
of fields and étale sites. This module retains the original public
declarations and namespace while separating them from the field
comparison's heavier dependencies.
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopRep ContRepresentation ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge

universe u v w

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option autoImplicit false

section General

variable {T : Type u} {V : Type v} [TopologicalSpace T] [CompactSpace T]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]

/-- A compact source and discrete target make the compact-open additive
function space discrete. -/
theorem continuousMap_discrete_of_compact :
    DiscreteTopology C(T, V) := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have h := ContinuousMap.isOpen_setOfPred_range_subset (X := T) (isOpen_discrete ({(0 : V)} : Set V))
  convert h using 1
  ext f
  constructor
  · intro hf
    have hf' : f = 0 := Set.mem_singleton_iff.mp hf
    subst f
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    rfl
  · intro hf
    apply Set.mem_singleton_iff.mpr
    ext x
    exact hf (Set.mem_range_self x)

variable {k : Type u} {G : Type v} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Each term of the actual homogeneous resolution retains discreteness. -/
theorem resolution_discrete [CompactSpace G] (A : TopRep.{max v w} k G)
    [DiscreteTopology (A : Type (max v w))] (n : ℕ) :
    DiscreteTopology (resolutionX A n : Type (max v w)) := by
  induction n with
  | zero => exact inferInstance
  | succ n ih =>
    change DiscreteTopology C(G, resolutionX A n)
    let := ih
    exact continuousMap_discrete_of_compact

/-- Evaluation at the identity contracts the augmented native
homogeneous resolution after forgetting the action. -/
theorem native_resolution_eval_d (A : TopRep k G) (n : ℕ)
    (f : resolutionX A (n+1)) :
    (d A (n+1)).hom f 1 = f - (d A n).hom (f 1) := by
  rw [hom_d_succ]
  rfl

theorem native_resolution_exact (A : TopRep k G) (n : ℕ)
    (f : resolutionX A (n+1)) :
    (d A (n+1)).hom f = 0 ↔ ∃ x : resolutionX A n, (d A n).hom x = f := by
  constructor
  · intro h
    have h' := congrArg (fun f : resolutionX A (n+2) ↦ f 1) h
    rw [native_resolution_eval_d] at h'
    change f - (d A n).hom (f 1) = 0 at h'
    exact ⟨f 1, (sub_eq_zero.mp h').symm⟩
  · rintro ⟨x, rfl⟩
    have h := congrArg (fun f : resolutionX A n ⟶ resolutionX A (n+2) ↦ f.hom x)
      (d_comp_d A n)
    exact h

theorem native_resolution_augmentation_injective (A : TopRep k G) :
    Function.Injective (d A 0).hom := by
  intro a b h
  have h' := congrArg (fun f : resolutionX A 1 ↦ f 1) h
  exact h'



end General

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
