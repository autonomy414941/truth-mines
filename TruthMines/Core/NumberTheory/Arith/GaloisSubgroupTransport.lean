/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Galois
public import Mathlib.FieldTheory.Galois.Infinite

/-!
# Krull subgroup transport and embedded finite field extensions

A group identification preserving the underlying automorphism of the
extension field preserves the Krull topology. For a genuine finite
intermediate scalar tower, its relative Galois group is precisely the
open subgroup fixing the image of the middle field, with its actual
subspace topology.
-/

@[expose] public noncomputable section

open IntermediateField InfiniteGalois Filter
open scoped Topology
open TruthMines.Core.NumberTheory.Transcendence

namespace TruthMines.Core.NumberTheory.Arith

universe u
variable {K E L : Type u} [Field K] [Field E] [Field L]
    [Algebra K L] [Algebra E L] [Algebra.IsAlgebraic K L]
    [Algebra.IsAlgebraic E L]

/-- An identification of a subgroup of one Krull Galois group with
another Galois group, preserving underlying field automorphisms,
is a genuine topological group equivalence. -/
def krullSubgroupEquivOfIdentity (S : Subgroup (L ≃ₐ[K] L))
    (e : S ≃* (L ≃ₐ[E] L)) (he : ∀ g x, e g x = g.val x) :
    S ≃ₜ* (L ≃ₐ[E] L) := by
  refine ⟨e,?_,?_⟩
  · change Continuous e
    apply continuous_krull_iff.mpr
    intro x _ σ
    simp only [he]
    exact continuous_krull_iff.mp continuous_subtype_val x
      (Algebra.IsAlgebraic.isAlgebraic x) σ
  · change Continuous e.symm
    apply continuous_induced_rng.mpr
    apply continuous_krull_iff.mpr
    intro x _ σ
    simp only [Function.comp_apply, ← he, e.apply_symm_apply]
    exact eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) σ

section Tower

variable (K E L) [Algebra K E] [IsScalarTower K E L] [FiniteDimensional K E]

/-- The open subgroup fixing the image of an actual finite intermediate
extension, whether or not the extension is normal. -/
def finiteExtensionOpenSubgroup :
    OpenSubgroup (L ≃ₐ[K] L) := by
  let F := (IsScalarTower.toAlgHom K E L).fieldRange
  letI : FiniteDimensional K F := FiniteDimensional.of_injective
    (IsScalarTower.toAlgHom K E L).equivFieldRange.symm.toLinearMap
    (IsScalarTower.toAlgHom K E L).equivFieldRange.symm.injective
  exact ⟨F.fixingSubgroup,F.fixingSubgroup_isOpen⟩

/-- The actual Galois group over an embedded finite middle field is the
open subgroup fixing that image, including its Krull topology. -/
def finiteExtensionOpenSubgroupEquiv :
    finiteExtensionOpenSubgroup K E L ≃ₜ* (L ≃ₐ[E] L) := by
  let S := finiteExtensionOpenSubgroup K E L
  let F := (IsScalarTower.toAlgHom K E L).fieldRange
  let e : S ≃* (L ≃ₐ[E] L) := {
    toFun := fun g => {
      toRingEquiv := g.val.toRingEquiv
      commutes' := fun a =>
        (F.mem_fixingSubgroup_iff g.val).mp g.prop (algebraMap E L a) ⟨a,rfl⟩ }
    invFun := fun g => ⟨g.restrictScalars K,
      (F.mem_fixingSubgroup_iff _).mpr fun x hx => by
        obtain ⟨a,rfl⟩ := hx
        exact g.commutes a⟩
    left_inv := fun _ => Subtype.ext (AlgEquiv.ext fun _ => rfl)
    right_inv := fun _ => AlgEquiv.ext fun _ => rfl
    map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  exact krullSubgroupEquivOfIdentity S.toSubgroup e (fun _ _ => rfl)

@[simp] theorem finiteExtensionOpenSubgroupEquiv_apply
    (g : finiteExtensionOpenSubgroup K E L) (x : L) :
    finiteExtensionOpenSubgroupEquiv K E L g x = g.val x := rfl

end Tower

end TruthMines.Core.NumberTheory.Arith
