/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Galois
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Open Galois subgroups and their finite intermediate fields

The ordinary infinite Galois correspondence identifies an open subgroup
with the automorphism group over its fixed field. The identification is a
topological group equivalence for the actual Krull topologies, and the
fixed field is finite over the original base.
-/

@[expose] public noncomputable section

open IntermediateField InfiniteGalois Filter
open scoped Topology
open TruthMines.Core.NumberTheory.Transcendence

namespace TruthMines.Core.NumberTheory.Arith

universe u
variable (K L : Type u) [Field K] [Field L] [Algebra K L] [IsGalois K L]
variable (S : OpenSubgroup (L ≃ₐ[K] L))

theorem openSubgroup_fixingSubgroup_fixedField :
    (IntermediateField.fixedField S.toSubgroup).fixingSubgroup = S.toSubgroup :=
  InfiniteGalois.fixingSubgroup_fixedField (⟨S.toSubgroup,S.isClosed⟩ :
    ClosedSubgroup (L ≃ₐ[K] L))

/-- The actual Krull-topological form of the infinite Galois
correspondence for an open subgroup. -/
def openSubgroupFixedFieldEquiv :
    S ≃ₜ* (L ≃ₐ[IntermediateField.fixedField S.toSubgroup] L) := by
  let E := IntermediateField.fixedField S.toSubgroup
  let e : S ≃* (L ≃ₐ[E] L) :=
    (MulEquiv.subgroupCongr (openSubgroup_fixingSubgroup_fixedField K L S).symm).trans
      (E.fixingSubgroupEquiv)
  have he (g : S) (x : L) : e g x = g.val x := rfl
  letI : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.tower_top (K := K) E
  refine ⟨e,?_,?_⟩
  · change Continuous e
    apply continuous_krull_iff.mpr
    intro x _ σ
    simp only [he]
    exact continuous_krull_iff.mp continuous_subtype_val x
      (Algebra.IsAlgebraic.isAlgebraic x) σ
  · change Continuous e.symm
    apply continuous_induced_rng.mpr
    exact continuous_krull_iff.mpr fun x _ σ => by
      simp only [Function.comp_apply, ← he, e.apply_symm_apply]
      exact eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) σ

@[simp] theorem openSubgroupFixedFieldEquiv_apply (g : S) (x : L) :
    openSubgroupFixedFieldEquiv K L S g x = g.val x := rfl

/-- The fixed field of an open subgroup is a finite extension of the
base, by the actual Krull topology criterion. -/
theorem openSubgroup_fixedField_finite :
    FiniteDimensional K (IntermediateField.fixedField S.toSubgroup) := by
  apply (InfiniteGalois.isOpen_iff_finite _).1
  rw [openSubgroup_fixingSubgroup_fixedField K L S]
  exact S.isOpen

/-- A separable closure remains a separable closure over any intermediate
field, in particular over the finite fixed field of an open subgroup. -/
theorem openSubgroup_fixedField_isSepClosure [IsSepClosure K L] :
    IsSepClosure (IntermediateField.fixedField S.toSubgroup) L :=
  ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K _ L⟩

end TruthMines.Core.NumberTheory.Arith
