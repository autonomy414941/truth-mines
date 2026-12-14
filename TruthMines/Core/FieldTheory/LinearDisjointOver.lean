-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba), Transcendence/Shared/LinearDisjoint.
-- Modified for Truth Mines. Extract the intermediate-field and monomial
-- arguments and change the auxiliary namespace for Lean and Mathlib 4.35.0.
module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Linear disjointness over a common part

`IntermediateField.LinearDisjointOver L A B` bundles `L ≤ A`, `L ≤ B` and standard
linear disjointness of A and B over L. API e.g. `.linearIndependent_left` and
`.algebraicIndependent_left` (families valued in ambient field).
-/

@[expose] public section
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

namespace TruthMines.Core.FieldTheory

open MvPolynomial

lemma algebraicIndependent_iff_monomials {ι : Type*} {x : ι → S} :
    AlgebraicIndependent R x ↔
      LinearIndependent R (fun d : ι →₀ ℕ => d.prod fun i k => x i ^ k) := by
  let f := (aeval (R := R) x).toLinearMap
  have he : (fun d : ι →₀ ℕ => d.prod fun i k => x i ^ k) =
      f ∘ basisMonomials ι R := by
    ext
    simp [f, coe_basisMonomials, aeval_monomial]
  rw [he]
  exact ⟨fun h => (basisMonomials ι R).linearIndependent.map_injOn f h.injOn,
    fun h => LinearMap.injective_of_linearIndependent (basisMonomials ι R).span_eq h⟩

end TruthMines.Core.FieldTheory

namespace IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {L A B : IntermediateField K E} {ι : Type*} {x : ι → E}

structure LinearDisjointOver (L A B : IntermediateField K E) : Prop where
  le_left : L ≤ A
  le_right : L ≤ B
  disjoint : (extendScalars le_left).LinearDisjoint (extendScalars le_right)

open scoped algebraAdjoinAdjoin in
lemma LinearDisjoint.of_algebra_adjoin {s : Set E}
    (h : A.toSubalgebra.LinearDisjoint (Algebra.adjoin K s)) :
    A.LinearDisjoint (adjoin K s) := by
  let b := Module.Free.chooseBasis K A
  exact .of_basis_left b ((LinearIndependent.iff_fractionRing _ _).mp
    (h.linearIndependent_left_of_flat b.linearIndependent))

namespace LinearDisjointOver

variable (h : LinearDisjointOver L A B)

include h

lemma inf_eq : A ⊓ B = L := by
  have he := h.disjoint.inf_eq_bot
  rw [extendScalars_inf] at he
  have he' := congr_arg (restrictScalars K) he
  rwa [extendScalars_restrictScalars, restrictScalars_bot_eq_self] at he'

lemma linearIndependent_left (hx : LinearIndependent L x) (ha : ∀ i, x i ∈ A) :
    LinearIndependent B x :=
  let y : ι → extendScalars h.le_left := fun i => ⟨x i, ha i⟩
  have hy : LinearIndependent L y :=
    LinearIndependent.of_comp (extendScalars h.le_left).val.toLinearMap hx
  (h.disjoint.symm.linearIndependent_right (b := y) hy)

lemma algebraicIndependent_left (hx : AlgebraicIndependent L x) (ha : ∀ i, x i ∈ A) :
    AlgebraicIndependent B x := by
  rw [TruthMines.Core.FieldTheory.algebraicIndependent_iff_monomials] at hx ⊢
  exact h.linearIndependent_left hx (fun _ => _root_.prod_mem fun i _ => _root_.pow_mem (ha i) _)

end LinearDisjointOver

end IntermediateField
