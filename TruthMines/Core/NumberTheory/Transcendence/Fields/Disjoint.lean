-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba), Transcendence/Fields/Disjoint.
-- Extracted the passage to linear disjointness and closure, with imports for Lean 4.35.
module

public import TruthMines.Core.NumberTheory.Transcendence.Fields.Kaehler
public import Mathlib.FieldTheory.LinearDisjoint

import TruthMines.Core.NumberTheory.Transcendence.Shared.FieldDerivation

/-! # Algebraic disjointness and linear disjointness

Disjoint spans of differentials characterize algebraic disjointness.
In characteristic zero over an algebraically closed base this agrees with
linear disjointness.
-/

@[expose] public section
noncomputable section

universe u

namespace IntermediateField

open TruthMines.Core.NumberTheory.Transcendence Fields Set Module

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
    {A B : IntermediateField F E} {ι : Type*} {a : ι → E}

/-- Algebraic disjointness of two subfields over the base field. -/
def AlgebraicDisjoint (A B : IntermediateField F E) : Prop :=
  ∀ ⦃I : Type u⦄ ⦃x : I → E⦄, AlgebraicIndependent F x → (∀ i, x i ∈ A) →
    AlgebraicIndependent B x

/-! ## Differential criterion -/

section

variable [CharZero E]

theorem algebraicDisjoint_iff :
    A.AlgebraicDisjoint B ↔ Disjoint (dSpan F (A : Set E)) (dSpan F (B : Set E)) := by
  constructor
  · intro h
    obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset F (A : Set E)
    have := (ai_field_iff.mp (h hi (fun x => ht x.2))).2
    rw [Subtype.range_coe] at this
    exact this.mono_left (dSpan_le_iff.mpr hs)
  intro h I x hx hm
  exact ai_field_iff.mpr ⟨hx, h.mono_left (dSpan_mono (range_subset_iff.mpr hm))⟩

namespace AlgebraicDisjoint

theorem acl (h : A.AlgebraicDisjoint B) : A.acl.AlgebraicDisjoint B.acl := by
  simpa only [algebraicDisjoint_iff, dSpan_acl] using h

/-! ## Linear disjointness -/

theorem liftDeriv (h : A.AlgebraicDisjoint B) (d : Derivation F B B) :
    ∃ d' : Derivation F E E, (∀ x : B, d' x = d x) ∧ ∀ x ∈ A, d' x = 0 := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset F (A : Set E)
  obtain ⟨d', hd, hv⟩ := FieldDerivation.extend_derivation
    (h hi (fun x => ht x.2)) d (fun _ => 0)
  exact ⟨d', hd, fun x hx => FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
    (mem_acl.mp (hs hx)) (fun y hy => hv ⟨y, hy⟩)⟩

/-- Coefficients of a normalized relation are algebraic. -/
theorem coeff_alg (h : A.AlgebraicDisjoint B) (ha : LinearIndependent B a)
    (hm : ∀ i, a i ∈ A) (s : Finset ι) (c : ι → B)
    (hc : ∑ i ∈ s, c i • a i ∈ A) :
    ∀ i ∈ s, IsAlgebraic F (c i) := by
  intro i hi
  refine FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun d => ?_
  obtain ⟨d', hB, hA⟩ := h.liftDeriv d
  apply linearIndependent_iff'.mp ha s (fun j => d (c j)) _ i hi
  rw [← hA _ hc, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (d (c j) : E) * a j = d' ((c j : E) * a j)
  rw [d'.leibniz, hB, hA _ (hm j)]
  simp [mul_comm]

theorem span_alg (h : A.AlgebraicDisjoint B) {s : Set E} (hs : s ⊆ A)
    {x : E} (hx : x ∈ A) (hxs : x ∈ Submodule.span B s) :
    x ∈ Submodule.span ↥(B ⊓ algebraicClosure F E) s := by
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent B s
  rw [← he, ← Subtype.range_coe (s := t)] at hxs
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxs
  refine Submodule.sum_mem _ fun i hi' => ?_
  have hc := (h.coeff_alg hi (fun j => hs (ht j.2)) _ _ hx i hi').isIntegral
  have hm : (c i : E) ∈ B ⊓ algebraicClosure F E :=
    ⟨(c i).2, mem_algebraicClosure_iff.mpr (hc.map B.val).isAlgebraic⟩
  exact (Submodule.span ↥(B ⊓ algebraicClosure F E) s).smul_mem ⟨_, hm⟩ (Submodule.subset_span (ht i.2))

theorem li_of_li_alg (h : A.AlgebraicDisjoint B)
    (ha : LinearIndependent ↥(B ⊓ algebraicClosure F E) a) (hm : ∀ i, a i ∈ A) :
    LinearIndependent B a := by
  rw [linearIndependent_iff_notMem_span] at ha ⊢
  refine fun i hx => ha i (h.span_alg ?_ (hm i) hx)
  rintro _ ⟨j, -, rfl⟩
  exact hm j

theorem ld_of_ld_alg (h : A.AlgebraicDisjoint B)
    (halg : A.LinearDisjoint ↥(B ⊓ algebraicClosure F E)) : A.LinearDisjoint B := by
  let b := Module.Free.chooseBasis F A
  apply LinearDisjoint.of_basis_left b
  exact h.li_of_li_alg (halg.linearIndependent_left b.linearIndependent) fun i => (b i).2

theorem linearDisjoint [IsAlgClosed F] (h : A.AlgebraicDisjoint B) : A.LinearDisjoint B := by
  apply h.ld_of_ld_alg
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F E), inf_bot_eq]
  exact LinearDisjoint.bot_right _

end AlgebraicDisjoint

end

end IntermediateField
