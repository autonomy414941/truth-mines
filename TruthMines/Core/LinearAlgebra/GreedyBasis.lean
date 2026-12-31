-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba), CurvePeriods/Geometry/Greedy.
-- Modified for Truth Mines and Lean 4.35.0. Select rows in their own
-- span in any ambient vector space, using the exchange lemmas of Tests.
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Greedy

/-!
# A single basis adapted to all weight thresholds

The finite family need not span the ambient space. Selecting a basis
of minimum weight preserves the spans of all lower level sets at once.
-/

public section
noncomputable section

namespace TruthMines.Core.LinearAlgebra

open Module Finset Function NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype I] [Fintype J]

theorem greedy_basis (v : I → V) (w : I → ℝ)
    (hc : Fintype.card J = finrank K (Submodule.span K (Set.range v))) :
    ∃ f : J → I, LinearIndependent K (v ∘ f) ∧
      ∀ r i, w i ≤ r → v i ∈ Submodule.span K
        (Set.range fun j : { j // w (f j) ≤ r } => v (f j)) := by
  let W := Submodule.span K (Set.range v)
  let u (i : I) : W := ⟨v i,Submodule.subset_span (Set.mem_range_self i)⟩
  let s := univ.filter (fun f : J → I => LinearIndependent K (u ∘ f))
  have hs : s.Nonempty := by
    obtain ⟨L,g,hg,he,hi⟩ := exists_linearIndependent' K v
    let : Fintype L := Fintype.ofInjective g hg
    have hc' : Fintype.card J = Fintype.card L := by
      rw [hc,← he,finrank_span_eq_card hi]
    let e := Fintype.equivOfCardEq hc'
    exact ⟨g ∘ e,mem_filter.mpr ⟨mem_univ _,LinearIndependent.of_comp W.subtype
      (hi.comp e e.injective)⟩⟩
  obtain ⟨f,hf,hmin⟩ := s.exists_min_image (fun f => ∑ j : J, w (f j)) hs
  have hi := (mem_filter.mp hf).2
  have : Module.Finite K W := Module.Finite.span_of_finite _ (Set.finite_range _)
  let B := Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' hc).ge
  have he : ⇑B = u ∘ f := Basis.coe_mk ..
  refine ⟨f,hi.map' W.subtype W.ker_subtype,fun r i hw => ?_⟩
  have hu : v i = W.subtype (u i) := rfl
  rw [hu,← B.sum_repr (u i),map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  by_cases hz : B.repr (u i) j = 0
  · rw [hz,zero_smul]
    exact Submodule.zero_mem _
  have hx : update f j i ∈ s := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [comp_update,← he]
    exact Tests.update_li _ hz
  have hle := hmin _ hx
  rw [Tests.sum_apply_update,le_add_iff_nonneg_left] at hle
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨j,(sub_nonneg.mp hle).trans hw⟩,rfl⟩)

end TruthMines.Core.LinearAlgebra
