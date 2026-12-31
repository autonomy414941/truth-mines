/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Compactness.Compact

/-! # Invariant open neighborhoods under a compact group action -/

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace TruthMines.Core.Geometry.SmoothGroupAction

variable (G : Type*) {M : Type*} [Group G] [MulAction G M]

/-- The largest invariant subset of a set, for the actual group action. -/
def invariantCore (s : Set M) : Set M := {x | ∀ g : G, g • x ∈ s}

theorem invariantCore_subset (s : Set M) : invariantCore G s ⊆ s := by
  intro x hx
  simpa using hx 1

theorem smul_mem_invariantCore {s : Set M} {x : M} (hx : x ∈ invariantCore G s)
    (g : G) : g • x ∈ invariantCore G s := by
  intro h
  simpa only [mul_smul] using hx (h * g)

theorem fixed_mem_invariantCore {s : Set M} {x : M} (hx : x ∈ s)
    (hfix : ∀ g : G, g • x = x) : x ∈ invariantCore G s := by
  intro g
  rw [hfix g]
  exact hx

variable [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M] [ContinuousSMul G M]

/-- Compactness makes the invariant core of an open neighborhood open. -/
theorem isOpen_invariantCore {s : Set M} (hs : IsOpen s) : IsOpen (invariantCore G s) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let P : Set (G × M) := (fun z : G × M => z.1 • z.2) ⁻¹' s
  have hP : IsOpen P := hs.preimage continuous_smul
  have hsub : (univ : Set G) ×ˢ ({x} : Set M) ⊆ P := by
    rintro ⟨g,y⟩ ⟨_,hy⟩
    change y = x at hy
    subst y
    exact hx g
  obtain ⟨u,v,hu,hv,hu',hv',huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hP hsub
  refine Filter.mem_of_superset (hv.mem_nhds (hv' (mem_singleton x))) ?_
  intro y hy g
  change (g,y) ∈ P
  exact huv ⟨hu' (mem_univ g),hy⟩

end TruthMines.Core.Geometry.SmoothGroupAction
