import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.Order

/-!
# Cardinal Vertex Connectivity of Complete Multipartite Graphs

This module develops cardinal-valued minimum degree `minDegree G`, cut-sets `IsCutSet G`, minimal
cut-sets `IsMinimalCutSet G`, and vertex connectivity `vertexConnectivity G` for an arbitrary
simple graph `G : SimpleGraph V` (universe-polymorphic in `V`), and proves:

1. **Complete-graph boundary** (`exists_isCutSet_iff_ne_top`, `vertexConnectivity_top_eq_of_fintype`,
   `vertexConnectivity_top_eq_of_infinite`): a graph has no cut-set iff `G = ⊤`, in which case
   `vertexConnectivity ⊤` equals `Fintype.card V - 1` when `V` is finite and `#V` when `V` is
   infinite.
2. **Minimal cut-set characterization** (`isMinimalCutSet_iff_of_completeMultipartite`): in any
   complete multipartite graph (i.e. whenever non-adjacency is an equivalence relation), the minimal
   cut-sets are precisely the neighbor sets `G.neighborSet u` of vertices `u` lying in a
   non-singleton part, and when `G` is non-complete (`G ≠ ⊤`), `vertexConnectivity G` equals the
   infimum of `#S` over minimal cut-sets (`vertexConnectivity_eq_iInf_isMinimalCutSet_of_completeMultipartite`).
3. **Connectivity equals minimum degree** (`vertexConnectivity_eq_minDegree_of_completeMultipartite`):
   for every nonempty complete multipartite graph `G`, `vertexConnectivity G = minDegree G` as
   cardinals, uniformly covering finite, infinite, and mixed-degree graphs.
4. **Connectivity and positive connectivity** (`connected_of_completeMultipartite`,
   `one_le_vertexConnectivity_of_completeMultipartite`): if `V` is nonempty and `G` is complete
   multipartite and not edgeless whenever `Nontrivial V`, then `G` is connected (diameter at most
   two) and has `1 ≤ vertexConnectivity G` whenever `Nontrivial V`.
-/

set_option autoImplicit false

open Cardinal

namespace WeaklyZeroDivisorConnectivity

universe u

variable {V : Type u}

/-- The cardinal degree `#(G.neighborSet vertex)` of a vertex in a simple graph `G`. -/
noncomputable def vertexDegree (G : SimpleGraph V) (vertex : V) : Cardinal.{u} :=
  #(G.neighborSet vertex)

/-- The cardinal minimum degree `⨅ vertex, vertexDegree G vertex` of a simple graph `G`. -/
noncomputable def minDegree (G : SimpleGraph V) : Cardinal.{u} :=
  ⨅ vertex : V, vertexDegree G vertex

/-- A vertex subset `cutSet` is a cut-set of `G` if deleting `cutSet` leaves two distinct vertices
in different connected components of the induced subgraph `G.induce cutSetᶜ`. -/
def IsCutSet (G : SimpleGraph V) (cutSet : Set V) : Prop :=
  ∃ leftVertex rightVertex : V,
    ∃ (hLeft : leftVertex ∉ cutSet) (hRight : rightVertex ∉ cutSet),
      leftVertex ≠ rightVertex ∧
      ¬ (G.induce cutSetᶜ).Reachable ⟨leftVertex, hLeft⟩ ⟨rightVertex, hRight⟩

/-- A cut-set `cutSet` of `G` is minimal if no proper subset of `cutSet` is a cut-set of `G`. -/
def IsMinimalCutSet (G : SimpleGraph V) (cutSet : Set V) : Prop :=
  IsCutSet G cutSet ∧ ∀ subSet : Set V, subSet ⊂ cutSet → ¬ IsCutSet G subSet

/-- The cardinal vertex connectivity `κ(G)` of a simple graph `G`: the minimum cardinality of a
cut-set when one exists, and `minDegree G` when `G` is complete (no cut-set exists). -/
noncomputable def vertexConnectivity (G : SimpleGraph V) : Cardinal.{u} :=
  open Classical in
  if _ : ∃ cutSet : Set V, IsCutSet G cutSet then
    ⨅ cutSet : { cutSet : Set V // IsCutSet G cutSet }, #(cutSet.val)
  else
    minDegree G

/-- A simple graph admits a cut-set if and only if it is not complete (`G ≠ ⊤`). -/
theorem exists_isCutSet_iff_ne_top (G : SimpleGraph V) :
    (∃ cutSet : Set V, IsCutSet G cutSet) ↔ G ≠ ⊤ := by
  constructor
  · rintro ⟨cutSet, leftVertex, rightVertex, hLeft, hRight, hNe, hNotReach⟩ hTop
    subst hTop
    have hAdjInd :
        ((⊤ : SimpleGraph V).induce cutSetᶜ).Adj ⟨leftVertex, hLeft⟩ ⟨rightVertex, hRight⟩ :=
      hNe
    exact hNotReach hAdjInd.reachable
  · intro hNeTop
    have hExistsPair : ∃ leftVertex rightVertex : V, leftVertex ≠ rightVertex ∧
        ¬ G.Adj leftVertex rightVertex := by
      by_contra hAllAdj
      push Not at hAllAdj
      apply hNeTop
      ext leftVertex rightVertex
      simp only [SimpleGraph.top_adj]
      exact ⟨fun hAdj => hAdj.ne, hAllAdj leftVertex rightVertex⟩
    rcases hExistsPair with ⟨leftVertex, rightVertex, hNe, hNotAdj⟩
    refine ⟨({leftVertex, rightVertex} : Set V)ᶜ, leftVertex, rightVertex,
      by simp, by simp, hNe, ?_⟩
    rintro ⟨walk⟩
    cases walk with
    | nil => exact hNe rfl
    | @cons _ midVertex _ hEdge _ =>
      have hMidAdj : G.Adj leftVertex midVertex.val := hEdge
      have hMidMem : midVertex.val ∈ ({leftVertex, rightVertex} : Set V) := by
        simpa using midVertex.prop
      rcases hMidMem with hEqLeft | hEqRight
      · rw [hEqLeft] at hMidAdj
        exact G.loopless.irrefl leftVertex hMidAdj
      · rw [hEqRight] at hMidAdj
        exact hNotAdj hMidAdj

/-- For an infinite complete graph `⊤` on `V`, `vertexConnectivity ⊤ = #V`. -/
theorem vertexConnectivity_top_eq_of_infinite [Infinite V] :
    vertexConnectivity (⊤ : SimpleGraph V) = #V := by
  have hNoCut : ¬ ∃ cutSet : Set V, IsCutSet (⊤ : SimpleGraph V) cutSet := by
    rw [exists_isCutSet_iff_ne_top]
    exact not_not.mpr rfl
  rw [vertexConnectivity, dif_neg hNoCut, minDegree]
  have hDeg : ∀ vertex : V, vertexDegree (⊤ : SimpleGraph V) vertex = #V := by
    intro vertex
    have hNeigh : (⊤ : SimpleGraph V).neighborSet vertex = ({vertex} : Set V)ᶜ := by
      ext other
      simp [ne_comm]
    rw [vertexDegree, hNeigh]
    exact Cardinal.mk_compl_of_infinite {vertex} (by
      rw [Cardinal.mk_singleton]
      exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk V))
  simp_rw [hDeg]
  exact ciInf_const

/-- For a finite nonempty complete graph `⊤` on `V`,
`vertexConnectivity ⊤ = (Fintype.card V - 1 : ℕ)`. -/
theorem vertexConnectivity_top_eq_of_fintype [Fintype V] [Nonempty V] :
    vertexConnectivity (⊤ : SimpleGraph V) = ((Fintype.card V - 1 : ℕ) : Cardinal.{u}) := by
  have hNoCut : ¬ ∃ cutSet : Set V, IsCutSet (⊤ : SimpleGraph V) cutSet := by
    rw [exists_isCutSet_iff_ne_top]
    exact not_not.mpr rfl
  rw [vertexConnectivity, dif_neg hNoCut, minDegree]
  have hDeg : ∀ vertex : V,
      vertexDegree (⊤ : SimpleGraph V) vertex = ((Fintype.card V - 1 : ℕ) : Cardinal.{u}) := by
    intro vertex
    classical
    have hNeigh : (⊤ : SimpleGraph V).neighborSet vertex = ({vertex} : Set V)ᶜ := by
      ext other
      simp [ne_comm]
    rw [vertexDegree, hNeigh, Cardinal.mk_fintype]
    have hCard : Fintype.card (({vertex} : Set V)ᶜ : Set V) = Fintype.card V - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase vertex) (by simp)]
      exact Finset.card_erase_of_mem (Finset.mem_univ vertex)
    rw [hCard]
  simp_rw [hDeg]
  exact ciInf_const

/-- In a complete multipartite graph, non-adjacent vertices have identical neighbor sets. -/
lemma neighborSet_eq_of_not_adj {G : SimpleGraph V}
    (hEquiv : Equivalence (fun left right : V => ¬ G.Adj left right))
    {leftVertex rightVertex : V} (hNotAdj : ¬ G.Adj leftVertex rightVertex) :
    G.neighborSet leftVertex = G.neighborSet rightVertex := by
  ext other
  simp only [SimpleGraph.mem_neighborSet]
  constructor
  · intro hAdjLeft
    by_contra hNotAdjRight
    exact (hEquiv.trans hNotAdj hNotAdjRight) hAdjLeft
  · intro hAdjRight
    by_contra hNotAdjLeft
    exact (hEquiv.trans (hEquiv.symm hNotAdj) hNotAdjLeft) hAdjRight

/-- Every cut-set of a complete multipartite graph contains the neighbor set of some vertex lying
in a non-singleton part. -/
theorem neighborSet_subset_of_isCutSet {G : SimpleGraph V}
    (hEquiv : Equivalence (fun left right : V => ¬ G.Adj left right))
    {cutSet : Set V} (hCut : IsCutSet G cutSet) :
    ∃ baseVertex otherVertex : V,
      otherVertex ≠ baseVertex ∧
      ¬ G.Adj baseVertex otherVertex ∧
      G.neighborSet baseVertex ⊆ cutSet := by
  rcases hCut with ⟨baseVertex, otherVertex, hBaseOut, hOtherOut, hNe, hNotReach⟩
  have hNotAdj : ¬ G.Adj baseVertex otherVertex := by
    intro hAdj
    exact hNotReach (SimpleGraph.Adj.reachable hAdj)
  refine ⟨baseVertex, otherVertex, hNe.symm, hNotAdj, ?_⟩
  intro neigh hNeigh
  by_contra hNeighOut
  have hAdjBase : G.Adj baseVertex neigh := hNeigh
  have hAdjOther : G.Adj otherVertex neigh := by
    rw [← SimpleGraph.mem_neighborSet, ← neighborSet_eq_of_not_adj hEquiv hNotAdj]
    exact hAdjBase
  have hWalkBase :
      (G.induce cutSetᶜ).Reachable ⟨baseVertex, hBaseOut⟩ ⟨neigh, hNeighOut⟩ :=
    SimpleGraph.Adj.reachable hAdjBase
  have hWalkOther :
      (G.induce cutSetᶜ).Reachable ⟨neigh, hNeighOut⟩ ⟨otherVertex, hOtherOut⟩ :=
    SimpleGraph.Adj.reachable hAdjOther.symm
  exact hNotReach (hWalkBase.trans hWalkOther)

/-- The neighbor set of any vertex that has a distinct non-adjacent vertex is a cut-set. -/
theorem isCutSet_neighborSet_of_exists_ne_nonAdj {G : SimpleGraph V} {baseVertex : V}
    (hNonUniv : ∃ otherVertex : V, otherVertex ≠ baseVertex ∧ ¬ G.Adj baseVertex otherVertex) :
    IsCutSet G (G.neighborSet baseVertex) := by
  rcases hNonUniv with ⟨otherVertex, hNe, hNotAdj⟩
  refine ⟨baseVertex, otherVertex, G.loopless.irrefl baseVertex, hNotAdj, hNe.symm, ?_⟩
  rintro ⟨walk⟩
  cases walk with
  | nil => exact hNe rfl
  | @cons _ midVertex _ hEdge _ =>
    exact midVertex.prop hEdge

/-- Exact characterization of minimal cut-sets in any complete multipartite graph. -/
theorem isMinimalCutSet_iff_of_completeMultipartite {G : SimpleGraph V}
    (hEquiv : Equivalence (fun left right : V => ¬ G.Adj left right))
    (cutSet : Set V) :
    IsMinimalCutSet G cutSet ↔
      ∃ baseVertex : V,
        (∃ otherVertex : V, otherVertex ≠ baseVertex ∧ ¬ G.Adj baseVertex otherVertex) ∧
        cutSet = G.neighborSet baseVertex := by
  constructor
  · rintro ⟨hCut, hMin⟩
    rcases neighborSet_subset_of_isCutSet hEquiv hCut with
      ⟨baseVertex, otherVertex, hNe, hNotAdj, hSub⟩
    have hNonUniv :
        ∃ witness : V, witness ≠ baseVertex ∧ ¬ G.Adj baseVertex witness :=
      ⟨otherVertex, hNe, hNotAdj⟩
    have hNeighCut : IsCutSet G (G.neighborSet baseVertex) :=
      isCutSet_neighborSet_of_exists_ne_nonAdj hNonUniv
    have hEq : G.neighborSet baseVertex = cutSet := by
      by_contra hStrictNe
      exact hMin (G.neighborSet baseVertex) ⟨hSub, fun hBack => hStrictNe (Set.Subset.antisymm hSub hBack)⟩ hNeighCut
    exact ⟨baseVertex, hNonUniv, hEq.symm⟩
  · rintro ⟨baseVertex, hNonUniv, rfl⟩
    refine ⟨isCutSet_neighborSet_of_exists_ne_nonAdj hNonUniv, ?_⟩
    intro subSet hSubStrict hSubCut
    rcases neighborSet_subset_of_isCutSet hEquiv hSubCut with
      ⟨otherBase, _, _, _, hOtherSub⟩
    by_cases hAdjBases : G.Adj baseVertex otherBase
    · have hBaseInOther : baseVertex ∈ G.neighborSet otherBase := hAdjBases.symm
      have hBaseInBase : baseVertex ∈ G.neighborSet baseVertex :=
        hSubStrict.1 (hOtherSub hBaseInOther)
      exact G.loopless.irrefl baseVertex hBaseInBase
    · have hNeighEq : G.neighborSet baseVertex = G.neighborSet otherBase :=
        neighborSet_eq_of_not_adj hEquiv hAdjBases
      exact hSubStrict.2 (hNeighEq ▸ hOtherSub)

/-- Every vertex in a non-singleton part has degree at most the degree of any universal vertex. -/
lemma vertexDegree_le_of_universal {G : SimpleGraph V} {nonUniv univVertex : V}
    (hNonUniv : ∃ otherVertex : V, otherVertex ≠ nonUniv ∧ ¬ G.Adj nonUniv otherVertex)
    (hUniv : ∀ otherVertex : V, otherVertex ≠ univVertex → G.Adj univVertex otherVertex) :
    vertexDegree G nonUniv ≤ vertexDegree G univVertex := by
  classical
  have hNe : nonUniv ≠ univVertex := by
    intro hEq
    subst hEq
    rcases hNonUniv with ⟨otherVertex, hOtherNe, hNotAdj⟩
    exact hNotAdj (hUniv otherVertex hOtherNe)
  have hNonUnivMem : nonUniv ∈ G.neighborSet univVertex := hUniv nonUniv hNe
  refine Cardinal.mk_le_of_injective
    (f := fun elem : G.neighborSet nonUniv =>
      if hEq : elem.val = univVertex then
        ⟨nonUniv, hNonUnivMem⟩
      else
        ⟨elem.val, hUniv elem.val hEq⟩) ?_
  intro left right hImg
  have hValImg := congrArg Subtype.val hImg
  by_cases hLeft : left.val = univVertex <;> by_cases hRight : right.val = univVertex
  · exact Subtype.ext (hLeft.trans hRight.symm)
  · simp only [hLeft, hRight, dite_true, dite_false] at hValImg
    exfalso
    have hRightAdj : G.Adj nonUniv right.val := right.prop
    rw [← hValImg] at hRightAdj
    exact G.loopless.irrefl nonUniv hRightAdj
  · simp only [hLeft, hRight, dite_true, dite_false] at hValImg
    exfalso
    have hLeftAdj : G.Adj nonUniv left.val := left.prop
    rw [hValImg] at hLeftAdj
    exact G.loopless.irrefl nonUniv hLeftAdj
  · simp only [hLeft, hRight, dite_false] at hValImg
    exact Subtype.ext hValImg

/-- **Main general graph theorem**: for every nonempty complete multipartite simple graph `G`,
the cardinal vertex connectivity equals the cardinal minimum degree:
`vertexConnectivity G = minDegree G`. -/
theorem vertexConnectivity_eq_minDegree_of_completeMultipartite [Nonempty V] {G : SimpleGraph V}
    (hEquiv : Equivalence (fun left right : V => ¬ G.Adj left right)) :
    vertexConnectivity G = minDegree G := by
  by_cases hHasCut : ∃ cutSet : Set V, IsCutSet G cutSet
  · rw [vertexConnectivity, dif_pos hHasCut]
    have : Nonempty { cutSet : Set V // IsCutSet G cutSet } :=
      let ⟨cutSet, hCut⟩ := hHasCut
      ⟨⟨cutSet, hCut⟩⟩
    apply le_antisymm
    · apply le_ciInf
      intro vertex
      by_cases hNonUniv :
          ∃ otherVertex : V, otherVertex ≠ vertex ∧ ¬ G.Adj vertex otherVertex
      · have hCut : IsCutSet G (G.neighborSet vertex) :=
          isCutSet_neighborSet_of_exists_ne_nonAdj hNonUniv
        exact ciInf_le
          (f := fun cutSet : { cutSet : Set V // IsCutSet G cutSet } => #(cutSet.val))
          (OrderBot.bddBelow _) ⟨G.neighborSet vertex, hCut⟩
      · push Not at hNonUniv
        rcases hHasCut with ⟨sampleCut, hSampleCut⟩
        rcases neighborSet_subset_of_isCutSet hEquiv hSampleCut with
          ⟨nonUniv, witness, hWitnessNe, hWitnessNotAdj, _⟩
        have hNonUnivWitness :
            ∃ otherVertex : V, otherVertex ≠ nonUniv ∧ ¬ G.Adj nonUniv otherVertex :=
          ⟨witness, hWitnessNe, hWitnessNotAdj⟩
        have hCut : IsCutSet G (G.neighborSet nonUniv) :=
          isCutSet_neighborSet_of_exists_ne_nonAdj hNonUnivWitness
        have hLeNonUniv :
            (⨅ cutSet : { cutSet : Set V // IsCutSet G cutSet }, #(cutSet.val)) ≤
              vertexDegree G nonUniv :=
          ciInf_le
            (f := fun cutSet : { cutSet : Set V // IsCutSet G cutSet } => #(cutSet.val))
            (OrderBot.bddBelow _) ⟨G.neighborSet nonUniv, hCut⟩
        exact hLeNonUniv.trans (vertexDegree_le_of_universal hNonUnivWitness hNonUniv)
    · apply le_ciInf
      rintro ⟨cutSet, hCut⟩
      rcases neighborSet_subset_of_isCutSet hEquiv hCut with ⟨baseVertex, _, _, _, hSub⟩
      exact (ciInf_le (OrderBot.bddBelow _) baseVertex).trans (Cardinal.mk_le_mk_of_subset hSub)
  · rw [vertexConnectivity, dif_neg hHasCut]

/-- For a non-complete complete multipartite graph, `vertexConnectivity G` also equals the infimum
of cardinalities over minimal cut-sets. -/
theorem vertexConnectivity_eq_iInf_isMinimalCutSet_of_completeMultipartite {G : SimpleGraph V}
    (hEquiv : Equivalence (fun left right : V => ¬ G.Adj left right))
    (hNeTop : G ≠ ⊤) :
    vertexConnectivity G =
      ⨅ cutSet : { cutSet : Set V // IsMinimalCutSet G cutSet }, #(cutSet.val) := by
  have hHasCut : ∃ cutSet : Set V, IsCutSet G cutSet :=
    (exists_isCutSet_iff_ne_top G).mpr hNeTop
  rw [vertexConnectivity, dif_pos hHasCut]
  have : Nonempty { cutSet : Set V // IsCutSet G cutSet } :=
    let ⟨cutSet, hCut⟩ := hHasCut
    ⟨⟨cutSet, hCut⟩⟩
  rcases hHasCut with ⟨sampleCut, hSampleCut⟩
  rcases neighborSet_subset_of_isCutSet hEquiv hSampleCut with
    ⟨sampleBase, sampleOther, hSampleNe, hSampleNotAdj, _⟩
  have hSampleMin : IsMinimalCutSet G (G.neighborSet sampleBase) :=
    (isMinimalCutSet_iff_of_completeMultipartite hEquiv _).mpr
      ⟨sampleBase, ⟨sampleOther, hSampleNe, hSampleNotAdj⟩, rfl⟩
  have : Nonempty { cutSet : Set V // IsMinimalCutSet G cutSet } :=
    ⟨⟨G.neighborSet sampleBase, hSampleMin⟩⟩
  apply le_antisymm
  · apply le_ciInf
    rintro ⟨minCut, hMinCut⟩
    exact ciInf_le
      (f := fun cutSet : { cutSet : Set V // IsCutSet G cutSet } => #(cutSet.val))
      (OrderBot.bddBelow _) ⟨minCut, hMinCut.1⟩
  · apply le_ciInf
    rintro ⟨cutSet, hCut⟩
    rcases neighborSet_subset_of_isCutSet hEquiv hCut with
      ⟨baseVertex, otherVertex, hNe, hNotAdj, hSub⟩
    have hBaseMin : IsMinimalCutSet G (G.neighborSet baseVertex) :=
      (isMinimalCutSet_iff_of_completeMultipartite hEquiv _).mpr
        ⟨baseVertex, ⟨otherVertex, hNe, hNotAdj⟩, rfl⟩
    have hLeBase :
        (⨅ minCut : { minCut : Set V // IsMinimalCutSet G minCut }, #(minCut.val)) ≤
          #(G.neighborSet baseVertex) :=
      ciInf_le
        (f := fun minCut : { minCut : Set V // IsMinimalCutSet G minCut } => #(minCut.val))
        (OrderBot.bddBelow _) ⟨G.neighborSet baseVertex, hBaseMin⟩
    exact hLeBase.trans (Cardinal.mk_le_mk_of_subset hSub)

/-- Every nonempty complete multipartite graph that is not edgeless when nontrivial is connected. -/
theorem connected_of_completeMultipartite [Nonempty V] {G : SimpleGraph V}
    (hEquiv : Equivalence (fun left right : V => ¬ G.Adj left right))
    (hNotEdgeless : Nontrivial V → ∃ left right : V, G.Adj left right) :
    G.Connected := by
  refine SimpleGraph.Connected.mk ?_
  intro leftVertex rightVertex
  by_cases hEq : leftVertex = rightVertex
  · subst hEq
    exact SimpleGraph.Reachable.refl leftVertex
  · by_cases hAdj : G.Adj leftVertex rightVertex
    · exact hAdj.reachable
    · have : Nontrivial V := ⟨⟨leftVertex, rightVertex, hEq⟩⟩
      rcases hNotEdgeless inferInstance with ⟨edgeLeft, edgeRight, hEdge⟩
      by_cases hAdjLeft : G.Adj leftVertex edgeLeft
      · have hAdjRight : G.Adj rightVertex edgeLeft := by
          rw [← SimpleGraph.mem_neighborSet, ← neighborSet_eq_of_not_adj hEquiv hAdj]
          exact hAdjLeft
        exact hAdjLeft.reachable.trans hAdjRight.symm.reachable
      · have hAdjLeftOther : G.Adj leftVertex edgeRight := by
          by_contra hNotAdjOther
          exact (hEquiv.trans (hEquiv.symm hAdjLeft) hNotAdjOther) hEdge
        have hAdjRightOther : G.Adj rightVertex edgeRight := by
          rw [← SimpleGraph.mem_neighborSet, ← neighborSet_eq_of_not_adj hEquiv hAdj]
          exact hAdjLeftOther
        exact hAdjLeftOther.reachable.trans hAdjRightOther.symm.reachable

/-- A nontrivial complete multipartite graph that is not edgeless has vertex connectivity at least
one. -/
theorem one_le_vertexConnectivity_of_completeMultipartite [Nontrivial V] {G : SimpleGraph V}
    (hEquiv : Equivalence (fun left right : V => ¬ G.Adj left right))
    (hNotEdgeless : Nontrivial V → ∃ left right : V, G.Adj left right) :
    1 ≤ vertexConnectivity G := by
  rw [vertexConnectivity_eq_minDegree_of_completeMultipartite hEquiv, minDegree]
  apply le_ciInf
  intro vertex
  rcases hNotEdgeless inferInstance with ⟨edgeLeft, edgeRight, hEdge⟩
  have hNonemptyNeigh : (G.neighborSet vertex).Nonempty := by
    by_cases hAdjLeft : G.Adj vertex edgeLeft
    · exact ⟨edgeLeft, hAdjLeft⟩
    · refine ⟨edgeRight, ?_⟩
      by_contra hNotAdjRight
      exact (hEquiv.trans (hEquiv.symm hAdjLeft) hNotAdjRight) hEdge
  have : Nonempty (G.neighborSet vertex) := hNonemptyNeigh.to_subtype
  exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero _)

end WeaklyZeroDivisorConnectivity
