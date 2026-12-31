/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TruthMines.Core.Combinatorics.EdgeColoring.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import TruthMines.Core.Combinatorics.BipartiteListColoring

/-!
# König's Line-Coloring Theorem for `SimpleGraph`

This module derives **König's Line-Coloring Theorem** (König 1916; Diestel, *Graph Theory*,
5th ed., Proposition 5.3.1; Bondy–Murty, *Graph Theory*, Theorem 17.2) for every finite bipartite
simple graph `G` (`G.IsBipartite`, i.e., `G.Colorable 2`):

* `exists_properEdgeColoring_maxDegree_of_bipartite`: `Nonempty (ProperEdgeColoring G (Fin G.maxDegree))`
* `edgeColorable_maxDegree_of_bipartite`: `EdgeColorable G G.maxDegree`
* `chromaticIndex_eq_maxDegree_of_bipartite`: `chromaticIndex G = G.maxDegree`

Rather than re-proving König's theorem, we orient each edge of a `2`-colored simple graph from its
color-`0` endpoint to its color-`1` endpoint and delegate directly to
`TruthMines.Core.Combinatorics.BipartiteListColoring.konig_bipartite_edge_coloring`.

## References

* D. König, *Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre*,
  Math. Ann. 77 (1916), 453–465.
* R. Diestel, *Graph Theory*, 5th ed., Springer (2017), Proposition 5.3.1.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer (2008), Theorem 17.2.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Combinatorics.EdgeColoring

open SimpleGraph

section Konig

variable {V : Type*} {G : SimpleGraph V}

/-- **König's Line-Coloring Theorem** (existence form): every finite bipartite simple graph `G`
admits a proper edge coloring using `G.maxDegree` colors. Derived directly from
`TruthMines.Core.Combinatorics.BipartiteListColoring.konig_bipartite_edge_coloring`. -/
theorem exists_properEdgeColoring_maxDegree_of_bipartite
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hbip : G.IsBipartite) :
    Nonempty (ProperEdgeColoring G (Fin G.maxDegree)) := by
  classical
  rcases hbip with ⟨f⟩
  let A := {v : V // f v = 0}
  let B := {v : V // f v = 1}
  have hsplit : ∀ v : V, f v = 0 ∨ f v = 1 := fun v => by
    have hlt := (f v).isLt
    by_cases h0 : (f v).val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by omega))
  have hexA : ∀ e : G.edgeSet, ∃ a : A, a.1 ∈ (e : Sym2 V) := by
    rintro ⟨s, hs⟩
    induction s using Sym2.inductionOn with
    | _ u v =>
      have hadj : G.Adj u v := hs
      have hne : f u ≠ f v := f.valid hadj
      rcases hsplit u with hu | hu
      · exact ⟨⟨u, hu⟩, Sym2.mem_mk_left u v⟩
      · rcases hsplit v with hv | hv
        · exact ⟨⟨v, hv⟩, Sym2.mem_mk_right u v⟩
        · exact (hne (hu.trans hv.symm)).elim
  have hexB : ∀ e : G.edgeSet, ∃ b : B, b.1 ∈ (e : Sym2 V) := by
    rintro ⟨s, hs⟩
    induction s using Sym2.inductionOn with
    | _ u v =>
      have hadj : G.Adj u v := hs
      have hne : f u ≠ f v := f.valid hadj
      rcases hsplit u with hu | hu
      · rcases hsplit v with hv | hv
        · exact (hne (hu.trans hv.symm)).elim
        · exact ⟨⟨v, hv⟩, Sym2.mem_mk_right u v⟩
      · exact ⟨⟨u, hu⟩, Sym2.mem_mk_left u v⟩
  let src : G.edgeSet → A := fun e => Classical.choose (hexA e)
  let dst : G.edgeSet → B := fun e => Classical.choose (hexB e)
  have hsrc_mem : ∀ e : G.edgeSet, (src e).1 ∈ (e : Sym2 V) :=
    fun e => Classical.choose_spec (hexA e)
  have hdst_mem : ∀ e : G.edgeSet, (dst e).1 ∈ (e : Sym2 V) :=
    fun e => Classical.choose_spec (hexB e)
  have hsrc_ne_dst : ∀ e : G.edgeSet, (src e).1 ≠ (dst e).1 := fun e heq => by
    have h0 : f (src e).1 = 0 := (src e).2
    have h1 : f (dst e).1 = 1 := (dst e).2
    rw [heq] at h0
    exact absurd (h0.symm.trans h1) (by decide)
  have hedge_eq : ∀ e : G.edgeSet, (e : Sym2 V) = s((src e).1, (dst e).1) := by
    rintro ⟨s, hs⟩
    induction s using Sym2.inductionOn with
    | _ u v =>
      have h1 := hsrc_mem ⟨s(u, v), hs⟩
      have h2 := hdst_mem ⟨s(u, v), hs⟩
      have hne := hsrc_ne_dst ⟨s(u, v), hs⟩
      simp only [Sym2.mem_iff] at h1 h2
      rcases h1 with ha | ha <;> rcases h2 with hb | hb
      · exact (hne (ha.trans hb.symm)).elim
      · rw [ha, hb]
      · rw [ha, hb]; exact Sym2.eq_swap
      · exact (hne (ha.trans hb.symm)).elim
  have hadj_sd : ∀ e : G.edgeSet, G.Adj (src e).1 (dst e).1 := fun e => by
    have hm : s((src e).1, (dst e).1) ∈ G.edgeSet := hedge_eq e ▸ e.2
    exact (G.mem_edgeSet).1 hm
  have hsrc_uniq : ∀ (e : G.edgeSet) (a : A), a.1 ∈ (e : Sym2 V) → src e = a := by
    intro e a ha
    rw [hedge_eq e, Sym2.mem_iff] at ha
    rcases ha with h | h
    · exact Subtype.ext h.symm
    · exfalso
      have h0 : f a.1 = 0 := a.2
      have h1 : f (dst e).1 = 1 := (dst e).2
      rw [h] at h0
      exact absurd (h0.symm.trans h1) (by decide)
  have hdst_uniq : ∀ (e : G.edgeSet) (b : B), b.1 ∈ (e : Sym2 V) → dst e = b := by
    intro e b hb
    rw [hedge_eq e, Sym2.mem_iff] at hb
    rcases hb with h | h
    · exfalso
      have h0 : f (src e).1 = 0 := (src e).2
      have h1 : f b.1 = 1 := b.2
      rw [h] at h1
      exact absurd (h0.symm.trans h1) (by decide)
    · exact Subtype.ext h.symm
  have hdegL : ∀ a : A,
      (Finset.univ.filter (fun e : G.edgeSet => src e = a)).card ≤ G.maxDegree := by
    intro a
    have hcard :
        (Finset.univ.filter (fun e : G.edgeSet => src e = a)).card ≤
          (G.neighborFinset a.1).card := by
      refine Finset.card_le_card_of_injOn (fun e => (dst e).1) ?_ ?_
      · intro e he
        have hse : src e = a := (Finset.mem_filter.mp he).2
        exact (G.mem_neighborFinset a.1 (dst e).1).2 (hse ▸ hadj_sd e)
      · intro e₁ he₁ e₂ he₂ hd
        have hs₁ : src e₁ = a := (Finset.mem_filter.mp he₁).2
        have hs₂ : src e₂ = a := (Finset.mem_filter.mp he₂).2
        apply Subtype.ext
        dsimp only at hd; rw [hedge_eq e₁, hedge_eq e₂, hs₁, hs₂, hd]
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
    exact hcard.trans (G.degree_le_maxDegree a.1)
  have hdegR : ∀ b : B,
      (Finset.univ.filter (fun e : G.edgeSet => dst e = b)).card ≤ G.maxDegree := by
    intro b
    have hcard :
        (Finset.univ.filter (fun e : G.edgeSet => dst e = b)).card ≤
          (G.neighborFinset b.1).card := by
      refine Finset.card_le_card_of_injOn (fun e => (src e).1) ?_ ?_
      · intro e he
        have hde : dst e = b := (Finset.mem_filter.mp he).2
        exact (G.mem_neighborFinset b.1 (src e).1).2 (hde ▸ (hadj_sd e).symm)
      · intro e₁ he₁ e₂ he₂ hs
        have hd₁ : dst e₁ = b := (Finset.mem_filter.mp he₁).2
        have hd₂ : dst e₂ = b := (Finset.mem_filter.mp he₂).2
        apply Subtype.ext
        dsimp only at hs; rw [hedge_eq e₁, hedge_eq e₂, hd₁, hd₂, hs]
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
    exact hcard.trans (G.degree_le_maxDegree b.1)
  obtain ⟨rank, hrank⟩ :=
    TruthMines.Core.Combinatorics.BipartiteListColoring.konig_bipartite_edge_coloring
      src dst G.maxDegree hdegL hdegR
  refine ⟨ProperEdgeColoring.ofIncident rank ?_⟩
  intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
  rcases hsplit v with hv0 | hv1
  · exact (hrank hne).1 ((hsrc_uniq e₁ ⟨v, hv0⟩ hv₁).trans (hsrc_uniq e₂ ⟨v, hv0⟩ hv₂).symm)
  · exact (hrank hne).2 ((hdst_uniq e₁ ⟨v, hv1⟩ hv₁).trans (hdst_uniq e₂ ⟨v, hv1⟩ hv₂).symm)

/-- Every finite bipartite simple graph is `G.maxDegree`-edge-colorable. -/
theorem edgeColorable_maxDegree_of_bipartite
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hbip : G.IsBipartite) :
    EdgeColorable G G.maxDegree :=
  exists_properEdgeColoring_maxDegree_of_bipartite hbip

/-- **König's Line-Coloring Theorem** (chromatic index form): for every finite bipartite simple
graph `G`, `χ'(G) = Δ(G)`. -/
theorem chromaticIndex_eq_maxDegree_of_bipartite
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hbip : G.IsBipartite) :
    chromaticIndex G = G.maxDegree :=
  chromaticIndex_eq_maxDegree_of_edgeColorable (edgeColorable_maxDegree_of_bipartite hbip)

end Konig

end TruthMines.Core.Combinatorics.EdgeColoring
