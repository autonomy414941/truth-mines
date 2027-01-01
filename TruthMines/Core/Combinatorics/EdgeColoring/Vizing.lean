/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Combinatorics.EdgeColoring.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Vizing's Theorem and Vizing's Adjacency Lemma

This module proves **Vizing's Theorem** (Vizing 1964) via the constructive fan-and-Kempe-chain
method of Misra & Gries (1992), together with **Vizing's Adjacency Lemma** (Vizing 1965):

* `IsFan`: a Vizing fan `y₀, y₁, ..., y_r` of distinct neighbors of a pivot vertex `x`, starting
  from an uncolored edge `x ~ y₀` such that the color of `x ~ y_{i+1}` is missing at `y_i`.
* `shiftFan_exists`: rotating (shifting) a fan `L` preserves the number of colored edges, uncolors
  the final edge `x ~ y_r`, preserves missingness at `x`, and preserves missing colors at `y_r`.
* `augment_of_fan_shared_color`: the Misra–Gries Kempe-inversion and fan-rotation step showing that
  whenever a color `a` missing at `x` and a color `b` missing at `y_r` satisfies that `b` appears
  on some edge `x ~ y_{j+1}` of the fan, the partial coloring can be augmented to color strictly
  more edges.
* `exists_properEdgeColoring_maxDegree_add_one`, `edgeColorable_maxDegree_add_one`,
  `chromaticIndex_le_maxDegree_add_one`, `vizing_theorem`,
  `chromaticIndex_eq_maxDegree_or_maxDegree_add_one`: for every finite simple graph `G`,
  `Δ(G) ≤ χ'(G) ≤ Δ(G) + 1`, so `χ'(G) ∈ {Δ(G), Δ(G) + 1}` (Class 1 / Class 2 dichotomy).
* `vizing_adjacency_lemma_erase`, `vizing_adjacency_lemma`: if `G` is not `Δ(G)`-edge-colorable
  but deleting an edge `x ~ y` makes it `Δ(G)`-edge-colorable, then `x` is adjacent to at least
  `Δ(G) - d(y) + 1` vertices of degree `Δ(G)` other than `y`, and at least
  `max 2 (Δ(G) - d(y) + 1)` vertices of degree `Δ(G)` in total.

## References

* V. G. Vizing, *On an estimate of the chromatic class of a p-graph* (Russian), Diskret. Analiz 3
  (1964), 25–30.
* V. G. Vizing, *Critical graphs with given chromatic class* (Russian), Diskret. Analiz 5 (1965),
  9–17.
* J. Misra and D. Gries, *A constructive proof of Vizing's theorem*, Inform. Process. Lett. 41(3)
  (1992), 131–133.
* R. Diestel, *Graph Theory*, 5th ed., Springer (2017), Theorem 5.3.2.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer (2008), Theorem 17.4.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Combinatorics.EdgeColoring

open SimpleGraph

section Fan

variable {V α : Type*} {G : SimpleGraph V}

/-- A Vizing fan at pivot vertex `x` under partial coloring `c`: a nonempty duplicate-free list
`L = [y₀, y₁, ..., y_r]` of neighbors of `x` such that `x ~ y₀` is uncolored and for every
`i + 1 < L.length`, the edge `x ~ L[i + 1]` has some color missing at `L[i]`. -/
structure IsFan (c : PartialEdgeColoring G α) (x : V) (L : List V) : Prop where
  /-- A fan is nonempty. -/
  nonempty : L ≠ []
  /-- Fan vertices are pairwise distinct. -/
  nodup : L.Nodup
  /-- Every vertex in the fan is adjacent to the pivot `x`. -/
  adj : ∀ v ∈ L, G.Adj x v
  /-- The initial edge `x ~ y₀` is uncolored. -/
  head_uncolored : ∀ h : L ≠ [], c.color.get x (L.head h) (adj _ (List.head_mem h)) = none
  /-- For each step `i`, the edge `x ~ L[i + 1]` carries a color missing at `L[i]`. -/
  step : ∀ (i : ℕ) (hi : i + 1 < L.length),
    ∃ a : α,
      c.color.get x L[i + 1] (adj _ (List.getElem_mem hi)) = some a ∧
      c.IsMissing L[i] a

namespace IsFan

/-- A single uncolored edge `x ~ y₀` forms a singleton fan `[y₀]`. -/
theorem singleton {c : PartialEdgeColoring G α} {x y₀ : V}
    (hxy : G.Adj x y₀) (hnone : c.color.get x y₀ hxy = none) :
    IsFan c x [y₀] where
  nonempty := List.cons_ne_nil _ _
  nodup := List.nodup_singleton y₀
  adj v hv := by
    simp only [List.mem_singleton] at hv
    exact hv ▸ hxy
  head_uncolored _ := hnone
  step i hi := by
    simp only [List.length_singleton] at hi
    omega

/-- Any nonempty prefix `L.take (k + 1)` (`k < L.length`) of a fan is again a fan. -/
theorem take {c : PartialEdgeColoring G α} {x : V} {L : List V}
    (hF : IsFan c x L) {k : ℕ} (hk : k < L.length) :
    IsFan c x (L.take (k + 1)) where
  nonempty := by
    intro h
    have hlen : (L.take (k + 1)).length = 0 := by rw [h]; rfl
    rw [List.length_take] at hlen
    omega
  nodup := hF.nodup.sublist (List.take_sublist _ _)
  adj v hv := hF.adj v (List.mem_of_mem_take hv)
  head_uncolored h := by
    have hhead : (L.take (k + 1)).head h = L.head hF.nonempty := by
      cases L with
      | nil => exact (hF.nonempty rfl).elim
      | cons y ys => rfl
    have h1 : c.color.get x ((L.take (k + 1)).head h)
        (hF.adj _ (List.mem_of_mem_take (List.head_mem h))) =
        c.color.get x (L.head hF.nonempty) (hF.adj _ (List.head_mem hF.nonempty)) := by
      congr 1
    rw [h1]
    exact hF.head_uncolored hF.nonempty
  step i hi := by
    rw [List.length_take] at hi
    have hiL : i + 1 < L.length := lt_of_lt_of_le hi (Nat.min_le_right _ _)
    obtain ⟨a, hcol, hmiss⟩ := hF.step i hiL
    have hi_le : i < k + 1 := by omega
    have hi1_le : i + 1 < k + 1 := by omega
    refine ⟨a, ?_, ?_⟩
    · have hget : (L.take (k + 1))[i + 1] = L[i + 1] := List.getElem_take
      convert hcol using 2
    · have hget : (L.take (k + 1))[i] = L[i] := List.getElem_take
      rwa [hget]

/-- Appending a new neighbor `w ∉ L` whose edge color from `x` is missing at `L.getLast` extends
a fan `L` to `L ++ [w]`. -/
theorem append {c : PartialEdgeColoring G α} {x w : V} {L : List V}
    (hF : IsFan c x L) (hw_not_mem : w ∉ L) (hxw : G.Adj x w) {a : α}
    (hcol : c.color.get x w hxw = some a)
    (hmiss : c.IsMissing (L.getLast hF.nonempty) a) :
    IsFan c x (L ++ [w]) where
  nonempty := List.append_ne_nil_of_left_ne_nil hF.nonempty [w]
  nodup := List.nodup_append.2 ⟨hF.nodup, List.nodup_singleton w, fun v hv u hu hEq => by
    simp only [List.mem_singleton] at hu
    subst hu
    subst hEq
    exact hw_not_mem hv⟩
  adj v hv := by
    rw [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hF.adj v hv
    · exact hxw
  head_uncolored h := by
    have hhead : (L ++ [w]).head h = L.head hF.nonempty := List.head_append_of_ne_nil hF.nonempty
    have h1 : c.color.get x ((L ++ [w]).head h)
        (by
          have hv := List.head_mem h
          rw [List.mem_append, List.mem_singleton] at hv
          rcases hv with hv | hEq
          · exact hF.adj _ hv
          · rw [hEq]; exact hxw) =
        c.color.get x (L.head hF.nonempty) (hF.adj _ (List.head_mem hF.nonempty)) := by
      congr 1
    rw [h1]
    exact hF.head_uncolored hF.nonempty
  step i hi := by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hilt : i + 1 < L.length
    · obtain ⟨b, hcol_b, hmiss_b⟩ := hF.step i hilt
      have hil : i < L.length := by omega
      refine ⟨b, ?_, ?_⟩
      · have hget : (L ++ [w])[i + 1] = L[i + 1] := List.getElem_append_left hilt
        convert hcol_b using 2
      · have hget : (L ++ [w])[i] = L[i] := List.getElem_append_left hil
        rwa [hget]
    · have hi_eq : i + 1 = L.length := by omega
      have hpos : 0 < L.length := List.length_pos_of_ne_nil hF.nonempty
      have hi_last : i = L.length - 1 := by omega
      refine ⟨a, ?_, ?_⟩
      · have hget : (L ++ [w])[i + 1] = w := by
          rw [List.getElem_append_right (by omega)]
          simp [hi_eq]
        convert hcol using 2
      · have hget : (L ++ [w])[i] = L.getLast hF.nonempty := by
          rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
          congr 1
        rwa [hget]

/-- Every uncolored edge `x ~ y₀` in a finite graph can be extended to a maximal fan `L` starting
at `y₀`. -/
theorem exists_maximal [Fintype V] {c : PartialEdgeColoring G α} {x y₀ : V}
    (hxy : G.Adj x y₀) (hnone : c.color.get x y₀ hxy = none) :
    ∃ L : List V, ∃ hF : IsFan c x L,
      L.head hF.nonempty = y₀ ∧
      ∀ w (hxw : G.Adj x w) (a : α),
        c.color.get x w hxw = some a →
        c.IsMissing (L.getLast hF.nonempty) a → w ∈ L := by
  classical
  have haux : ∀ (rem : ℕ) (L : List V) (hF : IsFan c x L),
      L.head hF.nonempty = y₀ →
      Fintype.card V - L.length ≤ rem →
      ∃ L' : List V, ∃ hF' : IsFan c x L',
        L'.head hF'.nonempty = y₀ ∧
        ∀ w (hxw : G.Adj x w) (a : α),
          c.color.get x w hxw = some a →
          c.IsMissing (L'.getLast hF'.nonempty) a → w ∈ L' := by
    intro rem
    induction rem with
    | zero =>
      intro L hF hhead hrem
      have hlen_le : L.length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hF.nodup]
        exact Finset.card_le_univ _
      have hcard_eq : L.toFinset.card = Fintype.card V := by
        rw [List.toFinset_card_of_nodup hF.nodup]
        omega
      have huniv : L.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard_eq
      refine ⟨L, hF, hhead, fun w _ _ _ _ => ?_⟩
      rw [← List.mem_toFinset, huniv]
      exact Finset.mem_univ w
    | succ k ih =>
      intro L hF hhead hrem
      by_cases hmax : ∀ w (hxw : G.Adj x w) (a : α),
          c.color.get x w hxw = some a →
          c.IsMissing (L.getLast hF.nonempty) a → w ∈ L
      · exact ⟨L, hF, hhead, hmax⟩
      · push Not at hmax
        obtain ⟨w, hxw, a, hcol, hmiss, hwnot⟩ := hmax
        have hF' : IsFan c x (L ++ [w]) := hF.append hwnot hxw hcol hmiss
        have hhead' : (L ++ [w]).head hF'.nonempty = y₀ := by
          rw [List.head_append_of_ne_nil hF.nonempty, hhead]
        have hlen_le' : (L ++ [w]).length ≤ Fintype.card V := by
          rw [← List.toFinset_card_of_nodup hF'.nodup]
          exact Finset.card_le_univ _
        have hlen_eq : (L ++ [w]).length = L.length + 1 := by simp
        exact ih (L ++ [w]) hF' hhead' (by omega)
  exact haux (Fintype.card V) [y₀] (IsFan.singleton hxy hnone) rfl (Nat.sub_le _ _)

end IsFan

/-- Elementary one-step fan shift: move color `a` from `x ~ y₁` onto the uncolored edge `x ~ y₀`
(where `a` is missing at `y₀` and `y₀ ≠ y₁`), leaving `x ~ y₁` uncolored. -/
private theorem shiftStep_exists [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {c : PartialEdgeColoring G α} {x y₀ y₁ : V}
    (hxy₀ : G.Adj x y₀) (hxy₁ : G.Adj x y₁) (hne : y₀ ≠ y₁)
    (hnone : c.color.get x y₀ hxy₀ = none)
    {a : α} (hcol : c.color.get x y₁ hxy₁ = some a)
    (hmiss : c.IsMissing y₀ a) :
    ∃ c' : PartialEdgeColoring G α,
      c'.coloredCount = c.coloredCount ∧
      c'.color.get x y₁ hxy₁ = none ∧
      (∀ v (hxv : G.Adj x v), v ≠ y₀ → v ≠ y₁ → c'.color.get x v hxv = c.color.get x v hxv) ∧
      (∀ b, c'.IsMissing x b ↔ c.IsMissing x b) ∧
      (∀ v, v ≠ y₀ → ∀ b, c.IsMissing v b → c'.IsMissing v b) := by
  let c₁ := c.erase x y₁
  have hc₁_x : c₁.IsMissing x a := c.erase_isMissing_left hxy₁ hcol
  have hc₁_y₀ : c₁.IsMissing y₀ a := c.erase_isMissing_of_isMissing hmiss
  have hsne : s(x, y₀) ≠ s(x, y₁) := by
    intro hs
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact G.loopless.irrefl _ hxy₀
  have hc₁_none : c₁.color.get x y₀ hxy₀ = none := by
    rw [c.erase_get_of_ne hxy₀ hsne]
    exact hnone
  let c₂ := c₁.set hxy₀ a hc₁_x hc₁_y₀
  refine ⟨c₂, ?_, ?_, ?_, ?_, ?_⟩
  · have hcount₁ : c₁.coloredCount + 1 = c.coloredCount :=
      c.erase_coloredCount_add_one hxy₁ (by rw [hcol]; rfl)
    have hcount₂ : c₂.coloredCount = c₁.coloredCount + 1 :=
      c₁.set_coloredCount_of_none hxy₀ a hc₁_x hc₁_y₀ hc₁_none
    omega
  · rw [c₁.set_get_of_ne hxy₀ a hc₁_x hc₁_y₀ hxy₁ hsne.symm]
    exact c.erase_get_self hxy₁
  · intro v hxv hv₀ hv₁
    have hne₀ : s(x, v) ≠ s(x, y₀) := by
      intro hs
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv₀ rfl
      · exact G.loopless.irrefl _ hxv
    have hne₁ : s(x, v) ≠ s(x, y₁) := by
      intro hs
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv₁ rfl
      · exact G.loopless.irrefl _ hxv
    rw [c₁.set_get_of_ne hxy₀ a hc₁_x hc₁_y₀ hxv hne₀, c.erase_get_of_ne hxv hne₁]
  · intro b
    constructor
    · intro hb w hxw heq
      by_cases hwy₁ : w = y₁
      · subst hwy₁
        have hba : a = b := Option.some.inj (hcol.symm.trans heq)
        subst hba
        exact hb y₀ hxy₀ (c₁.set_get_self hxy₀ a hc₁_x hc₁_y₀)
      · by_cases hwy₀ : w = y₀
        · subst hwy₀
          rw [hnone] at heq
          cases heq
        · apply hb w hxw
          have hne₀ : s(x, w) ≠ s(x, y₀) := by
            intro hs
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
            · exact hwy₀ rfl
            · exact G.loopless.irrefl _ hxw
          have hne₁ : s(x, w) ≠ s(x, y₁) := by
            intro hs
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
            · exact hwy₁ rfl
            · exact G.loopless.irrefl _ hxw
          rw [c₁.set_get_of_ne hxy₀ a hc₁_x hc₁_y₀ hxw hne₀, c.erase_get_of_ne hxw hne₁]
          exact heq
    · intro hb
      have hba : b ≠ a := by
        rintro rfl
        exact hb y₁ hxy₁ hcol
      exact c₁.set_isMissing_of_ne_color hxy₀ hc₁_x hc₁_y₀ hba
        (c.erase_isMissing_of_isMissing hb)
  · intro v hvy₀ b hvb
    by_cases hvx : v = x
    · subst hvx
      have hba : b ≠ a := by
        rintro rfl
        exact hvb y₁ hxy₁ hcol
      exact c₁.set_isMissing_of_ne_color hxy₀ hc₁_x hc₁_y₀ hba
        (c.erase_isMissing_of_isMissing hvb)
    · exact c₁.set_isMissing_of_not_mem hxy₀ hc₁_x hc₁_y₀ hvx hvy₀
        (c.erase_isMissing_of_isMissing hvb)

/-- **Fan Rotation (Shifting)**: given any fan `L` at `x` under `c`, we can rotate the colors
along `L` to obtain a partial coloring `c'` with the same number of colored edges in which the
final edge `x ~ L.getLast` is uncolored, missing colors at `x` are unchanged, and every color
missing at `L.getLast` remains missing at `L.getLast`. -/
theorem shiftFan_exists [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {x : V} : ∀ {L : List V} {c : PartialEdgeColoring G α} (hF : IsFan c x L),
    ∃ c' : PartialEdgeColoring G α,
      c'.coloredCount = c.coloredCount ∧
      c'.color.get x (L.getLast hF.nonempty) (hF.adj _ (List.getLast_mem hF.nonempty)) = none ∧
      (∀ b, c'.IsMissing x b ↔ c.IsMissing x b) ∧
      (∀ b, c.IsMissing (L.getLast hF.nonempty) b → c'.IsMissing (L.getLast hF.nonempty) b) := by
  intro L
  induction L with
  | nil =>
    intro c hF
    exact (hF.nonempty rfl).elim
  | cons y₀ rest ih =>
    intro c hF
    cases rest with
    | nil =>
      refine ⟨c, rfl, ?_, fun _ => Iff.rfl, fun _ h => h⟩
      simpa using hF.head_uncolored hF.nonempty
    | cons y₁ tail =>
      have hxy₀ : G.Adj x y₀ := hF.adj y₀ (by simp)
      have hxy₁ : G.Adj x y₁ := hF.adj y₁ (by simp)
      have hnodup := List.nodup_cons.1 hF.nodup
      have hne : y₀ ≠ y₁ := fun h => hnodup.1 (by simp [h])
      have hnone : c.color.get x y₀ hxy₀ = none := hF.head_uncolored hF.nonempty
      obtain ⟨a₀, hcol₀, hmiss₀⟩ := hF.step 0 (by simp)
      obtain ⟨c₁, hcount₁, hc₁_y₁, hc₁_other, hc₁_x, hc₁_miss⟩ :=
        shiftStep_exists hxy₀ hxy₁ hne hnone hcol₀ hmiss₀
      have hF₁ : IsFan c₁ x (y₁ :: tail) := by
        refine
          { nonempty := List.cons_ne_nil _ _
            nodup := hnodup.2
            adj := fun v hv => hF.adj v (List.mem_cons_of_mem y₀ hv)
            head_uncolored := fun _ => hc₁_y₁
            step := fun i hi => ?_ }
        obtain ⟨a, hcol, hmiss⟩ := hF.step (i + 1) (by simp at hi ⊢; omega)
        have hv_ne_y₀ : (y₁ :: tail)[i] ≠ y₀ := by
          intro hEq
          exact hnodup.1 (hEq ▸ List.getElem_mem (by omega : i < (y₁ :: tail).length))
        have hv1_ne_y₀ : (y₁ :: tail)[i + 1] ≠ y₀ := by
          intro hEq
          exact hnodup.1 (hEq ▸ List.getElem_mem hi)
        have hv1_ne_y₁ : (y₁ :: tail)[i + 1] ≠ y₁ := by
          have hnodup₁ := List.nodup_cons.1 hnodup.2
          intro hEq
          have hmem_tail : (y₁ :: tail)[i + 1] ∈ tail := by
            simp only [List.getElem_cons_succ]
            exact List.getElem_mem (by simp at hi; omega)
          exact hnodup₁.1 (hEq ▸ hmem_tail)
        refine ⟨a, ?_, hc₁_miss _ hv_ne_y₀ a hmiss⟩
        rw [hc₁_other _ _ hv1_ne_y₀ hv1_ne_y₁]
        exact hcol
      obtain ⟨c₂, hcount₂, hc₂_last, hc₂_x, hc₂_miss⟩ := ih hF₁
      have hlast_eq : (y₀ :: y₁ :: tail).getLast hF.nonempty =
          (y₁ :: tail).getLast hF₁.nonempty := rfl
      have hlast_ne_y₀ : (y₁ :: tail).getLast hF₁.nonempty ≠ y₀ := by
        intro hEq
        exact hnodup.1 (hEq ▸ List.getLast_mem hF₁.nonempty)
      refine ⟨c₂, hcount₂.trans hcount₁, hc₂_last,
        fun b => (hc₂_x b).trans (hc₁_x b),
        fun b hb => hc₂_miss b (hc₁_miss _ hlast_ne_y₀ b hb)⟩

/-- If `x` and `L.getLast` share a common missing color `b` for a fan `L` at `x`, rotating `L` and
coloring `x ~ L.getLast` with `b` strictly increases `coloredCount`. -/
theorem augment_of_fan_common_missing [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {c : PartialEdgeColoring G α} {x : V} {L : List V} (hF : IsFan c x L) {b : α}
    (hx : c.IsMissing x b) (hlast : c.IsMissing (L.getLast hF.nonempty) b) :
    ∃ c' : PartialEdgeColoring G α, c.coloredCount < c'.coloredCount := by
  obtain ⟨c₁, hcount₁, hnone₁, hx₁, hlast₁⟩ := shiftFan_exists hF
  have hadj := hF.adj _ (List.getLast_mem hF.nonempty)
  let c₂ := c₁.set hadj b ((hx₁ b).2 hx) (hlast₁ b hlast)
  refine ⟨c₂, ?_⟩
  rw [c₁.set_coloredCount_of_none hadj b ((hx₁ b).2 hx) (hlast₁ b hlast) hnone₁, hcount₁]
  omega

/-- **Misra–Gries Fan-and-Kempe Augmentation Step**: given a fan `L` at `x` under `c`, a color `a`
missing at `x`, and a color `b` missing at `y_r = L.getLast` such that `b` appears on some fan
edge `x ~ L[j + 1]`, inverting the `(a, b)`-Kempe component at `x` and rotating either the prefix
`L.take (j + 1)` or the entire fan `L` yields a partial coloring with strictly more colored edges. -/
theorem augment_of_fan_shared_color [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [DecidableEq α] {c : PartialEdgeColoring G α} {x : V} {L : List V}
    (hF : IsFan c x L) {a b : α}
    (ha : c.IsMissing x a)
    (hb : c.IsMissing (L.getLast hF.nonempty) b)
    {j : ℕ} (hj : j + 1 < L.length)
    (hcol : c.color.get x L[j + 1] (hF.adj _ (List.getElem_mem hj)) = some b) :
    ∃ c' : PartialEdgeColoring G α, c.coloredCount < c'.coloredCount := by
  have hj_lt : j < L.length := by omega
  have hLj_miss_b : c.IsMissing L[j] b := by
    obtain ⟨d, hd_col, hd_miss⟩ := hF.step j hj
    have hdb : d = b := Option.some.inj (hd_col.symm.trans hcol)
    exact hdb ▸ hd_miss
  have hLj_ne_last : L[j] ≠ L.getLast hF.nonempty := by
    rw [List.getLast_eq_getElem]
    intro hEq
    have hidx := (List.Nodup.getElem_inj_iff hF.nodup).1 hEq
    omega
  have hx_ne_Lj : x ≠ L[j] := G.ne_of_adj (hF.adj _ (List.getElem_mem hj_lt))
  have hx_ne_last : x ≠ L.getLast hF.nonempty :=
    G.ne_of_adj (hF.adj _ (List.getLast_mem hF.nonempty))
  let c₁ := c.swapKempeComponent a b x
  have hc₁_count : c₁.coloredCount = c.coloredCount := c.swapKempeComponent_coloredCount a b x
  have hc₁_x_b : c₁.IsMissing x b := by
    rw [c.swapKempeComponent_isMissing_of_reachable a b b x x (Reachable.refl x)]
    simpa using ha
  -- Every fan edge `x ~ L[i + 1]` with `i ≠ j` has color outside `{a, b}`, so `c₁` preserves both
  -- its edge color and its missingness at `L[i]`.
  have hstep_ne : ∀ (i : ℕ) (hi : i + 1 < L.length), i ≠ j →
      ∃ d : α,
        c₁.color.get x L[i + 1] (hF.adj _ (List.getElem_mem hi)) = some d ∧
        c₁.IsMissing L[i] d := by
    intro i hi hij
    obtain ⟨d, hd_col, hd_miss⟩ := hF.step i hi
    have hda : d ≠ a := by
      rintro rfl
      exact ha _ (hF.adj _ (List.getElem_mem hi)) hd_col
    have hdb : d ≠ b := by
      rintro rfl
      have hEq : L[i + 1] = L[j + 1] :=
        c.proper (hF.adj _ (List.getElem_mem hi)) (hF.adj _ (List.getElem_mem hj)) hd_col hcol
      have hidx := (List.Nodup.getElem_inj_iff hF.nodup).1 hEq
      omega
    refine ⟨d, ?_, ?_⟩
    · exact (c.swapKempeComponent_get_of_ne a b d x x L[i + 1]
        (hF.adj _ (List.getElem_mem hi)) hda hdb).2 hd_col
    · exact (c.swapKempeComponent_isMissing_of_ne a b d x L[i] hda hdb).2 hd_miss
  by_cases hreach : (c.kempeGraph a b).Reachable x L[j]
  · -- Since `x` reaches `L[j]`, the three-endpoint obstruction rules out reaching `L.getLast`.
    have hnr : ¬ (c.kempeGraph a b).Reachable x (L.getLast hF.nonempty) := by
      intro hreach_last
      exact c.kempe_not_reachable_both a b hx_ne_Lj hx_ne_last hLj_ne_last
        (Or.inl ha) (Or.inr hLj_miss_b) (Or.inr hb) ⟨hreach, hreach_last⟩
    -- The entire fan `L` remains a valid fan under `c₁`.
    have hF₁ : IsFan c₁ x L := by
      refine
        { nonempty := hF.nonempty
          nodup := hF.nodup
          adj := hF.adj
          head_uncolored := fun h =>
            (c.swapKempeComponent_get_eq_none_iff a b x x (L.head h) _).2 (hF.head_uncolored h)
          step := fun i hi => ?_ }
      by_cases hij : i = j
      · subst hij
        refine ⟨a, ?_, ?_⟩
        · rw [c.swapKempeComponent_get_of_reachable a b x x L[i + 1] _ (Reachable.refl x), hcol]
          simp
        · rw [c.swapKempeComponent_isMissing_of_reachable a b a x L[i] hreach]
          simpa using hLj_miss_b
      · exact hstep_ne i hi hij
    have hc₁_last_b : c₁.IsMissing (L.getLast hF₁.nonempty) b :=
      (c.swapKempeComponent_isMissing_of_not_reachable a b b x _ hnr).2 hb
    obtain ⟨c₂, hlt⟩ := augment_of_fan_common_missing hF₁ hc₁_x_b hc₁_last_b
    exact ⟨c₂, hc₁_count ▸ hlt⟩
  · -- `x` does not reach `L[j]`, so the prefix `L.take (j + 1)` is a valid fan under `c₁`
    -- whose endpoint `L[j]` still misses `b`.
    let Lpre := L.take (j + 1)
    have hFpre_orig : IsFan c x Lpre := hF.take hj_lt
    have hFpre : IsFan c₁ x Lpre := by
      refine
        { nonempty := hFpre_orig.nonempty
          nodup := hFpre_orig.nodup
          adj := hFpre_orig.adj
          head_uncolored := fun h =>
            (c.swapKempeComponent_get_eq_none_iff a b x x (Lpre.head h) _).2
              (hFpre_orig.head_uncolored h)
          step := fun i hi => ?_ }
      have hi_take : i + 1 < j + 1 := by
        have hlen : Lpre.length = j + 1 := List.length_take_of_le (by omega)
        omega
      have hiL : i + 1 < L.length := by omega
      obtain ⟨d, hd_col, hd_miss⟩ := hstep_ne i hiL (by omega)
      refine ⟨d, ?_, ?_⟩
      · have hget : Lpre[i + 1] = L[i + 1] := List.getElem_take
        convert hd_col using 2
      · have hget : Lpre[i] = L[i] := List.getElem_take
        rwa [hget]
    have hlast_pre : Lpre.getLast hFpre.nonempty = L[j] := by
      rw [List.getLast_eq_getElem]
      have hlen : Lpre.length = j + 1 := List.length_take_of_le (by omega)
      have hget : Lpre[Lpre.length - 1] = L[Lpre.length - 1] := List.getElem_take
      rw [hget]
      congr 1
      omega
    have hc₁_Lj_b : c₁.IsMissing (Lpre.getLast hFpre.nonempty) b := by
      rw [hlast_pre]
      exact (c.swapKempeComponent_isMissing_of_not_reachable a b b x L[j] hreach).2 hLj_miss_b
    obtain ⟨c₂, hlt⟩ := augment_of_fan_common_missing hFpre hc₁_x_b hc₁_Lj_b
    exact ⟨c₂, hc₁_count ▸ hlt⟩

end Fan

section VizingTheorem

variable {V : Type*} {G : SimpleGraph V}

/-- **Vizing's Theorem** (existence form): every finite simple graph `G` admits a proper edge
coloring using `G.maxDegree + 1` colors. -/
theorem exists_properEdgeColoring_maxDegree_add_one
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Nonempty (ProperEdgeColoring G (Fin (G.maxDegree + 1))) := by
  refine PartialEdgeColoring.exists_properEdgeColoring_of_step fun c x y₀ hxy hnone => ?_
  obtain ⟨L, hF, _, hmax⟩ := IsFan.exists_maximal hxy hnone
  have hdeg_x : G.degree x < Fintype.card (Fin (G.maxDegree + 1)) := by
    simp [G.degree_le_maxDegree x]
  have hdeg_last : G.degree (L.getLast hF.nonempty) < Fintype.card (Fin (G.maxDegree + 1)) := by
    simp [G.degree_le_maxDegree _]
  obtain ⟨a, ha⟩ := c.exists_missing_of_degree_lt x hdeg_x
  obtain ⟨b, hb⟩ := c.exists_missing_of_degree_lt (L.getLast hF.nonempty) hdeg_last
  by_cases hxb : c.IsMissing x b
  · exact augment_of_fan_common_missing hF hxb hb
  · unfold PartialEdgeColoring.IsMissing at hxb
    push Not at hxb
    obtain ⟨w, hxw, hcol_w⟩ := hxb
    have hw_mem : w ∈ L := hmax w hxw b hcol_w hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw_mem
    cases k with
    | zero =>
      have hhead : L[0] = L.head hF.nonempty := (List.head_eq_getElem_zero hF.nonempty).symm
      have hEq_none : c.color.get x L[0] hxw = none := by
        convert hF.head_uncolored hF.nonempty using 2
      rw [hEq_none] at hcol_w
      cases hcol_w
    | succ j =>
      exact augment_of_fan_shared_color hF ha hb hk hcol_w

/-- Every finite simple graph is `(G.maxDegree + 1)`-edge-colorable. -/
theorem edgeColorable_maxDegree_add_one
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    EdgeColorable G (G.maxDegree + 1) :=
  exists_properEdgeColoring_maxDegree_add_one

/-- Upper bound of **Vizing's Theorem**: `χ'(G) ≤ Δ(G) + 1`. -/
theorem chromaticIndex_le_maxDegree_add_one
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    chromaticIndex G ≤ G.maxDegree + 1 := by
  exact_mod_cast (edgeColorable_maxDegree_add_one (G := G)).chromaticIndex_le

/-- **Vizing's Theorem**: for every finite simple graph `G`, `Δ(G) ≤ χ'(G) ≤ Δ(G) + 1`. -/
theorem vizing_theorem
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (G.maxDegree : ℕ∞) ≤ chromaticIndex G ∧ chromaticIndex G ≤ G.maxDegree + 1 :=
  ⟨maxDegree_le_chromaticIndex, chromaticIndex_le_maxDegree_add_one⟩

/-- **Class 1 / Class 2 Dichotomy**: for every finite simple graph `G`, either `χ'(G) = Δ(G)`
(Class 1) or `χ'(G) = Δ(G) + 1` (Class 2). -/
theorem chromaticIndex_eq_maxDegree_or_maxDegree_add_one
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    chromaticIndex G = G.maxDegree ∨ chromaticIndex G = G.maxDegree + 1 := by
  by_cases h : EdgeColorable G G.maxDegree
  · exact Or.inl (chromaticIndex_eq_maxDegree_of_edgeColorable h)
  · refine Or.inr (le_antisymm chromaticIndex_le_maxDegree_add_one ?_)
    have hge : ((G.maxDegree + 1 : ℕ) : ℕ∞) ≤ chromaticIndex G := by
      rw [le_chromaticIndex_iff_edgeColorable]
      intro m hm
      have hle := maxDegree_le_of_edgeColorable hm
      by_contra hlt
      have hm_eq : m = G.maxDegree := by omega
      exact h (hm_eq ▸ hm)
    simpa using hge

end VizingTheorem

section VizingAdjacencyLemma

variable {V : Type*} {G : SimpleGraph V}

/-- Counting missing colors at a vertex `v` when every incident edge of `v` is colored:
`#{b : Fin k | c.IsMissing v b} = k - G.degree v`. -/
private theorem card_missing_of_all_colored [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {k : ℕ} (c : PartialEdgeColoring G (Fin k)) (v : V)
    [DecidablePred (fun b : Fin k => c.IsMissing v b)]
    (hall : ∀ w (h : G.Adj v w), (c.color.get v w h).isSome) :
    (Finset.univ.filter (fun b : Fin k => c.IsMissing v b)).card = k - G.degree v := by
  classical
  let used : Finset (Fin k) := (G.neighborFinset v).attach.image fun w =>
    (c.color.get v w.1 ((G.mem_neighborFinset v w.1).1 w.2)).get
      (hall w.1 ((G.mem_neighborFinset v w.1).1 w.2))
  have hinj : Function.Injective fun w : {x // x ∈ G.neighborFinset v} =>
      (c.color.get v w.1 ((G.mem_neighborFinset v w.1).1 w.2)).get
        (hall w.1 ((G.mem_neighborFinset v w.1).1 w.2)) := by
    intro w₁ w₂ heq
    dsimp only at heq
    have h1 := (Option.some_get (hall w₁.1 ((G.mem_neighborFinset v w₁.1).1 w₁.2))).symm
    have h2 := (Option.some_get (hall w₂.1 ((G.mem_neighborFinset v w₂.1).1 w₂.2))).symm
    rw [heq] at h1
    exact Subtype.ext (c.proper ((G.mem_neighborFinset v w₁.1).1 w₁.2)
      ((G.mem_neighborFinset v w₂.1).1 w₂.2) h1 h2)
  have hcard_used : used.card = G.degree v := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hcomp : Finset.univ.filter (fun b : Fin k => c.IsMissing v b) = Finset.univ \ used := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, used]
    constructor
    · intro hmiss ⟨w, hw, hEq⟩
      have hadj := (G.mem_neighborFinset v w).1 hw
      have hsome := (Option.some_get (hall w hadj)).symm
      rw [hEq] at hsome
      exact hmiss w hadj hsome
    · intro hnmem w hvw hEq
      apply hnmem
      refine ⟨w, (G.mem_neighborFinset v w).2 hvw, ?_⟩
      apply Option.some.inj
      rw [Option.some_get]
      exact hEq
  rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    hcard_used]

/-- Counting missing colors at `y` when `x ~ y` is uncolored and every other incident edge of `y`
is colored: `#{b : Fin k | c.IsMissing y b} = k - (G.degree y - 1)`. -/
private theorem card_missing_of_one_uncolored [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {k : ℕ} (c : PartialEdgeColoring G (Fin k)) {x y : V} (hxy : G.Adj x y)
    [DecidablePred (fun b : Fin k => c.IsMissing y b)]
    (hnone : c.color.get x y hxy = none)
    (hother : ∀ w (h : G.Adj y w), w ≠ x → (c.color.get y w h).isSome) :
    (Finset.univ.filter (fun b : Fin k => c.IsMissing y b)).card = k - (G.degree y - 1) := by
  classical
  let N := (G.neighborFinset y).erase x
  have hmemN : ∀ w ∈ N, G.Adj y w ∧ w ≠ x := fun w hw =>
    ⟨(G.mem_neighborFinset y w).1 (Finset.mem_of_mem_erase hw), (Finset.mem_erase.1 hw).1⟩
  let used : Finset (Fin k) := N.attach.image fun w =>
    (c.color.get y w.1 (hmemN w.1 w.2).1).get (hother w.1 (hmemN w.1 w.2).1 (hmemN w.1 w.2).2)
  have hinj : Function.Injective fun w : {z // z ∈ N} =>
      (c.color.get y w.1 (hmemN w.1 w.2).1).get
        (hother w.1 (hmemN w.1 w.2).1 (hmemN w.1 w.2).2) := by
    intro w₁ w₂ heq
    dsimp only at heq
    have h1 := (Option.some_get (hother w₁.1 (hmemN w₁.1 w₁.2).1 (hmemN w₁.1 w₁.2).2)).symm
    have h2 := (Option.some_get (hother w₂.1 (hmemN w₂.1 w₂.2).1 (hmemN w₂.1 w₂.2).2)).symm
    rw [heq] at h1
    exact Subtype.ext (c.proper (hmemN w₁.1 w₁.2).1 (hmemN w₂.1 w₂.2).1 h1 h2)
  have hcard_used : used.card = G.degree y - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset y x).2 hxy.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hcomp : Finset.univ.filter (fun b : Fin k => c.IsMissing y b) = Finset.univ \ used := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, used]
    constructor
    · intro hmiss ⟨w, hw, hEq⟩
      have hsome := (Option.some_get (hother w (hmemN w hw).1 (hmemN w hw).2)).symm
      rw [hEq] at hsome
      exact hmiss w (hmemN w hw).1 hsome
    · intro hnmem w hyw hEq
      have hwx : w ≠ x := by
        rintro rfl
        rw [c.color.get_comm w y hxy.symm, hnone] at hEq
        cases hEq
      apply hnmem
      refine ⟨w, Finset.mem_erase.2 ⟨hwx, (G.mem_neighborFinset y w).2 hyw⟩, ?_⟩
      apply Option.some.inj
      rw [Option.some_get]
      exact hEq
  rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    hcard_used]

/-- **Vizing's Adjacency Lemma** (excluding `y`): if `G` is not `Δ(G)`-edge-colorable, while
deleting the edge `x ~ y` makes it `Δ(G)`-edge-colorable, then `x` has at least
`Δ(G) - G.degree y + 1` neighbors `v ≠ y` of maximum degree `Δ(G)`. -/
theorem vizing_adjacency_lemma_erase
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {x y : V} (hxy : G.Adj x y)
    (hnot : ¬ EdgeColorable G G.maxDegree)
    (hdel : EdgeColorable (G.deleteEdges {s(x, y)}) G.maxDegree) :
    G.maxDegree - G.degree y + 1 ≤
      (((G.neighborFinset x).erase y).filter (fun v => G.degree v = G.maxDegree)).card := by
  classical
  rcases hdel with ⟨cdel⟩
  -- Build a partial `G.maxDegree`-coloring of `G` with only `x ~ y` uncolored.
  let c : PartialEdgeColoring G (Fin G.maxDegree) :=
    { color := fun e =>
        if h : e.1 = s(x, y) then none
        else some (cdel ⟨e.1, by
          rw [SimpleGraph.edgeSet_deleteEdges]
          exact ⟨e.2, h⟩⟩)
      proper := by
        intro u v w huv huw a hv hw
        simp only [EdgeLabeling.get] at hv hw
        by_cases h₁ : s(u, v) = s(x, y)
        · simp [h₁] at hv
        · simp only [h₁, ↓reduceDIte] at hv
          by_cases h₂ : s(u, w) = s(x, y)
          · simp [h₂] at hw
          · simp only [h₂, ↓reduceDIte] at hw
            have hadjv : (G.deleteEdges {s(x, y)}).Adj u v := SimpleGraph.deleteEdges_adj.2 ⟨huv, h₁⟩
            have hadjw : (G.deleteEdges {s(x, y)}).Adj u w := SimpleGraph.deleteEdges_adj.2 ⟨huw, h₂⟩
            exact cdel.eq_of_get_eq hadjv hadjw (Option.some.inj (hv.trans hw.symm)) }
  have hc_xy : c.color.get x y hxy = none := by
    simp [c, EdgeLabeling.get]
  have hc_ne : ∀ {u v : V} (huv : G.Adj u v), s(u, v) ≠ s(x, y) →
      (c.color.get u v huv).isSome := by
    intro u v huv hne
    simp [c, EdgeLabeling.get, hne]
  have hcount_c : c.coloredCount = G.edgeFinset.card - 1 := by
    let e₀ : G.edgeSet := ⟨s(x, y), hxy⟩
    have hfilt : Finset.univ.filter (fun e : G.edgeSet => (c.color e).isSome) =
        Finset.univ.erase e₀ := by
      ext e
      rw [Finset.mem_filter, Finset.mem_erase]
      simp only [Finset.mem_univ, true_and, and_true]
      by_cases he : e = e₀
      · subst he
        simp [c, e₀]
      · have hval : e.1 ≠ s(x, y) := fun hv => he (Subtype.ext hv)
        simp [c, he, hval]
    rw [PartialEdgeColoring.coloredCount, hfilt, Finset.card_erase_of_mem (Finset.mem_univ e₀)]
    simp [SimpleGraph.edgeFinset]
  -- No partial `G.maxDegree`-coloring can have strictly more colored edges than `c`.
  have hno_aug : ∀ c' : PartialEdgeColoring G (Fin G.maxDegree), ¬ (c.coloredCount < c'.coloredCount) := by
    intro c' hlt
    have hle := c'.coloredCount_le_card_edgeFinset
    have hpos : 0 < G.edgeFinset.card :=
      Finset.card_pos.2 ⟨s(x, y), SimpleGraph.mem_edgeFinset.2 hxy⟩
    have heq : c'.coloredCount = G.edgeFinset.card := by omega
    exact hnot ⟨c'.toProperEdgeColoring (c'.isSome_of_coloredCount_eq heq)⟩
  -- `x` misses at least one color `a`.
  obtain ⟨a, ha⟩ := c.exists_missing_of_uncolored_edge hxy hc_xy (by simpa using G.degree_le_maxDegree x)
  -- The multifan set `T`: neighbors of `x` reachable as the endpoint of a fan starting at `y`.
  let T : Finset V := (G.neighborFinset x).filter fun v =>
    ∃ L : List V, ∃ hF : IsFan c x L, L.head hF.nonempty = y ∧ L.getLast hF.nonempty = v
  have hyT : y ∈ T := by
    rw [Finset.mem_filter]
    exact ⟨(G.mem_neighborFinset x y).2 hxy, [y], IsFan.singleton hxy hc_xy, rfl, rfl⟩
  -- No vertex in `T` can share a missing color with `x`.
  have hno_common : ∀ u ∈ T, ∀ b : Fin G.maxDegree, c.IsMissing u b → ¬ c.IsMissing x b := by
    intro u hu b hub hxb
    obtain ⟨_, L, hF, _, hlast⟩ := Finset.mem_filter.1 hu
    have hlast_b : c.IsMissing (L.getLast hF.nonempty) b := hlast.symm ▸ hub
    obtain ⟨c', hlt⟩ := augment_of_fan_common_missing hF hxb hlast_b
    exact hno_aug c' hlt
  -- Every missing color `b` of any `u ∈ T` appears on `x ~ w` for some `w ∈ T.erase y`.
  have hmem_T_of_missing : ∀ u ∈ T, ∀ b : Fin G.maxDegree, c.IsMissing u b →
      ∃ w ∈ T.erase y, ∃ hxw : G.Adj x w, c.color.get x w hxw = some b := by
    intro u hu b hub
    have hnot_xb := hno_common u hu b hub
    unfold PartialEdgeColoring.IsMissing at hnot_xb
    push Not at hnot_xb
    obtain ⟨w, hxw, hcol_w⟩ := hnot_xb
    have hwy : w ≠ y := by
      rintro rfl
      rw [hc_xy] at hcol_w
      cases hcol_w
    obtain ⟨_, L, hF, hhead, hlast⟩ := Finset.mem_filter.1 hu
    have hwT : w ∈ T := by
      rw [Finset.mem_filter]
      refine ⟨(G.mem_neighborFinset x w).2 hxw, ?_⟩
      by_cases hwL : w ∈ L
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwL
        have hFpre := hF.take hk
        refine ⟨L.take (k + 1), hFpre, ?_, ?_⟩
        · cases L with
          | nil => exact (hF.nonempty rfl).elim
          | cons z zs => exact hhead
        · rw [List.getLast_eq_getElem]
          have hlen : (L.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
          have hget : (L.take (k + 1))[(L.take (k + 1)).length - 1] = L[(L.take (k + 1)).length - 1] :=
            List.getElem_take
          rw [hget]
          congr 1
          omega
      · have hF' := hF.append hwL hxw hcol_w (hlast.symm ▸ hub)
        refine ⟨L ++ [w], hF', ?_, by simp⟩
        rw [List.head_append_of_ne_nil hF.nonempty, hhead]
    exact ⟨w, Finset.mem_erase.2 ⟨hwy, hwT⟩, hxw, hcol_w⟩
  -- Distinct vertices in `T` have disjoint missing-color sets.
  have hdisj : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∀ b : Fin G.maxDegree,
      c.IsMissing u b → ¬ c.IsMissing v b := by
    intro u hu v hv huv b hub hvb
    have hxu : x ≠ u := G.ne_of_adj ((G.mem_neighborFinset x u).1 (Finset.mem_filter.1 hu).1)
    have hxv : x ≠ v := G.ne_of_adj ((G.mem_neighborFinset x v).1 (Finset.mem_filter.1 hv).1)
    have hnr_or : ¬ (c.kempeGraph a b).Reachable x u ∨ ¬ (c.kempeGraph a b).Reachable x v := by
      have hnb := c.kempe_not_reachable_both a b hxu hxv huv (Or.inl ha) (Or.inr hub) (Or.inr hvb)
      tauto
    -- Symmetric helper: if `z ∈ T`, `c.IsMissing z b`, and `¬ (c.kempeGraph a b).Reachable x z`,
    -- then we obtain an augmentation, contradiction.
    have hcontra : ∀ z ∈ T, c.IsMissing z b → ¬ (c.kempeGraph a b).Reachable x z → False := by
      intro z hz hzb hnr
      obtain ⟨_, L, hF, _, hlast⟩ := Finset.mem_filter.1 hz
      have hlast_b : c.IsMissing (L.getLast hF.nonempty) b := hlast.symm ▸ hzb
      by_cases hex : ∃ (j : ℕ) (hj : j + 1 < L.length),
          c.color.get x L[j + 1] (hF.adj _ (List.getElem_mem hj)) = some b
      · obtain ⟨j, hj, hcol_b⟩ := hex
        obtain ⟨c', hlt⟩ := augment_of_fan_shared_color hF ha hlast_b hj hcol_b
        exact hno_aug c' hlt
      · push Not at hex
        let c₁ := c.swapKempeComponent a b x
        have hc₁_count : c₁.coloredCount = c.coloredCount :=
          c.swapKempeComponent_coloredCount a b x
        have hc₁_x_b : c₁.IsMissing x b := by
          rw [c.swapKempeComponent_isMissing_of_reachable a b b x x (Reachable.refl x)]
          simpa using ha
        have hF₁ : IsFan c₁ x L := by
          refine
            { nonempty := hF.nonempty
              nodup := hF.nodup
              adj := hF.adj
              head_uncolored := fun h =>
                (c.swapKempeComponent_get_eq_none_iff a b x x (L.head h) _).2 (hF.head_uncolored h)
              step := fun i hi => ?_ }
          obtain ⟨d, hd_col, hd_miss⟩ := hF.step i hi
          have hda : d ≠ a := by
            rintro rfl
            exact ha _ (hF.adj _ (List.getElem_mem hi)) hd_col
          have hdb : d ≠ b := by
            rintro rfl
            exact hex i hi hd_col
          refine ⟨d, ?_, ?_⟩
          · exact (c.swapKempeComponent_get_of_ne a b d x x L[i + 1]
              (hF.adj _ (List.getElem_mem hi)) hda hdb).2 hd_col
          · exact (c.swapKempeComponent_isMissing_of_ne a b d x L[i] hda hdb).2 hd_miss
        have hc₁_last_b : c₁.IsMissing (L.getLast hF₁.nonempty) b := by
          have hnr' : ¬ (c.kempeGraph a b).Reachable x (L.getLast hF₁.nonempty) :=
            hlast.symm ▸ hnr
          exact (c.swapKempeComponent_isMissing_of_not_reachable a b b x _ hnr').2 hlast_b
        obtain ⟨c₂, hlt⟩ := augment_of_fan_common_missing hF₁ hc₁_x_b hc₁_last_b
        exact hno_aug c₂ (hc₁_count ▸ hlt)
    rcases hnr_or with hnr_u | hnr_v
    · exact hcontra u hu hub hnr_u
    · exact hcontra v hv hvb hnr_v
  -- Define missing-color finsets `M u` for `u ∈ T`.
  let M : V → Finset (Fin G.maxDegree) := fun u =>
    Finset.univ.filter fun b => c.IsMissing u b
  have hpairwise : (T : Set V).PairwiseDisjoint M := by
    intro u hu v hv huv
    change Disjoint (M u) (M v)
    rw [Finset.disjoint_left]
    intro b hbu hbv
    exact hdisj u hu v hv huv b (Finset.mem_filter.1 hbu).2 (Finset.mem_filter.1 hbv).2
  -- Injection from `T.biUnion M` into `T.erase y` via the unique `b`-neighbor of `x`.
  have hbiUnion_le : (T.biUnion M).card ≤ (T.erase y).card := by
    have hmap : ∀ b ∈ T.biUnion M, ∃ w ∈ T.erase y, ∃ hxw : G.Adj x w, c.color.get x w hxw = some b := by
      intro b hb
      obtain ⟨u, huT, hbu⟩ := Finset.mem_biUnion.1 hb
      exact hmem_T_of_missing u huT b (Finset.mem_filter.1 hbu).2
    let f : {b : Fin G.maxDegree // b ∈ T.biUnion M} → {w : V // w ∈ T.erase y} :=
      fun b => ⟨(hmap b.1 b.2).choose, (hmap b.1 b.2).choose_spec.1⟩
    have hf_inj : Function.Injective f := by
      intro b₁ b₂ heq
      have hw_eq : (hmap b₁.1 b₁.2).choose = (hmap b₂.1 b₂.2).choose := congrArg Subtype.val heq
      obtain ⟨_, hxw₁, hcol₁⟩ := (hmap b₁.1 b₁.2).choose_spec
      obtain ⟨_, hxw₂, hcol₂⟩ := (hmap b₂.1 b₂.2).choose_spec
      have hsame : c.color.get x (hmap b₁.1 b₁.2).choose hxw₁ =
          c.color.get x (hmap b₂.1 b₂.2).choose hxw₂ := by
        congr 1
      exact Subtype.ext (Option.some.inj (hcol₁.symm.trans (hsame.trans hcol₂)))
    have hcard := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_coe, Fintype.card_coe] at hcard
    exact hcard
  have hsum_le : ∑ u ∈ T, (M u).card ≤ (T.erase y).card := by
    rw [← Finset.card_biUnion hpairwise]
    exact hbiUnion_le
  -- Compute `(M y).card = Δ - d(y) + 1`.
  have hMy : (M y).card = G.maxDegree - G.degree y + 1 := by
    have h1 := card_missing_of_one_uncolored c hxy hc_xy fun w hyw hwx => by
      apply hc_ne hyw
      intro hs
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact G.loopless.irrefl _ hxy
      · exact hwx rfl
    have hy_pos : 1 ≤ G.degree y := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨x, (G.mem_neighborFinset y x).2 hxy.symm⟩
    have hy_le : G.degree y ≤ G.maxDegree := G.degree_le_maxDegree y
    change (Finset.univ.filter fun b : Fin G.maxDegree => c.IsMissing y b).card = _
    rw [h1]
    omega
  -- For every `u ∈ T.erase y`, `(M u).card = Δ - d(u)`.
  have hMu : ∀ u ∈ T.erase y, (M u).card = G.maxDegree - G.degree u := by
    intro u hu
    have huy : u ≠ y := (Finset.mem_erase.1 hu).1
    have hux : u ≠ x :=
      (G.ne_of_adj ((G.mem_neighborFinset x u).1 (Finset.mem_filter.1 (Finset.mem_of_mem_erase hu)).1)).symm
    exact card_missing_of_all_colored c u fun w huw => by
      apply hc_ne huw
      intro hs
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hux rfl
      · exact huy rfl
  -- Split `T = insert y (T.erase y)` and split `T.erase y` by `G.degree u = G.maxDegree`.
  let Tmax := (T.erase y).filter (fun u => G.degree u = G.maxDegree)
  let Tlt := (T.erase y).filter (fun u => G.degree u ≠ G.maxDegree)
  have hT_split : (T.erase y).card = Tmax.card + Tlt.card := by
    have hunion : Tmax ∪ Tlt = T.erase y := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Tmax, Tlt]
      tauto
    have hdisj_T : Disjoint Tmax Tlt := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_filter.1 hu2).2 (Finset.mem_filter.1 hu1).2
    rw [← hunion, Finset.card_union_of_disjoint hdisj_T]
  have hlt_le : Tlt.card ≤ ∑ u ∈ T.erase y, (M u).card := by
    calc
      Tlt.card = ∑ _u ∈ Tlt, 1 := by simp
      _ ≤ ∑ u ∈ Tlt, (M u).card := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hu_erase := (Finset.mem_filter.1 hu).1
        have hne_deg := (Finset.mem_filter.1 hu).2
        have hle_deg := G.degree_le_maxDegree u
        rw [hMu u hu_erase]
        omega
      _ ≤ ∑ u ∈ T.erase y, (M u).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_split : ∑ u ∈ T, (M u).card = (M y).card + ∑ u ∈ T.erase y, (M u).card := by
    rw [← Finset.add_sum_erase _ _ hyT]
  have hTmax_sub : Tmax ⊆ ((G.neighborFinset x).erase y).filter (fun v => G.degree v = G.maxDegree) := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hu.1).1,
      (Finset.mem_filter.1 (Finset.mem_of_mem_erase hu.1)).1⟩, hu.2⟩
  have hcard_sub : Tmax.card ≤
      (((G.neighborFinset x).erase y).filter (fun v => G.degree v = G.maxDegree)).card :=
    Finset.card_le_card hTmax_sub
  omega

/-- **Vizing's Adjacency Lemma** (full form): if `G` is not `Δ(G)`-edge-colorable, while deleting
the edge `x ~ y` makes it `Δ(G)`-edge-colorable, then `x` has at least `max 2 (Δ(G) - d(y) + 1)`
neighbors of maximum degree `Δ(G)`. -/
theorem vizing_adjacency_lemma
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {x y : V} (hxy : G.Adj x y)
    (hnot : ¬ EdgeColorable G G.maxDegree)
    (hdel : EdgeColorable (G.deleteEdges {s(x, y)}) G.maxDegree) :
    max 2 (G.maxDegree - G.degree y + 1) ≤
      ((G.neighborFinset x).filter (fun v => G.degree v = G.maxDegree)).card := by
  have herase := vizing_adjacency_lemma_erase hxy hnot hdel
  have hle_deg : G.degree y ≤ G.maxDegree := G.degree_le_maxDegree y
  by_cases hdy : G.degree y = G.maxDegree
  · have hy_mem : y ∈ (G.neighborFinset x).filter (fun v => G.degree v = G.maxDegree) :=
      Finset.mem_filter.2 ⟨(G.mem_neighborFinset x y).2 hxy, hdy⟩
    have hfilt_eq :
        ((G.neighborFinset x).erase y).filter (fun v => G.degree v = G.maxDegree) =
        ((G.neighborFinset x).filter (fun v => G.degree v = G.maxDegree)).erase y := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hfilt_eq] at herase
    have hcard_add := Finset.card_erase_add_one hy_mem
    omega
  · have hsub : ((G.neighborFinset x).erase y).filter (fun v => G.degree v = G.maxDegree) ⊆
        (G.neighborFinset x).filter (fun v => G.degree v = G.maxDegree) := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_of_mem_erase hv.1, hv.2⟩
    have hle_card := Finset.card_le_card hsub
    omega

end VizingAdjacencyLemma

end TruthMines.Core.Combinatorics.EdgeColoring
