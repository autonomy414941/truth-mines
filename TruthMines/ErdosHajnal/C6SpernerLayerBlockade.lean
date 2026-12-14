/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6BonferroniBlockade

/-!
# Sperner Co-Degree Layer Blockades, Chain-Bounded Mirsky Cliques, Greedy Blockade Coalescence, and Scale-Free Potential Closure for Single-Forbidden `C_6`

This module upgrades the co-degree-1 Bonferroni shattering and binary `(1 / K)`-potential engine of
`C6BonferroniBlockade.lean` across all higher co-degree layers `1 ≤ d ≤ k` and variable intermediate
densities `p → 0`:

1. **Incomparable Non-Neighborhood Adjacency, Sperner Antichain Blockades, and the Co-Degree
   Threshold Chain-Drop Theorem**
   (`probeNonNbrs`, `exactCodegreeFiber`,
   `adj_of_incomparable_probeNonNbrs_of_inducedFree_cycleGraph_six`,
   `isCompleteBlockade_spernerAntichain_fibers_of_inducedFree_cycleGraph_six`,
   `isCompleteBlockade_uniformCodegreeLayer_of_inducedFree_cycleGraph_six`,
   `subIndepNum_codegreeThreshold_add_le_of_inducedFree_cycleGraph_six`,
   `multiplicative_threeQuarters_indepDrop_on_halfCodegree_zone_of_inducedFree_cycleGraph_six`):
   * Across any non-edge `u ≁ v` in an `InducedFree (cycleGraph 6)` graph `G` and any `k`-independent
     probe `I : Fin k → V` in `A = N(v) \ N[u]`, any two vertices `b₁, b₂ ∈ B = N(u) \ N[v]` whose
     probe non-neighborhoods `probeNonNbrs G I b = {i | ¬ G.Adj b (I i)}` are `⊆`-incomparable must
     be adjacent in `G`.
   * Consequently, **every** Sperner antichain of signatures (and in particular **every** uniform
     co-degree-`d` layer `{S ⊆ Fin k | S.card = d}` for `1 ≤ d ≤ k - 1`, not merely `d = 1`) induces
     an exact multi-block complete blockade (`IsCompleteBlockade G`).
   * **Co-Degree Threshold Chain-Drop Theorem**: in every cumulative high-co-degree zone
     `B_{≥ d₀} = {b ∈ B | d₀ ≤ (probeNonNbrs G I b).card}` (`1 ≤ d₀ ≤ k`), every independent set
     forms a `⊆`-chain of probe non-neighborhoods, forcing
     `subIndepNum G B_{≥ d₀} + d₀ ≤ subIndepNum G U`. Choosing `I` to realize `subIndepNum G A` and
     `d₀ = ⌈k / 2⌉` upgrades the additive `α - 2` drop of `C6BonferroniBlockade.lean` to an exact
     **multiplicative** `(1 / 2)`-drop on `A` or `(3 / 4)`-drop on `B_{≥ ⌈k / 2⌉}` with **zero
     `1 / k²` second-moment loss**.
2. **Mirsky Height-Coloring Clique Bound, Exact First-Moment Split, and Greedy Blockade Coalescence**
   (`card_positiveCodegree_le_maxNondeg_mul_subCliqueNum_of_inducedFree_cycleGraph_six`,
   `sum_nondeg_le_threshold_split`,
   `mirsky_clique_or_deep_chainDrop_of_inducedFree_cycleGraph_six`,
   `exists_coalesced_completeBlockade_of_maxCard_le`,
   `uniformLayer_completeBlockade_or_deep_chainDrop_of_inducedFree_cycleGraph_six`):
   * Proves via an explicit Mirsky poset height coloring that on the entire positive-co-degree zone
     `B_+ = {b ∈ B | (probeNonNbrs G I b).Nonempty}`, `|B_+| ≤ Δ * subCliqueNum G B_+` whenever
     `∀ i, nondeg_B(I i) ≤ Δ`, yielding an unconditional clique-vs-chain-drop dichotomy for any
     threshold `1 ≤ d₀ ≤ k`.
   * Proves greedy bin-packing coalescence of any pairwise-complete family with block sizes `≤ τ`
     into `r` pairwise-complete blocks of size `≥ τ` each, lifting uniform Sperner layers `L_d`
     (`1 ≤ d < d₀`) directly to `r`-block complete blockades of heavy blocks.
3. **Scale-Free Multi-Block Potential Engine & Parameter-Free `t`-Stage Non-Neighborhood Envelope**
   (`subCliqueNum_rpow_of_scaleFree_completeBlockade_or_indepDrop`,
   `hasErdosHajnalProperty_cycleGraph_six_of_scaleFree_completeBlockade_or_indepDrop`,
   `maxNondeg_clique_and_pivot_drop`,
   `iterated_maxNondeg_clique_or_indepDrop`,
   `subCliqueNum_ge_min_pow_indepNum_inv_two_mul`):
   * Extends the continuous-potential closure engine from binary `(1 / K)`-complete pairs to
     arbitrary variable-scale `r`-block complete blockades (`∑ s, |D' s|^c ≥ |W|^c`, handling
     `p → 0` whenever `r · σ^c ≥ 1`) and variable-scale independence drops
     (`|W|^c · α(Z)^E ≤ |Z|^c · α(W)^E`), and establishes the `t`-stage non-neighborhood density
     envelope for the small-`α` (`ω(F) ≪ 1 / p`) regime.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Sperner Co-Degree Layer Complete Blockades & Co-Degree Threshold Chain-Drop -/

/-- Exact probe non-neighborhood of a vertex `b : V` inside an indexed probe `I : Fin k → V`:
`probeNonNbrs G I b = {i : Fin k | ¬ G.Adj b (I i)}`. -/
def probeNonNbrs {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (I : Fin k → V) (b : V) : Finset (Fin k) :=
  Finset.univ.filter (fun i => ¬ G.Adj b (I i))

/-- Exact co-degree signature fiber inside `B : Finset V` associated with `S : Finset (Fin k)`. -/
def exactCodegreeFiber {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) {k : ℕ} (I : Fin k → V) (S : Finset (Fin k)) : Finset V :=
  B.filter (fun b => probeNonNbrs G I b = S)

@[simp]
theorem mem_probeNonNbrs_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (I : Fin k → V) (b : V) (i : Fin k) :
    i ∈ probeNonNbrs G I b ↔ ¬ G.Adj b (I i) := by
  simp [probeNonNbrs]

/-- **Incomparable Probe Non-Neighborhood Adjacency Lemma for Single-Forbidden `C_6`**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, let `u ≁ v`, let `I : Fin k → V` be a pairwise
non-adjacent probe inside `A = U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a)`,
and let `b₁, b₂ ∈ B = U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)`.
Whenever `probeNonNbrs G I b₁` and `probeNonNbrs G I b₂` are `⊆`-incomparable, `G.Adj b₁ b₂`
holds unconditionally. -/
theorem adj_of_incomparable_probeNonNbrs_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {u v : V} (hnot_uv : ¬ G.Adj u v)
    (U : Finset V)
    {k : ℕ} (I : Fin k → V)
    (hI_A : ∀ i : Fin k, I i ∈ U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a))
    (hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j))
    {b₁ b₂ : V}
    (hb₁ : b₁ ∈ U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b))
    (hb₂ : b₂ ∈ U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b))
    (hn12 : ¬ probeNonNbrs G I b₁ ⊆ probeNonNbrs G I b₂)
    (hn21 : ¬ probeNonNbrs G I b₂ ⊆ probeNonNbrs G I b₁) :
    G.Adj b₁ b₂ := by
  rw [Finset.not_subset] at hn12 hn21
  obtain ⟨i, hi1, hi2⟩ := hn12
  obtain ⟨j, hj2, hj1⟩ := hn21
  have hij : i ≠ j := by
    intro h
    subst h
    exact hi2 hj2
  rw [mem_probeNonNbrs_iff] at hi1 hi2 hj2 hj1
  rw [not_not] at hi2 hj1
  have hcomp := isCompletePair_crossPrivate_of_two_nonedges_of_inducedFree_cycleGraph_six
    hfree hnot_uv U (hI_A i) (hI_A j) (hI_ind i j hij)
  dsimp only at hcomp
  exact hcomp.2 b₁ (Finset.mem_filter.mpr ⟨hb₁, hi1, hj1⟩)
    b₂ (Finset.mem_filter.mpr ⟨hb₂, hi2, hj2⟩)

/-- **Sperner Antichain Multi-Block Complete Blockade in Single-Forbidden `C_6`**:
For any Sperner antichain `S : Fin m → Finset (Fin k)` (`∀ x ≠ y, ¬ S x ⊆ S y`), the exact signature
fibers `fun x => exactCodegreeFiber G B I (S x)` form an exact `m`-block complete blockade
(`IsCompleteBlockade G`). -/
theorem isCompleteBlockade_spernerAntichain_fibers_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {u v : V} (hnot_uv : ¬ G.Adj u v)
    (U : Finset V)
    {k : ℕ} (I : Fin k → V)
    (hI_A : ∀ i : Fin k, I i ∈ U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a))
    (hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j))
    {m : ℕ} (S : Fin m → Finset (Fin k))
    (hanti : ∀ x y : Fin m, x ≠ y → ¬ S x ⊆ S y) :
    let B := U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)
    IsCompleteBlockade G (fun x => exactCodegreeFiber G B I (S x)) := by
  intro B x y hxy
  have hneS : S x ≠ S y := fun h => hanti x y hxy (h ▸ Finset.Subset.refl _)
  refine ⟨Finset.disjoint_left.mpr (fun b hbx hby => ?_), fun b₁ hb₁ b₂ hb₂ => ?_⟩
  · obtain ⟨_, hTx⟩ := Finset.mem_filter.mp hbx
    obtain ⟨_, hTy⟩ := Finset.mem_filter.mp hby
    exact hneS (hTx.symm.trans hTy)
  · obtain ⟨hb₁B, hT₁⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨hb₂B, hT₂⟩ := Finset.mem_filter.mp hb₂
    exact adj_of_incomparable_probeNonNbrs_of_inducedFree_cycleGraph_six
      hfree hnot_uv U I hI_A hI_ind hb₁B hb₂B
      (by rw [hT₁, hT₂]; exact hanti x y hxy)
      (by rw [hT₁, hT₂]; exact hanti y x hxy.symm)

/-- **Uniform Co-Degree-`d` Layer `(k.choose d)`-Block Complete Blockade**:
For every co-degree `d` and `I : Fin k → V`, every enumeration
`e : Fin (k.choose d) ≃ {S : Finset (Fin k) // S ∈ Finset.powersetCard d Finset.univ}` of the
uniform co-degree-`d` layer induces an exact `(k.choose d)`-block complete blockade in
`B = N(u) \ N[v]` (for `1 ≤ d ≤ k - 1`, nontrivial pairwise-complete fibers across all
`k.choose d` subsets of size `d`, strictly generalizing `d = 1` of `C6BonferroniBlockade.lean`). -/
theorem isCompleteBlockade_uniformCodegreeLayer_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {u v : V} (hnot_uv : ¬ G.Adj u v)
    (U : Finset V)
    {k : ℕ} (I : Fin k → V)
    (hI_A : ∀ i : Fin k, I i ∈ U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a))
    (hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j))
    (d : ℕ)
    (e : Fin (k.choose d) ≃
      {S : Finset (Fin k) // S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin k))}) :
    let B := U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)
    IsCompleteBlockade G (fun idx => exactCodegreeFiber G B I (e idx).1) := by
  refine isCompleteBlockade_spernerAntichain_fibers_of_inducedFree_cycleGraph_six
    hfree hnot_uv U I hI_A hI_ind (fun idx => (e idx).1) ?_
  intro idx₁ idx₂ hne hsub
  apply hne
  apply e.injective
  ext1
  have h1 : (e idx₁).1.card = d := (Finset.mem_powersetCard.mp (e idx₁).2).2
  have h2 : (e idx₂).1.card = d := (Finset.mem_powersetCard.mp (e idx₂).2).2
  exact Finset.eq_of_subset_of_card_le hsub (by rw [h1, h2])

/-- **The Co-Degree Threshold Chain-Drop Theorem for Single-Forbidden `C_6`**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, let `u ≁ v`, and let `I : Fin k → V` be an
injective `k`-element independent probe inside
`A = U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a)`.
For **every** threshold `d₀` with `1 ≤ d₀` and `d₀ ≤ k`, on the cumulative high-co-degree zone
`B_{≥ d₀} = B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)`, every independent set has
linearly ordered (`⊆`-chain) probe non-neighborhoods, forcing
`subIndepNum G B_{≥ d₀} + d₀ ≤ subIndepNum G U`. -/
theorem subIndepNum_codegreeThreshold_add_le_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} {u v : V} (hnot_uv : ¬ G.Adj u v)
    {k d₀ : ℕ} (hd₀_le_k : d₀ ≤ k)
    (I : Fin k → V) (hI_inj : Function.Injective I)
    (hI_A : ∀ i : Fin k, I i ∈ U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a))
    (hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j)) :
    let B := U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)
    let B_ge := B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)
    subIndepNum G B_ge + d₀ ≤ subIndepNum G U := by
  intro B B_ge
  obtain ⟨J, hJ_sub, hJ_ind, hJ_card⟩ := exists_isIndepSet_card_eq_subIndepNum G B_ge
  by_cases hJ_ne : J.Nonempty
  · obtain ⟨x₀, hx₀J, hx₀_min⟩ :=
      J.exists_min_image (fun x => (probeNonNbrs G I x).card) hJ_ne
    have hx₀_Bge : x₀ ∈ B_ge := hJ_sub hx₀J
    have hd₀_le_x₀ : d₀ ≤ (probeNonNbrs G I x₀).card := (Finset.mem_filter.mp hx₀_Bge).2
    -- Every `x ∈ J` satisfies `probeNonNbrs G I x₀ ⊆ probeNonNbrs G I x`!
    have hchain : ∀ x ∈ J, probeNonNbrs G I x₀ ⊆ probeNonNbrs G I x := by
      intro x hxJ
      by_contra hnot_sub
      have hne_xx₀ : x₀ ≠ x := by
        intro heq
        subst heq
        exact hnot_sub (Finset.Subset.refl _)
      have hnot_rev : ¬ probeNonNbrs G I x ⊆ probeNonNbrs G I x₀ := by
        intro hrev
        have heqT := Finset.eq_of_subset_of_card_le hrev (hx₀_min x hxJ)
        exact hnot_sub (heqT ▸ Finset.Subset.refl _)
      have hx₀B : x₀ ∈ B := (Finset.mem_filter.mp (hJ_sub hx₀J)).1
      have hxB : x ∈ B := (Finset.mem_filter.mp (hJ_sub hxJ)).1
      have hadj : G.Adj x₀ x :=
        adj_of_incomparable_probeNonNbrs_of_inducedFree_cycleGraph_six
          hfree hnot_uv U I hI_A hI_ind hx₀B hxB hnot_sub hnot_rev
      exact hJ_ind hx₀J hxJ hne_xx₀ hadj
    -- Join `J` with `(probeNonNbrs G I x₀).image I ⊆ A` to form an independent set in `U`!
    let IA : Finset V := (probeNonNbrs G I x₀).image I
    have hIA_card : IA.card = (probeNonNbrs G I x₀).card :=
      Finset.card_image_of_injective _ hI_inj
    have hIA_A : IA ⊆ U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a) := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hI_A i
    have hIA_U : IA ⊆ U := fun z hz => (Finset.mem_filter.mp (hIA_A hz)).1
    have hJ_B : J ⊆ B := fun z hz => (Finset.mem_filter.mp (hJ_sub hz)).1
    have hJ_U : J ⊆ U := fun z hz => (Finset.mem_filter.mp (hJ_B hz)).1
    have hdisj_J_IA : Disjoint J IA := by
      rw [Finset.disjoint_left]
      intro z hzJ hzIA
      have h1 := (Finset.mem_filter.mp (hJ_B hzJ)).2.2.2.1
      have h2 := (Finset.mem_filter.mp (hIA_A hzIA)).2.2.2.1
      exact h2 h1
    have hunion_U : J ∪ IA ⊆ U := Finset.union_subset hJ_U hIA_U
    have hunion_ind : G.IsIndepSet ((J ∪ IA : Finset V) : Set V) := by
      intro y₁ hy₁ y₂ hy₂ hne12
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hy₁ hy₂
      rcases hy₁ with hy₁J | hy₁IA <;> rcases hy₂ with hy₂J | hy₂IA
      · exact hJ_ind hy₁J hy₂J hne12
      · obtain ⟨i, hiT₀, rfl⟩ := Finset.mem_image.mp hy₂IA
        exact (mem_probeNonNbrs_iff G I y₁ i).mp (hchain y₁ hy₁J hiT₀)
      · obtain ⟨i, hiT₀, rfl⟩ := Finset.mem_image.mp hy₁IA
        intro hadj
        exact (mem_probeNonNbrs_iff G I y₂ i).mp (hchain y₂ hy₂J hiT₀) hadj.symm
      · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hy₁IA
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hy₂IA
        exact hI_ind i₁ i₂ (fun h => hne12 (congr_arg I h))
    have hcard_le : (J ∪ IA).card ≤ subIndepNum G U :=
      card_le_subIndepNum_of_subset hunion_U hunion_ind
    rw [Finset.card_union_of_disjoint hdisj_J_IA, hJ_card, hIA_card] at hcard_le
    omega
  · -- `J = ∅`: `(Finset.univ.image I)` is an independent set of size `k ≥ d₀` in `U`!
    have hJ_empty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ_ne
    have hsub0 : subIndepNum G B_ge = 0 := by rw [← hJ_card, hJ_empty, Finset.card_empty]
    let IA_all : Finset V := Finset.univ.image I
    have hIA_card : IA_all.card = k := by
      rw [Finset.card_image_of_injective _ hI_inj, Finset.card_univ, Fintype.card_fin]
    have hIA_U : IA_all ⊆ U := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp (hI_A i)).1
    have hIA_ind : G.IsIndepSet (IA_all : Set V) := by
      intro y₁ hy₁ y₂ hy₂ hne12
      rw [Finset.mem_coe] at hy₁ hy₂
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hy₂
      exact hI_ind i₁ i₂ (fun h => hne12 (congr_arg I h))
    have hk_le : k ≤ subIndepNum G U := by
      rw [← hIA_card]
      exact card_le_subIndepNum_of_subset hIA_U hIA_ind
    omega

/-- **Multiplicative `(1 / 2)`- or `(3 / 4)`-Independence Drop Across Any Non-Edge**:
Let `G` satisfy `InducedFree (cycleGraph 6) G` and let `u ≁ v` in `U`, with private neighborhoods
`A = N(v) \ N[u]` and `B = N(u) \ N[v]` inside `U`.
Either `A` itself already has a **`(1 / 2)`-multiplicative independence drop**
(`2 * subIndepNum G A ≤ subIndepNum G U`), **or** there exist `k = subIndepNum G A` (`1 ≤ k`),
an injective `k`-independent probe `I : Fin k → V` inside `A`, and threshold `d₀ = (k + 1) / 2`
(`1 ≤ d₀ ≤ k`) such that the high-co-degree zone
`B_{≥ d₀} = B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)` achieves an exact
**`(3 / 4)`-multiplicative independence drop**:
`4 * subIndepNum G B_{≥ d₀} ≤ 3 * subIndepNum G U`. -/
theorem multiplicative_threeQuarters_indepDrop_on_halfCodegree_zone_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} {u v : V} (hnot_uv : ¬ G.Adj u v) :
    let A := U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a)
    let B := U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)
    2 * subIndepNum G A ≤ subIndepNum G U ∨
    (∃ (k : ℕ) (I : Fin k → V),
      k = subIndepNum G A ∧
      1 ≤ k ∧
      Function.Injective I ∧
      (∀ i : Fin k, I i ∈ A) ∧
      (∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j)) ∧
      let d₀ := (k + 1) / 2
      let B_ge := B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)
      1 ≤ d₀ ∧ d₀ ≤ k ∧
      4 * subIndepNum G B_ge ≤ 3 * subIndepNum G U) := by
  intro A B
  by_cases hhalf : 2 * subIndepNum G A ≤ subIndepNum G U
  · exact Or.inl hhalf
  · right
    have hgt : subIndepNum G U < 2 * subIndepNum G A := not_le.mp hhalf
    let k : ℕ := subIndepNum G A
    have hk_ge1 : 1 ≤ k := by omega
    obtain ⟨JA, hJA_sub, hJA_ind, hJA_card⟩ := exists_isIndepSet_card_eq_subIndepNum G A
    have hcard_eq : Fintype.card {x // x ∈ JA} = k := by
      rw [Fintype.card_coe, hJA_card]
    let eA : Fin k ≃ {x // x ∈ JA} :=
      (finCongr hcard_eq.symm).trans (Fintype.equivFin {x // x ∈ JA}).symm
    let I : Fin k → V := fun i => (eA i).1
    have hI_inj : Function.Injective I := fun i₁ i₂ h => eA.injective (Subtype.ext h)
    have hI_A : ∀ i : Fin k, I i ∈ A := fun i => hJA_sub (eA i).2
    have hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j) := by
      intro i j hij
      exact hJA_ind (eA i).2 (eA j).2 (fun h => hij (hI_inj h))
    let d₀ : ℕ := (k + 1) / 2
    have hd₀_ge1 : 1 ≤ d₀ := by dsimp only [d₀]; omega
    have hd₀_le_k : d₀ ≤ k := by dsimp only [d₀]; omega
    have hdrop := subIndepNum_codegreeThreshold_add_le_of_inducedFree_cycleGraph_six
      hfree hnot_uv hd₀_le_k I hI_inj hI_A hI_ind
    dsimp only at hdrop
    refine ⟨k, I, rfl, hk_ge1, hI_inj, hI_A, hI_ind, hd₀_ge1, hd₀_le_k, ?_⟩
    dsimp only [B, d₀, k] at hgt hdrop ⊢
    omega

/-! ## Part 2: Mirsky Chain-Peeling Clique Bound, Exact First-Moment Split, and Blockade Coalescence -/

/-- Exact Fubini first-moment identity between total probe non-degree and vertex co-degrees:
`∑ i : Fin k, (B.filter (fun b => ¬ G.Adj b (I i))).card = ∑ b ∈ B, (probeNonNbrs G I b).card`. -/
theorem sum_nondeg_eq_sum_card_probeNonNbrs
    {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) {k : ℕ} (I : Fin k → V) :
    (∑ i : Fin k, (B.filter (fun b => ¬ G.Adj b (I i))).card) =
      ∑ b ∈ B, (probeNonNbrs G I b).card := by
  simp only [probeNonNbrs, Finset.card_filter]
  exact Finset.sum_comm

/-- **Exact First-Moment Threshold Split**:
For every `1 ≤ d₀ ≤ k`, let `B_+ = B.filter (fun b => (probeNonNbrs G I b).Nonempty)` and
`B_{≥ d₀} = B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)`. Then
`∑ i : Fin k, (B.filter (fun b => ¬ G.Adj b (I i))).card ≤ (d₀ - 1) * B_+.card + k * B_{≥ d₀}.card`. -/
theorem sum_nondeg_le_threshold_split
    {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) {k d₀ : ℕ} (hd₀_ge1 : 1 ≤ d₀) (I : Fin k → V) :
    let B_pos := B.filter (fun b => (probeNonNbrs G I b).Nonempty)
    let B_ge := B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)
    (∑ i : Fin k, (B.filter (fun b => ¬ G.Adj b (I i))).card) ≤
      (d₀ - 1) * B_pos.card + k * B_ge.card := by
  intro B_pos B_ge
  rw [sum_nondeg_eq_sum_card_probeNonNbrs]
  have hpt : ∀ b ∈ B, (probeNonNbrs G I b).card ≤
      (if (probeNonNbrs G I b).Nonempty then d₀ - 1 else 0) +
      (if d₀ ≤ (probeNonNbrs G I b).card then k else 0) := by
    intro b _
    have hle_k : (probeNonNbrs G I b).card ≤ k := by
      calc
        (probeNonNbrs G I b).card ≤ (Finset.univ : Finset (Fin k)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = k := by simp
    by_cases hne : (probeNonNbrs G I b).Nonempty
    · by_cases hge : d₀ ≤ (probeNonNbrs G I b).card
      · simp only [hne, hge, ↓reduceIte]
        omega
      · simp only [hne, hge, ↓reduceIte]
        omega
    · have hc0 : (probeNonNbrs G I b).card = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
      have hnot_ge : ¬ d₀ ≤ (probeNonNbrs G I b).card := by omega
      simp [hne, hc0]
  calc
    (∑ b ∈ B, (probeNonNbrs G I b).card)
        ≤ ∑ b ∈ B, ((if (probeNonNbrs G I b).Nonempty then d₀ - 1 else 0) +
            (if d₀ ≤ (probeNonNbrs G I b).card then k else 0)) :=
      Finset.sum_le_sum hpt
    _ = (∑ b ∈ B, if (probeNonNbrs G I b).Nonempty then d₀ - 1 else 0) +
        (∑ b ∈ B, if d₀ ≤ (probeNonNbrs G I b).card then k else 0) :=
      Finset.sum_add_distrib
    _ = (d₀ - 1) * B_pos.card + k * B_ge.card := by
      have h1 : (∑ b ∈ B, if (probeNonNbrs G I b).Nonempty then d₀ - 1 else 0) =
          (d₀ - 1) * B_pos.card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : (∑ b ∈ B, if d₀ ≤ (probeNonNbrs G I b).card then k else 0) =
          k * B_ge.card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h1, h2]
/-- **Mirsky Chain-Peeling Clique Bound on the Positive Co-Degree Zone**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, let `u ≁ v`, and let `I : Fin k → V` be a
pairwise non-adjacent probe inside `A = U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a)`
such that every `i : Fin k` has `(B.filter (fun b => ¬ G.Adj b (I i))).card ≤ Δ`.
Then on the entire positive-co-degree zone `B_+ = B.filter (fun b => (probeNonNbrs G I b).Nonempty)`,
`B_+.card ≤ Δ * subCliqueNum G B_+`. -/
theorem card_positiveCodegree_le_maxNondeg_mul_subCliqueNum_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} {u v : V} (hnot_uv : ¬ G.Adj u v)
    {k Δ : ℕ} (I : Fin k → V)
    (hI_A : ∀ i : Fin k, I i ∈ U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a))
    (hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j))
    (hΔ : ∀ i : Fin k,
      ((U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)).filter
        (fun b => ¬ G.Adj b (I i))).card ≤ Δ) :
    let B := U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)
    let B_pos := B.filter (fun b => (probeNonNbrs G I b).Nonempty)
    B_pos.card ≤ Δ * subCliqueNum G B_pos := by
  intro B B_pos
  have hpeel : ∀ (m : ℕ) (S : Finset V), S ⊆ B_pos →
      (∀ 𝓒 : Finset (Finset (Fin k)),
        (∀ T ∈ 𝓒, T.Nonempty) →
        (∀ T₁ ∈ 𝓒, ∀ T₂ ∈ 𝓒, T₁ ⊆ T₂ ∨ T₂ ⊆ T₁) →
        (∑ T ∈ 𝓒, (S.filter (fun b => probeNonNbrs G I b = T)).card) ≤ m) →
      S.card ≤ m * subCliqueNum G B_pos := by
    intro m
    induction m with
    | zero =>
      intro S hSB hchain
      have hS_empty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hbS
        have hb_ne : (probeNonNbrs G I b).Nonempty := (Finset.mem_filter.mp (hSB hbS)).2
        have h1 := hchain {probeNonNbrs G I b}
          (fun T hT => by rw [Finset.mem_singleton.mp hT]; exact hb_ne)
          (fun T₁ hT₁ T₂ hT₂ => by
            rw [Finset.mem_singleton.mp hT₁, Finset.mem_singleton.mp hT₂]; exact Or.inl Subset.rfl)
        rw [Finset.sum_singleton] at h1
        have hb_in : b ∈ S.filter (fun x => probeNonNbrs G I x = probeNonNbrs G I b) :=
          Finset.mem_filter.mpr ⟨hbS, rfl⟩
        have hpos : 1 ≤ (S.filter (fun x => probeNonNbrs G I x = probeNonNbrs G I b)).card :=
          Finset.card_pos.mpr ⟨b, hb_in⟩
        omega
      simp [hS_empty]
    | succ m ih =>
      intro S hSB hchain
      let sigs : Finset (Finset (Fin k)) := S.image (probeNonNbrs G I)
      let maxSigs : Finset (Finset (Fin k)) :=
        sigs.filter (fun T => ∀ T' ∈ sigs, T ⊆ T' → T' = T)
      have hrep_ex : ∀ T : Finset (Fin k), T ∈ maxSigs →
          ∃ b ∈ S, probeNonNbrs G I b = T := by
        intro T hT
        exact Finset.mem_image.mp (Finset.mem_filter.mp hT).1
      let rep : Finset (Fin k) → V := fun T =>
        if hT : T ∈ maxSigs then Classical.choose (hrep_ex T hT) else u
      have hrep_spec : ∀ {T : Finset (Fin k)} (hT : T ∈ maxSigs),
          rep T ∈ S ∧ probeNonNbrs G I (rep T) = T := by
        intro T hT
        dsimp only [rep]
        simp only [hT, ↓reduceDIte]
        exact Classical.choose_spec (hrep_ex T hT)
      let C₁ : Finset V := maxSigs.image rep
      have hC₁_sub_S : C₁ ⊆ S := by
        intro x hx
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hx
        exact (hrep_spec hT).1
      have hC₁_cl : G.IsClique (C₁ : Set V) := by
        intro x hx y hy hxy
        rw [Finset.mem_coe] at hx hy
        obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hy
        have hneT : T₁ ≠ T₂ := fun h => hxy (congr_arg rep h)
        have hT₁_sig := (Finset.mem_filter.mp hT₁).1
        have hT₂_sig := (Finset.mem_filter.mp hT₂).1
        have hn12 : ¬ T₁ ⊆ T₂ := fun hsub => hneT ((Finset.mem_filter.mp hT₁).2 T₂ hT₂_sig hsub).symm
        have hn21 : ¬ T₂ ⊆ T₁ := fun hsub => hneT ((Finset.mem_filter.mp hT₂).2 T₁ hT₁_sig hsub)
        have hxB : rep T₁ ∈ B := (Finset.mem_filter.mp (hSB ((hrep_spec hT₁).1))).1
        have hyB : rep T₂ ∈ B := (Finset.mem_filter.mp (hSB ((hrep_spec hT₂).1))).1
        exact adj_of_incomparable_probeNonNbrs_of_inducedFree_cycleGraph_six
          hfree hnot_uv U I hI_A hI_ind hxB hyB
          (by rw [(hrep_spec hT₁).2, (hrep_spec hT₂).2]; exact hn12)
          (by rw [(hrep_spec hT₁).2, (hrep_spec hT₂).2]; exact hn21)
      have hC₁_le : C₁.card ≤ subCliqueNum G B_pos :=
        card_le_subCliqueNum_of_subset (hC₁_sub_S.trans hSB) hC₁_cl
      let S' : Finset V := S \ C₁
      have hS'_sub : S' ⊆ B_pos := Finset.sdiff_subset.trans hSB
      have hS'_chain : ∀ 𝓒 : Finset (Finset (Fin k)),
          (∀ T ∈ 𝓒, T.Nonempty) →
          (∀ T₁ ∈ 𝓒, ∀ T₂ ∈ 𝓒, T₁ ⊆ T₂ ∨ T₂ ⊆ T₁) →
          (∑ T ∈ 𝓒, (S'.filter (fun b => probeNonNbrs G I b = T)).card) ≤ m := by
        intro 𝓒 h𝓒_ne h𝓒_ord
        let 𝓒_act := 𝓒.filter (fun T => (S'.filter (fun b => probeNonNbrs G I b = T)).Nonempty)
        have hsum_eq : (∑ T ∈ 𝓒, (S'.filter (fun b => probeNonNbrs G I b = T)).card) =
            ∑ T ∈ 𝓒_act, (S'.filter (fun b => probeNonNbrs G I b = T)).card := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun T hT hnot => ?_)
          have hempty : ¬ (S'.filter (fun b => probeNonNbrs G I b = T)).Nonempty :=
            fun hne => hnot (Finset.mem_filter.mpr ⟨hT, hne⟩)
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          simp [hempty]
        rw [hsum_eq]
        by_cases hact_ne : 𝓒_act.Nonempty
        · obtain ⟨T_top, hT_top_act, hT_top_max⟩ :=
            𝓒_act.exists_max_image (fun T => T.card) hact_ne
          have hT_top_sub : ∀ T ∈ 𝓒_act, T ⊆ T_top := by
            intro T hT
            rcases h𝓒_ord T (Finset.mem_filter.mp hT).1 T_top (Finset.mem_filter.mp hT_top_act).1 with
              h1 | h2
            · exact h1
            · exact (Finset.eq_of_subset_of_card_le h2 (hT_top_max T hT)) ▸ Subset.rfl
          obtain ⟨b_top, hb_top⟩ := (Finset.mem_filter.mp hT_top_act).2
          have hb_top_S : b_top ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb_top).1).1
          have hT_top_sig : T_top ∈ sigs := by
            rw [← (Finset.mem_filter.mp hb_top).2]
            exact Finset.mem_image_of_mem _ hb_top_S
          let supSigs := sigs.filter (fun T' => T_top ⊆ T')
          have hsup_ne : supSigs.Nonempty :=
            ⟨T_top, Finset.mem_filter.mpr ⟨hT_top_sig, Subset.rfl⟩⟩
          obtain ⟨T_max, hT_max_sup, hT_max_card⟩ :=
            supSigs.exists_max_image (fun T' => T'.card) hsup_ne
          have hT_max_sig : T_max ∈ sigs := (Finset.mem_filter.mp hT_max_sup).1
          have hT_top_le_max : T_top ⊆ T_max := (Finset.mem_filter.mp hT_max_sup).2
          have hT_max_in : T_max ∈ maxSigs := by
            refine Finset.mem_filter.mpr ⟨hT_max_sig, fun T' hT' hsub => ?_⟩
            have hT'_sup : T' ∈ supSigs :=
              Finset.mem_filter.mpr ⟨hT', hT_top_le_max.trans hsub⟩
            exact (Finset.eq_of_subset_of_card_le hsub (hT_max_card T' hT'_sup)).symm
          have hT_max_ne : T_max.Nonempty :=
            (h𝓒_ne T_top (Finset.mem_filter.mp hT_top_act).1).mono hT_top_le_max
          let 𝓒' : Finset (Finset (Fin k)) := insert T_max 𝓒_act
          have h𝓒'_ne : ∀ T ∈ 𝓒', T.Nonempty := by
            intro T hT
            rcases Finset.mem_insert.mp hT with rfl | hT_act
            · exact hT_max_ne
            · exact h𝓒_ne T (Finset.mem_filter.mp hT_act).1
          have h𝓒'_ord : ∀ T₁ ∈ 𝓒', ∀ T₂ ∈ 𝓒', T₁ ⊆ T₂ ∨ T₂ ⊆ T₁ := by
            intro T₁ hT₁ T₂ hT₂
            rcases Finset.mem_insert.mp hT₁ with rfl | hT₁_act <;>
              rcases Finset.mem_insert.mp hT₂ with rfl | hT₂_act
            · exact Or.inl Subset.rfl
            · exact Or.inr ((hT_top_sub T₂ hT₂_act).trans hT_top_le_max)
            · exact Or.inl ((hT_top_sub T₁ hT₁_act).trans hT_top_le_max)
            · exact h𝓒_ord T₁ (Finset.mem_filter.mp hT₁_act).1
                T₂ (Finset.mem_filter.mp hT₂_act).1
          have hbound_𝓒' := hchain 𝓒' h𝓒'_ne h𝓒'_ord
          have hrep_in_S : rep T_max ∈ S.filter (fun b => probeNonNbrs G I b = T_max) :=
            Finset.mem_filter.mpr ⟨(hrep_spec hT_max_in).1, (hrep_spec hT_max_in).2⟩
          have hrep_not_S' : rep T_max ∉ S'.filter (fun b => probeNonNbrs G I b = T_max) := by
            intro hmem
            have hC₁_mem : rep T_max ∈ C₁ := Finset.mem_image_of_mem rep hT_max_in
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 hC₁_mem
          have hle_pt : ∀ T : Finset (Fin k),
              (S'.filter (fun b => probeNonNbrs G I b = T)).card ≤
                (S.filter (fun b => probeNonNbrs G I b = T)).card :=
            fun T => Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          have hlt_max :
              (S'.filter (fun b => probeNonNbrs G I b = T_max)).card + 1 ≤
                (S.filter (fun b => probeNonNbrs G I b = T_max)).card :=
            Nat.succ_le_of_lt (Finset.card_lt_card
              ⟨Finset.filter_subset_filter _ Finset.sdiff_subset,
               fun hsub => hrep_not_S' (hsub hrep_in_S)⟩)
          by_cases hmem_max : T_max ∈ 𝓒_act
          · have h1 : (∑ T ∈ 𝓒_act.erase T_max,
                (S'.filter (fun b => probeNonNbrs G I b = T)).card) ≤
                ∑ T ∈ 𝓒_act.erase T_max,
                  (S.filter (fun b => probeNonNbrs G I b = T)).card :=
              Finset.sum_le_sum (fun T _ => hle_pt T)
            have hsum1 := Finset.add_sum_erase 𝓒_act
              (fun T => (S'.filter (fun b => probeNonNbrs G I b = T)).card) hmem_max
            have hsum2 := Finset.add_sum_erase 𝓒_act
              (fun T => (S.filter (fun b => probeNonNbrs G I b = T)).card) hmem_max
            have hinsert_eq : 𝓒' = 𝓒_act := Finset.insert_eq_of_mem hmem_max
            rw [hinsert_eq] at hbound_𝓒'
            omega
          · rw [Finset.sum_insert hmem_max] at hbound_𝓒'
            have h1 : (∑ T ∈ 𝓒_act, (S'.filter (fun b => probeNonNbrs G I b = T)).card) ≤
                ∑ T ∈ 𝓒_act, (S.filter (fun b => probeNonNbrs G I b = T)).card :=
              Finset.sum_le_sum (fun T _ => hle_pt T)
            omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hact_ne, Finset.sum_empty]
          exact Nat.zero_le m
      have hih := ih S' hS'_sub hS'_chain
      have hS_split : S.card = S'.card + C₁.card := by
        have := Finset.card_sdiff_add_card_eq_card hC₁_sub_S
        dsimp only [S']
        omega
      calc
        S.card = S'.card + C₁.card := hS_split
        _ ≤ m * subCliqueNum G B_pos + subCliqueNum G B_pos := Nat.add_le_add hih hC₁_le
        _ = (m + 1) * subCliqueNum G B_pos := by ring
  refine hpeel Δ B_pos Subset.rfl ?_
  intro 𝓒 h𝓒_ne h𝓒_ord
  by_cases hne : 𝓒.Nonempty
  · obtain ⟨T₀, hT₀, hT₀_min⟩ := 𝓒.exists_min_image (fun T => T.card) hne
    obtain ⟨i₀, hi₀⟩ := h𝓒_ne T₀ hT₀
    have hT₀_sub : ∀ T ∈ 𝓒, T₀ ⊆ T := by
      intro T hT
      rcases h𝓒_ord T₀ hT₀ T hT with h1 | h2
      · exact h1
      · exact (Finset.eq_of_subset_of_card_le h2 (hT₀_min T hT)) ▸ Subset.rfl
    have hbi_sub : 𝓒.biUnion (fun T => B_pos.filter (fun b => probeNonNbrs G I b = T)) ⊆
        B.filter (fun b => ¬ G.Adj b (I i₀)) := by
      intro b hb
      obtain ⟨T, hT, hbT⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨hb_pos, hTb⟩ := Finset.mem_filter.mp hbT
      have hbB : b ∈ B := (Finset.mem_filter.mp hb_pos).1
      have hi₀_b : i₀ ∈ probeNonNbrs G I b := by
        rw [hTb]
        exact hT₀_sub T hT hi₀
      exact Finset.mem_filter.mpr ⟨hbB, (mem_probeNonNbrs_iff G I b i₀).mp hi₀_b⟩
    have hdisj : (𝓒 : Set (Finset (Fin k))).PairwiseDisjoint
        (fun T => B_pos.filter (fun b => probeNonNbrs G I b = T)) := by
      intro T₁ _ T₂ _ hne12
      rw [Function.onFun, Finset.disjoint_left]
      intro b hb1 hb2
      exact hne12 ((Finset.mem_filter.mp hb1).2.symm.trans (Finset.mem_filter.mp hb2).2)
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_card hbi_sub).trans (hΔ i₀)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Nat.zero_le Δ

/-- **Mirsky Clique vs. Deep Chain-Drop Dichotomy (Eliminating the `1 / k²` Second-Moment Loss)**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, let `u ≁ v`, and let `I : Fin k → V` be an
injective `k`-independent probe in `A = N(v) \ N[u]` with per-vertex non-degree `≤ Δ` in
`B = N(u) \ N[v]`. For **every** co-degree threshold `1 ≤ d₀ ≤ k`, let
`S₁ = ∑ i : Fin k, (B.filter (fun b => ¬ G.Adj b (I i))).card`. Then **either**:
1. **Mirsky Clique Amplification**: `S₁ ≤ 2 * (d₀ - 1) * Δ * subCliqueNum G U` (extracting an
   immediate clique of size `≥ S₁ / (2 * d₀ * Δ)` inside `B_+`), **or**
2. **Full-Density Deep Chain-Drop**: `S₁ ≤ 2 * k * B_{≥ d₀}.card` (zero `1 / k²` penalty!) and
   `subIndepNum G B_{≥ d₀} + d₀ ≤ subIndepNum G U`. -/
theorem mirsky_clique_or_deep_chainDrop_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} {u v : V} (hnot_uv : ¬ G.Adj u v)
    {k d₀ Δ : ℕ} (hd₀_ge1 : 1 ≤ d₀) (hd₀_le_k : d₀ ≤ k)
    (I : Fin k → V) (hI_inj : Function.Injective I)
    (hI_A : ∀ i : Fin k, I i ∈ U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a))
    (hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j))
    (hΔ : ∀ i : Fin k,
      ((U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)).filter
        (fun b => ¬ G.Adj b (I i))).card ≤ Δ) :
    let B := U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)
    let S₁ := ∑ i : Fin k, (B.filter (fun b => ¬ G.Adj b (I i))).card
    let B_ge := B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)
    S₁ ≤ 2 * (d₀ - 1) * Δ * subCliqueNum G U ∨
    (S₁ ≤ 2 * k * B_ge.card ∧ subIndepNum G B_ge + d₀ ≤ subIndepNum G U) := by
  intro B S₁ B_ge
  let B_pos := B.filter (fun b => (probeNonNbrs G I b).Nonempty)
  have hsplit := sum_nondeg_le_threshold_split G B hd₀_ge1 I
  dsimp only at hsplit
  have hmirsky :=
    card_positiveCodegree_le_maxNondeg_mul_subCliqueNum_of_inducedFree_cycleGraph_six
      hfree hnot_uv I hI_A hI_ind hΔ
  dsimp only at hmirsky
  have hdrop := subIndepNum_codegreeThreshold_add_le_of_inducedFree_cycleGraph_six
    hfree hnot_uv hd₀_le_k I hI_inj hI_A hI_ind
  dsimp only at hdrop
  have hcl_mono : subCliqueNum G B_pos ≤ subCliqueNum G U :=
    subCliqueNum_mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  by_cases hbranch : S₁ ≤ 2 * k * B_ge.card
  · exact Or.inr ⟨hbranch, hdrop⟩
  · left
    have hlow : S₁ ≤ 2 * ((d₀ - 1) * B_pos.card) := by
      dsimp only [S₁, B_pos, B_ge, B] at *
      nlinarith
    calc
      S₁ ≤ 2 * ((d₀ - 1) * B_pos.card) := hlow
      _ ≤ 2 * ((d₀ - 1) * (Δ * subCliqueNum G B_pos)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (d₀ - 1) hmirsky)
      _ ≤ 2 * ((d₀ - 1) * (Δ * subCliqueNum G U)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (d₀ - 1) (Nat.mul_le_mul_left Δ hcl_mono))
      _ = 2 * (d₀ - 1) * Δ * subCliqueNum G U := by ring

/-- **Greedy Complete-Blockade Coalescence (Bin-Packing Pairwise-Complete Fibers)**:
Let `F : Fin M → Finset V` be a complete blockade (`IsCompleteBlockade G F`) inside `W` such that
every fiber satisfies `(F m).card ≤ τ` (`1 ≤ τ`). Whenever `2 * r * τ ≤ ∑ m : Fin M, (F m).card`,
greedy prefix bin-packing coalesces `F` into `r` pairwise-complete blocks `X : Fin r → Finset V`
inside `(Finset.univ.biUnion F) ⊆ W` such that every block satisfies `τ ≤ (X s).card` and
`IsCompleteBlockade G X`. -/
theorem exists_coalesced_completeBlockade_of_maxCard_le
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {W : Finset V} {τ r : ℕ} (hτ : 1 ≤ τ) :
    ∀ {M : ℕ} {F : Fin M → Finset V},
      (∀ m : Fin M, F m ⊆ W) →
      IsCompleteBlockade G F →
      (∀ m : Fin M, (F m).card ≤ τ) →
      2 * r * τ ≤ (∑ m : Fin M, (F m).card) →
      ∃ X : Fin r → Finset V,
        (∀ s : Fin r, X s ⊆ Finset.univ.biUnion F ∧ X s ⊆ W ∧ τ ≤ (X s).card) ∧
        IsCompleteBlockade G X := by
  induction r with
  | zero =>
    intro M F _ _ _ _
    exact ⟨Fin.elim0, fun s => Fin.elim0 s, fun s => Fin.elim0 s⟩
  | succ r ih =>
    intro M F hFW hF_comp hF_le hsum
    let prefSum : ℕ → ℕ := fun p =>
      ∑ m ∈ (Finset.univ : Finset (Fin M)).filter (fun m => m.1 < p), (F m).card
    have hex_p : ∃ p : ℕ, p ≤ M ∧ τ ≤ prefSum p := by
      refine ⟨M, le_rfl, ?_⟩
      have heqM : prefSum M = ∑ m : Fin M, (F m).card := by
        dsimp only [prefSum]
        congr 1
        ext m
        simp
      rw [heqM]
      nlinarith
    classical
    let p : ℕ := Nat.find hex_p
    have hp_spec : p ≤ M ∧ τ ≤ prefSum p := Nat.find_spec hex_p
    have hp_pos : 1 ≤ p := by
      by_contra h0
      have hp0 : p = 0 := by omega
      have hps0 : prefSum 0 = 0 := by
        dsimp only [prefSum]
        convert Finset.sum_empty
        ext m
        simp
      have := hp_spec.2
      rw [hp0, hps0] at this
      omega
    have hprev_lt : prefSum (p - 1) < τ := by
      by_contra hge
      have hlt : p - 1 < p := by omega
      exact Nat.find_min hex_p hlt ⟨by omega, not_lt.mp hge⟩
    have hp_lt_M_succ : p - 1 < M := by omega
    let m_last : Fin M := ⟨p - 1, hp_lt_M_succ⟩
    have hpref_step : prefSum p = prefSum (p - 1) + (F m_last).card := by
      dsimp only [prefSum]
      have hfilt : (Finset.univ : Finset (Fin M)).filter (fun m => m.1 < p) =
          insert m_last ((Finset.univ : Finset (Fin M)).filter (fun m => m.1 < p - 1)) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, m_last]
        omega
      have hnot_in : m_last ∉ (Finset.univ : Finset (Fin M)).filter (fun m => m.1 < p - 1) := by
        simp [m_last]
      rw [hfilt, Finset.sum_insert hnot_in]
      omega
    have hpref_lt_2τ : prefSum p < 2 * τ := by
      have hlast := hF_le m_last
      omega
    let headIdx := (Finset.univ : Finset (Fin M)).filter (fun m => m.1 < p)
    let X_head : Finset V := headIdx.biUnion F
    have hdisj_head : (headIdx : Set (Fin M)).PairwiseDisjoint F :=
      fun m₁ _ m₂ _ hne => (hF_comp m₁ m₂ hne).1
    have hX_head_card : X_head.card = prefSum p := Finset.card_biUnion hdisj_head
    have hX_head_ge : τ ≤ X_head.card := by rw [hX_head_card]; exact hp_spec.2
    have hX_head_bi : X_head ⊆ Finset.univ.biUnion F :=
      Finset.biUnion_subset_biUnion_of_subset_left F (Finset.filter_subset _ _)
    have hX_head_W : X_head ⊆ W := Finset.biUnion_subset.mpr (fun m _ => hFW m)
    -- Suffix family `F_tail : Fin (M - p) → Finset V`
    let F_tail : Fin (M - p) → Finset V := fun j => F ⟨p + j.1, by omega⟩
    have htail_W : ∀ j : Fin (M - p), F_tail j ⊆ W := fun j => hFW _
    have htail_comp : IsCompleteBlockade G F_tail := by
      intro j₁ j₂ hne
      exact hF_comp _ _ (fun h => hne (Fin.ext (by
        have := congr_arg Fin.val h
        dsimp only at this
        omega)))
    have htail_le : ∀ j : Fin (M - p), (F_tail j).card ≤ τ := fun j => hF_le _
    have htail_sum_eq : prefSum p + (∑ j : Fin (M - p), (F_tail j).card) =
        ∑ m : Fin M, (F m).card := by
      have hpart := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin M)) (fun m => m.1 < p) (fun m => (F m).card)
      have hsuff : (∑ m ∈ (Finset.univ : Finset (Fin M)).filter (fun m => ¬ m.1 < p),
          (F m).card) = ∑ j : Fin (M - p), (F_tail j).card := by
        symm
        refine Finset.sum_bij (fun (j : Fin (M - p)) _ => (⟨p + j.1, by omega⟩ : Fin M))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
          (fun j₁ _ j₂ _ h => Fin.ext (by
            have := congr_arg Fin.val h
            dsimp only at this
            omega))
          (fun m hm => ⟨⟨m.1 - p, by
            have := (Finset.mem_filter.mp hm).2
            omega⟩, Finset.mem_univ _, Fin.ext (by
            have := (Finset.mem_filter.mp hm).2
            dsimp only
            omega)⟩)
          (fun _ _ => rfl)
      dsimp only [prefSum]
      omega
    have htail_2rτ : 2 * r * τ ≤ ∑ j : Fin (M - p), (F_tail j).card := by nlinarith
    obtain ⟨X_tail, hX_tail_props, hX_tail_comp⟩ :=
      ih htail_W htail_comp htail_le htail_2rτ
    have htail_bi_sub : ∀ s : Fin r,
        X_tail s ⊆ ((Finset.univ : Finset (Fin M)).filter (fun m => p ≤ m.1)).biUnion F := by
      intro s x hx
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp ((hX_tail_props s).1 hx)
      exact Finset.mem_biUnion.mpr
        ⟨⟨p + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, hxj⟩
    have hhead_tail_comp : ∀ s : Fin r, IsCompletePair G X_head (X_tail s) := by
      intro s
      refine ⟨Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_), fun x hx1 y hy2 => ?_⟩
      · obtain ⟨m₁, hm₁, hxm₁⟩ := Finset.mem_biUnion.mp hx1
        obtain ⟨m₂, hm₂, hxm₂⟩ := Finset.mem_biUnion.mp (htail_bi_sub s hx2)
        have hne12 : m₁ ≠ m₂ := by
          intro h; subst h
          have h1 := (Finset.mem_filter.mp hm₁).2
          have h2 := (Finset.mem_filter.mp hm₂).2
          omega
        exact Finset.disjoint_left.mp (hF_comp m₁ m₂ hne12).1 hxm₁ hxm₂
      · obtain ⟨m₁, hm₁, hxm₁⟩ := Finset.mem_biUnion.mp hx1
        obtain ⟨m₂, hm₂, hym₂⟩ := Finset.mem_biUnion.mp (htail_bi_sub s hy2)
        have hne12 : m₁ ≠ m₂ := by
          intro h; subst h
          have h1 := (Finset.mem_filter.mp hm₁).2
          have h2 := (Finset.mem_filter.mp hm₂).2
          omega
        exact (hF_comp m₁ m₂ hne12).2 x hxm₁ y hym₂
    let X : Fin (r + 1) → Finset V := Fin.cases X_head X_tail
    refine ⟨X, fun s => ?_, fun s₁ s₂ hne => ?_⟩
    · refine Fin.cases ?_ ?_ s
      · exact ⟨hX_head_bi, hX_head_W, hX_head_ge⟩
      · intro j
        have hsub_all : X_tail j ⊆ Finset.univ.biUnion F :=
          (htail_bi_sub j).trans (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.filter_subset _ _))
        exact ⟨hsub_all, (hX_tail_props j).2.1, (hX_tail_props j).2.2⟩
    · revert hne
      refine Fin.cases ?_ (fun j₁ => ?_) s₁
      · refine Fin.cases (fun h => (h rfl).elim) (fun j₂ _ => hhead_tail_comp j₂) s₂
      · refine Fin.cases (fun _ => ?_) (fun j₂ hne12 => ?_) s₂
        · have hc := hhead_tail_comp j₁
          exact ⟨hc.1.symm, fun x hx y hy => (hc.2 y hy x hx).symm⟩
        · exact hX_tail_comp j₁ j₂ (fun h => hne12 (congr_arg Fin.succ h))
/-- **Uniform-Layer Coalesced `r`-Block Complete Blockade vs. Deep Chain-Drop Dichotomy**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, let `u ≁ v`, and let `I : Fin k → V` be an
injective `k`-independent probe in `A = N(v) \ N[u]` with `1 ≤ Δ` and per-vertex non-degree `≤ Δ`
in `B = N(u) \ N[v]`. For any co-degree cutoff `2 ≤ d₀ ≤ k` and target block count `r`, let
`S₁ = ∑ i : Fin k, (B.filter (fun b => ¬ G.Adj b (I i))).card`.
Whenever `4 * (d₀ - 1) ^ 2 * r * Δ ≤ S₁`, **either**:
1. **Coalesced `r`-Block Complete Blockade on Some Uniform Sperner Layer `1 ≤ d < d₀`**:
   there exist `d` (`1 ≤ d ∧ d < d₀`) and `X : Fin r → Finset V` inside `B` such that
   `IsCompleteBlockade G X` and every block satisfies `Δ ≤ (X s).card` **and**
   `subIndepNum G (X s) + d ≤ subIndepNum G U`, **or**
2. **Full-Density Deep Chain-Drop (`d ≥ d₀`)**:
   `S₁ ≤ 2 * k * B_{≥ d₀}.card` **and** `subIndepNum G B_{≥ d₀} + d₀ ≤ subIndepNum G U`. -/
theorem uniformLayer_completeBlockade_or_deep_chainDrop_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} {u v : V} (hnot_uv : ¬ G.Adj u v)
    {k d₀ Δ r : ℕ} (hd₀_ge2 : 2 ≤ d₀) (hd₀_le_k : d₀ ≤ k) (hΔ_pos : 1 ≤ Δ)
    (I : Fin k → V) (hI_inj : Function.Injective I)
    (hI_A : ∀ i : Fin k, I i ∈ U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a))
    (hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j))
    (hΔ : ∀ i : Fin k,
      ((U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)).filter
        (fun b => ¬ G.Adj b (I i))).card ≤ Δ)
    (hS₁_large :
      let B := U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)
      4 * (d₀ - 1) ^ 2 * r * Δ ≤ ∑ i : Fin k, (B.filter (fun b => ¬ G.Adj b (I i))).card) :
    let B := U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)
    let S₁ := ∑ i : Fin k, (B.filter (fun b => ¬ G.Adj b (I i))).card
    let B_ge := B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)
    (∃ (d : ℕ) (X : Fin r → Finset V),
      1 ≤ d ∧ d < d₀ ∧
      (∀ s : Fin r, X s ⊆ B ∧ Δ ≤ (X s).card ∧ subIndepNum G (X s) + d ≤ subIndepNum G U) ∧
      IsCompleteBlockade G X) ∨
    (S₁ ≤ 2 * k * B_ge.card ∧ subIndepNum G B_ge + d₀ ≤ subIndepNum G U) := by
  intro B S₁ B_ge
  by_cases hhigh : S₁ ≤ 2 * k * B_ge.card
  · exact Or.inr ⟨hhigh,
      subIndepNum_codegreeThreshold_add_le_of_inducedFree_cycleGraph_six
        hfree hnot_uv hd₀_le_k I hI_inj hI_A hI_ind⟩
  · left
    let L : ℕ → Finset V := fun d => B.filter (fun b => (probeNonNbrs G I b).card = d)
    -- Pointwise layer decomposition of `S₁`
    have hlayer_split : S₁ ≤ (∑ d ∈ Finset.Ico 1 d₀, d * (L d).card) + k * B_ge.card := by
      have hS₁_eq : S₁ = ∑ b ∈ B, (probeNonNbrs G I b).card :=
        sum_nondeg_eq_sum_card_probeNonNbrs G B I
      rw [hS₁_eq]
      have hpt : ∀ b ∈ B, (probeNonNbrs G I b).card ≤
          (∑ d ∈ Finset.Ico 1 d₀, if (probeNonNbrs G I b).card = d then d else 0) +
          (if d₀ ≤ (probeNonNbrs G I b).card then k else 0) := by
        intro b _
        set c := (probeNonNbrs G I b).card
        have hc_le_k : c ≤ k := by
          calc
            c ≤ (Finset.univ : Finset (Fin k)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            _ = k := by simp
        by_cases hc0 : c = 0
        · simp [hc0]
        · by_cases hge : d₀ ≤ c
          · simp only [hge, ↓reduceIte]
            omega
          · have hmem : c ∈ Finset.Ico 1 d₀ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            rw [Finset.sum_ite_eq (Finset.Ico 1 d₀) c (fun d => d)]
            simp [hmem, hge]
      calc
        (∑ b ∈ B, (probeNonNbrs G I b).card)
            ≤ ∑ b ∈ B, ((∑ d ∈ Finset.Ico 1 d₀,
                if (probeNonNbrs G I b).card = d then d else 0) +
                (if d₀ ≤ (probeNonNbrs G I b).card then k else 0)) :=
          Finset.sum_le_sum hpt
        _ = (∑ b ∈ B, ∑ d ∈ Finset.Ico 1 d₀,
              if (probeNonNbrs G I b).card = d then d else 0) +
            (∑ b ∈ B, if d₀ ≤ (probeNonNbrs G I b).card then k else 0) :=
          Finset.sum_add_distrib
        _ = (∑ d ∈ Finset.Ico 1 d₀, d * (L d).card) + k * B_ge.card := by
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun d _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
          · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    have hlow_sum : S₁ ≤ 2 * ∑ d ∈ Finset.Ico 1 d₀, d * (L d).card := by
      dsimp only [S₁, B_ge, B] at *
      nlinarith
    have hIco_ne : (Finset.Ico 1 d₀).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hd₀_ge2⟩⟩
    obtain ⟨d, hd_mem, hd_max⟩ :=
      (Finset.Ico 1 d₀).exists_max_image (fun d => d * (L d).card) hIco_ne
    have hd_ge1 : 1 ≤ d := (Finset.mem_Ico.mp hd_mem).1
    have hd_lt_d₀ : d < d₀ := (Finset.mem_Ico.mp hd_mem).2
    have hsum_le_max : (∑ x ∈ Finset.Ico 1 d₀, x * (L x).card) ≤
        (d₀ - 1) * (d * (L d).card) := by
      calc
        (∑ x ∈ Finset.Ico 1 d₀, x * (L x).card)
            ≤ ∑ _x ∈ Finset.Ico 1 d₀, d * (L d).card := Finset.sum_le_sum (fun x hx => hd_max x hx)
        _ = (Finset.Ico 1 d₀).card * (d * (L d).card) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (d₀ - 1) * (d * (L d).card) := by rw [Nat.card_Ico]
    have hd_le_d₀1 : d ≤ d₀ - 1 := by omega
    have hLd_ge : 2 * r * Δ ≤ (L d).card := by
      dsimp only at hS₁_large
      have h1 : 4 * (d₀ - 1) ^ 2 * r * Δ ≤ 2 * ((d₀ - 1) * (d * (L d).card)) :=
        hS₁_large.trans (hlow_sum.trans (Nat.mul_le_mul_left 2 hsum_le_max))
      have h2 : d * (L d).card ≤ (d₀ - 1) * (L d).card := Nat.mul_le_mul_right _ hd_le_d₀1
      have h3 : 4 * (d₀ - 1) ^ 2 * r * Δ ≤ 2 * (d₀ - 1) ^ 2 * (L d).card := by
        calc
          4 * (d₀ - 1) ^ 2 * r * Δ ≤ 2 * ((d₀ - 1) * ((d₀ - 1) * (L d).card)) :=
            h1.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (d₀ - 1) h2))
          _ = 2 * (d₀ - 1) ^ 2 * (L d).card := by ring
      have hpos_sq : 0 < 2 * (d₀ - 1) ^ 2 := by
        have : 1 ≤ d₀ - 1 := by omega
        positivity
      exact le_of_mul_le_mul_left
        (by calc 2 * (d₀ - 1) ^ 2 * (2 * r * Δ) = 4 * (d₀ - 1) ^ 2 * r * Δ := by ring
              _ ≤ 2 * (d₀ - 1) ^ 2 * (L d).card := h3)
        hpos_sq
    -- Partition `L d` into the `k.choose d` uniform co-degree-`d` Sperner fibers!
    let pcard := Finset.powersetCard d (Finset.univ : Finset (Fin k))
    have hpcard_card : Fintype.card {S : Finset (Fin k) // S ∈ pcard} = k.choose d := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    let e : Fin (k.choose d) ≃ {S : Finset (Fin k) // S ∈ pcard} :=
      (finCongr hpcard_card.symm).trans (Fintype.equivFin {S : Finset (Fin k) // S ∈ pcard}).symm
    let F : Fin (k.choose d) → Finset V := fun idx => exactCodegreeFiber G B I (e idx).1
    have hF_comp : IsCompleteBlockade G F :=
      isCompleteBlockade_uniformCodegreeLayer_of_inducedFree_cycleGraph_six
        hfree hnot_uv U I hI_A hI_ind d e
    have hF_sub_Ld : ∀ idx : Fin (k.choose d), F idx ⊆ L d := by
      intro idx b hb
      obtain ⟨hbB, hTb⟩ := Finset.mem_filter.mp hb
      have hcard_d : (e idx).1.card = d := (Finset.mem_powersetCard.mp (e idx).2).2
      exact Finset.mem_filter.mpr ⟨hbB, by rw [hTb, hcard_d]⟩
    have hbi_eq_Ld : Finset.univ.biUnion F = L d := by
      ext b
      constructor
      · intro hb
        obtain ⟨idx, _, hb_idx⟩ := Finset.mem_biUnion.mp hb
        exact hF_sub_Ld idx hb_idx
      · intro hbLd
        obtain ⟨hbB, hcard_b⟩ := Finset.mem_filter.mp hbLd
        have hmem_p : probeNonNbrs G I b ∈ pcard :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_b⟩
        let idx := e.symm ⟨probeNonNbrs G I b, hmem_p⟩
        refine Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, ?_⟩
        dsimp only [F, exactCodegreeFiber, idx]
        rw [Equiv.apply_symm_apply]
        exact Finset.mem_filter.mpr ⟨hbB, rfl⟩
    have hF_sum : (∑ idx : Fin (k.choose d), (F idx).card) = (L d).card := by
      rw [← hbi_eq_Ld]
      symm
      exact Finset.card_biUnion (fun idx₁ _ idx₂ _ hne => (hF_comp idx₁ idx₂ hne).1)
    have hF_le_Δ : ∀ idx : Fin (k.choose d), (F idx).card ≤ Δ := by
      intro idx
      have hcard_d : (e idx).1.card = d := (Finset.mem_powersetCard.mp (e idx).2).2
      obtain ⟨i₀, hi₀⟩ : (e idx).1.Nonempty := Finset.card_pos.mp (by omega)
      have hsub_i₀ : F idx ⊆ B.filter (fun b => ¬ G.Adj b (I i₀)) := by
        intro b hb
        obtain ⟨hbB, hTb⟩ := Finset.mem_filter.mp hb
        have hi₀_b : i₀ ∈ probeNonNbrs G I b := by rw [hTb]; exact hi₀
        exact Finset.mem_filter.mpr ⟨hbB, (mem_probeNonNbrs_iff G I b i₀).mp hi₀_b⟩
      exact (Finset.card_le_card hsub_i₀).trans (hΔ i₀)
    obtain ⟨X, hX_props, hX_comp⟩ :=
      exists_coalesced_completeBlockade_of_maxCard_le hΔ_pos hF_sub_Ld hF_comp hF_le_Δ
        (by rw [hF_sum]; exact hLd_ge)
    have hLd_sub_Bge_d : L d ⊆ B.filter (fun b => d ≤ (probeNonNbrs G I b).card) := by
      intro b hb
      obtain ⟨hbB, hcd⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hbB, by omega⟩
    have hd_le_k : d ≤ k := hd_lt_d₀.le.trans hd₀_le_k
    have hLd_drop :
        subIndepNum G (B.filter (fun b => d ≤ (probeNonNbrs G I b).card)) + d ≤
          subIndepNum G U :=
      subIndepNum_codegreeThreshold_add_le_of_inducedFree_cycleGraph_six
        hfree hnot_uv hd_le_k I hI_inj hI_A hI_ind
    refine ⟨d, X, hd_ge1, hd_lt_d₀, fun s => ?_, hX_comp⟩
    have hXs_Ld : X s ⊆ L d := (hX_props s).2.1
    have hXs_B : X s ⊆ B := hXs_Ld.trans (Finset.filter_subset _ _)
    have hXs_drop : subIndepNum G (X s) + d ≤ subIndepNum G U :=
      (Nat.add_le_add_right (subIndepNum_mono (hXs_Ld.trans hLd_sub_Bge_d)) d).trans hLd_drop
    exact ⟨hXs_B, (hX_props s).2.2, hXs_drop⟩

/-! ## Part 3: Scale-Free Multi-Block Potential Engine & `t`-Stage Small-`α` Envelope -/

/-- **Scale-Free Multi-Block (`∑ |D' s|^c ≥ |W|^c`) & Variable-Density Independence-Drop Potential Bound**:
Let `M₁ ≥ 3`, `0 < c ≤ 1 / 3`, and `0 < E`. Suppose every subset `W ⊆ U₀` with `M₁ ≤ W.card` and
`3 ≤ subIndepNum G W` satisfies **at least one** of:
1. **Direct Polynomial Clique**: `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)`,
2. **Arbitrary-Scale `r`-Block Complete Blockade (handling `p → 0` when `r · σ^c ≥ 1`)**:
   there exist `r ≥ 2` and `D' : Fin r → Finset V` with `IsCompleteBlockade G D'`,
   `∀ s, D' s ⊆ W ∧ (D' s).Nonempty`, and `(W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c`,
3. **Variable-Density Independence Drop**:
   there exists a nonempty proper subset `Z ⊂ W` (`Z ⊆ W`, `Z.Nonempty`, `Z.card < W.card`) with
   `(W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E`.
Then **every** nonempty `W ⊆ U₀` satisfies
`(W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ)`. -/
theorem subCliqueNum_rpow_of_scaleFree_completeBlockade_or_indepDrop
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M₁ : ℕ} (hM₁ : 3 ≤ M₁)
    {c E : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3) (hE_pos : 0 < E)
    {U₀ : Finset V}
    (hdich : ∀ W ⊆ U₀, M₁ ≤ W.card → 3 ≤ subIndepNum G W →
      (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) ∨
      (∃ (r : ℕ) (D' : Fin r → Finset V),
        2 ≤ r ∧
        (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
        IsCompleteBlockade G D' ∧
        (W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c) ∨
      (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
        (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
          (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)) :
    ∀ {W : Finset V}, W ⊆ U₀ → W.Nonempty →
      (W.card : ℝ) ^ c ≤
        (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
  have hM₁_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁)
  have hM₁c_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) ^ c := Real.one_le_rpow hM₁_ge1 hc_pos.le
  have hmain : ∀ (n : ℕ) (W : Finset V), W.card = n → W ⊆ U₀ → W.Nonempty →
      (W.card : ℝ) ^ c ≤
        (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W hWn hWU₀ hW_ne
      have h1_le_ind : (1 : ℝ) ≤ (subIndepNum G W : ℝ) := by
        exact_mod_cast one_le_subIndepNum hW_ne
      have h1_le_indE : (1 : ℝ) ≤ (subIndepNum G W : ℝ) ^ E :=
        Real.one_le_rpow h1_le_ind hE_pos.le
      have h1_le_pot : (1 : ℝ) ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E :=
        one_le_mul_of_one_le_of_one_le hM₁c_ge1 h1_le_indE
      by_cases hlarge : M₁ ≤ W.card
      · by_cases hα3 : 3 ≤ subIndepNum G W
        · rcases hdich W hWU₀ hlarge hα3 with
            hcl_base | ⟨r, D', hr2, hD'_props, hD'_comp, hD'_sum⟩ |
            ⟨Z, hZW, hZ_ne, hZ_lt, hZ_pot⟩
          · calc
              (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) := hcl_base
              _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
                nlinarith [Nat.cast_nonneg (α := ℝ) (subCliqueNum G W)]
          · -- `r`-block complete blockade (`r ≥ 2`, so every `(D' s).card < W.card`)
            have hDs_lt : ∀ s : Fin r, (D' s).card < n := by
              intro s
              let s' : Fin r := if s.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
              have hne_ss' : s ≠ s' := by
                intro h
                have hv := congr_arg Fin.val h
                dsimp only [s'] at hv
                by_cases hs0 : s.1 = 0 <;> simp [hs0] at hv
              have hdisj := (hD'_comp s s' hne_ss').1
              have hsum_le : (D' s).card + (D' s').card ≤ W.card := by
                rw [← Finset.card_union_of_disjoint hdisj]
                exact Finset.card_le_card (Finset.union_subset (hD'_props s).1 (hD'_props s').1)
              have hs'_pos : 1 ≤ (D' s').card := (hD'_props s').2.card_pos
              omega
            have hih_s : ∀ s : Fin r, ((D' s).card : ℝ) ^ c ≤
                ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * (subCliqueNum G (D' s) : ℝ) := by
              intro s
              have h1 := ih (D' s).card (hDs_lt s) (D' s) rfl
                ((hD'_props s).1.trans hWU₀) (hD'_props s).2
              have hind_mono : (subIndepNum G (D' s) : ℝ) ^ E ≤ (subIndepNum G W : ℝ) ^ E :=
                Real.rpow_le_rpow (Nat.cast_nonneg _)
                  (by exact_mod_cast subIndepNum_mono (hD'_props s).1) hE_pos.le
              exact h1.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hind_mono (by positivity)) (Nat.cast_nonneg _))
            have hcl_sup : (∑ s : Fin r, (subCliqueNum G (D' s) : ℝ)) ≤ (subCliqueNum G W : ℝ) := by
              exact_mod_cast sum_subCliqueNum_le_of_isCompleteBlockade
                (fun s => (hD'_props s).1) hD'_comp
            calc
              (W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c := hD'_sum
              _ ≤ ∑ s : Fin r,
                    (((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * (subCliqueNum G (D' s) : ℝ)) :=
                Finset.sum_le_sum (fun s _ => hih_s s)
              _ = ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) *
                    (∑ s : Fin r, (subCliqueNum G (D' s) : ℝ)) := by
                rw [← Finset.mul_sum]
              _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) :=
                mul_le_mul_of_nonneg_left hcl_sup (by positivity)
          · -- Variable-scale independence-drop step
            have ihZ := ih Z.card (by omega) Z rfl (hZW.trans hWU₀) hZ_ne
            have hclZ : (subCliqueNum G Z : ℝ) ≤ (subCliqueNum G W : ℝ) := by
              exact_mod_cast subCliqueNum_mono hZW
            have hZ_ind_pos : (0 : ℝ) < (subIndepNum G Z : ℝ) ^ E := by
              have h1 : (1 : ℝ) ≤ (subIndepNum G Z : ℝ) := by
                exact_mod_cast one_le_subIndepNum hZ_ne
              positivity
            have hmul1 : (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
                ((M₁ : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E * (subCliqueNum G W : ℝ)) *
                  (subIndepNum G W : ℝ) ^ E := by
              refine hZ_pot.trans ?_
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact ihZ.trans (mul_le_mul_of_nonneg_left hclZ (by positivity))
            have hmul2 : (subIndepNum G Z : ℝ) ^ E * (W.card : ℝ) ^ c ≤
                (subIndepNum G Z : ℝ) ^ E *
                  ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ)) := by
              linarith
            exact le_of_mul_le_mul_left hmul2 hZ_ind_pos
        · -- `subIndepNum G W ≤ 2`
          have hα2 : subIndepNum G W ≤ 2 := by omega
          have hquad := two_mul_card_le_subCliqueNum_of_subIndepNum_le_two G hα2
          have hcl_ge1 : 1 ≤ subCliqueNum G W := one_le_subCliqueNum hW_ne
          have hcub : W.card ≤ (subCliqueNum G W) ^ 3 := by
            by_cases hcl2 : 2 ≤ subCliqueNum G W
            · have hq2 : subCliqueNum G W + 3 ≤ 2 * (subCliqueNum G W) ^ 2 := by nlinarith
              have hq3 : 2 * W.card ≤ 2 * (subCliqueNum G W) ^ 3 := by
                calc
                  2 * W.card ≤ subCliqueNum G W * (subCliqueNum G W + 3) := hquad
                  _ ≤ subCliqueNum G W * (2 * (subCliqueNum G W) ^ 2) :=
                    Nat.mul_le_mul_left _ hq2
                  _ = 2 * (subCliqueNum G W) ^ 3 := by ring
              omega
            · have hcl1 : subCliqueNum G W = 1 := by omega
              rw [hcl1] at hquad
              omega
          have hcub_r : (W.card : ℝ) ≤ (subCliqueNum G W : ℝ) ^ (3 : ℕ) := by exact_mod_cast hcub
          have hw_rpow : (W.card : ℝ) ^ (1 / 3 : ℝ) ≤ (subCliqueNum G W : ℝ) := by
            have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hcub_r (by norm_num : (0 : ℝ) ≤ 1 / 3)
            have hrhs : ((subCliqueNum G W : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) =
                (subCliqueNum G W : ℝ) := by
              rw [← Real.rpow_natCast (subCliqueNum G W : ℝ) 3,
                ← Real.rpow_mul (Nat.cast_nonneg _)]
              norm_num
            rwa [hrhs] at h1
          have hW_ge1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW_ne.card_pos
          calc
            (W.card : ℝ) ^ c ≤ (W.card : ℝ) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hW_ge1 hc_le
            _ ≤ (subCliqueNum G W : ℝ) := hw_rpow
            _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) (subCliqueNum G W)]
      · -- Small leaf `W.card < M₁`
        have hW_le_M₁ : (W.card : ℝ) ≤ (M₁ : ℝ) := by
          have : W.card ≤ M₁ := (not_le.mp hlarge).le
          exact_mod_cast this
        have h1_le_cl : (1 : ℝ) ≤ (subCliqueNum G W : ℝ) := by
          exact_mod_cast one_le_subCliqueNum hW_ne
        have h1_le_prod : (1 : ℝ) ≤ (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) :=
          one_le_mul_of_one_le_of_one_le h1_le_indE h1_le_cl
        calc
          (W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hW_le_M₁ hc_pos.le
          _ ≤ (M₁ : ℝ) ^ c * ((subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ)) := by
            nlinarith [Real.rpow_nonneg (Nat.cast_nonneg M₁) c]
          _ = (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by ring
  exact fun {W} hWU₀ hW_ne => hmain W.card W rfl hWU₀ hW_ne
/-- **Unconditional Closure of `HasErdosHajnalProperty (cycleGraph 6)` from Scale-Free Multi-Block Blockades or Variable-Density Independence Drops**:
If there exist constants `K ≥ 2`, `M₁ ≥ 3`, `0 < c ≤ 1 / 3`, and `0 < E` such that on the
`(1 / K)`-pure-pair-free `P_4 ∧ 2K_2 ∧ C_4` core `H` (`(H.indepNum : ℝ) ≤ (m : ℝ) ^ δ` at
`δ = min (1 / 4) (c / (2 * E))`), every subset `W` with `M₁ ≤ W.card` and `3 ≤ subIndepNum H W`
admits a polynomial clique `W.card ^ c ≤ subCliqueNum H W`, a scale-free `r`-block complete
blockade (`2 ≤ r`, `IsCompleteBlockade H D'`, `W.card ^ c ≤ ∑ s, (D' s).card ^ c`), or a
variable-density independence drop (`W.card ^ c * α(Z) ^ E ≤ Z.card ^ c * α(W) ^ E`), then
**`HasErdosHajnalProperty (cycleGraph 6)` holds unconditionally for all finite graphs**. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_scaleFree_completeBlockade_or_indepDrop
    {K M₁ : ℕ} (hK : 2 ≤ K) (hM₁ : 3 ≤ M₁)
    {c E : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3) (hE_pos : 0 < E)
    (hdich :
      let δ : ℝ := min (1 / 4) (c / (2 * E))
      ∀ (m : ℕ), 1 ≤ m → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
        InducedFree (cycleGraph 6) H →
        (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ →
        (¬ ∃ A B : Finset (Fin m),
          m ≤ K * A.card ∧ m ≤ K * B.card ∧ IsPurePair H A B) →
        HasInducedP4 H (Finset.univ : Finset (Fin m)) →
        HasInducedTwoK2 H (Finset.univ : Finset (Fin m)) →
        ¬ InducedFree (cycleGraph 4) H →
        ∀ W : Finset (Fin m), M₁ ≤ W.card → 3 ≤ subIndepNum H W →
          (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
          (∃ (r : ℕ) (D' : Fin r → Finset (Fin m)),
            2 ≤ r ∧
            (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
            IsCompleteBlockade H D' ∧
            (W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c) ∨
          (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
            (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
              (Z.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E)) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  let δ : ℝ := min (1 / 4) (c / (2 * E))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hc_pos (by positivity))
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let d_nat : ℕ := Nat.ceil (4 / c) + 1
  have hd_pos : (0 : ℝ) < (d_nat : ℝ) := by dsimp only [d_nat]; positivity
  have h4c_le : 4 / c ≤ (d_nat : ℝ) := by
    have h1 : 4 / c ≤ (Nat.ceil (4 / c) : ℝ) := Nat.le_ceil (4 / c)
    dsimp only [d_nat]; push_cast; linarith
  let M₀ : ℕ := M₁ ^ d_nat + 2
  refine hasErdosHajnalProperty_cycleGraph_six_of_arbitraryScale_purePairFree_core
    hK hδ_pos hδ_lt (by positivity : 0 < c / 4) (M₀ := M₀) ?_
  intro m H _ hM₀_le hfreeH hindH hnopureH hp4H h2k2H hc4H
  have hm_ge1 : 1 ≤ m := by dsimp only [M₀] at hM₀_le; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  have hm_r_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
  have hpot := subCliqueNum_rpow_of_scaleFree_completeBlockade_or_indepDrop
    H hM₁ hc_pos hc_le hE_pos (U₀ := (Finset.univ : Finset (Fin m)))
    (fun W _ hW_M₁ hW_α3 => hdich m hm_ge1 H hfreeH hindH hnopureH hp4H h2k2H hc4H W hW_M₁ hW_α3)
    (W := Finset.univ) (Finset.Subset.refl _)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  rw [Finset.card_univ, Fintype.card_fin] at hpot
  have hM₁c_le : (M₁ : ℝ) ^ c ≤ (m : ℝ) ^ (c / 4) := by
    have hM₁_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁)
    have h1 : (M₁ : ℝ) ^ c ≤ (M₁ : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM₁_ge1
        (hc_le.trans (by norm_num : (1 : ℝ) / 3 ≤ 1))
    have hM₁d_le_m : ((M₁ : ℝ) ^ d_nat) ≤ (m : ℝ) := by
      have hnat : M₁ ^ d_nat ≤ m := by dsimp only [M₀] at hM₀_le; omega
      exact_mod_cast hnat
    have h2 : (M₁ : ℝ) ≤ (m : ℝ) ^ (1 / (d_nat : ℝ)) := by
      have hrp := Real.rpow_le_rpow (by positivity) hM₁d_le_m (by positivity : 0 ≤ 1 / (d_nat : ℝ))
      have lhs_eq : ((M₁ : ℝ) ^ d_nat) ^ (1 / (d_nat : ℝ)) = (M₁ : ℝ) := by
        rw [← Real.rpow_natCast (M₁ : ℝ) d_nat, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      rwa [lhs_eq] at hrp
    have hexp_d : 1 / (d_nat : ℝ) ≤ c / 4 := by
      rw [div_le_div_iff₀ hd_pos (by norm_num)]
      have := (div_le_iff₀ hc_pos).mp h4c_le
      linarith
    exact (h1.trans h2).trans (Real.rpow_le_rpow_of_exponent_le hm_r_ge1 hexp_d)
  have hindE_le : (subIndepNum H Finset.univ : ℝ) ^ E ≤ (m : ℝ) ^ (c / 2) := by
    have h1 : (subIndepNum H Finset.univ : ℝ) ≤ (m : ℝ) ^ δ :=
      (by exact_mod_cast subIndepNum_le_indepNum H Finset.univ :
        (subIndepNum H Finset.univ : ℝ) ≤ (H.indepNum : ℝ)).trans hindH
    have h2 : (subIndepNum H Finset.univ : ℝ) ^ E ≤ ((m : ℝ) ^ δ) ^ E :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hE_pos.le
    have h3 : ((m : ℝ) ^ δ) ^ E = (m : ℝ) ^ (δ * E) := (Real.rpow_mul hm_pos.le δ E).symm
    have hδE_le : δ * E ≤ c / 2 := by
      have hmin : δ ≤ c / (2 * E) := min_le_right _ _
      have := mul_le_mul_of_nonneg_right hmin hE_pos.le
      field_simp [hE_pos.ne'] at this ⊢
      linarith
    exact (h3 ▸ h2).trans (Real.rpow_le_rpow_of_exponent_le hm_r_ge1 hδE_le)
  have hcl_le : (subCliqueNum H Finset.univ : ℝ) ≤ (H.cliqueNum : ℝ) := by
    exact_mod_cast subCliqueNum_le_cliqueNum H Finset.univ
  have hcomb : (m : ℝ) ^ c ≤
      ((m : ℝ) ^ (c / 4) * (m : ℝ) ^ (c / 2)) * (H.cliqueNum : ℝ) :=
    hpot.trans (mul_le_mul (mul_le_mul hM₁c_le hindE_le (by positivity) (by positivity))
      hcl_le (Nat.cast_nonneg _) (by positivity))
  have hsplit_c : (m : ℝ) ^ c = ((m : ℝ) ^ (c / 4) * (m : ℝ) ^ (c / 2)) * (m : ℝ) ^ (c / 4) := by
    rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 1; ring
  have hcl_ge : (m : ℝ) ^ (c / 4) ≤ (H.cliqueNum : ℝ) :=
    le_of_mul_le_mul_left (hsplit_c ▸ hcomb) (by positivity)
  exact hcl_ge.trans (by exact_mod_cast le_max_left H.cliqueNum H.indepNum)

/-- **Parameter-Free Maximum-Non-Degree Clique Lower Bound & Pivot Non-Neighborhood Drop**:
For every finite graph `G` and nonempty `U : Finset V`, there exists a maximum-non-degree pivot
`u ∈ U` whose non-neighborhood `M_u = U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)` simultaneously
satisfies:
1. `U.card ≤ (M_u.card + 1) * subCliqueNum G U` (greedy Turán clique bound with zero factor-8 loss),
2. `subIndepNum G M_u + 1 ≤ subIndepNum G U`. -/
theorem maxNondeg_clique_and_pivot_drop
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hU : U.Nonempty) :
    ∃ u ∈ U,
      let M_u := U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)
      U.card ≤ (M_u.card + 1) * subCliqueNum G U ∧
      subIndepNum G M_u + 1 ≤ subIndepNum G U := by
  obtain ⟨u₀, hu₀U, hu₀_max⟩ :=
    U.exists_max_image (fun u => (U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) hU
  let M₀ := U.filter (fun w => u₀ ≠ w ∧ ¬ G.Adj u₀ w)
  let D := M₀.card
  -- Prove `S.card ≤ (D + 1) * subCliqueNum G S` for every `S ⊆ U` by strong induction on `S.card`
  have hgreedy : ∀ (n : ℕ) (S : Finset V), S.card = n → S ⊆ U →
      S.card ≤ (D + 1) * subCliqueNum G S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hSn hSU
      by_cases hS_ne : S.Nonempty
      · obtain ⟨x, hxS⟩ := hS_ne
        let N_S := S.filter (fun w => G.Adj x w)
        let M_S := S.filter (fun w => x ≠ w ∧ ¬ G.Adj x w)
        have hMS_sub : M_S ⊆ U.filter (fun w => x ≠ w ∧ ¬ G.Adj x w) :=
          Finset.filter_subset_filter _ hSU
        have hMS_le_D : M_S.card ≤ D :=
          (Finset.card_le_card hMS_sub).trans (hu₀_max x (hSU hxS))
        have hS_sub_union : S ⊆ insert x (M_S ∪ N_S) := by
          intro w hw
          by_cases hxw : x = w
          · subst hxw; exact Finset.mem_insert_self x _
          · apply Finset.mem_insert_of_mem
            by_cases hadj : G.Adj x w
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hadj⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hxw, hadj⟩)
        have hS_card_le : S.card ≤ (D + 1) + N_S.card := by
          calc
            S.card ≤ (insert x (M_S ∪ N_S)).card := Finset.card_le_card hS_sub_union
            _ ≤ 1 + (M_S ∪ N_S).card := by
              have := Finset.card_insert_le x (M_S ∪ N_S); omega
            _ ≤ 1 + (M_S.card + N_S.card) := Nat.add_le_add_left (Finset.card_union_le _ _) 1
            _ ≤ (D + 1) + N_S.card := by omega
        have hx_not_NS : x ∉ N_S := by
          intro hmem
          exact G.ne_of_adj (Finset.mem_filter.mp hmem).2 rfl
        have hNS_lt : N_S.card < n := by
          rw [← hSn]
          exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => hx_not_NS (h hxS)⟩
        have hih_NS := ih N_S.card hNS_lt N_S rfl ((Finset.filter_subset _ _).trans hSU)
        -- Every clique in `N_S` extends with `x` to a clique in `S`
        obtain ⟨C, hC_NS, hC_cl, hC_eq⟩ := exists_isClique_card_eq_subCliqueNum G N_S
        have hx_not_C : x ∉ C := fun h => hx_not_NS (hC_NS h)
        have hins_S : insert x C ⊆ S :=
          Finset.insert_subset hxS (hC_NS.trans (Finset.filter_subset _ _))
        have hins_cl : G.IsClique ((insert x C : Finset V) : Set V) := by
          intro y₁ hy₁ y₂ hy₂ hne12
          rw [Finset.mem_coe] at hy₁ hy₂
          rcases Finset.mem_insert.mp hy₁ with rfl | hy₁C <;>
            rcases Finset.mem_insert.mp hy₂ with rfl | hy₂C
          · exact (hne12 rfl).elim
          · exact (Finset.mem_filter.mp (hC_NS hy₂C)).2
          · exact ((Finset.mem_filter.mp (hC_NS hy₁C)).2).symm
          · exact hC_cl hy₁C hy₂C hne12
        have hcl_step : subCliqueNum G N_S + 1 ≤ subCliqueNum G S := by
          have := card_le_subCliqueNum_of_subset hins_S hins_cl
          rw [Finset.card_insert_of_notMem hx_not_C, hC_eq] at this
          omega
        calc
          S.card ≤ (D + 1) + N_S.card := hS_card_le
          _ ≤ (D + 1) + (D + 1) * subCliqueNum G N_S := Nat.add_le_add_left hih_NS (D + 1)
          _ = (D + 1) * (subCliqueNum G N_S + 1) := by ring
          _ ≤ (D + 1) * subCliqueNum G S := Nat.mul_le_mul_left (D + 1) hcl_step
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne, Finset.card_empty]
        exact Nat.zero_le _
  refine ⟨u₀, hu₀U, hgreedy U.card U rfl Subset.rfl, ?_⟩
  -- Prove `subIndepNum G M₀ + 1 ≤ subIndepNum G U`
  obtain ⟨J, hJ_M₀, hJ_ind, hJ_eq⟩ := exists_isIndepSet_card_eq_subIndepNum G M₀
  have hu₀_not_J : u₀ ∉ J := fun h => (Finset.mem_filter.mp (hJ_M₀ h)).2.1 rfl
  have hins_U : insert u₀ J ⊆ U :=
    Finset.insert_subset hu₀U (hJ_M₀.trans (Finset.filter_subset _ _))
  have hins_ind : G.IsIndepSet ((insert u₀ J : Finset V) : Set V) := by
    intro y₁ hy₁ y₂ hy₂ hne12
    rw [Finset.mem_coe] at hy₁ hy₂
    rcases Finset.mem_insert.mp hy₁ with rfl | hy₁J <;>
      rcases Finset.mem_insert.mp hy₂ with rfl | hy₂J
    · exact (hne12 rfl).elim
    · exact (Finset.mem_filter.mp (hJ_M₀ hy₂J)).2.2
    · intro hadj
      exact (Finset.mem_filter.mp (hJ_M₀ hy₁J)).2.2 hadj.symm
    · exact hJ_ind hy₁J hy₂J hne12
  have := card_le_subIndepNum_of_subset hins_U hins_ind
  rw [Finset.card_insert_of_notMem hu₀_not_J, hJ_eq] at this
  omega

/-- **`t`-Stage Iterated Non-Neighborhood Density Amplification & Small-`α` Envelope**:
For every graph `G`, nonempty `U₀ : Finset V`, depth `t : ℕ`, and scale `0 < p ≤ 1`, **either**:
1. **Amplified Greedy Clique**: `min (p ^ t * (U₀.card : ℝ)) (1 / (2 * p)) ≤ (subCliqueNum G U₀ : ℝ)`,
2. **Dense `t`-Fold Common Non-Neighborhood**: there exists `W ⊆ U₀` with
   `p ^ t * (U₀.card : ℝ) ≤ (W.card : ℝ)` and `subIndepNum G W + t ≤ subIndepNum G U₀`.
In particular, when `t = subIndepNum G U₀` (addressing the `ω(F) = α(G) ≪ 1 / p` regime whenever
`p ^ α(G[U₀]) * |U₀| ≥ 1`), Branch 2 forces `subIndepNum G W = 0` (`W = ∅`), unconditionally
forcing `min (p ^ α(G[U₀]) * |U₀|) (1 / (2 * p)) ≤ subCliqueNum G U₀`! -/
theorem iterated_maxNondeg_clique_or_indepDrop
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U₀ : Finset V} (hU₀ : U₀.Nonempty)
    (t : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    min (p ^ t * (U₀.card : ℝ)) (1 / (2 * p)) ≤ (subCliqueNum G U₀ : ℝ) ∨
    (∃ W ⊆ U₀,
      p ^ t * (U₀.card : ℝ) ≤ (W.card : ℝ) ∧
      subIndepNum G W + t ≤ subIndepNum G U₀) := by
  induction t with
  | zero =>
    right
    exact ⟨U₀, Subset.rfl, by simp, by simp⟩
  | succ t ih =>
    rcases ih with hcl_t | ⟨W, hWU₀, hW_card, hW_drop⟩
    · left
      have hpow_le : p ^ (t + 1) * (U₀.card : ℝ) ≤ p ^ t * (U₀.card : ℝ) := by
        calc
          p ^ (t + 1) * (U₀.card : ℝ) = p * (p ^ t * (U₀.card : ℝ)) := by rw [pow_succ']; ring
          _ ≤ 1 * (p ^ t * (U₀.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hp1 (by positivity)
          _ = p ^ t * (U₀.card : ℝ) := one_mul _
      exact (min_le_min_right _ hpow_le).trans hcl_t
    · have hW_pos_r : (0 : ℝ) < (W.card : ℝ) :=
        lt_of_lt_of_le (mul_pos (pow_pos hp0 t) (Nat.cast_pos.mpr hU₀.card_pos)) hW_card
      have hW_ne : W.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hW_pos_r)
      obtain ⟨u, _, hW_cl_bound, hMu_drop⟩ := maxNondeg_clique_and_pivot_drop G hW_ne
      let M_u := W.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)
      by_cases hMu_dense : p * (W.card : ℝ) ≤ (M_u.card : ℝ)
      · right
        refine ⟨M_u, (Finset.filter_subset _ _).trans hWU₀, ?_, by dsimp only [M_u] at *; omega⟩
        calc
          p ^ (t + 1) * (U₀.card : ℝ) = p * (p ^ t * (U₀.card : ℝ)) := by rw [pow_succ']; ring
          _ ≤ p * (W.card : ℝ) := mul_le_mul_of_nonneg_left hW_card hp0.le
          _ ≤ (M_u.card : ℝ) := hMu_dense
      · left
        have hMu_lt : (M_u.card : ℝ) < p * (W.card : ℝ) := not_le.mp hMu_dense
        have hW_cl_mono : (subCliqueNum G W : ℝ) ≤ (subCliqueNum G U₀ : ℝ) := by
          exact_mod_cast subCliqueNum_mono hWU₀
        have hW_bound_r : (W.card : ℝ) ≤ ((M_u.card : ℝ) + 1) * (subCliqueNum G W : ℝ) := by
          exact_mod_cast hW_cl_bound
        by_cases hpW1 : 1 ≤ p * (W.card : ℝ)
        · have hdenom : (M_u.card : ℝ) + 1 ≤ 2 * p * (W.card : ℝ) := by linarith
          have h1 : (W.card : ℝ) ≤ (2 * p * (W.card : ℝ)) * (subCliqueNum G W : ℝ) :=
            hW_bound_r.trans (mul_le_mul_of_nonneg_right hdenom (Nat.cast_nonneg _))
          have h2 : 1 ≤ (2 * p) * (subCliqueNum G W : ℝ) := by
            have hrew : (W.card : ℝ) * 1 ≤ (W.card : ℝ) * ((2 * p) * (subCliqueNum G W : ℝ)) := by
              linarith
            exact le_of_mul_le_mul_left hrew hW_pos_r
          have h3 : 1 / (2 * p) ≤ (subCliqueNum G W : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          exact (min_le_right _ _).trans (h3.trans hW_cl_mono)
        · -- `p * W.card < 1` forces `M_u.card < 1`, hence `M_u.card = 0` and `W.card ≤ subCliqueNum G W`!
          have hMu0 : M_u.card = 0 := by
            have : (M_u.card : ℝ) < 1 := lt_of_lt_of_le hMu_lt (not_le.mp hpW1).le
            have hnat : M_u.card < 1 := by exact_mod_cast this
            omega
          have hW_le_cl : (W.card : ℝ) ≤ (subCliqueNum G W : ℝ) := by
            rw [hMu0] at hW_cl_bound
            simpa using (by exact_mod_cast hW_cl_bound : (W.card : ℝ) ≤ 1 * (subCliqueNum G W : ℝ))
          have hpow_le : p ^ (t + 1) * (U₀.card : ℝ) ≤ (W.card : ℝ) := by
            calc
              p ^ (t + 1) * (U₀.card : ℝ) = p * (p ^ t * (U₀.card : ℝ)) := by rw [pow_succ']; ring
              _ ≤ 1 * (p ^ t * (U₀.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hp1 (by positivity)
              _ ≤ (W.card : ℝ) := by linarith
          exact (min_le_left _ _).trans (hpow_le.trans (hW_le_cl.trans hW_cl_mono))

/-- **Small-Independence Intermediate-Density Closure Corollary (`ω(F) = α(G) ≪ 1 / p` Envelope)**:
For every graph `G`, nonempty `U₀ : Finset V`, and scale `0 < p ≤ 1`,
`min (p ^ (subIndepNum G U₀) * (U₀.card : ℝ)) (1 / (2 * p)) ≤ (subCliqueNum G U₀ : ℝ)`.
In particular, whenever `1 ≤ p ^ (subIndepNum G U₀) * (U₀.card : ℝ)` (covering every intermediate
density `p` with `α(G[U₀]) · log(1 / p) ≤ log |U₀|`, e.g. `1 / p = (log m)^C` and
`α(G[U₀]) ≤ log m / (C log log m)`), `min (p ^ α * |U₀|) (1 / (2 p))` unconditionally bounds
`subCliqueNum G U₀` from below (and evaluating at `p = |U₀| ^ (- 1 / (α + 1))` recovers a
constructive `|U₀| ^ (1 / (α + 1)) / 2` Erdős–Szekeres clique lower bound). -/
theorem subCliqueNum_ge_min_pow_indepNum_inv_two_mul
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U₀ : Finset V} (hU₀ : U₀.Nonempty)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    min (p ^ (subIndepNum G U₀) * (U₀.card : ℝ)) (1 / (2 * p)) ≤
      (subCliqueNum G U₀ : ℝ) := by
  rcases iterated_maxNondeg_clique_or_indepDrop G hU₀ (subIndepNum G U₀) hp0 hp1 with
    hcl | ⟨W, _, hW_card, hW_drop⟩
  · exact hcl
  · exfalso
    have hW_pos_r : (0 : ℝ) < (W.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (pow_pos hp0 _) (Nat.cast_pos.mpr hU₀.card_pos)) hW_card
    have hW_ne : W.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hW_pos_r)
    have h1 : 1 ≤ subIndepNum G W := one_le_subIndepNum hW_ne
    omega

end TruthMines.ErdosHajnal
