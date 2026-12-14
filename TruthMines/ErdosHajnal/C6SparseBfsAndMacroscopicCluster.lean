/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6TwoLevelCycleObstruction

/-!
# Sparse-`G` BFS Two-Layer Concentration, Macroscopic Hub-Cluster Pinning Across `(hardConflictGraph)ᶜ`, and Decoupled-Exponent Two-Level Closure for Single-Forbidden `C_6`

In the high-non-edge-density regime (`D_star > 64 r^3` barrier) isolated by
`C6HalfCoreAndBicliqueHolonomy.lean` and `C6TwoLevelCycleObstruction.lean`, every active node `W`
carries a `> 1 / 4`-covering transversal `k`-independent packing `J : Fin T → Finset V`
(`k = ⌊(15 / 16) α(H[W])⌋ + 1`) governed by the two-level conflict graphs
`hardConflictGraph H k J ⊆ modConflictGraph H k J` on `Fin T`:
* every edge `(u, v)` of `hardConflictGraph` is `H`-sparse (`256 * bipEdges H (J u) (J v) < k ^ 2`),
* every non-edge `(u ≠ v)` of `hardConflictGraph` — covering **both** `(modConflictGraph)ᶜ` and the
  entire intermediate zone `H_mid = modConflictGraph \ hardConflictGraph` uniformly — carries a
  linear `c_c4 * k × c_c4 * k` complete pair (`c_c4 = 1 / (2 * 10 ^ 24)`).

This module establishes the **Two-Way Macroscopic Density vs. Sparse-BFS Dichotomy** across
`hardConflictGraph` and `H_mid ∪ (modConflictGraph)ᶜ`, together with **decoupled `(c, E)`
active-potential closure**:

1. **Iterated BFS Distance Balls, Connected-Component Coalescence, Two-Layer Concentration
   (`t ≥ 2`), and Shortest-Path `C_6` Bridge Exclusion**
   (`iteratedBall`, `bfsLayer`, `IsClosedIn`, `isAnticompletePair_iteratedBall_sdiff_succ`,
   `anticompletePair_or_giantComponent`, `bfs_anticompletePair_or_twoLayer_concentration`,
   `bfs_shortestPath_inducedP5_no_common_neighbor_of_inducedFree_cycleGraph_six`,
   `bfs_layerTwo_no_external_twoBridge_of_inducedFree_cycleGraph_six`):
   * Formalizes `n`-step `G[U]`-distance balls `iteratedBall G U S n`, proves stabilization by step
     `U.card`, and establishes that every finite vertex set `U` (`8 ≤ U.card`) either contains a
     `(1 / 8)`-balanced anticomplete pure pair `IsAnticompletePair G A B` (eliminating disconnected
     cluster obstructions such as `k · K_T` as well as small-component ensembles via greedy closed
     coalescence), or possesses a single giant connected component `C_star ⊆ U` (`7 |U| < 8 |C_star|`)
     equal to `iteratedBall G U {r₀} U.card` from **every** root `r₀ ∈ C_star`.
   * Whenever `8 * |B_1(r₀)| < |U|` (e.g., max `G[U]`-degree `< |U| / 16`), either a non-consecutive
     BFS distance cut `(B_n(r₀), U \ B_{n+1}(r₀))` forms a `(1 / 8)`-balanced anticomplete pure
     pair, or `> 3 / 4` of `U` concentrates into **two consecutive distance layers**
     `L_t(r₀) ∪ L_{t+1}(r₀) = B_{t+1}(r₀) \ B_{t-1}(r₀)` at some depth **`t ≥ 2`**.
   * Every cross-layer BFS chain `v_0 ∈ L_0, …, v_4 ∈ L_4` is automatically chordless (induced
     `P_5`), forbidding common neighbors under `InducedFree (cycleGraph 6) G`; moreover, around any
     non-adjacent `y₁, y₂ ∈ L_1(r₀)` with private `L_2`-neighbors `z₁ ≁ z₂`, **no vertex in
     `U \ B_2(r₀)`** can be adjacent to both `z₁` and `z₂` (`(r₀, y₁, z₁, q, z₂, y₂)` is an
     induced `C_6` with all `q`-non-adjacencies automatic from `q ∉ B_2(r₀)`!).
2. **Macroscopic `hardConflictGraph` Density Dichotomy: Sparse-`G` Elimination vs. Positive-Density
   Hub-Cluster Pinning Across `H_mid ∪ (modConflictGraph)ᶜ`**
   (`orderedEdges_biUnion_le_of_sparse_nonHard`,
   `exists_boundedDeg_halfCore_of_sparse_orderedEdges`,
   `dense_hardConflict_anticompletePurePair_or_twoLayerBfs`,
   `positiveDensity_nonHard_hub_cluster_pinning_of_inducedFree_cycleGraph_six`):
   * **Dense-`hardConflictGraph` Branch (`256 * |nonHardPairs| ≤ T ^ 2`)**: forces the `> 1 / 4`-sized
     transversal union `U_J = univ.biUnion J` to be globally `G`-sparse
     (`128 * E_G(U_J) ≤ |U_J| ^ 2`), yielding a Markov half-core `U' ⊆ U_J` (`|W| < 8 |U'|`,
     `max deg_{U'} < |U'| / 32`) that either produces a local `(1 / 64)`-anticomplete pure pair in
     `W` (immediately closing active node `W` whenever `64 ≤ K₀`) or locks `U'` into a connected
     two-layer BFS shell structure (`t ≥ 2`, `> 3 / 4` mass in `L_t ∪ L_{t+1}` from every root in
     the `> 7 / 8` giant component).
   * **Positive-Density Non-Hard Branch (`T ^ 2 < 256 * |nonHardPairs|`)**: double-counts uniform
     `c_c4 * k × c_c4 * k` complete pairs across `H_mid ∪ (modConflictGraph)ᶜ` from a high-degree
     quotient block `u₀ ∈ Fin T` (`T < 256 * |N_good(u₀)|`) to pin a single hub vertex `x₀ ∈ J u₀`
     (and a `(c_c4 / 2) * k` heavy hub core `A_hub ⊆ J u₀`) simultaneously complete to a macroscopic
     bundle of `S_good.card > (c_c4 / 256) * T` disjoint `≥ c_c4 * k`-independent sub-blocks inside
     `N_W(x₀)` (total vertices `> (c_c4 ^ 2 / 1024) * |W|`, with
     `1 + subCliqueNum G (S_good.biUnion B_sub) ≤ subCliqueNum G W`).
3. **Decoupled-Exponent `(c, E)` Two-Level BFS & Hub-Cluster Closure Reduction and Dual `Fin 16`
   Satisfiability Witnesses**
   (`hasErdosHajnalProperty_cycleGraph_six_of_decoupled_twoLevel_closure`,
   `hasErdosHajnalProperty_cycleGraph_six_of_decoupled_bfs_and_cluster_closure`,
   `sparse_cluster_vs_connected_bfs_witness`):
   * Decouples `E` from `c` (`E ≥ max(...)` arbitrary, enabling arbitrarily small active independence
     exponent `c / E > 0` so `α(H[W]) < (|W| / M₁) ^ (c / E)` on every active node `W`), eliminates
     the `(1 / 64)`-anticomplete branch unconditionally at `64 ≤ K₀`, and certifies both BFS
     extraction mechanisms on `Fin 16` (`4 · K_4` disconnected component split vs. connected
     4-regular `C_8[\overline{K_2}]` distance-sphere split).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Iterated BFS Balls, Giant-Component Coalescence, Two-Layer Concentration, and `C_6` Shell Obstructions -/

/-- `iteratedBall G U S n` is the set of vertices in `U` reachable from `S ∩ U` by a walk in `G[U]`
of length at most `n`. -/
def iteratedBall {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U S : Finset V) : ℕ → Finset V
  | 0 => S ∩ U
  | n + 1 =>
      let B := iteratedBall G U S n
      B ∪ U.filter (fun w => ∃ u ∈ B, G.Adj u w)

/-- Exact BFS distance layer `L_d(S)` inside `U`. -/
def bfsLayer {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U S : Finset V) : ℕ → Finset V
  | 0 => S ∩ U
  | n + 1 => iteratedBall G U S (n + 1) \ iteratedBall G U S n

/-- `IsClosedIn G U A` means `A ⊆ U` has no `G`-edges crossing to `U \ A`. -/
def IsClosedIn {V : Type*} (G : SimpleGraph V) (U A : Finset V) : Prop :=
  A ⊆ U ∧ ∀ u ∈ A, ∀ w ∈ U, G.Adj u w → w ∈ A

theorem iteratedBall_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U S : Finset V) (n : ℕ) :
    iteratedBall G U S n ⊆ U := by
  induction n with
  | zero => exact Finset.inter_subset_right
  | succ n ih => exact Finset.union_subset ih (Finset.filter_subset _ U)

theorem iteratedBall_succ_superset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) (n : ℕ) :
    iteratedBall G U S n ⊆ iteratedBall G U S (n + 1) :=
  Finset.subset_union_left

theorem iteratedBall_mono {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) {m n : ℕ} (hmn : m ≤ n) :
    iteratedBall G U S m ⊆ iteratedBall G U S n := by
  induction hmn with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih => exact ih.trans (iteratedBall_succ_superset G U S k)

theorem bfsLayer_subset_iteratedBall {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) (d : ℕ) :
    bfsLayer G U S d ⊆ iteratedBall G U S d := by
  cases d with
  | zero => exact Finset.Subset.refl _
  | succ n => exact Finset.sdiff_subset

theorem bfsLayer_subset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) (d : ℕ) :
    bfsLayer G U S d ⊆ U :=
  (bfsLayer_subset_iteratedBall G U S d).trans (iteratedBall_subset G U S d)

/-- **Fundamental BFS Cut Lemma**: `B_n(S)` and `U \ B_{n+1}(S)` are strictly anticomplete in `G`. -/
theorem isAnticompletePair_iteratedBall_sdiff_succ
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U S : Finset V) (n : ℕ) :
    IsAnticompletePair G (iteratedBall G U S n) (U \ iteratedBall G U S (n + 1)) := by
  refine ⟨Finset.disjoint_left.mpr (fun x hx hy =>
    (Finset.mem_sdiff.mp hy).2 (iteratedBall_succ_superset G U S n hx)), ?_⟩
  intro u hu w hw hadj
  obtain ⟨hwU, hw_not⟩ := Finset.mem_sdiff.mp hw
  apply hw_not
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwU, u, hu, hadj⟩)

/-- Vertices in BFS distance layers separated by at least `2` steps are never `G`-adjacent. -/
theorem not_adj_of_bfsLayer_gap
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U S : Finset V} {i j : ℕ} (hij : i + 2 ≤ j)
    {x y : V} (hx : x ∈ bfsLayer G U S i) (hy : y ∈ bfsLayer G U S j) :
    ¬ G.Adj x y := by
  cases j with
  | zero => omega
  | succ k =>
    have hik : i + 1 ≤ k := by omega
    obtain ⟨hy_succ, hy_not_k⟩ := Finset.mem_sdiff.mp hy
    have hyU : y ∈ U := iteratedBall_subset G U S (k + 1) hy_succ
    have hxB : x ∈ iteratedBall G U S i := bfsLayer_subset_iteratedBall G U S i hx
    intro hadj
    have hy_i1 : y ∈ iteratedBall G U S (i + 1) :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyU, x, hxB, hadj⟩)
    exact hy_not_k (iteratedBall_mono G U S hik hy_i1)

theorem iteratedBall_add_eq_of_eq_succ
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U S : Finset V) {n : ℕ}
    (hfix : iteratedBall G U S (n + 1) = iteratedBall G U S n) :
    ∀ k : ℕ, iteratedBall G U S (n + k) = iteratedBall G U S n
  | 0 => rfl
  | k + 1 => by
      have hk := iteratedBall_add_eq_of_eq_succ G U S hfix k
      change (let B := iteratedBall G U S (n + k);
        B ∪ U.filter (fun w => ∃ u ∈ B, G.Adj u w)) = iteratedBall G U S n
      dsimp only
      rw [hk]
      exact hfix

/-- `iteratedBall G U S` stabilizes at step `U.card`: `B_{U.card + 1}(S) = B_{U.card}(S)`. -/
theorem iteratedBall_card_fixed
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U S : Finset V) :
    iteratedBall G U S (U.card + 1) = iteratedBall G U S U.card := by
  by_cases hex : ∃ n ≤ U.card, iteratedBall G U S (n + 1) = iteratedBall G U S n
  · obtain ⟨n, hn, hfix⟩ := hex
    have h1 := iteratedBall_add_eq_of_eq_succ G U S hfix (U.card - n)
    have h2 := iteratedBall_add_eq_of_eq_succ G U S hfix (U.card + 1 - n)
    have e1 : n + (U.card - n) = U.card := by omega
    have e2 : n + (U.card + 1 - n) = U.card + 1 := by omega
    rw [e1] at h1
    rw [e2] at h2
    exact h2.trans h1.symm
  · push Not at hex
    have hgrow : ∀ m : ℕ, m ≤ U.card + 1 → m ≤ (iteratedBall G U S m).card := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hm_le : m ≤ U.card := by omega
        have hlt : (iteratedBall G U S m).card < (iteratedBall G U S (m + 1)).card :=
          Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr
              ⟨iteratedBall_succ_superset G U S m, (hex m hm_le).symm⟩)
        have prev := ih (by omega)
        omega
    have hbad := hgrow (U.card + 1) (le_refl _)
    have hle : (iteratedBall G U S (U.card + 1)).card ≤ U.card :=
      Finset.card_le_card (iteratedBall_subset G U S (U.card + 1))
    omega

theorem isClosedIn_iteratedBall_card
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U S : Finset V) :
    IsClosedIn G U (iteratedBall G U S U.card) := by
  refine ⟨iteratedBall_subset G U S U.card, fun u hu w hw hadj => ?_⟩
  have hmem : w ∈ iteratedBall G U S (U.card + 1) :=
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, u, hu, hadj⟩)
  rwa [iteratedBall_card_fixed G U S] at hmem

theorem isClosedIn_empty {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) :
    IsClosedIn G U ∅ :=
  ⟨Finset.empty_subset U, fun _ hu => (Finset.notMem_empty _ hu).elim⟩

theorem isClosedIn_union {V : Type*} [DecidableEq V] (G : SimpleGraph V) {U A B : Finset V}
    (hA : IsClosedIn G U A) (hB : IsClosedIn G U B) :
    IsClosedIn G U (A ∪ B) := by
  refine ⟨Finset.union_subset hA.1 hB.1, fun u hu w hw hadj => ?_⟩
  rcases Finset.mem_union.mp hu with huA | huB
  · exact Finset.mem_union_left _ (hA.2 u huA w hw hadj)
  · exact Finset.mem_union_right _ (hB.2 u huB w hw hadj)

theorem isClosedIn_sdiff {V : Type*} [DecidableEq V] (G : SimpleGraph V) {U A : Finset V}
    (hA : IsClosedIn G U A) :
    IsClosedIn G U (U \ A) := by
  refine ⟨Finset.sdiff_subset, fun u hu w hw hadj => ?_⟩
  refine Finset.mem_sdiff.mpr ⟨hw, fun hwA => ?_⟩
  exact (Finset.mem_sdiff.mp hu).2 (hA.2 w hwA u (Finset.mem_sdiff.mp hu).1 hadj.symm)

theorem isAnticompletePair_of_isClosedIn
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) {U A : Finset V}
    (hA : IsClosedIn G U A) :
    IsAnticompletePair G A (U \ A) :=
  ⟨Finset.disjoint_sdiff, fun u hu w hw hadj =>
    (Finset.mem_sdiff.mp hw).2 (hA.2 u hu w (Finset.mem_sdiff.mp hw).1 hadj)⟩

theorem iteratedBall_subset_of_isClosedIn
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U S A : Finset V} (hA : IsClosedIn G U A) (hS : S ∩ U ⊆ A) (n : ℕ) :
    iteratedBall G U S n ⊆ A := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    refine Finset.union_subset ih ?_
    intro w hw
    obtain ⟨hwU, u, huB, hadj⟩ := Finset.mem_filter.mp hw
    exact hA.2 u (ih huB) w hwU hadj

theorem mem_iteratedBall_self
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {r₀ : V} (hr₀ : r₀ ∈ U) (n : ℕ) :
    r₀ ∈ iteratedBall G U {r₀} n := by
  refine iteratedBall_mono G U {r₀} (Nat.zero_le n) ?_
  exact Finset.mem_inter.mpr ⟨Finset.mem_singleton_self r₀, hr₀⟩

theorem iteratedBall_singleton_eq_of_mem
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {r₀ x : V} (_hr₀ : r₀ ∈ U)
    (hx : x ∈ iteratedBall G U {r₀} U.card) :
    iteratedBall G U {x} U.card = iteratedBall G U {r₀} U.card := by
  let Cr := iteratedBall G U {r₀} U.card
  let Cx := iteratedBall G U {x} U.card
  have hCr : IsClosedIn G U Cr := isClosedIn_iteratedBall_card G U {r₀}
  have hCx : IsClosedIn G U Cx := isClosedIn_iteratedBall_card G U {x}
  have hxU : x ∈ U := hCr.1 hx
  have hsub1 : Cx ⊆ Cr :=
    iteratedBall_subset_of_isClosedIn G hCr
      (fun z hz => by
        obtain ⟨hz1, _⟩ := Finset.mem_inter.mp hz
        rw [Finset.mem_singleton.mp hz1]
        exact hx)
      U.card
  have hr_in_Cx : r₀ ∈ Cx := by
    by_contra hr_not
    have hCr_sub_compl : Cr ⊆ U \ Cx :=
      iteratedBall_subset_of_isClosedIn G (isClosedIn_sdiff G hCx)
        (fun z hz => by
          obtain ⟨hz1, hzU⟩ := Finset.mem_inter.mp hz
          rw [Finset.mem_singleton.mp hz1] at hzU ⊢
          exact Finset.mem_sdiff.mpr ⟨hzU, hr_not⟩)
        U.card
    exact (Finset.mem_sdiff.mp (hCr_sub_compl hx)).2 (mem_iteratedBall_self G hxU U.card)
  have hsub2 : Cr ⊆ Cx :=
    iteratedBall_subset_of_isClosedIn G hCx
      (fun z hz => by
        obtain ⟨hz1, _⟩ := Finset.mem_inter.mp hz
        rw [Finset.mem_singleton.mp hz1]
        exact hr_in_Cx)
      U.card
  exact Finset.Subset.antisymm hsub1 hsub2

/-- **Connected-Component Coalescence vs. Giant Component Dichotomy (`8 ≤ U.card`)**:
Every finite vertex subset `U` (`8 ≤ U.card`) **either**:
1. Contains a `(1 / 8)`-balanced anticomplete pure pair `(A, B)` (`A ⊆ U`, `B ⊆ U`,
   `U.card ≤ 8 * A.card`, `U.card ≤ 8 * B.card`, `IsAnticompletePair G A B`), **or**
2. Possesses a single giant connected component `C_star ⊆ U` (`7 * U.card < 8 * C_star.card`,
   `IsAnticompletePair G C_star (U \ C_star)`) such that `iteratedBall G U {r₀} U.card = C_star`
   for **every** `r₀ ∈ C_star`. -/
theorem anticompletePair_or_giantComponent
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hU8 : 8 ≤ U.card) :
    (∃ A B : Finset V, A ⊆ U ∧ B ⊆ U ∧
      U.card ≤ 8 * A.card ∧ U.card ≤ 8 * B.card ∧ IsAnticompletePair G A B) ∨
    (∃ C_star : Finset V, C_star ⊆ U ∧ 7 * U.card < 8 * C_star.card ∧
      IsAnticompletePair G C_star (U \ C_star) ∧
      ∀ r₀ ∈ C_star, iteratedBall G U {r₀} U.card = C_star) := by
  classical
  by_cases hgiant : ∃ r₀ ∈ U, 7 * U.card < 8 * (iteratedBall G U {r₀} U.card).card
  · right
    obtain ⟨r₀, hr₀, hbig⟩ := hgiant
    let C_star := iteratedBall G U {r₀} U.card
    have hclosed := isClosedIn_iteratedBall_card G U {r₀}
    refine ⟨C_star, hclosed.1, hbig, isAnticompletePair_of_isClosedIn G hclosed, ?_⟩
    intro x hx
    exact iteratedBall_singleton_eq_of_mem G hr₀ hx
  · left
    push Not at hgiant
    by_cases hmed : ∃ r₀ ∈ U, U.card ≤ 8 * (iteratedBall G U {r₀} U.card).card
    · obtain ⟨r₀, hr₀, hge⟩ := hmed
      let C := iteratedBall G U {r₀} U.card
      have hle7 : 8 * C.card ≤ 7 * U.card := hgiant r₀ hr₀
      have hclosed := isClosedIn_iteratedBall_card G U {r₀}
      have hsdiff_card : (U \ C).card = U.card - C.card := Finset.card_sdiff_of_subset hclosed.1
      refine ⟨C, U \ C, hclosed.1, Finset.sdiff_subset, hge, ?_,
        isAnticompletePair_of_isClosedIn G hclosed⟩
      omega
    · push Not at hmed
      -- Every component has size `< U.card / 8`; pick a maximum-cardinality closed subset `< U.card / 8`
      let ℱ := U.powerset.filter (fun A => IsClosedIn G U A ∧ 8 * A.card < U.card)
      have hempty_mem : (∅ : Finset V) ∈ ℱ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset U),
          isClosedIn_empty G U, ?_⟩
        rw [Finset.card_empty]; omega
      obtain ⟨A, hA_mem, hA_max⟩ := ℱ.exists_max_image Finset.card ⟨∅, hempty_mem⟩
      obtain ⟨_, hA_closed, hA_lt⟩ := Finset.mem_filter.mp hA_mem
      have hU_sdiff_ne : (U \ A).Nonempty := by
        refine Finset.card_pos.mp ?_
        have hsdiff := Finset.card_sdiff_of_subset hA_closed.1
        omega
      obtain ⟨r₀, hr₀_sdiff⟩ := hU_sdiff_ne
      obtain ⟨hr₀U, hr₀_notA⟩ := Finset.mem_sdiff.mp hr₀_sdiff
      let C := iteratedBall G U {r₀} U.card
      let A' := A ∪ C
      have hC_closed := isClosedIn_iteratedBall_card G U {r₀}
      have hA'_closed : IsClosedIn G U A' := isClosedIn_union G hA_closed hC_closed
      have hA'_gt_A : A.card < A'.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩)
        intro heq
        apply hr₀_notA
        rw [heq]
        exact Finset.mem_union_right _ (mem_iteratedBall_self G hr₀U U.card)
      have hA'_ge : U.card ≤ 8 * A'.card := by
        by_contra hlt
        push Not at hlt
        have hA'_mem : A' ∈ ℱ := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hA'_closed.1, hA'_closed, hlt⟩
        have hle := hA_max A' hA'_mem
        omega
      have hC_lt : 8 * C.card < U.card := hmed r₀ hr₀U
      have hA'_le_sum : A'.card ≤ A.card + C.card := Finset.card_union_le A C
      have hsdiff_A' : (U \ A').card = U.card - A'.card :=
        Finset.card_sdiff_of_subset hA'_closed.1
      refine ⟨A', U \ A', hA'_closed.1, Finset.sdiff_subset, hA'_ge, ?_,
        isAnticompletePair_of_isClosedIn G hA'_closed⟩
      omega

/-- **BFS Distance-Sphere Anticomplete-Pair vs. Two-Layer Concentration (`t ≥ 2`)**:
If `r₀ ∈ U` (`8 ≤ U.card`) has small `1`-ball `8 * (iteratedBall G U {r₀} 1).card < U.card`
and belongs to a giant component `7 * U.card < 8 * (iteratedBall G U {r₀} U.card).card`, then
**either**:
1. Some BFS distance cut `(iteratedBall G U {r₀} n, U \ iteratedBall G U {r₀} (n + 1))` is a
   `(1 / 8)`-balanced anticomplete pure pair inside `U`, **or**
2. There exists a depth **`t` with `2 ≤ t ∧ t ≤ U.card`** such that `< 1 / 8` of `U` lies at
   distance `≤ t - 1`, `< 1 / 8` of `U` lies outside distance `t + 1`, and **`> 3 / 4` of `U`
   concentrates into the two consecutive shells `L_t(r₀) ∪ L_{t+1}(r₀)`**:
   `3 * U.card < 4 * (iteratedBall G U {r₀} (t + 1) \ iteratedBall G U {r₀} (t - 1)).card`. -/
theorem bfs_anticompletePair_or_twoLayer_concentration
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (_hU8 : 8 ≤ U.card) {r₀ : V} (_hr₀ : r₀ ∈ U)
    (hball1 : 8 * (iteratedBall G U {r₀} 1).card < U.card)
    (hgiant : 7 * U.card < 8 * (iteratedBall G U {r₀} U.card).card) :
    (∃ A B : Finset V, A ⊆ U ∧ B ⊆ U ∧
      U.card ≤ 8 * A.card ∧ U.card ≤ 8 * B.card ∧ IsAnticompletePair G A B) ∨
    (∃ t : ℕ, 2 ≤ t ∧ t ≤ U.card ∧
      8 * (iteratedBall G U {r₀} (t - 1)).card < U.card ∧
      8 * (U \ iteratedBall G U {r₀} (t + 1)).card < U.card ∧
      3 * U.card <
        4 * (iteratedBall G U {r₀} (t + 1) \ iteratedBall G U {r₀} (t - 1)).card) := by
  let S_idx := (Finset.Iic U.card).filter
    (fun n => U.card ≤ 8 * (iteratedBall G U {r₀} n).card)
  have hS_ne : S_idx.Nonempty := by
    refine ⟨U.card, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (le_refl _), ?_⟩⟩
    omega
  let t := S_idx.min' hS_ne
  have ht_mem : t ∈ S_idx := Finset.min'_mem S_idx hS_ne
  obtain ⟨ht_Iic, ht_ge⟩ := Finset.mem_filter.mp ht_mem
  have ht_le : t ≤ U.card := Finset.mem_Iic.mp ht_Iic
  have hball0 : 8 * (iteratedBall G U {r₀} 0).card < U.card := by
    have h01 : (iteratedBall G U {r₀} 0).card ≤ (iteratedBall G U {r₀} 1).card :=
      Finset.card_le_card (iteratedBall_succ_superset G U {r₀} 0)
    omega
  have ht_ge2 : 2 ≤ t := by
    by_contra hlt2
    rcases (by omega : t = 0 ∨ t = 1) with ht0 | ht1
    · rw [ht0] at ht_ge; omega
    · rw [ht1] at ht_ge; omega
  have ht_prev_lt : 8 * (iteratedBall G U {r₀} (t - 1)).card < U.card := by
    by_contra hge
    push Not at hge
    have hmem_prev : t - 1 ∈ S_idx :=
      Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hge⟩
    have hmin_le : t ≤ t - 1 := Finset.min'_le S_idx (t - 1) hmem_prev
    omega
  let R := U \ iteratedBall G U {r₀} (t + 1)
  by_cases hR_big : U.card ≤ 8 * R.card
  · left
    exact ⟨iteratedBall G U {r₀} t, R,
      iteratedBall_subset G U {r₀} t, Finset.sdiff_subset,
      ht_ge, hR_big, isAnticompletePair_iteratedBall_sdiff_succ G U {r₀} t⟩
  · right
    push Not at hR_big
    let B_lo := iteratedBall G U {r₀} (t - 1)
    let B_hi := iteratedBall G U {r₀} (t + 1)
    have hlo_sub_hi : B_lo ⊆ B_hi := iteratedBall_mono G U {r₀} (by omega)
    have hhi_sub_U : B_hi ⊆ U := iteratedBall_subset G U {r₀} (t + 1)
    have hcard_hi : (B_hi \ B_lo).card = B_hi.card - B_lo.card :=
      Finset.card_sdiff_of_subset hlo_sub_hi
    have hcard_R : R.card = U.card - B_hi.card :=
      Finset.card_sdiff_of_subset hhi_sub_U
    have hBhi_le_U : B_hi.card ≤ U.card := Finset.card_le_card hhi_sub_U
    have hBlo_le_Bhi : B_lo.card ≤ B_hi.card := Finset.card_le_card hlo_sub_hi
    refine ⟨t, ht_ge2, ht_le, ht_prev_lt, hR_big, ?_⟩
    dsimp only [B_lo, B_hi, R] at *
    omega

/-- Reusable `6`-vertex chordless-cycle contradiction helper for `InducedFree (cycleGraph 6) G`. -/
theorem not_inducedCycleSix_of_inducedFree_cycleGraph_six
    {V : Type*} {G : SimpleGraph V} (hfree : InducedFree (cycleGraph 6) G)
    {x₀ x₁ x₂ x₃ x₄ x₅ : V}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃)
    (h34 : G.Adj x₃ x₄) (h45 : G.Adj x₄ x₅) (h50 : G.Adj x₅ x₀)
    (hn02 : ¬ G.Adj x₀ x₂) (hn03 : ¬ G.Adj x₀ x₃) (hn04 : ¬ G.Adj x₀ x₄)
    (hn13 : ¬ G.Adj x₁ x₃) (hn14 : ¬ G.Adj x₁ x₄) (hn15 : ¬ G.Adj x₁ x₅)
    (hn24 : ¬ G.Adj x₂ x₄) (hn25 : ¬ G.Adj x₂ x₅) (hn35 : ¬ G.Adj x₃ x₅) :
    False := by
  let f : Fin 6 → V := ![x₀, x₁, x₂, x₃, x₄, x₅]
  have emb : cycleGraph 6 ↪g G :=
    embedding_cycleGraph_six_of_spec f (by
      intro i j hij
      revert hij
      fin_cases i <;> fin_cases j <;> intro hij
      all_goals try exact absurd hij (by decide)
      all_goals dsimp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
      · exact ⟨fun _ => by decide, fun _ => h01⟩
      · exact ⟨fun h => (hn02 h).elim, fun h => absurd h (by decide)⟩
      · exact ⟨fun h => (hn03 h).elim, fun h => absurd h (by decide)⟩
      · exact ⟨fun h => (hn04 h).elim, fun h => absurd h (by decide)⟩
      · exact ⟨fun _ => by decide, fun _ => h50.symm⟩
      · exact ⟨fun _ => by decide, fun _ => h12⟩
      · exact ⟨fun h => (hn13 h).elim, fun h => absurd h (by decide)⟩
      · exact ⟨fun h => (hn14 h).elim, fun h => absurd h (by decide)⟩
      · exact ⟨fun h => (hn15 h).elim, fun h => absurd h (by decide)⟩
      · exact ⟨fun _ => by decide, fun _ => h23⟩
      · exact ⟨fun h => (hn24 h).elim, fun h => absurd h (by decide)⟩
      · exact ⟨fun h => (hn25 h).elim, fun h => absurd h (by decide)⟩
      · exact ⟨fun _ => by decide, fun _ => h34⟩
      · exact ⟨fun h => (hn35 h).elim, fun h => absurd h (by decide)⟩
      · exact ⟨fun _ => by decide, fun _ => h45⟩)
  exact hfree.false emb

/-- **BFS Cross-Layer Shortest-Path Induced-`P_5` Common-Neighbor Exclusion**:
Any `5`-step BFS chain `v_d ∈ bfsLayer G U S d` (`d = 0..4`) with consecutive `G`-adjacencies
`G.Adj v₀ v₁, G.Adj v₁ v₂, G.Adj v₂ v₃, G.Adj v₃ v₄` is automatically chordless (an induced `P_5`),
so under `InducedFree (cycleGraph 6) G`, no vertex `w : V` non-adjacent to `{v₁, v₂, v₃}` can be
adjacent to both `v₀` and `v₄`. -/
theorem bfs_shortestPath_inducedP5_no_common_neighbor_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U S : Finset V} {v₀ v₁ v₂ v₃ v₄ w : V}
    (hv₀ : v₀ ∈ bfsLayer G U S 0)
    (hv₁ : v₁ ∈ bfsLayer G U S 1)
    (hv₂ : v₂ ∈ bfsLayer G U S 2)
    (hv₃ : v₃ ∈ bfsLayer G U S 3)
    (hv₄ : v₄ ∈ bfsLayer G U S 4)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (hnw1 : ¬ G.Adj w v₁) (hnw2 : ¬ G.Adj w v₂) (hnw3 : ¬ G.Adj w v₃) :
    ¬ (G.Adj w v₀ ∧ G.Adj w v₄) := by
  rintro ⟨hw0, hw4⟩
  exact not_inducedCycleSix_of_inducedFree_cycleGraph_six hfree
    h01 h12 h23 h34 hw4.symm hw0
    (not_adj_of_bfsLayer_gap G (by omega) hv₀ hv₂)
    (not_adj_of_bfsLayer_gap G (by omega) hv₀ hv₃)
    (not_adj_of_bfsLayer_gap G (by omega) hv₀ hv₄)
    (not_adj_of_bfsLayer_gap G (by omega) hv₁ hv₃)
    (not_adj_of_bfsLayer_gap G (by omega) hv₁ hv₄)
    (fun h => hnw1 h.symm)
    (not_adj_of_bfsLayer_gap G (by omega) hv₂ hv₄)
    (fun h => hnw2 h.symm)
    (fun h => hnw3 h.symm)

/-- **BFS Layer-2 Private-Fiber External Bridge Exclusion**:
Around any root `r₀ ∈ U`, if `y₁, y₂ ∈ bfsLayer G U {r₀} 1` are non-adjacent (`¬ G.Adj y₁ y₂`) and
`z₁, z₂ ∈ bfsLayer G U {r₀} 2` are private `L_2`-neighbors (`G.Adj y₁ z₁`, `¬ G.Adj y₂ z₁`,
`G.Adj y₂ z₂`, `¬ G.Adj y₁ z₂`) with `¬ G.Adj z₁ z₂`, then **no vertex `q ∈ U \ iteratedBall G U {r₀} 2`
at distance `≥ 3` from `r₀` can be adjacent to both `z₁` and `z₂`** (all three non-adjacencies
`¬ G.Adj q r₀`, `¬ G.Adj q y₁`, `¬ G.Adj q y₂` follow automatically from `q ∉ B_2(r₀)`!). -/
theorem bfs_layerTwo_no_external_twoBridge_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} {r₀ y₁ y₂ z₁ z₂ q : V} (hr₀ : r₀ ∈ U)
    (hy₁ : y₁ ∈ bfsLayer G U {r₀} 1) (hy₂ : y₂ ∈ bfsLayer G U {r₀} 1)
    (hny12 : ¬ G.Adj y₁ y₂)
    (hz₁ : z₁ ∈ bfsLayer G U {r₀} 2) (hz₂ : z₂ ∈ bfsLayer G U {r₀} 2)
    (hy1z1 : G.Adj y₁ z₁) (hny2z1 : ¬ G.Adj y₂ z₁)
    (hy2z2 : G.Adj y₂ z₂) (hny1z2 : ¬ G.Adj y₁ z₂)
    (hnz12 : ¬ G.Adj z₁ z₂)
    (hq : q ∈ U \ iteratedBall G U {r₀} 2) :
    ¬ (G.Adj q z₁ ∧ G.Adj q z₂) := by
  rintro ⟨hqz1, hqz2⟩
  obtain ⟨hqU, hq_notB2⟩ := Finset.mem_sdiff.mp hq
  have hr₀_L0 : r₀ ∈ bfsLayer G U {r₀} 0 :=
    Finset.mem_inter.mpr ⟨Finset.mem_singleton_self r₀, hr₀⟩
  have hry1 : G.Adj r₀ y₁ := by
    obtain ⟨hy1B1, hy1_notB0⟩ := Finset.mem_sdiff.mp hy₁
    rcases Finset.mem_union.mp hy1B1 with hB0 | hflt
    · exact (hy1_notB0 hB0).elim
    · obtain ⟨_, u, huB0, hadj⟩ := Finset.mem_filter.mp hflt
      rw [Finset.mem_singleton.mp (Finset.mem_inter.mp huB0).1] at hadj
      exact hadj
  have hry2 : G.Adj r₀ y₂ := by
    obtain ⟨hy2B1, hy2_notB0⟩ := Finset.mem_sdiff.mp hy₂
    rcases Finset.mem_union.mp hy2B1 with hB0 | hflt
    · exact (hy2_notB0 hB0).elim
    · obtain ⟨_, u, huB0, hadj⟩ := Finset.mem_filter.mp hflt
      rw [Finset.mem_singleton.mp (Finset.mem_inter.mp huB0).1] at hadj
      exact hadj
  have hnr_z1 : ¬ G.Adj r₀ z₁ := not_adj_of_bfsLayer_gap G (by omega) hr₀_L0 hz₁
  have hnr_z2 : ¬ G.Adj r₀ z₂ := not_adj_of_bfsLayer_gap G (by omega) hr₀_L0 hz₂
  have hnq_r : ¬ G.Adj r₀ q := by
    intro hadj
    have hqB1 : q ∈ iteratedBall G U {r₀} 1 :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqU, r₀, hr₀_L0, hadj⟩)
    exact hq_notB2 (iteratedBall_succ_superset G U {r₀} 1 hqB1)
  have hnq_y1 : ¬ G.Adj y₁ q := by
    intro hadj
    have hy1B1 : y₁ ∈ iteratedBall G U {r₀} 1 := bfsLayer_subset_iteratedBall G U {r₀} 1 hy₁
    exact hq_notB2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqU, y₁, hy1B1, hadj⟩))
  have hnq_y2 : ¬ G.Adj y₂ q := by
    intro hadj
    have hy2B1 : y₂ ∈ iteratedBall G U {r₀} 1 := bfsLayer_subset_iteratedBall G U {r₀} 1 hy₂
    exact hq_notB2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqU, y₂, hy2B1, hadj⟩))
  exact not_inducedCycleSix_of_inducedFree_cycleGraph_six hfree
    hry1 hy1z1 hqz1.symm hqz2 hy2z2.symm hry2.symm
    hnr_z1 hnq_r hnr_z2
    hnq_y1 hny1z2 hny12
    hnz12 (fun h => hny2z1 h.symm)
    (fun h => hnq_y2 h.symm)

/-! ## Part 2: Macroscopic Density Dichotomy Across `hardConflictGraph` and `H_mid ∪ (modConflictGraph)ᶜ` -/

section ClassicalQuotientSection

open Classical

/-- **Global `G`-Edge Sparsity of the Transversal Union When `hardConflictGraph` Covers `≥ 255 / 256`
of All Block Pairs**:
If `J : Fin T → Finset V` is a pairwise-disjoint family of `k`-independent sets (`1 ≤ k`) in an
`InducedFree (cycleGraph 6)` graph `G`, and the ordered non-edges of `hardConflictGraph G k J`
satisfy `256 * nonHardPairs.card ≤ T ^ 2`, then `U_J := Finset.univ.biUnion J` satisfies
`128 * (∑ u ∈ U_J, (U_J.filter (fun w => G.Adj u w)).card) ≤ U_J.card ^ 2`. -/
theorem orderedEdges_biUnion_le_of_sparse_nonHard
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {T k : ℕ} (hk : 1 ≤ k)
    (J : Fin T → Finset V)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hJ_ind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hJ_card : ∀ t : Fin T, (J t).card = k)
    (hsparse_nonHard :
      256 * (((Finset.univ : Finset (Fin T)).offDiag).filter
        (fun p : Fin T × Fin T => ¬ (hardConflictGraph G k J).Adj p.1 p.2)).card ≤ T ^ 2) :
    let U_J := (Finset.univ : Finset (Fin T)).biUnion J
    128 * (∑ u ∈ U_J, (U_J.filter (fun w => G.Adj u w)).card) ≤ U_J.card ^ 2 := by
  intro U_J
  have hU_card : U_J.card = T * k := by
    rw [Finset.card_biUnion hdisj]
    simp [hJ_card]
  have hsum_eq := sum_orderedEdges_biUnion_indepBlocks_eq G (Finset.univ : Finset (Fin T))
    J hdisj hJ_ind
  change ∑ u ∈ U_J, (U_J.filter (fun w => G.Adj u w)).card = _ at hsum_eq
  let OD := (Finset.univ : Finset (Fin T)).offDiag
  let hardP := OD.filter (fun p => (hardConflictGraph G k J).Adj p.1 p.2)
  let nonHardP := OD.filter (fun p => ¬ (hardConflictGraph G k J).Adj p.1 p.2)
  have hsplit : OD.sum (fun p => bipEdges G (J p.1) (J p.2)) =
      hardP.sum (fun p => bipEdges G (J p.1) (J p.2)) +
      nonHardP.sum (fun p => bipEdges G (J p.1) (J p.2)) := by
    dsimp only [hardP, nonHardP]
    exact (Finset.sum_filter_add_sum_filter_not OD
      (fun p => (hardConflictGraph G k J).Adj p.1 p.2)
      (fun p => bipEdges G (J p.1) (J p.2))).symm
  have hhard_le : 256 * hardP.sum (fun p => bipEdges G (J p.1) (J p.2)) ≤ T ^ 2 * k ^ 2 := by
    have h1 : 256 * hardP.sum (fun p => bipEdges G (J p.1) (J p.2)) =
        hardP.sum (fun p => 256 * bipEdges G (J p.1) (J p.2)) := by
      rw [Finset.mul_sum]
    have h2 : hardP.sum (fun p => 256 * bipEdges G (J p.1) (J p.2)) ≤
        hardP.sum (fun _ => k ^ 2) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hadj := (Finset.mem_filter.mp hp).2
      exact (bipEdges_lt_of_hardConflictGraph_adj_of_inducedFree_cycleGraph_six
        hfree hk J hdisj hJ_ind hJ_card hadj).le
    have hcard_le : hardP.card ≤ T ^ 2 := by
      calc hardP.card ≤ OD.card := Finset.card_le_card (Finset.filter_subset _ OD)
        _ = T * T - T := by simp [OD, Finset.offDiag_card]
        _ ≤ T * T := Nat.sub_le _ _
        _ = T ^ 2 := (sq T).symm
    calc 256 * hardP.sum (fun p => bipEdges G (J p.1) (J p.2))
        ≤ hardP.sum (fun _ => k ^ 2) := h1.le.trans h2
      _ = hardP.card * k ^ 2 := by simp
      _ ≤ T ^ 2 * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hcard_le
  have hnonHard_le :
      256 * nonHardP.sum (fun p => bipEdges G (J p.1) (J p.2)) ≤ T ^ 2 * k ^ 2 := by
    have hpt : ∀ p ∈ nonHardP, bipEdges G (J p.1) (J p.2) ≤ k ^ 2 := by
      intro p _
      calc bipEdges G (J p.1) (J p.2)
          = ∑ x ∈ J p.1, ((J p.2).filter (fun y => G.Adj x y)).card := rfl
        _ ≤ ∑ _x ∈ J p.1, (J p.2).card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_le_card (Finset.filter_subset _ _))
        _ = (J p.1).card * (J p.2).card := by simp
        _ = k ^ 2 := by rw [hJ_card p.1, hJ_card p.2, sq]
    have h1 : nonHardP.sum (fun p => bipEdges G (J p.1) (J p.2)) ≤ nonHardP.card * k ^ 2 := by
      calc nonHardP.sum (fun p => bipEdges G (J p.1) (J p.2))
          ≤ nonHardP.sum (fun _ => k ^ 2) := Finset.sum_le_sum hpt
        _ = nonHardP.card * k ^ 2 := by simp
    calc 256 * nonHardP.sum (fun p => bipEdges G (J p.1) (J p.2))
        ≤ 256 * (nonHardP.card * k ^ 2) := Nat.mul_le_mul_left 256 h1
      _ = (256 * nonHardP.card) * k ^ 2 := by ring
      _ ≤ T ^ 2 * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hsparse_nonHard
  rw [hsum_eq, hU_card]
  change 128 * OD.sum (fun p => bipEdges G (J p.1) (J p.2)) ≤ (T * k) ^ 2
  rw [hsplit]
  have h256_tot :
      256 * (hardP.sum (fun p => bipEdges G (J p.1) (J p.2)) +
             nonHardP.sum (fun p => bipEdges G (J p.1) (J p.2))) ≤ 2 * (T * k) ^ 2 := by
    calc 256 * (hardP.sum (fun p => bipEdges G (J p.1) (J p.2)) +
                nonHardP.sum (fun p => bipEdges G (J p.1) (J p.2)))
        = 256 * hardP.sum (fun p => bipEdges G (J p.1) (J p.2)) +
          256 * nonHardP.sum (fun p => bipEdges G (J p.1) (J p.2)) := by ring
      _ ≤ T ^ 2 * k ^ 2 + T ^ 2 * k ^ 2 := Nat.add_le_add hhard_le hnonHard_le
      _ = 2 * (T * k) ^ 2 := by ring
  omega

/-- **Markov Bounded-`G`-Degree Strict Half-Core (`max deg_{U'} < |U'| / 32`)**:
If a nonempty finite vertex set `U₀` satisfies
`128 * (∑ u ∈ U₀, (U₀.filter (fun w => G.Adj u w)).card) ≤ U₀.card ^ 2`, then
`U' := U₀.filter (fun u => 64 * (U₀.filter (fun w => G.Adj u w)).card ≤ U₀.card)` satisfies
`U' ⊆ U₀`, `U₀.card < 2 * U'.card`, and
`∀ u ∈ U', 32 * (U'.filter (fun w => G.Adj u w)).card < U'.card`. -/
theorem exists_boundedDeg_halfCore_of_sparse_orderedEdges
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U₀ : Finset V} (hU₀ : U₀.Nonempty)
    (hsparse : 128 * (∑ u ∈ U₀, (U₀.filter (fun w => G.Adj u w)).card) ≤ U₀.card ^ 2) :
    ∃ U' ⊆ U₀,
      U₀.card < 2 * U'.card ∧
      ∀ u ∈ U', 32 * (U'.filter (fun w => G.Adj u w)).card < U'.card := by
  let deg₀ : V → ℕ := fun u => (U₀.filter (fun w => G.Adj u w)).card
  let U' := U₀.filter (fun u => 64 * deg₀ u ≤ U₀.card)
  let Bad := U₀.filter (fun u => ¬ 64 * deg₀ u ≤ U₀.card)
  have hpart : U'.card + Bad.card = U₀.card :=
    Finset.card_filter_add_card_filter_not _
  have hBad_sum : Bad.card * (U₀.card + 1) ≤ 64 * ∑ u ∈ U₀, deg₀ u := by
    have hsub : Bad ⊆ U₀ := Finset.filter_subset _ U₀
    calc Bad.card * (U₀.card + 1)
        = ∑ _u ∈ Bad, (U₀.card + 1) := by simp
      _ ≤ ∑ u ∈ Bad, (64 * deg₀ u) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have hgt := (Finset.mem_filter.mp hu).2
          omega
      _ ≤ ∑ u ∈ U₀, (64 * deg₀ u) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = 64 * ∑ u ∈ U₀, deg₀ u := by rw [← Finset.mul_sum]
  have h2Bad_lt : 2 * Bad.card < U₀.card := by
    by_contra hge
    push Not at hge
    have hU₀_pos : 1 ≤ U₀.card := hU₀.card_pos
    have h1 : U₀.card * (U₀.card + 1) ≤ (2 * Bad.card) * (U₀.card + 1) :=
      Nat.mul_le_mul_right _ hge
    have h2 : (2 * Bad.card) * (U₀.card + 1) ≤ 128 * ∑ u ∈ U₀, deg₀ u := by
      calc (2 * Bad.card) * (U₀.card + 1)
          = 2 * (Bad.card * (U₀.card + 1)) := by ring
        _ ≤ 2 * (64 * ∑ u ∈ U₀, deg₀ u) := Nat.mul_le_mul_left 2 hBad_sum
        _ = 128 * ∑ u ∈ U₀, deg₀ u := by ring
    have h3 : U₀.card * (U₀.card + 1) ≤ U₀.card ^ 2 := (h1.trans h2).trans hsparse
    nlinarith
  have hhalf : U₀.card < 2 * U'.card := by omega
  refine ⟨U', Finset.filter_subset _ U₀, hhalf, fun u hu => ?_⟩
  have hu_le : 64 * deg₀ u ≤ U₀.card := (Finset.mem_filter.mp hu).2
  have hdeg_mono : (U'.filter (fun w => G.Adj u w)).card ≤ deg₀ u :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ U₀))
  have h64 : 64 * (U'.filter (fun w => G.Adj u w)).card ≤ U₀.card :=
    (Nat.mul_le_mul_left 64 hdeg_mono).trans hu_le
  omega

/-- **Dense-`hardConflictGraph` Dichotomy: Local `(1 / 64)`-Anticomplete Pure Pair vs. Connected
Two-Layer BFS Core (`t ≥ 2`)**:
Whenever `256 ≤ W.card`, `J : Fin T → Finset V` covers `> 1 / 4` of `W`
(`W.card < 4 * (Finset.univ.biUnion J).card`), and `256 * |nonHardPairs| ≤ T ^ 2`, **either**:
1. `W` contains a local `(1 / 64)`-anticomplete pure pair `A, B ⊆ W` (`W.card ≤ 64 * A.card`,
   `W.card ≤ 64 * B.card`, `IsAnticompletePair G A B`), **or**
2. `Finset.univ.biUnion J` contains a bounded-`G`-degree half-core `U'` (`W.card < 8 * U'.card`,
   `∀ u ∈ U', 32 * deg_{U'}(u) < U'.card`) with a single giant connected component `C_star ⊆ U'`
   (`7 * U'.card < 8 * C_star.card`) such that from **every** root `r₀ ∈ C_star`, `> 3 / 4` of `U'`
   concentrates into two consecutive BFS shells `L_t(r₀) ∪ L_{t+1}(r₀)` at some depth **`t ≥ 2`**. -/
theorem dense_hardConflict_anticompletePurePair_or_twoLayerBfs
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} (hW256 : 256 ≤ W.card)
    {T k : ℕ} (hk : 1 ≤ k)
    (J : Fin T → Finset V)
    (hJW : ∀ t : Fin T, J t ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hJ_ind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hJ_card : ∀ t : Fin T, (J t).card = k)
    (hW_cov : W.card < 4 * ((Finset.univ : Finset (Fin T)).biUnion J).card)
    (hsparse_nonHard :
      256 * (((Finset.univ : Finset (Fin T)).offDiag).filter
        (fun p : Fin T × Fin T => ¬ (hardConflictGraph G k J).Adj p.1 p.2)).card ≤ T ^ 2) :
    (∃ A B : Finset V, A ⊆ W ∧ B ⊆ W ∧
      W.card ≤ 64 * A.card ∧ W.card ≤ 64 * B.card ∧ IsAnticompletePair G A B) ∨
    (∃ U' C_star : Finset V,
      C_star ⊆ U' ∧ U' ⊆ (Finset.univ : Finset (Fin T)).biUnion J ∧
      W.card < 8 * U'.card ∧ 7 * U'.card < 8 * C_star.card ∧
      (∀ u ∈ U', 32 * (U'.filter (fun w => G.Adj u w)).card < U'.card) ∧
      IsAnticompletePair G C_star (U' \ C_star) ∧
      ∀ r₀ ∈ C_star, ∃ t : ℕ, 2 ≤ t ∧ t ≤ U'.card ∧
        8 * (iteratedBall G U' {r₀} (t - 1)).card < U'.card ∧
        8 * (U' \ iteratedBall G U' {r₀} (t + 1)).card < U'.card ∧
        3 * U'.card <
          4 * (iteratedBall G U' {r₀} (t + 1) \ iteratedBall G U' {r₀} (t - 1)).card) := by
  let U_J := (Finset.univ : Finset (Fin T)).biUnion J
  have hUJ_W : U_J ⊆ W := Finset.biUnion_subset.mpr (fun t _ => hJW t)
  have hW_cov_UJ : W.card < 4 * U_J.card := hW_cov
  have hUJ_ne : U_J.Nonempty := Finset.card_pos.mp (by omega)
  have h128 := orderedEdges_biUnion_le_of_sparse_nonHard hfree hk J hdisj hJ_ind hJ_card
    hsparse_nonHard
  obtain ⟨U', hU'_UJ, hU'_half, hU'_deg⟩ :=
    exists_boundedDeg_halfCore_of_sparse_orderedEdges G hUJ_ne h128
  have hU'_W : U' ⊆ W := hU'_UJ.trans hUJ_W
  have hW_lt_8U' : W.card < 8 * U'.card := by omega
  have hU'_gt32 : 32 < U'.card := by omega
  have hU'_ge8 : 8 ≤ U'.card := by omega
  have hball1_small : ∀ r₀ ∈ U', 8 * (iteratedBall G U' {r₀} 1).card < U'.card := by
    intro r₀ hr₀
    have hB0_eq : iteratedBall G U' {r₀} 0 = {r₀} := by
      ext z
      simp only [iteratedBall, Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hr₀⟩⟩
    have hB1_sub : iteratedBall G U' {r₀} 1 ⊆ {r₀} ∪ U'.filter (fun w => G.Adj r₀ w) := by
      intro w hw
      change w ∈ iteratedBall G U' {r₀} 0 ∪ _ at hw
      rw [hB0_eq] at hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact Finset.mem_union_left _ h1
      · obtain ⟨hwU', u, hu, hadj⟩ := Finset.mem_filter.mp h2
        rw [Finset.mem_singleton.mp hu] at hadj
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwU', hadj⟩)
    have hB1_le : (iteratedBall G U' {r₀} 1).card ≤ 1 + (U'.filter (fun w => G.Adj r₀ w)).card := by
      calc (iteratedBall G U' {r₀} 1).card
          ≤ ({r₀} ∪ U'.filter (fun w => G.Adj r₀ w)).card := Finset.card_le_card hB1_sub
        _ ≤ ({r₀} : Finset V).card + (U'.filter (fun w => G.Adj r₀ w)).card :=
            Finset.card_union_le _ _
        _ = 1 + (U'.filter (fun w => G.Adj r₀ w)).card := by simp
    have hdeg32 := hU'_deg r₀ hr₀
    omega
  rcases anticompletePair_or_giantComponent G hU'_ge8 with
    ⟨A, B, hAU', hBU', hA8, hB8, hanti⟩ |
    ⟨C_star, hCU', hC_giant, hC_anti, hC_comp⟩
  · left
    exact ⟨A, B, hAU'.trans hU'_W, hBU'.trans hU'_W, by omega, by omega, hanti⟩
  · by_cases hcut : ∃ A B : Finset V, A ⊆ U' ∧ B ⊆ U' ∧
        U'.card ≤ 8 * A.card ∧ U'.card ≤ 8 * B.card ∧ IsAnticompletePair G A B
    · left
      obtain ⟨A, B, hAU', hBU', hA8, hB8, hanti⟩ := hcut
      exact ⟨A, B, hAU'.trans hU'_W, hBU'.trans hU'_W, by omega, by omega, hanti⟩
    · right
      refine ⟨U', C_star, hCU', hU'_UJ, hW_lt_8U', hC_giant, hU'_deg, hC_anti, ?_⟩
      intro r₀ hr₀
      have hr₀U' : r₀ ∈ U' := hCU' hr₀
      have hgiant_r₀ : 7 * U'.card < 8 * (iteratedBall G U' {r₀} U'.card).card := by
        rw [hC_comp r₀ hr₀]
        exact hC_giant
      rcases bfs_anticompletePair_or_twoLayer_concentration G hU'_ge8 hr₀U'
          (hball1_small r₀ hr₀U') hgiant_r₀ with
        hpair | htwo
      · exact (hcut hpair).elim
      · exact htwo

/-- **Positive-Density Non-Hard Zone (`H_mid ∪ (modConflictGraph)ᶜ`) Hub-Cluster Pinning Theorem**:
Whenever `T ^ 2 < 256 * |nonHardPairs|` (`1 ≤ T`, `1 ≤ k`), double-counting the uniform
`c_c4 * k × c_c4 * k` complete pairs (`c_c4 = 1 / (2 * 10 ^ 24)`) across `(hardConflictGraph G k J)ᶜ`
pins:
* a quotient hub block `u₀ : Fin T` whose `(hardConflictGraph G k J)ᶜ`-neighborhood `N_good`
  satisfies `T < 256 * N_good.card`,
* a heavy `(c_c4 / 2) * k` core `A_hub ⊆ J u₀` of vertices each complete to sub-blocks in at least
  `(c_c4 / 2) * N_good.card` blocks of `N_good`, and
* a single optimal hub vertex `x₀ ∈ J u₀` together with a macroscopic cluster `S_good ⊆ N_good`
  (`c_c4 * N_good.card ≤ S_good.card`, so `(c_c4 / 256) * T < S_good.card`) and pairwise-disjoint
  `≥ c_c4 * k`-independent sub-blocks `B_sub v ⊆ J v` (`v ∈ S_good`) **all contained inside `x₀`'s
  `G`-neighborhood `W.filter (G.Adj x₀ ·)`**, yielding both `(c_c4 ^ 2 / 256) * T * k < |(S_good.biUnion B_sub)|`
  and `1 + subCliqueNum G (S_good.biUnion B_sub) ≤ subCliqueNum G W`. -/
theorem positiveDensity_nonHard_hub_cluster_pinning_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V}
    {T k : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k)
    (J : Fin T → Finset V)
    (hJW : ∀ t : Fin T, J t ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hJ_ind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hJ_card : ∀ t : Fin T, (J t).card = k)
    (hdense_nonHard :
      T ^ 2 < 256 * (((Finset.univ : Finset (Fin T)).offDiag).filter
        (fun p : Fin T × Fin T => ¬ (hardConflictGraph G k J).Adj p.1 p.2)).card) :
    let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
    ∃ (u₀ : Fin T) (x₀ : V) (A_hub : Finset V) (S_good : Finset (Fin T))
      (B_sub : Fin T → Finset V),
      x₀ ∈ J u₀ ∧ A_hub ⊆ J u₀ ∧ u₀ ∉ S_good ∧
      (c_c4 / 2) * (k : ℝ) ≤ (A_hub.card : ℝ) ∧
      (c_c4 / 256) * (T : ℝ) < (S_good.card : ℝ) ∧
      (∀ v ∈ S_good, ¬ (hardConflictGraph G k J).Adj u₀ v ∧
        B_sub v ⊆ J v ∧ (B_sub v).Nonempty ∧
        c_c4 * (k : ℝ) ≤ ((B_sub v).card : ℝ) ∧
        B_sub v ⊆ W.filter (fun w => G.Adj x₀ w)) ∧
      (c_c4 ^ (2 : ℕ) / 256) * ((T * k : ℕ) : ℝ) < ((S_good.biUnion B_sub).card : ℝ) ∧
      1 + subCliqueNum G (S_good.biUnion B_sub) ≤ subCliqueNum G W := by
  intro c_c4
  have hc_pos : 0 < c_c4 := by dsimp only [c_c4]; positivity
  let nonHardP := (Finset.univ : Finset (Fin T)).offDiag.filter
    (fun p => ¬ (hardConflictGraph G k J).Adj p.1 p.2)
  let N_fn : Fin T → Finset (Fin T) := fun u =>
    (Finset.univ.erase u).filter (fun v => ¬ (hardConflictGraph G k J).Adj u v)
  -- Express `nonHardP.card = ∑ u : Fin T, (N_fn u).card`
  have hsum_N : nonHardP.card = ∑ u : Fin T, (N_fn u).card := by
    let rowMap : Fin T → Finset (Fin T × Fin T) := fun u =>
      (N_fn u).image (fun v => (u, v))
    have hbij : nonHardP = (Finset.univ : Finset (Fin T)).biUnion rowMap := by
      ext ⟨u, v⟩
      simp only [nonHardP, rowMap, N_fn, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
        true_and, and_true, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨hne, hnh⟩
        exact ⟨u, v, ⟨hne.symm, hnh⟩, rfl, rfl⟩
      · rintro ⟨u', v', ⟨hne, hnh⟩, rfl, rfl⟩
        exact ⟨hne.symm, hnh⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun u _ => ?_)
      exact Finset.card_image_of_injective (N_fn u) (fun _ _ h => (Prod.mk.inj h).2)
    · intro u₁ _ u₂ _ hne
      change Disjoint (rowMap u₁) (rowMap u₂)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨v₁, _, hp1_eq⟩ := Finset.mem_image.mp hp1
      obtain ⟨v₂, _, hp2_eq⟩ := Finset.mem_image.mp hp2
      exact hne ((Prod.mk.inj (hp1_eq.trans hp2_eq.symm)).1)
  -- Pigeonhole a hub block `u₀ : Fin T` with `T < 256 * (N_fn u₀).card`
  have hdense_nh : T ^ 2 < 256 * nonHardP.card := hdense_nonHard
  have hex_u₀ : ∃ u₀ : Fin T, T < 256 * (N_fn u₀).card := by
    by_contra hno
    push Not at hno
    have hle : 256 * nonHardP.card ≤ T ^ 2 := by
      rw [hsum_N, Finset.mul_sum]
      calc ∑ u : Fin T, 256 * (N_fn u).card
          ≤ ∑ _u : Fin T, T := Finset.sum_le_sum (fun u _ => hno u)
        _ = T * T := by simp
        _ = T ^ 2 := (sq T).symm
    omega
  obtain ⟨u₀, hu₀_deg⟩ := hex_u₀
  let N_good := N_fn u₀
  have hT_lt_256Ng : T < 256 * N_good.card := hu₀_deg
  have hNg_pos : 1 ≤ N_good.card := by omega
  have hNg_pos_r : (0 : ℝ) < (N_good.card : ℝ) := Nat.cast_pos.mpr hNg_pos
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  -- Choose `(A_sub v, B_sub v)` uniformly for every `v ∈ N_good` (and dummy `∅` outside)
  have hex_pair : ∀ v : Fin T,
      ∃ A' B' : Finset V,
        (v ∈ N_good →
          A' ⊆ J u₀ ∧ B' ⊆ J v ∧ A'.Nonempty ∧ B'.Nonempty ∧
          c_c4 * (k : ℝ) ≤ (A'.card : ℝ) ∧ c_c4 * (k : ℝ) ≤ (B'.card : ℝ) ∧
          IsCompletePair G A' B') := by
    intro v
    by_cases hv : v ∈ N_good
    · obtain ⟨hv_er, hnh⟩ := Finset.mem_filter.mp hv
      have huv : u₀ ≠ v := (Finset.mem_erase.mp hv_er).1.symm
      obtain ⟨A', hA', B', hB', hAne, hBne, hAc, hBc, _, hcp⟩ :=
        every_nonHardEdge_has_linear_completePair_of_inducedFree_cycleGraph_six
          hfree hk J hdisj hJ_ind hJ_card huv hnh
      exact ⟨A', B', fun _ => ⟨hA', hB', hAne, hBne, hAc, hBc, hcp⟩⟩
    · exact ⟨∅, ∅, fun h => (hv h).elim⟩
  choose A_sub B_sub hpair_spec using hex_pair
  -- Double-count `{(x, v) ∈ J u₀ × N_good | x ∈ A_sub v}`
  let deg_x : V → ℕ := fun x => (N_good.filter (fun v => x ∈ A_sub v)).card
  have hdouble : (∑ x ∈ J u₀, deg_x x) = ∑ v ∈ N_good, (A_sub v).card := by
    have hL : ∀ x ∈ J u₀, deg_x x = ∑ v ∈ N_good, (if x ∈ A_sub v then 1 else 0) := by
      intro x _
      dsimp only [deg_x]
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hsub : A_sub v ⊆ J u₀ := (hpair_spec v hv).1
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  have hsum_ge : c_c4 * (k : ℝ) * (N_good.card : ℝ) ≤ (∑ x ∈ J u₀, (deg_x x : ℝ)) := by
    have hcast : (∑ x ∈ J u₀, (deg_x x : ℝ)) = ∑ v ∈ N_good, ((A_sub v).card : ℝ) := by
      exact_mod_cast hdouble
    rw [hcast]
    calc c_c4 * (k : ℝ) * (N_good.card : ℝ)
        = ∑ _v ∈ N_good, (c_c4 * (k : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ v ∈ N_good, ((A_sub v).card : ℝ) :=
            Finset.sum_le_sum (fun v hv => (hpair_spec v hv).2.2.2.2.1)
  -- Pick optimal `x₀ ∈ J u₀` maximizing `deg_x`
  have hJu₀_ne : (J u₀).Nonempty := Finset.card_pos.mp (by rw [hJ_card u₀]; exact hk)
  obtain ⟨x₀, hx₀J, hx₀_max⟩ := (J u₀).exists_max_image deg_x hJu₀_ne
  let S_good := N_good.filter (fun v => x₀ ∈ A_sub v)
  have hSg_ge : c_c4 * (N_good.card : ℝ) ≤ (S_good.card : ℝ) := by
    have hsum_le : (∑ x ∈ J u₀, (deg_x x : ℝ)) ≤ (k : ℝ) * (S_good.card : ℝ) := by
      calc (∑ x ∈ J u₀, (deg_x x : ℝ))
          ≤ ∑ _x ∈ J u₀, (deg_x x₀ : ℝ) :=
            Finset.sum_le_sum (fun x hx => by exact_mod_cast hx₀_max x hx)
        _ = ((J u₀).card : ℝ) * (S_good.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (k : ℝ) * (S_good.card : ℝ) := by rw [hJ_card u₀]
    have hmul : (k : ℝ) * (c_c4 * (N_good.card : ℝ)) ≤ (k : ℝ) * (S_good.card : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left hmul hk_pos_r
  -- Also extract the heavy Markov core `A_hub ⊆ J u₀` of size `≥ (c_c4 / 2) * k`
  let A_hub := (J u₀).filter (fun x => (c_c4 / 2) * (N_good.card : ℝ) ≤ (deg_x x : ℝ))
  have hAhub_ge : (c_c4 / 2) * (k : ℝ) ≤ (A_hub.card : ℝ) := by
    let A_low := (J u₀).filter (fun x => ¬ (c_c4 / 2) * (N_good.card : ℝ) ≤ (deg_x x : ℝ))
    have hsplit_hub : (∑ x ∈ J u₀, (deg_x x : ℝ)) =
        (∑ x ∈ A_hub, (deg_x x : ℝ)) + (∑ x ∈ A_low, (deg_x x : ℝ)) := by
      dsimp only [A_hub, A_low]
      exact (Finset.sum_filter_add_sum_filter_not (J u₀)
        (fun x => (c_c4 / 2) * (N_good.card : ℝ) ≤ (deg_x x : ℝ))
        (fun x => (deg_x x : ℝ))).symm
    have hhub_ub : (∑ x ∈ A_hub, (deg_x x : ℝ)) ≤ (A_hub.card : ℝ) * (N_good.card : ℝ) := by
      calc (∑ x ∈ A_hub, (deg_x x : ℝ))
          ≤ ∑ _x ∈ A_hub, (N_good.card : ℝ) := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ N_good)
        _ = (A_hub.card : ℝ) * (N_good.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlow_ub : (∑ x ∈ A_low, (deg_x x : ℝ)) ≤
        (k : ℝ) * ((c_c4 / 2) * (N_good.card : ℝ)) := by
      have h1 : (∑ x ∈ A_low, (deg_x x : ℝ)) ≤
          ∑ _x ∈ A_low, ((c_c4 / 2) * (N_good.card : ℝ)) := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        exact (not_le.mp (Finset.mem_filter.mp hx).2).le
      have hcard_low : (A_low.card : ℝ) ≤ (k : ℝ) := by
        rw [← hJ_card u₀]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ (J u₀))
      calc (∑ x ∈ A_low, (deg_x x : ℝ))
          ≤ (A_low.card : ℝ) * ((c_c4 / 2) * (N_good.card : ℝ)) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using h1
        _ ≤ (k : ℝ) * ((c_c4 / 2) * (N_good.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_low (by positivity)
    have hlow_ub2 : (∑ x ∈ A_low, (deg_x x : ℝ)) ≤
        ((c_c4 / 2) * (k : ℝ)) * (N_good.card : ℝ) := by
      calc (∑ x ∈ A_low, (deg_x x : ℝ))
          ≤ (k : ℝ) * ((c_c4 / 2) * (N_good.card : ℝ)) := hlow_ub
        _ = ((c_c4 / 2) * (k : ℝ)) * (N_good.card : ℝ) := by ring
    have hsum_ge2 : (2 * ((c_c4 / 2) * (k : ℝ))) * (N_good.card : ℝ) ≤
        (∑ x ∈ J u₀, (deg_x x : ℝ)) := by
      have heq : (2 * ((c_c4 / 2) * (k : ℝ))) * (N_good.card : ℝ) =
          c_c4 * (k : ℝ) * (N_good.card : ℝ) := by ring
      rw [heq]
      exact hsum_ge
    have hcomb : (N_good.card : ℝ) * ((c_c4 / 2) * (k : ℝ)) ≤
        (N_good.card : ℝ) * (A_hub.card : ℝ) := by
      linarith [hsum_ge2, hsplit_hub, hhub_ub, hlow_ub2]
    exact le_of_mul_le_mul_left hcomb hNg_pos_r
  have hT_lt_Ng : (T : ℝ) / 256 < (N_good.card : ℝ) := by
    rw [div_lt_iff₀ (by norm_num)]
    have : (T : ℝ) < 256 * (N_good.card : ℝ) := by exact_mod_cast hu₀_deg
    linarith
  have hSg_gt_T : (c_c4 / 256) * (T : ℝ) < (S_good.card : ℝ) := by
    have h1 : (c_c4 / 256) * (T : ℝ) < c_c4 * (N_good.card : ℝ) := by
      calc (c_c4 / 256) * (T : ℝ)
          = c_c4 * ((T : ℝ) / 256) := by ring
        _ < c_c4 * (N_good.card : ℝ) := mul_lt_mul_of_pos_left hT_lt_Ng hc_pos
    exact lt_of_lt_of_le h1 hSg_ge
  have hu₀_not_Sg : u₀ ∉ S_good := by
    intro hmem
    have hv_Ng := (Finset.mem_filter.mp hmem).1
    have hv_er := (Finset.mem_filter.mp hv_Ng).1
    exact (Finset.mem_erase.mp hv_er).1 rfl
  have hSg_props : ∀ v ∈ S_good, ¬ (hardConflictGraph G k J).Adj u₀ v ∧
      B_sub v ⊆ J v ∧ (B_sub v).Nonempty ∧
      c_c4 * (k : ℝ) ≤ ((B_sub v).card : ℝ) ∧
      B_sub v ⊆ W.filter (fun w => G.Adj x₀ w) := by
    intro v hv
    obtain ⟨hv_Ng, hx₀_Av⟩ := Finset.mem_filter.mp hv
    have hsp := hpair_spec v hv_Ng
    have hnh := (Finset.mem_filter.mp hv_Ng).2
    refine ⟨hnh, hsp.2.1, hsp.2.2.2.1, hsp.2.2.2.2.2.1, fun w hw => ?_⟩
    exact Finset.mem_filter.mpr ⟨hJW v (hsp.2.1 hw), hsp.2.2.2.2.2.2.2 x₀ hx₀_Av w hw⟩
  -- Disjointness of `B_sub` over `S_good` gives total union size & clique extension
  have hdisj_B : (S_good : Set (Fin T)).PairwiseDisjoint B_sub := by
    intro v₁ hv₁ v₂ hv₂ hne
    exact Disjoint.mono (hSg_props v₁ hv₁).2.1 (hSg_props v₂ hv₂).2.1
      (hdisj (Finset.mem_univ v₁) (Finset.mem_univ v₂) hne)
  have hunion_gt :
      (c_c4 ^ (2 : ℕ) / 256) * ((T * k : ℕ) : ℝ) < ((S_good.biUnion B_sub).card : ℝ) := by
    have hcard_bi : ((S_good.biUnion B_sub).card : ℝ) =
        ∑ v ∈ S_good, ((B_sub v).card : ℝ) := by
      rw [Finset.card_biUnion hdisj_B]
      push_cast; rfl
    rw [hcard_bi]
    have hsum_B_ge : (S_good.card : ℝ) * (c_c4 * (k : ℝ)) ≤
        ∑ v ∈ S_good, ((B_sub v).card : ℝ) := by
      calc (S_good.card : ℝ) * (c_c4 * (k : ℝ))
          = ∑ _v ∈ S_good, (c_c4 * (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ S_good, ((B_sub v).card : ℝ) :=
            Finset.sum_le_sum (fun v hv => (hSg_props v hv).2.2.2.1)
    have hstrict : ((c_c4 / 256) * (T : ℝ)) * (c_c4 * (k : ℝ)) <
        (S_good.card : ℝ) * (c_c4 * (k : ℝ)) :=
      mul_lt_mul_of_pos_right hSg_gt_T (mul_pos hc_pos hk_pos_r)
    have hrew : (c_c4 ^ (2 : ℕ) / 256) * ((T * k : ℕ) : ℝ) =
        ((c_c4 / 256) * (T : ℝ)) * (c_c4 * (k : ℝ)) := by
      push_cast; ring
    rw [hrew]
    exact lt_of_lt_of_le hstrict hsum_B_ge
  -- Every clique `C` inside `S_good.biUnion B_sub` extends by `x₀` to a clique in `W`
  have hcl_ext : 1 + subCliqueNum G (S_good.biUnion B_sub) ≤ subCliqueNum G W := by
    let U_cl := S_good.biUnion B_sub
    obtain ⟨C, hC_sub, hC_cl, hC_card⟩ := exists_isClique_card_eq_subCliqueNum G U_cl
    have hUcl_nbr : U_cl ⊆ W.filter (fun w => G.Adj x₀ w) :=
      Finset.biUnion_subset.mpr (fun v hv => (hSg_props v hv).2.2.2.2)
    have hx₀W : x₀ ∈ W := hJW u₀ hx₀J
    have hx₀_not_C : x₀ ∉ C := by
      intro hmem
      exact G.loopless.irrefl x₀ (Finset.mem_filter.mp (hUcl_nbr (hC_sub hmem))).2
    have hins_W : insert x₀ C ⊆ W :=
      Finset.insert_subset hx₀W (hC_sub.trans (hUcl_nbr.trans (Finset.filter_subset _ W)))
    have hins_cl : G.IsClique ((insert x₀ C : Finset V) : Set V) := by
      intro y₁ hy₁ y₂ hy₂ hne12
      rw [Finset.mem_coe] at hy₁ hy₂
      rcases Finset.mem_insert.mp hy₁ with rfl | hy₁C <;>
        rcases Finset.mem_insert.mp hy₂ with rfl | hy₂C
      · exact (hne12 rfl).elim
      · exact (Finset.mem_filter.mp (hUcl_nbr (hC_sub hy₂C))).2
      · exact ((Finset.mem_filter.mp (hUcl_nbr (hC_sub hy₁C))).2).symm
      · exact hC_cl hy₁C hy₂C hne12
    have hle := card_le_subCliqueNum_of_subset hins_W hins_cl
    rw [Finset.card_insert_of_notMem hx₀_not_C, hC_card] at hle
    dsimp only [U_cl] at hle
    omega
  exact ⟨u₀, x₀, A_hub, S_good, B_sub, hx₀J, Finset.filter_subset _ _, hu₀_not_Sg,
    hAhub_ge, hSg_gt_T, hSg_props, hunion_gt, hcl_ext⟩

/-! ## Part 3: Decoupled-Exponent `(c, E)` Two-Level BFS & Hub-Cluster Closure Reduction and Dual `Fin 16` Witnesses -/

/-- **Decoupled-Exponent `(c, E)` Median-Half-Core & Two-Level `(C_4, C_6)`-Obstruction Reduction for
`HasErdosHajnalProperty (cycleGraph 6)`**:
Generalizes `hasErdosHajnalProperty_cycleGraph_six_of_twoLevel_c6Obstruction_closure` by decoupling
the independence exponent `E` from `c`: **any** `E : ℝ` satisfying
`(c * Real.log 4) / (- Real.log (15 / 16)) ≤ E` and `(c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E`
is admissible (so `c / E > 0` may be chosen arbitrarily small while keeping `δ = min (1 / 4) (c / (2 * E))`
a fixed positive constant, guaranteeing `subIndepNum H W < (W.card / M₁) ^ (c / E)` on every
active node `W`). -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_decoupled_twoLevel_closure
    {K K₀ M₁ : ℕ} (hK : 2 ≤ K) (hK₀ : 2 ≤ K₀) (hM₁ : 8 ≤ M₁)
    {c E : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3)
    (hKc_le2 : (K₀ : ℝ) ^ c ≤ 2)
    (hE_drop : (c * Real.log 4) / (- Real.log (15 / 16)) ≤ E)
    (hE_pure : (c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E)
    (hclose :
      let δ : ℝ := min (1 / 4) (c / (2 * E))
      let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
      ∀ (m : ℕ), 1 ≤ m → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
        InducedFree (cycleGraph 6) H →
        (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ →
        (¬ ∃ A B : Finset (Fin m),
          m ≤ K * A.card ∧ m ≤ K * B.card ∧ IsPurePair H A B) →
        HasInducedP4 H (Finset.univ : Finset (Fin m)) →
        HasInducedTwoK2 H (Finset.univ : Finset (Fin m)) →
        ¬ InducedFree (cycleGraph 4) H →
        ∀ W : Finset (Fin m), M₁ ≤ W.card → 3 ≤ subIndepNum H W →
          (M₁ : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E < (W.card : ℝ) ^ c →
          (¬ ∃ A B : Finset (Fin m), A ⊆ W ∧ B ⊆ W ∧
            W.card ≤ K₀ * A.card ∧ W.card ≤ K₀ * B.card ∧ IsPurePair H A B) →
          let k := Nat.floor ((15 / 16 : ℝ) * (subIndepNum H W : ℝ)) + 1
          ∀ (D_star T : ℕ) (P_star S_star : Finset (Fin m)) (J : Fin T → Finset (Fin m)),
            1 ≤ D_star → 1 ≤ T →
            P_star ⊆ W → W.card ≤ 2 * P_star.card →
            W.card ≤ 2 * (D_star + 1) * subCliqueNum H W →
            (P_star.sum (fun u => (P_star.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card)) ≤
              2 * D_star * P_star.card →
            S_star ⊆ W → W.card < 2 * S_star.card →
            (∀ u ∈ S_star, D_star ≤ (S_star.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card) →
            ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J →
            W.card < 4 * (Finset.univ.biUnion J).card →
            (∀ t : Fin T, J t ⊆ P_star ∧ H.IsIndepSet ((J t) : Set (Fin m)) ∧ (J t).card = k) →
            (Finset.univ.offDiag.sum (fun p => bipNonedges H (J p.1) (J p.2))) +
              T * (k * (k - 1)) ≤ 2 * D_star * P_star.card →
            (∀ u₀ u₁ u₂ u₃ : Fin T, u₀ ≠ u₂ → u₁ ≠ u₃ →
              (hardConflictGraph H k J).Adj u₀ u₁ →
              (hardConflictGraph H k J).Adj u₁ u₂ →
              (hardConflictGraph H k J).Adj u₂ u₃ →
              (hardConflictGraph H k J).Adj u₀ u₃ →
              (modConflictGraph H k J).Adj u₀ u₂ ∨ (modConflictGraph H k J).Adj u₁ u₃) →
            (∀ u : Fin 6 → Fin T, Function.Injective u →
              ¬ ((∀ i j : Fin 6, (cycleGraph 6).Adj i j →
                    ¬ (modConflictGraph H k J).Adj (u i) (u j)) ∧
                 (∀ i j : Fin 6, i ≠ j → ¬ (cycleGraph 6).Adj i j →
                    (hardConflictGraph H k J).Adj (u i) (u j)))) →
            (∀ u v : Fin T, u ≠ v → ¬ (hardConflictGraph H k J).Adj u v →
              ∃ A' ⊆ J u, ∃ B' ⊆ J v,
                A'.Nonempty ∧ B'.Nonempty ∧
                c_c4 * (k : ℝ) ≤ (A'.card : ℝ) ∧
                c_c4 * (k : ℝ) ≤ (B'.card : ℝ) ∧
                IsCompletePair H A' B') →
            (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
            (∃ r : ℕ, ∃ D' : Fin r → Finset (Fin m),
              2 ≤ r ∧ (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
              IsCompleteBlockade H D' ∧
              (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c)) ∨
            (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
              (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
                (Z.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E)) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  let ρ₁ : ℝ := 15 / 16
  have hρ₁_pos : 0 < ρ₁ := by dsimp only [ρ₁]; norm_num
  have hρ₁_lt1 : ρ₁ < 1 := by dsimp only [ρ₁]; norm_num
  have hlogρ₁_neg : Real.log ρ₁ < 0 := Real.log_neg hρ₁_pos hρ₁_lt1
  let E₁ : ℝ := (c * Real.log 4) / (- Real.log ρ₁)
  let E₂ : ℝ := (c * Real.log (K₀ : ℝ)) / Real.log 2
  have hE₁_pos : 0 < E₁ :=
    div_pos (mul_pos hc_pos (Real.log_pos (by norm_num))) (neg_pos.mpr hlogρ₁_neg)
  have hE_pos : 0 < E := lt_of_lt_of_le hE₁_pos hE_drop
  let δ : ℝ := min (1 / 4) (c / (2 * E))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hc_pos (by positivity))
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let d_nat : ℕ := Nat.ceil (4 / c) + 1
  have h4c_le : 4 / c ≤ (d_nat : ℝ) := by
    have h1 : 4 / c ≤ (Nat.ceil (4 / c) : ℝ) := Nat.le_ceil (4 / c)
    dsimp only [d_nat]; push_cast; linarith
  let M₀ : ℕ := M₁ ^ d_nat + 2
  have hKc_halfE : (K₀ : ℝ) ^ c * ((1 / 2 : ℝ) ^ E) ≤ 1 := by
    have hhalf_le : (1 / 2 : ℝ) ^ E ≤ (1 / 2 : ℝ) ^ E₂ :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hE_pure
    have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hprod_eq1 : (K₀ : ℝ) ^ c * ((1 / 2 : ℝ) ^ E₂) = 1 := by
      rw [Real.rpow_def_of_pos hK₀_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        ← Real.exp_add]
      have hlog_half : Real.log (1 / 2 : ℝ) = - Real.log 2 := by
        rw [one_div, Real.log_inv]
      have hzero : Real.log (K₀ : ℝ) * c + Real.log (1 / 2 : ℝ) * E₂ = 0 := by
        dsimp only [E₂]; rw [hlog_half]
        field_simp [hlog2_pos.ne']; ring
      rw [hzero, Real.exp_zero]
    calc
      (K₀ : ℝ) ^ c * ((1 / 2 : ℝ) ^ E)
          ≤ (K₀ : ℝ) ^ c * ((1 / 2 : ℝ) ^ E₂) :=
            mul_le_mul_of_nonneg_left hhalf_le (by positivity)
      _ = 1 := hprod_eq1
  refine hasErdosHajnalProperty_cycleGraph_six_of_arbitraryScale_purePairFree_core
    hK hδ_pos hδ_lt (c₀ := c / 4) (by positivity) (M₀ := M₀) ?_
  intro m H hdec_H hm hfree hα hno_pure hp4 h2k2 hc4
  have hm_pos : 1 ≤ m := by dsimp only [M₀] at hm; omega
  have hstep : ∀ W : Finset (Fin m), W ⊆ Finset.univ → M₁ ≤ W.card → 3 ≤ subIndepNum H W →
      (M₁ : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E < (W.card : ℝ) ^ c →
      (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
      (∃ r : ℕ, ∃ D' : Fin r → Finset (Fin m),
        2 ≤ r ∧ (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
        IsCompleteBlockade H D' ∧
        (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c)) ∨
      (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
        (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
          (Z.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E) := by
    intro W _ hW_M₁ hW_ind hW_act
    have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hloc_pure : ∃ A B : Finset (Fin m), A ⊆ W ∧ B ⊆ W ∧
        W.card ≤ K₀ * A.card ∧ W.card ≤ K₀ * B.card ∧ IsPurePair H A B
    · obtain ⟨A, B, hAW, hBW, hA_big, hB_big, hpure⟩ := hloc_pure
      rcases activeNode_purePair_closes_scaleFree_potential H hK₀ hW_ne hc_pos hE_pos
        hKc_le2 hKc_halfE hAW hBW hA_big hB_big hpure with
        ⟨D', hD'_sub, hD'_blk, hD'_rpow⟩ | hZ
      · exact Or.inr (Or.inl ⟨2, D', by decide, hD'_sub, hD'_blk, hD'_rpow⟩)
      · exact Or.inr (Or.inr hZ)
    · let k := Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) + 1
      have hk_pos : 1 ≤ k := by dsimp only [k]; omega
      have h15_16 : 15 * subIndepNum H W < 16 * k := by
        have hlt_fl : ρ₁ * (subIndepNum H W : ℝ) <
            (Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h16 : (15 : ℝ) * (subIndepNum H W : ℝ) < 16 * (k : ℝ) := by
          dsimp only [k, ρ₁] at hlt_fl ⊢; push_cast; linarith
        exact_mod_cast h16
      rcases median_halfCore_quarterPacking_or_indepDrop_or_clique H (W := W) (k := k)
        (by omega) hk_pos with
        hcl_half | ⟨U'', hU''_W, hU''_cov, hU''_ind⟩ |
        ⟨D_star, T, P_star, S_star, J, hD_pos, hT_pos, hPW, hP_half, hW_cl, hEnon_P,
          hSW, hS_half, hS_min, hdisj, _, hW_cov, hJ_props, hEnon_cross⟩
      · left
        have hW8 : (8 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast (hM₁.trans hW_M₁)
        have hW_rpow_le : (W.card : ℝ) ^ c ≤ (W.card : ℝ) / 2 := by
          have hc3 : (W.card : ℝ) ^ c ≤ (W.card : ℝ) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hc_le
          have hcube : ((W.card : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (W.card : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            norm_num
          have hle_half : (W.card : ℝ) ^ (1 / 3 : ℝ) ≤ (W.card : ℝ) / 2 := by
            by_contra hgt
            push Not at hgt
            have hnn : (0 : ℝ) ≤ (W.card : ℝ) / 2 := by linarith
            have hc_gt : ((W.card : ℝ) / 2) ^ (3 : ℕ) <
                ((W.card : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
              pow_lt_pow_left₀ hgt hnn (by decide)
            rw [hcube] at hc_gt
            have hpow3 : ((W.card : ℝ) / 2) ^ (3 : ℕ) =
                (W.card : ℝ) * ((W.card : ℝ) * (W.card : ℝ)) / 8 := by ring
            have hsq64 : (64 : ℝ) ≤ (W.card : ℝ) * (W.card : ℝ) := by nlinarith
            rw [hpow3] at hc_gt
            nlinarith
          exact hc3.trans hle_half
        have hcl_r : (W.card : ℝ) / 2 ≤ (subCliqueNum H W : ℝ) := by
          have : (W.card : ℝ) ≤ 2 * (subCliqueNum H W : ℝ) := by exact_mod_cast hcl_half
          linarith
        exact hW_rpow_le.trans hcl_r
      · right; right
        have hU''_ne : U''.Nonempty := Finset.card_pos.mp (by omega)
        have hU''_lt : U''.card < W.card := by
          by_contra hge
          have heq : U'' = W := Finset.eq_of_subset_of_card_le hU''_W (by omega)
          subst heq
          have hk_le_α : k ≤ subIndepNum H U'' := by
            have hfl_le : (Nat.floor (ρ₁ * (subIndepNum H U'' : ℝ)) : ℝ) ≤
                ρ₁ * (subIndepNum H U'' : ℝ) :=
              Nat.floor_le (mul_nonneg hρ₁_pos.le (Nat.cast_nonneg _))
            have hα3 : (3 : ℝ) ≤ (subIndepNum H U'' : ℝ) := by exact_mod_cast hW_ind
            have hstrict :
                (Nat.floor (ρ₁ * (subIndepNum H U'' : ℝ)) : ℝ) < (subIndepNum H U'' : ℝ) := by
              dsimp only [ρ₁] at hfl_le; linarith
            have hlt_nat : Nat.floor (ρ₁ * (subIndepNum H U'' : ℝ)) < subIndepNum H U'' := by
              exact_mod_cast hstrict
            dsimp only [k]; omega
          omega
        have hU''_drop_r : (subIndepNum H U'' : ℝ) ≤ ρ₁ * (subIndepNum H W : ℝ) := by
          have h1 : (subIndepNum H U'' : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hU''_ind
          have h2 : ((k - 1 : ℕ) : ℝ) ≤ ρ₁ * (subIndepNum H W : ℝ) := by
            dsimp only [k]
            rw [Nat.add_sub_cancel]
            exact Nat.floor_le (mul_nonneg hρ₁_pos.le (Nat.cast_nonneg _))
          exact h1.trans h2
        exact ⟨U'', hU''_W, hU''_ne, hU''_lt,
          quarterCore_mulIndepDrop_closes_scaleFree_potential H hc_pos hρ₁_pos hρ₁_lt1
            hE_drop hU''_cov hU''_drop_r⟩
      · have hno_c4 : ∀ u₀ u₁ u₂ u₃ : Fin T, u₀ ≠ u₂ → u₁ ≠ u₃ →
            (hardConflictGraph H k J).Adj u₀ u₁ →
            (hardConflictGraph H k J).Adj u₁ u₂ →
            (hardConflictGraph H k J).Adj u₂ u₃ →
            (hardConflictGraph H k J).Adj u₀ u₃ →
            (modConflictGraph H k J).Adj u₀ u₂ ∨ (modConflictGraph H k J).Adj u₁ u₃ := by
          intro u₀ u₁ u₂ u₃ h02 h13 ha01 ha12 ha23 ha03
          by_contra hnor
          push Not at hnor
          exact no_hardCycle_modNonDiag_of_inducedFree_cycleGraph_six hfree hk_pos h15_16 J
            (fun t => (hJ_props t).1.trans hPW) hdisj
            (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2)
            h02 h13 ha01 ha12 ha23 ha03 hnor.1 hnor.2
        have hno_c6 : ∀ u : Fin 6 → Fin T, Function.Injective u →
            ¬ ((∀ i j : Fin 6, (cycleGraph 6).Adj i j →
                  ¬ (modConflictGraph H k J).Adj (u i) (u j)) ∧
               (∀ i j : Fin 6, i ≠ j → ¬ (cycleGraph 6).Adj i j →
                  (hardConflictGraph H k J).Adj (u i) (u j))) := by
          intro u hu_inj ⟨hcyc, hchd⟩
          exact no_modNonEdgeCycle_hardChords_of_inducedFree_cycleGraph_six hfree hk_pos J
            hdisj (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2) u hu_inj hcyc hchd
        have hlin_cp : ∀ u v : Fin T, u ≠ v → ¬ (hardConflictGraph H k J).Adj u v →
            ∃ A' ⊆ J u, ∃ B' ⊆ J v,
              A'.Nonempty ∧ B'.Nonempty ∧
              (1 / (2 * (10 : ℝ) ^ (24 : ℕ))) * (k : ℝ) ≤ (A'.card : ℝ) ∧
              (1 / (2 * (10 : ℝ) ^ (24 : ℕ))) * (k : ℝ) ≤ (B'.card : ℝ) ∧
              IsCompletePair H A' B' := by
          intro u v huv hnh
          obtain ⟨A', hA', B', hB', hAne, hBne, hAc, hBc, _, hcp⟩ :=
            every_nonHardEdge_has_linear_completePair_of_inducedFree_cycleGraph_six hfree hk_pos J
              hdisj (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2) huv hnh
          exact ⟨A', hA', B', hB', hAne, hBne, hAc, hBc, hcp⟩
        exact @hclose m hm_pos H hdec_H hfree hα hno_pure hp4 h2k2 hc4
          W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
          hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
          hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6 hlin_cp
  have hroot :=
    @subCliqueNum_rpow_of_scaleFree_completeBlockade_or_indepDrop_of_activePotential
      (Fin m) _ H hdec_H M₁ (by omega) c E hc_pos hc_le hE_pos Finset.univ hstep
      Finset.univ (Finset.Subset.refl _) (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  have hcard_univ : (Finset.univ : Finset (Fin m)).card = m := by simp
  rw [hcard_univ] at hroot
  have hcl_le_homog : (subCliqueNum H Finset.univ : ℝ) ≤ (homogNum H : ℝ) := by
    have h1 : subCliqueNum H Finset.univ ≤ H.cliqueNum := subCliqueNum_le_cliqueNum H Finset.univ
    have h2 : H.cliqueNum ≤ homogNum H := le_max_left _ _
    exact_mod_cast (h1.trans h2)
  have hα_univ_le : (subIndepNum H Finset.univ : ℝ) ≤ (m : ℝ) ^ δ := by
    have h1 : subIndepNum H Finset.univ ≤ H.indepNum := subIndepNum_le_indepNum H Finset.univ
    exact (by exact_mod_cast h1 : (subIndepNum H Finset.univ : ℝ) ≤ (H.indepNum : ℝ)).trans hα
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hαE_le : (subIndepNum H Finset.univ : ℝ) ^ E ≤ (m : ℝ) ^ (c / 2) := by
    calc
      (subIndepNum H Finset.univ : ℝ) ^ E
          ≤ ((m : ℝ) ^ δ) ^ E :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hα_univ_le hE_pos.le
      _ = (m : ℝ) ^ (δ * E) := (Real.rpow_mul (by positivity) δ E).symm
      _ ≤ (m : ℝ) ^ (c / 2) := by
            refine Real.rpow_le_rpow_of_exponent_le hm_ge1 ?_
            have : δ ≤ c / (2 * E) := min_le_right _ _
            have : δ * E ≤ (c / (2 * E)) * E := mul_le_mul_of_nonneg_right this hE_pos.le
            have hcancel : (c / (2 * E)) * E = c / 2 := by field_simp [hE_pos.ne']
            linarith
  have hM₁_le_mc4 : (M₁ : ℝ) ^ c ≤ (m : ℝ) ^ (c / 4) := by
    have hM₁_d : M₁ ^ d_nat ≤ m := by dsimp only [M₀] at hm; omega
    have hM₁_r : ((M₁ : ℝ) ^ (d_nat : ℝ)) ≤ (m : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hM₁_d
    have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
    have h1 : (M₁ : ℝ) ^ (4 / c) ≤ (M₁ : ℝ) ^ (d_nat : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M₁)) h4c_le
    have h2 : (M₁ : ℝ) ^ (4 / c) ≤ (m : ℝ) := h1.trans hM₁_r
    calc
      (M₁ : ℝ) ^ c = ((M₁ : ℝ) ^ (4 / c)) ^ (c ^ 2 / 4) := by
        rw [← Real.rpow_mul hM₁_pos.le]
        congr 1; field_simp [hc_pos.ne']
      _ ≤ (m : ℝ) ^ (c ^ 2 / 4) :=
        Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ ≤ (m : ℝ) ^ (c / 4) := by
        refine Real.rpow_le_rpow_of_exponent_le hm_ge1 ?_
        have hc1 : c ≤ 1 := by linarith
        nlinarith
  have hmc_le : (m : ℝ) ^ c ≤ (m : ℝ) ^ (3 * c / 4) * (homogNum H : ℝ) := by
    calc
      (m : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (subIndepNum H Finset.univ : ℝ) ^ E *
            (subCliqueNum H Finset.univ : ℝ) := hroot
      _ ≤ ((m : ℝ) ^ (c / 4) * (m : ℝ) ^ (c / 2)) * (homogNum H : ℝ) := by
            refine mul_le_mul (mul_le_mul hM₁_le_mc4 hαE_le (by positivity) (by positivity))
              hcl_le_homog (by positivity) (by positivity)
      _ = (m : ℝ) ^ (3 * c / 4) * (homogNum H : ℝ) := by
            rw [← Real.rpow_add (by positivity)]
            ring_nf
  have hmc_split : (m : ℝ) ^ c = (m : ℝ) ^ (3 * c / 4) * (m : ℝ) ^ (c / 4) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  rw [hmc_split] at hmc_le
  have hpos_3c4 : (0 : ℝ) < (m : ℝ) ^ (3 * c / 4) := Real.rpow_pos_of_pos (by positivity) _
  exact le_of_mul_le_mul_left hmc_le hpos_3c4

/-- **Unified Decoupled-Exponent Two-Way Macroscopic BFS vs. Hub-Cluster Reduction for
`HasErdosHajnalProperty (cycleGraph 6)`**:
Combines `hasErdosHajnalProperty_cycleGraph_six_of_decoupled_twoLevel_closure` (`64 ≤ K₀`,
`256 ≤ M₁`, arbitrary `E ≥ max(...)`) with our two-way `hardConflictGraph` density dichotomy:
eliminates disconnected/sparse anticomplete pairs unconditionally via local `(1 / K₀)`-pure-pair
freeness (`64 ≤ K₀`) so **every** active node `W` explicitly satisfies either:
* **Branch A (Connected Sparse-`H` Two-Layer BFS Shell Concentration)**: `U' ⊆ univ.biUnion J`,
  `W.card < 8 * U'.card`, `max deg_{U'} < U'.card / 32`, giant component `C_star` (`> 7 / 8`),
  and two-layer BFS concentration (`t ≥ 2`, `> 3 / 4` mass in `L_t(r₀) ∪ L_{t+1}(r₀)`) from every
  root `r₀ ∈ C_star`; **or**
* **Branch B (Positive-Density Non-Hard Zone & Macroscopic Hub-Cluster Bundle)**:
  `T ^ 2 < 256 * |nonHardPairs|`, pinning `x₀ ∈ J u₀` (`A_hub ⊆ J u₀` of size `≥ (c_c4 / 2) * k`)
  complete to `S_good.card > (c_c4 / 256) * T` disjoint `≥ c_c4 * k`-independent sub-blocks
  `B_sub v ⊆ J v ∩ N_W(x₀)` (`1 + subCliqueNum H (S_good.biUnion B_sub) ≤ subCliqueNum H W`). -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_decoupled_bfs_and_cluster_closure
    {K K₀ M₁ : ℕ} (hK : 2 ≤ K) (hK₀ : 64 ≤ K₀) (hM₁ : 256 ≤ M₁)
    {c E : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3)
    (hKc_le2 : (K₀ : ℝ) ^ c ≤ 2)
    (hE_drop : (c * Real.log 4) / (- Real.log (15 / 16)) ≤ E)
    (hE_pure : (c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E)
    (hclose :
      let δ : ℝ := min (1 / 4) (c / (2 * E))
      let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
      ∀ (m : ℕ), 1 ≤ m → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
        InducedFree (cycleGraph 6) H →
        (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ →
        (¬ ∃ A B : Finset (Fin m),
          m ≤ K * A.card ∧ m ≤ K * B.card ∧ IsPurePair H A B) →
        HasInducedP4 H (Finset.univ : Finset (Fin m)) →
        HasInducedTwoK2 H (Finset.univ : Finset (Fin m)) →
        ¬ InducedFree (cycleGraph 4) H →
        ∀ W : Finset (Fin m), M₁ ≤ W.card → 3 ≤ subIndepNum H W →
          (M₁ : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E < (W.card : ℝ) ^ c →
          (¬ ∃ A B : Finset (Fin m), A ⊆ W ∧ B ⊆ W ∧
            W.card ≤ K₀ * A.card ∧ W.card ≤ K₀ * B.card ∧ IsPurePair H A B) →
          let k := Nat.floor ((15 / 16 : ℝ) * (subIndepNum H W : ℝ)) + 1
          ∀ (D_star T : ℕ) (P_star S_star : Finset (Fin m)) (J : Fin T → Finset (Fin m)),
            1 ≤ D_star → 1 ≤ T →
            P_star ⊆ W → W.card ≤ 2 * P_star.card →
            W.card ≤ 2 * (D_star + 1) * subCliqueNum H W →
            (P_star.sum (fun u => (P_star.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card)) ≤
              2 * D_star * P_star.card →
            S_star ⊆ W → W.card < 2 * S_star.card →
            (∀ u ∈ S_star, D_star ≤ (S_star.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card) →
            ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J →
            W.card < 4 * (Finset.univ.biUnion J).card →
            (∀ t : Fin T, J t ⊆ P_star ∧ H.IsIndepSet ((J t) : Set (Fin m)) ∧ (J t).card = k) →
            (Finset.univ.offDiag.sum (fun p => bipNonedges H (J p.1) (J p.2))) +
              T * (k * (k - 1)) ≤ 2 * D_star * P_star.card →
            (∀ u₀ u₁ u₂ u₃ : Fin T, u₀ ≠ u₂ → u₁ ≠ u₃ →
              (hardConflictGraph H k J).Adj u₀ u₁ →
              (hardConflictGraph H k J).Adj u₁ u₂ →
              (hardConflictGraph H k J).Adj u₂ u₃ →
              (hardConflictGraph H k J).Adj u₀ u₃ →
              (modConflictGraph H k J).Adj u₀ u₂ ∨ (modConflictGraph H k J).Adj u₁ u₃) →
            (∀ u : Fin 6 → Fin T, Function.Injective u →
              ¬ ((∀ i j : Fin 6, (cycleGraph 6).Adj i j →
                    ¬ (modConflictGraph H k J).Adj (u i) (u j)) ∧
                 (∀ i j : Fin 6, i ≠ j → ¬ (cycleGraph 6).Adj i j →
                    (hardConflictGraph H k J).Adj (u i) (u j)))) →
            ((∃ U' C_star : Finset (Fin m),
                C_star ⊆ U' ∧ U' ⊆ Finset.univ.biUnion J ∧
                W.card < 8 * U'.card ∧ 7 * U'.card < 8 * C_star.card ∧
                (∀ u ∈ U', 32 * (U'.filter (fun w => H.Adj u w)).card < U'.card) ∧
                IsAnticompletePair H C_star (U' \ C_star) ∧
                ∀ r₀ ∈ C_star, ∃ t : ℕ, 2 ≤ t ∧ t ≤ U'.card ∧
                  8 * (iteratedBall H U' {r₀} (t - 1)).card < U'.card ∧
                  8 * (U' \ iteratedBall H U' {r₀} (t + 1)).card < U'.card ∧
                  3 * U'.card <
                    4 * (iteratedBall H U' {r₀} (t + 1) \ iteratedBall H U' {r₀} (t - 1)).card) ∨
             (T ^ 2 < 256 * (((Finset.univ : Finset (Fin T)).offDiag).filter
                  (fun p : Fin T × Fin T => ¬ (hardConflictGraph H k J).Adj p.1 p.2)).card ∧
              ∃ (u₀ : Fin T) (x₀ : Fin m) (A_hub : Finset (Fin m)) (S_good : Finset (Fin T))
                (B_sub : Fin T → Finset (Fin m)),
                x₀ ∈ J u₀ ∧ A_hub ⊆ J u₀ ∧ u₀ ∉ S_good ∧
                (c_c4 / 2) * (k : ℝ) ≤ (A_hub.card : ℝ) ∧
                (c_c4 / 256) * (T : ℝ) < (S_good.card : ℝ) ∧
                (∀ v ∈ S_good, ¬ (hardConflictGraph H k J).Adj u₀ v ∧
                  B_sub v ⊆ J v ∧ (B_sub v).Nonempty ∧
                  c_c4 * (k : ℝ) ≤ ((B_sub v).card : ℝ) ∧
                  B_sub v ⊆ W.filter (fun w => H.Adj x₀ w)) ∧
                (c_c4 ^ (2 : ℕ) / 256) * ((T * k : ℕ) : ℝ) < ((S_good.biUnion B_sub).card : ℝ) ∧
                1 + subCliqueNum H (S_good.biUnion B_sub) ≤ subCliqueNum H W)) →
            (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
            (∃ r : ℕ, ∃ D' : Fin r → Finset (Fin m),
              2 ≤ r ∧ (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
              IsCompleteBlockade H D' ∧
              (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c)) ∨
            (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
              (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
                (Z.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E)) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  refine hasErdosHajnalProperty_cycleGraph_six_of_decoupled_twoLevel_closure
    hK (K₀ := K₀) (M₁ := M₁) (by omega) (by omega) hc_pos hc_le hKc_le2 hE_drop hE_pure ?_
  intro _δ _c_c4 m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
    W hW_M₁ hW_ind hW_act hloc_pure _k D_star T P_star S_star J
    hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
    hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6 _hlin_cp
  let k := Nat.floor ((15 / 16 : ℝ) * (subIndepNum H W : ℝ)) + 1
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  have hJW : ∀ t : Fin T, J t ⊆ W := fun t => (hJ_props t).1.trans hPW
  have hW256 : 256 ≤ W.card := hM₁.trans hW_M₁
  let nonHardP := ((Finset.univ : Finset (Fin T)).offDiag).filter
    (fun p : Fin T × Fin T => ¬ (hardConflictGraph H k J).Adj p.1 p.2)
  have hdich_macro :
      (∃ U' C_star : Finset (Fin m),
          C_star ⊆ U' ∧ U' ⊆ Finset.univ.biUnion J ∧
          W.card < 8 * U'.card ∧ 7 * U'.card < 8 * C_star.card ∧
          (∀ u ∈ U', 32 * (U'.filter (fun w => H.Adj u w)).card < U'.card) ∧
          IsAnticompletePair H C_star (U' \ C_star) ∧
          ∀ r₀ ∈ C_star, ∃ t : ℕ, 2 ≤ t ∧ t ≤ U'.card ∧
            8 * (iteratedBall H U' {r₀} (t - 1)).card < U'.card ∧
            8 * (U' \ iteratedBall H U' {r₀} (t + 1)).card < U'.card ∧
            3 * U'.card <
              4 * (iteratedBall H U' {r₀} (t + 1) \ iteratedBall H U' {r₀} (t - 1)).card) ∨
       (T ^ 2 < 256 * nonHardP.card ∧
        ∃ (u₀ : Fin T) (x₀ : Fin m) (A_hub : Finset (Fin m)) (S_good : Finset (Fin T))
          (B_sub : Fin T → Finset (Fin m)),
          x₀ ∈ J u₀ ∧ A_hub ⊆ J u₀ ∧ u₀ ∉ S_good ∧
          ((1 / (2 * (10 : ℝ) ^ (24 : ℕ))) / 2) * (k : ℝ) ≤ (A_hub.card : ℝ) ∧
          ((1 / (2 * (10 : ℝ) ^ (24 : ℕ))) / 256) * (T : ℝ) < (S_good.card : ℝ) ∧
          (∀ v ∈ S_good, ¬ (hardConflictGraph H k J).Adj u₀ v ∧
            B_sub v ⊆ J v ∧ (B_sub v).Nonempty ∧
            (1 / (2 * (10 : ℝ) ^ (24 : ℕ))) * (k : ℝ) ≤ ((B_sub v).card : ℝ) ∧
            B_sub v ⊆ W.filter (fun w => H.Adj x₀ w)) ∧
          ((1 / (2 * (10 : ℝ) ^ (24 : ℕ))) ^ (2 : ℕ) / 256) * ((T * k : ℕ) : ℝ) <
            ((S_good.biUnion B_sub).card : ℝ) ∧
          1 + subCliqueNum H (S_good.biUnion B_sub) ≤ subCliqueNum H W) := by
    by_cases hsp : 256 * nonHardP.card ≤ T ^ 2
    · rcases dense_hardConflict_anticompletePurePair_or_twoLayerBfs
          hfree hW256 hk_pos J hJW hdisj
          (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2) hW_cov hsp with
        ⟨A, B, hAW, hBW, hA64, hB64, hanti⟩ | hbfs
      · exfalso
        refine hloc_pure ⟨A, B, hAW, hBW, ?_, ?_, Or.inr hanti⟩
        · exact hA64.trans (Nat.mul_le_mul_right A.card hK₀)
        · exact hB64.trans (Nat.mul_le_mul_right B.card hK₀)
      · exact Or.inl hbfs
    · push Not at hsp
      exact Or.inr ⟨hsp,
        positiveDensity_nonHard_hub_cluster_pinning_of_inducedFree_cycleGraph_six
          hfree hT_pos hk_pos J hJW hdisj
          (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2) hsp⟩
  exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
    W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
    hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
    hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6 hdich_macro

end ClassicalQuotientSection

/-! ### Dual Non-Vacuity Witnesses on `Fin 16`: Disconnected Cluster `4 · K_4` vs. Connected 4-Regular `C_8[\overline{K_2}]` -/

private def fourK4Graph : SimpleGraph (Fin 16) where
  Adj x y := x ≠ y ∧ x.1 / 4 = y.1 / 4
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance instDecidableFourK4Adj : DecidableRel fourK4Graph.Adj :=
  fun x y => by change Decidable (x ≠ y ∧ x.1 / 4 = y.1 / 4); infer_instance

private def blk16To8 (x : Fin 16) : Fin 8 := ⟨x.1 / 2, by omega⟩

private def c8BlowupGraph : SimpleGraph (Fin 16) where
  Adj x y := (cycleGraph 8).Adj (blk16To8 x) (blk16To8 y)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => (cycleGraph 8).loopless.irrefl (blk16To8 x) h⟩

private instance instDecidableC8BlowupAdj : DecidableRel c8BlowupGraph.Adj :=
  fun x y => by change Decidable ((cycleGraph 8).Adj (blk16To8 x) (blk16To8 y)); infer_instance

private theorem fourK4_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) fourK4Graph := by
  refine ⟨fun emb => ?_⟩
  have h01 : fourK4Graph.Adj (emb 0) (emb 1) := emb.map_rel_iff.mpr (by decide)
  have h12 : fourK4Graph.Adj (emb 1) (emb 2) := emb.map_rel_iff.mpr (by decide)
  have hn02 : ¬ fourK4Graph.Adj (emb 0) (emb 2) :=
    fun h => (by decide : ¬ (cycleGraph 6).Adj 0 2) (emb.map_rel_iff.mp h)
  have hne02 : emb 0 ≠ emb 2 := fun h => (by decide : (0 : Fin 6) ≠ 2) (emb.injective h)
  exact hn02 ⟨hne02, h01.2.trans h12.2⟩

private theorem c8_iteratedBall_full (u : Fin 8) :
    iteratedBall (cycleGraph 8) Finset.univ {u} 8 = Finset.univ := by
  fin_cases u <;> decide

private theorem c8_deg_eq_two (u : Fin 8) :
    ((Finset.univ : Finset (Fin 8)).filter (fun w => (cycleGraph 8).Adj u w)).card = 2 := by
  fin_cases u <;> decide

private theorem c6_nbrs_spec (i : Fin 6) :
    let i₁ : Fin 6 := ⟨(i.1 + 1) % 6, by omega⟩
    let i₂ : Fin 6 := ⟨(i.1 + 5) % 6, by omega⟩
    i₁ ≠ i₂ ∧ (cycleGraph 6).Adj i i₁ ∧ (cycleGraph 6).Adj i i₂ := by
  fin_cases i <;> decide

private theorem c8Blowup_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) c8BlowupGraph := by
  refine ⟨fun emb => ?_⟩
  let b : Fin 6 → Fin 8 := fun i => blk16To8 (emb i)
  have hb_inj : Function.Injective b := by
    intro i j hbij
    by_contra hij
    obtain ⟨m, hm⟩ := exists_adj_ne_of_ne_cycleGraph_six hij
    have hiff_i : (cycleGraph 6).Adj i m ↔ (cycleGraph 8).Adj (b i) (b m) :=
      emb.map_rel_iff.symm
    have hiff_j : (cycleGraph 6).Adj j m ↔ (cycleGraph 8).Adj (b j) (b m) :=
      emb.map_rel_iff.symm
    rw [hbij] at hiff_i
    exact hm (propext (hiff_i.trans hiff_j.symm))
  let S : Finset (Fin 8) := (Finset.univ : Finset (Fin 6)).image b
  have hS_card : S.card = 6 := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
  have hS_closed : IsClosedIn (cycleGraph 8) Finset.univ S := by
    refine ⟨Finset.subset_univ S, fun u hu w _ hadj => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    let i₁ : Fin 6 := ⟨(i.1 + 1) % 6, by omega⟩
    let i₂ : Fin 6 := ⟨(i.1 + 5) % 6, by omega⟩
    obtain ⟨hi_ne, ha1, ha2⟩ := c6_nbrs_spec i
    have hb1 : (cycleGraph 8).Adj (b i) (b i₁) := emb.map_rel_iff.mpr ha1
    have hb2 : (cycleGraph 8).Adj (b i) (b i₂) := emb.map_rel_iff.mpr ha2
    let N_bi := (Finset.univ : Finset (Fin 8)).filter (fun z => (cycleGraph 8).Adj (b i) z)
    let P_bi : Finset (Fin 8) := {b i₁, b i₂}
    have hP_sub_N : P_bi ⊆ N_bi := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩
      · rw [Finset.mem_singleton.mp hz2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2⟩
    have hP_card : P_bi.card = 2 := Finset.card_pair (fun h => hi_ne (hb_inj h))
    have hPN_eq : P_bi = N_bi :=
      Finset.eq_of_subset_of_card_le hP_sub_N (by rw [c8_deg_eq_two (b i), hP_card])
    have hwP : w ∈ P_bi := by
      rw [hPN_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩
    rcases Finset.mem_insert.mp hwP with rfl | hw2
    · exact Finset.mem_image_of_mem b (Finset.mem_univ i₁)
    · rw [Finset.mem_singleton.mp hw2]
      exact Finset.mem_image_of_mem b (Finset.mem_univ i₂)
  have hball_sub : iteratedBall (cycleGraph 8) Finset.univ {b 0} 8 ⊆ S := by
    refine iteratedBall_subset_of_isClosedIn (cycleGraph 8) hS_closed ?_ 8
    intro z hz
    rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hz).1]
    exact Finset.mem_image_of_mem b (Finset.mem_univ 0)
  have hfull_sub : (Finset.univ : Finset (Fin 8)) ⊆ S := by
    rwa [c8_iteratedBall_full (b 0)] at hball_sub
  have h8_le : 8 ≤ S.card := by
    have := Finset.card_le_card hfull_sub
    simpa using this
  omega

/-- **Dual Non-Vacuity Witnesses on `Fin 16` for Part 1's Component & BFS Sphere Peeling**:
1. `G_disc = 4 · K_4` is induced-`C_6`-free with `4` components of size `4` (`< 16` each), and
   coalescing two components yields an exact `8 × 8` anticomplete pure pair.
2. `G_ring = C_8[\overline{K_2}]` is induced-`C_6`-free, **connected** (`iteratedBall ... 16 = univ`),
   and `4`-regular, yet its BFS distance cut `(iteratedBall G_ring univ {0} 1, univ \ iteratedBall G_ring univ {0} 2)`
   yields an exact `5 × 6` (`≥ 16 / 8` on both sides) anticomplete pure pair! -/
theorem sparse_cluster_vs_connected_bfs_witness :
    ∃ (G_disc G_ring : SimpleGraph (Fin 16))
      (_ : DecidableRel G_disc.Adj) (_ : DecidableRel G_ring.Adj)
      (A_disc B_disc : Finset (Fin 16)),
      InducedFree (cycleGraph 6) G_disc ∧
      InducedFree (cycleGraph 6) G_ring ∧
      A_disc.card = 8 ∧ B_disc.card = 8 ∧ IsAnticompletePair G_disc A_disc B_disc ∧
      iteratedBall G_ring Finset.univ {0} 16 = Finset.univ ∧
      (iteratedBall G_ring Finset.univ {0} 1).card = 5 ∧
      (Finset.univ \ iteratedBall G_ring Finset.univ {0} 2).card = 6 ∧
      IsAnticompletePair G_ring
        (iteratedBall G_ring Finset.univ {0} 1)
        (Finset.univ \ iteratedBall G_ring Finset.univ {0} 2) := by
  let A_d : Finset (Fin 16) := Finset.univ.filter (fun x : Fin 16 => x.1 < 8)
  let B_d : Finset (Fin 16) := Finset.univ.filter (fun x : Fin 16 => 8 ≤ x.1)
  have hAd_card : A_d.card = 8 := by decide
  have hBd_card : B_d.card = 8 := by decide
  have hanti_d : IsAnticompletePair fourK4Graph A_d B_d := by
    refine ⟨Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_), fun x hx y hy hadj => ?_⟩
    · have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    · have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2
      have hdiv := hadj.2
      omega
  have hconn_r : iteratedBall c8BlowupGraph Finset.univ {0} 16 = Finset.univ := by decide
  have hB1_r : (iteratedBall c8BlowupGraph Finset.univ {0} 1).card = 5 := by decide
  have hR2_r : (Finset.univ \ iteratedBall c8BlowupGraph Finset.univ {0} 2).card = 6 := by decide
  exact ⟨fourK4Graph, c8BlowupGraph, instDecidableFourK4Adj, instDecidableC8BlowupAdj,
    A_d, B_d, fourK4_inducedFree_cycleGraph_six, c8Blowup_inducedFree_cycleGraph_six,
    hAd_card, hBd_card, hanti_d, hconn_r, hB1_r, hR2_r,
    isAnticompletePair_iteratedBall_sdiff_succ c8BlowupGraph Finset.univ {0} 1⟩

end TruthMines.ErdosHajnal
