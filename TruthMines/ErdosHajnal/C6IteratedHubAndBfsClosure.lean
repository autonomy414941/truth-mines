/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6SparseBfsAndMacroscopicCluster

/-!
# Radius-`2` `2`-Packing Domination on Sparse BFS Cores, Log-Free Truncated-Markov Supersaturation, `s`-Step Iterated Hub-Cluster Pinning, and Hub-Neighborhood Persistence Closure for Single-Forbidden `C_6`

Building on `C6SparseBfsAndMacroscopicCluster.lean`, this module advances both branches of the
macroscopic `hardConflictGraph` dichotomy — the connected sparse-`H` two-layer BFS core (Branch A)
and the positive-density `(hardConflictGraph)ᶜ` hub-cluster bundle (Branch B) — while eliminating
the `log₂ |W|` dyadic factor from high-density supersaturated slice extraction:

1. **Undirected `2`-Ball Symmetry, Pairwise-Disjoint `1`-Balls, and Radius-`2` Domination by
   `≤ α(G[U])` Roots (`|C| ≤ α(G[U]) · |B_2(r_\star)|`)**
   (`mem_iteratedBall_one_iff`, `mem_iteratedBall_two_iff`, `mem_iteratedBall_two_symm`,
   `disjoint_iteratedBall_one_of_not_mem_two`,
   `exists_radiusTwo_dominating_indepSet_and_heavy_twoBall`):
   * Proves exact `1`-ball and `2`-ball membership characterizations in `G[U]`, symmetry
     `y ∈ B_2({x}) ↔ x ∈ B_2({y})`, and strict `1`-ball disjointness
     `Disjoint (B_1({x})) (B_1({y}))` whenever `y ∉ B_2({x})`.
   * Extracts a maximal `2`-packing `P ⊆ C` inside any nonempty subset `C ⊆ U` (`subIndepNum G U ≤ a`,
     `1 ≤ a`), proving that `P` is an independent set of size `1 ≤ P.card ≤ a` whose `1`-balls in `U`
     are pairwise disjoint (`∑ u ∈ P, |B_1({u})| ≤ |U|`), whose `2`-balls cover all of `C`
     (`C ⊆ P.biUnion (fun u => B_2({u}))`), and which pins a heavy `2`-ball root `r_star ∈ P`
     satisfying **`C.card ≤ a * (iteratedBall G U {r_star} 2).card`** — ruling out deep-layer BFS
     escape (`t → ∞` with `o(|U| / a)` `2`-balls) on every bounded-independence core.
2. **Log-Free Truncated-Markov Dyadic Regularization & Supersaturated `√α`-Clique / Drop Theorem**
   (`exists_truncated_dyadic_regularized_probe_zone`,
   `logFree_supersaturated_sqrtClique_or_drop_of_inducedFree_cycleGraph_six`):
   * Eliminates the `Nat.log 2 W.card` factor from `C6SupersaturatedWagon.lean` by first pruning
     vertices below half the average degree (`2 * A.card * deg x < S_tot`) before dyadic bucketing,
     confining all surviving degrees to `[⌈S_tot / (2 |A|)⌉, M_max]` (at most
     `Nat.log 2 ((2 * M_max * A.card) / S_tot) + 2` buckets — completely independent of `|W|`
     whenever `D / |W|` is bounded below by a function of `a`!).
   * Yields a `|W|`-log-free supersaturated `(1 / 2)`-multiplicative drop, `√α`-Mirsky clique, or
     `√(α / 2)`-chain-drop on every `D`-minimum-non-degree core (including the median half-core
     `S_star`).
3. **Hub-Neighborhood `(15 / 16)`-Drop Closure, `s`-Step Iterated Hub-Cluster Pinning Engine,
   Unified Closure Reduction, and Connected `P_{15}` `2`-Packing Witness**
   (`hubNeighborhood_indepDrop_closes_scaleFree_potential`,
   `iterated_hubPinning_clique_or_sparseCore_of_inducedFree_cycleGraph_six`,
   `hasErdosHajnalProperty_cycleGraph_six_of_radiusTwoBfs_and_hubPersistence_closure`,
   `path15_radiusTwo_packing_witness`):
   * Proves that under decoupled `E ≥ (c * Real.log (1024 / c_c4 ^ 2)) / (- Real.log (15 / 16))`,
     any hub vertex `x₀ ∈ J u₀` in Branch B whose macroscopic neighborhood
     `N₀ = W.filter (H.Adj x₀ ·)` (`(c_c4 ^ 2 / 1024) * |W| < |N₀|`) drops in independence number
     by `15 / 16` **immediately closes the active node `W`**, forcing strict independence persistence
     `15 * subIndepNum H W < 16 * subIndepNum H (W.filter (H.Adj x₀ ·))` on every surviving Branch B
     node.
   * Iterates positive-density `(hardConflictGraph)ᶜ` hub pinning across `s` nested common
     neighborhoods to either build `s` mutually adjacent hub pivots (`s + subCliqueNum G U_s ≤ subCliqueNum G W`)
     or hit a dense-`hardConflictGraph` (`128 * E_G(U_i) ≤ |U_i| ^ 2`) transversal sub-bundle at some
     depth `i < s`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Undirected `2`-Ball Symmetry, Disjoint `1`-Balls, and Radius-`2` `2`-Packing Domination -/

theorem mem_iteratedBall_zero_singleton_iff
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {x y : V} (hx : x ∈ U) :
    y ∈ iteratedBall G U {x} 0 ↔ y = x := by
  simp only [iteratedBall, Finset.mem_inter, Finset.mem_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hx⟩⟩

theorem mem_iteratedBall_one_singleton_iff
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {x y : V} (hx : x ∈ U) :
    y ∈ iteratedBall G U {x} 1 ↔ y ∈ U ∧ (y = x ∨ G.Adj x y) := by
  change y ∈ iteratedBall G U {x} 0 ∪
    U.filter (fun w => ∃ u ∈ iteratedBall G U {x} 0, G.Adj u w) ↔ _
  simp only [Finset.mem_union, Finset.mem_filter, mem_iteratedBall_zero_singleton_iff G hx]
  constructor
  · rintro (rfl | ⟨hyU, u, rfl, hadj⟩)
    · exact ⟨hx, Or.inl rfl⟩
    · exact ⟨hyU, Or.inr hadj⟩
  · rintro ⟨hyU, rfl | hadj⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hyU, x, rfl, hadj⟩

theorem mem_iteratedBall_two_singleton_iff
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {x y : V} (hx : x ∈ U) :
    y ∈ iteratedBall G U {x} 2 ↔
      y ∈ U ∧ (y = x ∨ G.Adj x y ∨ ∃ z ∈ U, G.Adj x z ∧ G.Adj z y) := by
  change y ∈ iteratedBall G U {x} 1 ∪
    U.filter (fun w => ∃ u ∈ iteratedBall G U {x} 1, G.Adj u w) ↔ _
  simp only [Finset.mem_union, Finset.mem_filter, mem_iteratedBall_one_singleton_iff G hx]
  constructor
  · rintro (⟨hyU, rfl | hxy⟩ | ⟨hyU, u, ⟨huU, rfl | hxu⟩, huy⟩)
    · exact ⟨hyU, Or.inl rfl⟩
    · exact ⟨hyU, Or.inr (Or.inl hxy)⟩
    · exact ⟨hyU, Or.inr (Or.inl huy)⟩
    · exact ⟨hyU, Or.inr (Or.inr ⟨u, huU, hxu, huy⟩)⟩
  · rintro ⟨hyU, rfl | hxy | ⟨z, hzU, hxz, hzy⟩⟩
    · exact Or.inl ⟨hyU, Or.inl rfl⟩
    · exact Or.inl ⟨hyU, Or.inr hxy⟩
    · exact Or.inr ⟨hyU, z, ⟨hzU, Or.inr hxz⟩, hzy⟩

/-- Undirected `2`-ball symmetry in `G[U]`: for `x, y ∈ U`, `y ∈ B_2({x}) ↔ x ∈ B_2({y})`. -/
theorem mem_iteratedBall_two_symm
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    y ∈ iteratedBall G U {x} 2 ↔ x ∈ iteratedBall G U {y} 2 := by
  rw [mem_iteratedBall_two_singleton_iff G hx, mem_iteratedBall_two_singleton_iff G hy]
  constructor
  · rintro ⟨_, rfl | hxy | ⟨z, hzU, hxz, hzy⟩⟩
    · exact ⟨hx, Or.inl rfl⟩
    · exact ⟨hx, Or.inr (Or.inl hxy.symm)⟩
    · exact ⟨hx, Or.inr (Or.inr ⟨z, hzU, hzy.symm, hxz.symm⟩)⟩
  · rintro ⟨_, rfl | hyx | ⟨z, hzU, hyz, hzx⟩⟩
    · exact ⟨hy, Or.inl rfl⟩
    · exact ⟨hy, Or.inr (Or.inl hyx.symm)⟩
    · exact ⟨hy, Or.inr (Or.inr ⟨z, hzU, hzx.symm, hyz.symm⟩)⟩

/-- Any two vertices `x, y ∈ U` at `G[U]`-distance `≥ 3` (`y ∉ B_2({x})`) are distinct,
non-adjacent, and have **strictly disjoint `1`-balls** `B_1({x})` and `B_1({y})` inside `U`. -/
theorem disjoint_iteratedBall_one_of_not_mem_two
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (hnot2 : y ∉ iteratedBall G U {x} 2) :
    x ≠ y ∧ ¬ G.Adj x y ∧
      Disjoint (iteratedBall G U {x} 1) (iteratedBall G U {y} 1) := by
  rw [mem_iteratedBall_two_singleton_iff G hx] at hnot2
  have hxy : x ≠ y := fun h => hnot2 ⟨hy, Or.inl h.symm⟩
  have hnadj : ¬ G.Adj x y := fun h => hnot2 ⟨hy, Or.inr (Or.inl h)⟩
  refine ⟨hxy, hnadj, Finset.disjoint_left.mpr (fun w hw1 hw2 => ?_)⟩
  rw [mem_iteratedBall_one_singleton_iff G hx] at hw1
  rw [mem_iteratedBall_one_singleton_iff G hy] at hw2
  rcases hw1.2 with rfl | hxw <;> rcases hw2.2 with rfl | hyw
  · exact hxy rfl
  · exact hnadj hyw.symm
  · exact hnadj hxw
  · exact hnot2 ⟨hy, Or.inr (Or.inr ⟨w, hw1.1, hxw, hyw.symm⟩)⟩

/-- **Radius-`2` `2`-Packing Domination & Heavy `2`-Ball Root Theorem**:
For every nonempty subset `C ⊆ U` of a graph `G` with `subIndepNum G U ≤ a` (`1 ≤ a`), there exist
an independent set `P ⊆ C` (`1 ≤ P.card ∧ P.card ≤ a`) and a root `r_star ∈ P` such that:
1. Distinct vertices of `P` are at `G[U]`-distance `≥ 3` (`∀ u ∈ P, ∀ v ∈ P, u ≠ v → v ∉ B_2({u})`),
2. Their `1`-balls `{B_1({u})}_{u ∈ P}` are pairwise disjoint in `U`
   (`∑ u ∈ P, (iteratedBall G U {u} 1).card ≤ U.card`),
3. Their `2`-balls cover all of `C` (`C ⊆ P.biUnion (fun u => iteratedBall G U {u} 2)`), and
4. **`C.card ≤ P.card * (iteratedBall G U {r_star} 2).card`** (in particular,
   **`C.card ≤ a * (iteratedBall G U {r_star} 2).card`**). -/
theorem exists_radiusTwo_dominating_indepSet_and_heavy_twoBall
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U C : Finset V} (hCU : C ⊆ U) (hC_ne : C.Nonempty)
    {a : ℕ} (ha : subIndepNum G U ≤ a) :
    ∃ (P : Finset V) (r_star : V),
      P ⊆ C ∧ r_star ∈ P ∧ 1 ≤ P.card ∧ P.card ≤ a ∧
      G.IsIndepSet (P : Set V) ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → v ∉ iteratedBall G U {u} 2) ∧
      ((P : Set V).PairwiseDisjoint (fun u => iteratedBall G U {u} 1)) ∧
      (∑ u ∈ P, (iteratedBall G U {u} 1).card) ≤ U.card ∧
      C ⊆ P.biUnion (fun u => iteratedBall G U {u} 2) ∧
      C.card ≤ P.card * (iteratedBall G U {r_star} 2).card ∧
      C.card ≤ a * (iteratedBall G U {r_star} 2).card := by
  classical
  let IsTwoPack : Finset V → Prop := fun P =>
    P ⊆ C ∧ ∀ u ∈ P, ∀ v ∈ P, u ≠ v → v ∉ iteratedBall G U {u} 2
  let ℱ := C.powerset.filter IsTwoPack
  have hempty : (∅ : Finset V) ∈ ℱ :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset C),
      Finset.empty_subset C, fun _ hu => (Finset.notMem_empty _ hu).elim⟩
  obtain ⟨P, hP_mem, hP_max⟩ := ℱ.exists_max_image Finset.card ⟨∅, hempty⟩
  obtain ⟨_, hPC, hP_pack⟩ := Finset.mem_filter.mp hP_mem
  have hPU : P ⊆ U := hPC.trans hCU
  -- Maximality implies `2`-ball domination `C ⊆ P.biUnion (B_2({·}))`
  have hdom : C ⊆ P.biUnion (fun u => iteratedBall G U {u} 2) := by
    intro x hxC
    by_contra hx_not
    rw [Finset.mem_biUnion] at hx_not
    push Not at hx_not
    have hxU : x ∈ U := hCU hxC
    have hx_notP : x ∉ P := fun h =>
      hx_not x h (mem_iteratedBall_self G hxU 2)
    let P' := insert x P
    have hP'_mem : P' ∈ ℱ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxC hPC),
        Finset.insert_subset hxC hPC, ?_⟩
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huP <;>
        rcases Finset.mem_insert.mp hv with rfl | hvP
      · exact (huv rfl).elim
      · intro hmem
        exact hx_not v hvP ((mem_iteratedBall_two_symm G hxU (hPU hvP)).mp hmem)
      · exact hx_not u huP
      · exact hP_pack u huP v hvP huv
    have hle := hP_max P' hP'_mem
    rw [Finset.card_insert_of_notMem hx_notP] at hle
    omega
  have hP_ne : P.Nonempty := by
    obtain ⟨x₀, hx₀C⟩ := hC_ne
    obtain ⟨u, huP, _⟩ := Finset.mem_biUnion.mp (hdom hx₀C)
    exact ⟨u, huP⟩
  have hP_ind : G.IsIndepSet (P : Set V) := by
    intro u hu v hv huv
    exact (disjoint_iteratedBall_one_of_not_mem_two G (hPU hu) (hPU hv)
      (hP_pack u hu v hv huv)).2.1
  have hP_le_a : P.card ≤ a := (card_le_subIndepNum_of_subset hPU hP_ind).trans ha
  have hP_disj1 : (P : Set V).PairwiseDisjoint (fun u => iteratedBall G U {u} 1) := by
    intro u hu v hv huv
    exact (disjoint_iteratedBall_one_of_not_mem_two G (hPU hu) (hPU hv)
      (hP_pack u hu v hv huv)).2.2
  have hsum1_le : (∑ u ∈ P, (iteratedBall G U {u} 1).card) ≤ U.card := by
    rw [← Finset.card_biUnion hP_disj1]
    exact Finset.card_le_card
      (Finset.biUnion_subset.mpr (fun u _ => iteratedBall_subset G U {u} 1))
  obtain ⟨r_star, hr_star_P, hr_max⟩ :=
    P.exists_max_image (fun u => (iteratedBall G U {u} 2).card) hP_ne
  have hC_le_P : C.card ≤ P.card * (iteratedBall G U {r_star} 2).card := by
    calc C.card
        ≤ (P.biUnion (fun u => iteratedBall G U {u} 2)).card := Finset.card_le_card hdom
      _ ≤ ∑ u ∈ P, (iteratedBall G U {u} 2).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ P, (iteratedBall G U {r_star} 2).card :=
          Finset.sum_le_sum (fun u hu => hr_max u hu)
      _ = P.card * (iteratedBall G U {r_star} 2).card := by simp
  have hC_le_a : C.card ≤ a * (iteratedBall G U {r_star} 2).card :=
    hC_le_P.trans (Nat.mul_le_mul_right _ hP_le_a)
  exact ⟨P, r_star, hPC, hr_star_P, hP_ne.card_pos, hP_le_a, hP_ind, hP_pack,
    hP_disj1, hsum1_le, hdom, hC_le_P, hC_le_a⟩

/-! ## Part 2: Log-Free Truncated-Markov Dyadic Regularization & Supersaturated Drop Theorem -/

/-- **Truncated-Markov Bounded-Range Dyadic Probe Regularization (Eliminating `log₂ M_max`)**:
Given `A : Finset V`, `M_max : ℕ`, and `deg : V → ℕ` with `∀ x ∈ A, deg x ≤ M_max` and
`1 ≤ ∑ x ∈ A, deg x`, pruning vertices below half the average degree before dyadic bucketing
yields a nonempty slice `A_star ⊆ A` and scale `Δ` (`1 ≤ Δ`, `Δ ≤ 2 * M_max`) such that:
* `∀ x ∈ A_star, deg x ≤ Δ ∧ Δ ≤ 2 * deg x`, and
* `∑ x ∈ A, deg x ≤ 2 * (Nat.log 2 ((A.card * M_max) / (∑ x ∈ A, deg x)) + 3) * A_star.card * Δ`.
Unlike `exists_dyadic_regularized_probe_zone` (whose bucket count `Nat.log 2 M_max + 1` grows with
`log₂ |W|`), the bucket count here depends **only on the inverse density `(A.card * M_max) / S_tot`**. -/
theorem exists_truncated_dyadic_regularized_probe_zone
    {V : Type*} [DecidableEq V]
    (A : Finset V) (M_max : ℕ) (deg : V → ℕ)
    (hdeg_le : ∀ x ∈ A, deg x ≤ M_max)
    (hsum_pos : 1 ≤ ∑ x ∈ A, deg x) :
    let S_tot := ∑ x ∈ A, deg x
    ∃ (A_star : Finset V) (Δ : ℕ),
      A_star ⊆ A ∧ A_star.Nonempty ∧
      1 ≤ Δ ∧ Δ ≤ 2 * M_max ∧
      (∀ x ∈ A_star, deg x ≤ Δ ∧ Δ ≤ 2 * deg x) ∧
      S_tot ≤ 2 * (Nat.log 2 ((A.card * M_max) / S_tot) + 3) * A_star.card * Δ := by
  classical
  intro S_tot
  have hA_ne : A.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hsum_pos
    simp at hsum_pos
  have hA_pos : 1 ≤ A.card := hA_ne.card_pos
  let A_hi := A.filter (fun x => S_tot ≤ 2 * A.card * deg x)
  let A_lo := A.filter (fun x => ¬ S_tot ≤ 2 * A.card * deg x)
  have hsplit_S : S_tot = (∑ x ∈ A_hi, deg x) + (∑ x ∈ A_lo, deg x) := by
    dsimp only [S_tot, A_hi, A_lo]
    exact (Finset.sum_filter_add_sum_filter_not A
      (fun x => (∑ y ∈ A, deg y) ≤ 2 * A.card * deg x) deg).symm
  have hlo_bound : 2 * A.card * (∑ x ∈ A_lo, deg x) ≤ A.card * (S_tot - 1) := by
    rw [Finset.mul_sum]
    calc ∑ x ∈ A_lo, 2 * A.card * deg x
        ≤ ∑ _x ∈ A_lo, (S_tot - 1) := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have hlt := (Finset.mem_filter.mp hx).2
          omega
      _ = A_lo.card * (S_tot - 1) := by simp
      _ ≤ A.card * (S_tot - 1) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ A))
  have hS_le_2hi : S_tot ≤ 2 * (∑ x ∈ A_hi, deg x) := by
    by_contra hlt
    push Not at hlt
    have h1 : 2 * A.card * (∑ x ∈ A_hi, deg x) ≤ A.card * (S_tot - 1) := by
      have : 2 * (∑ x ∈ A_hi, deg x) ≤ S_tot - 1 := by omega
      calc 2 * A.card * (∑ x ∈ A_hi, deg x)
          = A.card * (2 * (∑ x ∈ A_hi, deg x)) := by ring
        _ ≤ A.card * (S_tot - 1) := Nat.mul_le_mul_left A.card this
    have h2 : 2 * A.card * S_tot ≤ 2 * A.card * (S_tot - 1) := by
      calc 2 * A.card * S_tot
          = 2 * A.card * (∑ x ∈ A_hi, deg x) + 2 * A.card * (∑ x ∈ A_lo, deg x) := by
              rw [hsplit_S]; ring
        _ ≤ A.card * (S_tot - 1) + A.card * (S_tot - 1) := Nat.add_le_add h1 hlo_bound
        _ = 2 * A.card * (S_tot - 1) := by ring
    have hS_pos : 1 ≤ S_tot := hsum_pos
    have hcancel : S_tot ≤ S_tot - 1 := Nat.le_of_mul_le_mul_left h2 (by omega)
    omega
  have hAhi_ne : A_hi.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.sum_empty] at hS_le_2hi
    have hS_pos : 1 ≤ S_tot := hsum_pos
    omega
  have hdeg_pos_hi : ∀ x ∈ A_hi, 1 ≤ deg x := by
    intro x hx
    have hge := (Finset.mem_filter.mp hx).2
    have hS_pos : 1 ≤ S_tot := hsum_pos
    by_contra h0
    have hd0 : deg x = 0 := by omega
    rw [hd0, mul_zero] at hge
    omega
  let B_idx := A_hi.image (fun x => Nat.log 2 (deg x))
  have hB_ne : B_idx.Nonempty := hAhi_ne.image _
  let j_min := B_idx.min' hB_ne
  let j_max := B_idx.max' hB_ne
  have hB_sub_Icc : B_idx ⊆ Finset.Icc j_min j_max :=
    fun j hj => Finset.mem_Icc.mpr ⟨Finset.min'_le B_idx j hj, Finset.le_max' B_idx j hj⟩
  have hB_card_le_diff : B_idx.card ≤ j_max - j_min + 1 := by
    have h1 := Finset.card_le_card hB_sub_Icc
    rw [Nat.card_Icc] at h1
    have hmin_le_max : j_min ≤ j_max := Finset.min'_le B_idx j_max (Finset.max'_mem B_idx hB_ne)
    omega
  -- Bound `j_max - j_min + 1 ≤ Nat.log 2 ((A.card * M_max) / S_tot) + 3`
  obtain ⟨x_min, hx_min_hi, hxmin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem B_idx hB_ne)
  obtain ⟨x_max, hx_max_hi, hxmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem B_idx hB_ne)
  have hxmin_lt : deg x_min < 2 ^ (j_min + 1) := by
    change deg x_min < 2 ^ (B_idx.min' hB_ne + 1)
    rw [← hxmin_eq]
    exact Nat.lt_pow_succ_log_self (by decide) (deg x_min)
  have hxmax_ge : 2 ^ j_max ≤ deg x_max := by
    change 2 ^ (B_idx.max' hB_ne) ≤ deg x_max
    rw [← hxmax_eq]
    exact Nat.pow_log_le_self 2 (by have := hdeg_pos_hi x_max hx_max_hi; omega)
  have hS_lt_pow : S_tot < A.card * 2 ^ (j_min + 2) := by
    have hge := (Finset.mem_filter.mp hx_min_hi).2
    calc S_tot ≤ 2 * A.card * deg x_min := hge
      _ < 2 * A.card * 2 ^ (j_min + 1) :=
          Nat.mul_lt_mul_of_pos_left hxmin_lt (by omega)
      _ = A.card * 2 ^ (j_min + 2) := by ring
  have hpow_le_M : 2 ^ j_max ≤ M_max :=
    hxmax_ge.trans (hdeg_le x_max (Finset.mem_filter.mp hx_max_hi).1)
  have hB_card_bound : B_idx.card ≤ Nat.log 2 ((A.card * M_max) / S_tot) + 3 := by
    by_cases hgap : j_min + 2 ≤ j_max
    · let d := j_max - (j_min + 2)
      have hj_eq : j_max = (j_min + 2) + d := by dsimp only [d]; omega
      have hmul_pow : S_tot * 2 ^ d ≤ A.card * M_max := by
        calc S_tot * 2 ^ d
            ≤ (A.card * 2 ^ (j_min + 2)) * 2 ^ d :=
              Nat.mul_le_mul_right (2 ^ d) hS_lt_pow.le
          _ = A.card * (2 ^ (j_min + 2) * 2 ^ d) := by ring
          _ = A.card * 2 ^ j_max := by rw [← pow_add, ← hj_eq]
          _ ≤ A.card * M_max := Nat.mul_le_mul_left A.card hpow_le_M
      have hpow_div : 2 ^ d ≤ (A.card * M_max) / S_tot := by
        refine (Nat.le_div_iff_mul_le hsum_pos).mpr ?_
        calc 2 ^ d * S_tot = S_tot * 2 ^ d := Nat.mul_comm _ _
          _ ≤ A.card * M_max := hmul_pow
      have hd_le_log : d ≤ Nat.log 2 ((A.card * M_max) / S_tot) := by
        have h1 := Nat.log_mono_right (b := 2) hpow_div
        rwa [Nat.log_pow (by decide)] at h1
      omega
    · omega
  -- Partition `A_hi` by `Nat.log 2 (deg x)` and pick the heaviest bucket `j_star ∈ B_idx`
  let bucket : ℕ → Finset V := fun j => A_hi.filter (fun x => Nat.log 2 (deg x) = j)
  let wt : ℕ → ℕ := fun j => ∑ x ∈ bucket j, deg x
  have hsum_buckets : (∑ x ∈ A_hi, deg x) = ∑ j ∈ B_idx, wt j := by
    have hbi : B_idx.biUnion bucket = A_hi := by
      ext x
      simp only [B_idx, bucket, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, ⟨hx, _⟩⟩; exact hx
      · intro hx; exact ⟨Nat.log 2 (deg x), ⟨x, hx, rfl⟩, hx, rfl⟩
    have hdisj_b : (B_idx : Set ℕ).PairwiseDisjoint bucket := by
      intro j₁ _ j₂ _ hne
      change Disjoint (bucket j₁) (bucket j₂)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    conv_lhs => rw [← hbi]
    exact Finset.sum_biUnion hdisj_b
  obtain ⟨j_star, hj_star_B, hj_max_wt⟩ := B_idx.exists_max_image wt hB_ne
  let A_star := bucket j_star
  let Δ := 2 ^ (j_star + 1)
  obtain ⟨x_star, hx_star_hi, hx_star_eq⟩ := Finset.mem_image.mp hj_star_B
  have hx_star_Astar : x_star ∈ A_star := Finset.mem_filter.mpr ⟨hx_star_hi, hx_star_eq⟩
  have hΔ_pos : 1 ≤ Δ := Nat.one_le_pow _ 2 (by decide)
  have hΔ_le_2M : Δ ≤ 2 * M_max := by
    have hpow_j : 2 ^ j_star ≤ deg x_star := by
      rw [← hx_star_eq]
      exact Nat.pow_log_le_self 2 (by have := hdeg_pos_hi x_star hx_star_hi; omega)
    have hd_le_M : deg x_star ≤ M_max := hdeg_le x_star (Finset.mem_filter.mp hx_star_hi).1
    dsimp only [Δ]
    rw [pow_succ]
    omega
  have hA_star_bounds : ∀ x ∈ A_star, deg x ≤ Δ ∧ Δ ≤ 2 * deg x := by
    intro x hx
    obtain ⟨hx_hi, hlog_eq⟩ := Finset.mem_filter.mp hx
    have h1 : deg x < 2 ^ (j_star + 1) := by
      rw [← hlog_eq]
      exact Nat.lt_pow_succ_log_self (by decide) (deg x)
    have h2 : 2 ^ j_star ≤ deg x := by
      rw [← hlog_eq]
      exact Nat.pow_log_le_self 2 (by have := hdeg_pos_hi x hx_hi; omega)
    dsimp only [Δ]
    rw [pow_succ]
    omega
  have hwt_le : wt j_star ≤ A_star.card * Δ := by
    calc wt j_star = ∑ x ∈ A_star, deg x := rfl
      _ ≤ ∑ _x ∈ A_star, Δ := Finset.sum_le_sum (fun x hx => (hA_star_bounds x hx).1)
      _ = A_star.card * Δ := by simp
  have hhi_le : (∑ x ∈ A_hi, deg x) ≤ B_idx.card * (A_star.card * Δ) := by
    rw [hsum_buckets]
    calc ∑ j ∈ B_idx, wt j
        ≤ ∑ _j ∈ B_idx, wt j_star := Finset.sum_le_sum (fun j hj => hj_max_wt j hj)
      _ = B_idx.card * wt j_star := by simp
      _ ≤ B_idx.card * (A_star.card * Δ) := Nat.mul_le_mul_left _ hwt_le
  have hfinal :
      S_tot ≤ 2 * (Nat.log 2 ((A.card * M_max) / S_tot) + 3) * A_star.card * Δ := by
    calc S_tot ≤ 2 * (∑ x ∈ A_hi, deg x) := hS_le_2hi
      _ ≤ 2 * (B_idx.card * (A_star.card * Δ)) := Nat.mul_le_mul_left 2 hhi_le
      _ ≤ 2 * ((Nat.log 2 ((A.card * M_max) / S_tot) + 3) * (A_star.card * Δ)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hB_card_bound)
      _ = 2 * (Nat.log 2 ((A.card * M_max) / S_tot) + 3) * A_star.card * Δ := by ring
  exact ⟨A_star, Δ, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
    ⟨x_star, hx_star_Astar⟩, hΔ_pos, hΔ_le_2M, hA_star_bounds, hfinal⟩

/-- **Log-Free Supersaturated Minimum-Non-Degree Core Theorem (Eliminating `log₂ |W|`)**:
On any nonempty `D`-minimum-non-degree subset `S ⊆ W` (`W.card ≤ 2 * S.card`,
`∀ u ∈ S, D ≤ nondeg_S(u)`) of an `InducedFree (cycleGraph 6)` graph `G` with
`2 ≤ subIndepNum G W ≤ a`, `2 * a ≤ D`, and `4 * a ^ 2 * S.card ≤ D ^ 2`, let
`L := Nat.log 2 ((8 * a ^ 3 * W.card ^ 3) / D ^ 3) + 3` (depending **only** on `a` and `|W| / D`,
completely independent of `|W|` at bounded `|W| / D`!). Then **at least one** of the following
holds:
1. **Private `(1 / 2)`-Multiplicative `α`-Drop (Zero `log₂ |W|` Factor)**:
   `∃ A_star ⊆ W, A_star.Nonempty ∧ D ^ 3 ≤ 32 * a ^ 3 * L * W.card ^ 2 * A_star.card ∧ 2 * subIndepNum G A_star ≤ subIndepNum G W`,
2. **Mirsky `√α`-Clique Lower Bound**: `subIndepNum G W ≤ 32 * (subCliqueNum G W) ^ 2`, **or**
3. **Log-Free `√(α / 2)`-Chain-Drop in `B \ B₀`**:
   `∃ Z ⊆ W, Z.Nonempty ∧ D ^ 3 ≤ 64 * a ^ 3 * L * W.card ^ 2 * Z.card ∧ subIndepNum G Z + Nat.sqrt (subIndepNum G W / 2) ≤ subIndepNum G W`. -/
theorem logFree_supersaturated_sqrtClique_or_drop_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W S : Finset V} (hSW : S ⊆ W) (hS_ne : S.Nonempty)
    {a D : ℕ} (hW_ge2 : 2 ≤ subIndepNum G W) (hW_ind : subIndepNum G W ≤ a)
    (hS_minD : ∀ u ∈ S, D ≤ (S.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)
    (h2a_le_D : 2 * a ≤ D) (h4a2S_le_D2 : 4 * a ^ 2 * S.card ≤ D ^ 2) :
    let L := Nat.log 2 ((8 * a ^ 3 * W.card ^ 3) / D ^ 3) + 3
    (∃ A_star ⊆ W, A_star.Nonempty ∧
      D ^ 3 ≤ 32 * a ^ 3 * L * W.card ^ 2 * A_star.card ∧
      2 * subIndepNum G A_star ≤ subIndepNum G W) ∨
    subIndepNum G W ≤ 32 * (subCliqueNum G W) ^ 2 ∨
    (∃ Z ⊆ W, Z.Nonempty ∧
      D ^ 3 ≤ 64 * a ^ 3 * L * W.card ^ 2 * Z.card ∧
      subIndepNum G Z + Nat.sqrt (subIndepNum G W / 2) ≤ subIndepNum G W) := by
  intro L
  have ha_pos : 1 ≤ a := by omega
  have hD_pos : 1 ≤ D := by omega
  have hS_le_W : S.card ≤ W.card := Finset.card_le_card hSW
  have hS_ind : subIndepNum G S ≤ a := (subIndepNum_mono hSW).trans hW_ind
  obtain ⟨u, _, v, _, _, hnot_uv, hD3_cross⟩ :=
    exists_nonedge_crossNonedges_ge_of_minNondeg_core
      G hS_ne ha_pos hS_ind hS_minD h2a_le_D h4a2S_le_D2
  dsimp only at hD3_cross
  let A := S.filter (fun x => x ≠ u ∧ x ≠ v ∧ ¬ G.Adj u x ∧ G.Adj v x)
  let B := S.filter (fun y => y ≠ u ∧ y ≠ v ∧ G.Adj u y ∧ ¬ G.Adj v y)
  let degB : V → ℕ := fun x => (B.filter (fun y => ¬ G.Adj x y)).card
  let S_tot := ∑ x ∈ A, degB x
  have hD3_Stot : D ^ 3 ≤ 8 * a ^ 3 * S.card * S_tot := hD3_cross
  have hStot_pos : 1 ≤ S_tot := by
    by_contra h0
    have hs0 : S_tot = 0 := by omega
    rw [hs0, mul_zero] at hD3_Stot
    have : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD_pos
    omega
  obtain ⟨A_star, Δ, hA_star_A, hA_star_ne, hΔ_pos, hΔ_le_2B, hA_star_bounds, hStot_le⟩ :=
    exists_truncated_dyadic_regularized_probe_zone A B.card degB
      (fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)) hStot_pos
  have hA_le_W : A.card ≤ W.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hS_le_W
  have hB_le_W : B.card ≤ W.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hS_le_W
  have hAstar_le_W : A_star.card ≤ W.card := (Finset.card_le_card hA_star_A).trans hA_le_W
  have hA_star_W : A_star ⊆ W := (hA_star_A.trans (Finset.filter_subset _ _)).trans hSW
  -- Compare `Nat.log 2 ((A.card * B.card) / S_tot) + 3 ≤ L`
  have hquot_le : (A.card * B.card) / S_tot ≤ (8 * a ^ 3 * W.card ^ 3) / D ^ 3 := by
    have hD3_pos : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD_pos
    have h1 : ((A.card * B.card) / S_tot) * S_tot ≤ W.card ^ 2 := by
      calc ((A.card * B.card) / S_tot) * S_tot
          ≤ A.card * B.card := Nat.div_mul_le_self _ _
        _ ≤ W.card * W.card := Nat.mul_le_mul hA_le_W hB_le_W
        _ = W.card ^ 2 := (sq W.card).symm
    have h2 : D ^ 3 ≤ 8 * a ^ 3 * W.card * S_tot :=
      hD3_Stot.trans (Nat.mul_le_mul_right S_tot (Nat.mul_le_mul_left (8 * a ^ 3) hS_le_W))
    have h3 : (((A.card * B.card) / S_tot) * D ^ 3) * S_tot ≤
        (8 * a ^ 3 * W.card ^ 3) * S_tot := by
      calc (((A.card * B.card) / S_tot) * D ^ 3) * S_tot
          = ((A.card * B.card) / S_tot) * S_tot * D ^ 3 := by ring
        _ ≤ W.card ^ 2 * (8 * a ^ 3 * W.card * S_tot) := Nat.mul_le_mul h1 h2
        _ = (8 * a ^ 3 * W.card ^ 3) * S_tot := by ring
    have h4 : ((A.card * B.card) / S_tot) * D ^ 3 ≤ 8 * a ^ 3 * W.card ^ 3 :=
      Nat.le_of_mul_le_mul_right h3 hStot_pos
    exact (Nat.le_div_iff_mul_le hD3_pos).mpr h4
  have hL_ge : Nat.log 2 ((A.card * B.card) / S_tot) + 3 ≤ L :=
    Nat.add_le_add_right (Nat.log_mono_right hquot_le) 3
  have hD3_Astar_Δ : D ^ 3 ≤ 16 * a ^ 3 * L * W.card * A_star.card * Δ := by
    calc D ^ 3 ≤ 8 * a ^ 3 * S.card * S_tot := hD3_Stot
      _ ≤ 8 * a ^ 3 * W.card *
            (2 * (Nat.log 2 ((A.card * B.card) / S_tot) + 3) * A_star.card * Δ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (8 * a ^ 3) hS_le_W) hStot_le
      _ ≤ 8 * a ^ 3 * W.card * (2 * L * A_star.card * Δ) := by
          refine Nat.mul_le_mul_left _ ?_
          exact Nat.mul_le_mul_right Δ
            (Nat.mul_le_mul_right A_star.card (Nat.mul_le_mul_left 2 hL_ge))
      _ = 16 * a ^ 3 * L * W.card * A_star.card * Δ := by ring
  by_cases hhalf_drop : 2 * subIndepNum G A_star ≤ subIndepNum G W
  · left
    have hΔ_le_2W : Δ ≤ 2 * W.card := hΔ_le_2B.trans (Nat.mul_le_mul_left 2 hB_le_W)
    refine ⟨A_star, hA_star_W, hA_star_ne, ?_, hhalf_drop⟩
    calc D ^ 3 ≤ 16 * a ^ 3 * L * W.card * A_star.card * Δ := hD3_Astar_Δ
      _ ≤ 16 * a ^ 3 * L * W.card * A_star.card * (2 * W.card) :=
          Nat.mul_le_mul_left _ hΔ_le_2W
      _ = 32 * a ^ 3 * L * W.card ^ 2 * A_star.card := by ring
  · let k := subIndepNum G A_star
    have hk_gt : subIndepNum G W < 2 * k := not_le.mp hhalf_drop
    have hk_ge2 : 2 ≤ k := by omega
    let d₀ := Nat.sqrt k + 1
    have hd₀_le_k : d₀ ≤ k := by
      have hsq : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
      have hlt_k : Nat.sqrt k < k := by
        by_contra hge
        have h1 : k ≤ Nat.sqrt k := not_lt.mp hge
        have : k * k ≤ k * 1 := by
          calc k * k ≤ Nat.sqrt k * Nat.sqrt k := Nat.mul_le_mul h1 h1
            _ ≤ k := hsq
            _ = k * 1 := by ring
        have hk_le1 : k ≤ 1 := Nat.le_of_mul_le_mul_left this (by omega)
        omega
      dsimp only [d₀]; omega
    obtain ⟨JA, hJA_star, hJA_ind, hJA_card⟩ := exists_isIndepSet_card_eq_subIndepNum G A_star
    have hcard_eq : Fintype.card {x // x ∈ JA} = k := by rw [Fintype.card_coe, hJA_card]
    let eA : Fin k ≃ {x // x ∈ JA} :=
      (finCongr hcard_eq.symm).trans (Fintype.equivFin {x // x ∈ JA}).symm
    let I : Fin k → V := fun i => (eA i).1
    have hI_inj : Function.Injective I := fun i₁ i₂ h => eA.injective (Subtype.ext h)
    have hI_star : ∀ i : Fin k, I i ∈ A_star := fun i => hJA_star (eA i).2
    have hI_A : ∀ i : Fin k, I i ∈ A := fun i => hA_star_A (hI_star i)
    have hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j) :=
      fun i j hij => hJA_ind (eA i).2 (eA j).2 (fun h => hij (hI_inj h))
    have hI_upper : ∀ i : Fin k, (B.filter (fun y => ¬ G.Adj y (I i))).card ≤ Δ := by
      intro i
      have hsym : B.filter (fun y => ¬ G.Adj y (I i)) =
          B.filter (fun y => ¬ G.Adj (I i) y) := by ext y; simp [G.adj_comm]
      rw [hsym]
      exact (hA_star_bounds (I i) (hI_star i)).1
    let S₁ := ∑ i : Fin k, (B.filter (fun y => ¬ G.Adj y (I i))).card
    have hkΔ_le_2S₁ : k * Δ ≤ 2 * S₁ := by
      calc k * Δ = ∑ _i : Fin k, Δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin k, 2 * (B.filter (fun y => ¬ G.Adj y (I i))).card := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have hsym : B.filter (fun y => ¬ G.Adj y (I i)) =
                B.filter (fun y => ¬ G.Adj (I i) y) := by ext y; simp [G.adj_comm]
            rw [hsym]
            exact (hA_star_bounds (I i) (hI_star i)).2
        _ = 2 * S₁ := by rw [← Finset.mul_sum]
    rcases mirsky_clique_or_deep_chainDrop_of_inducedFree_cycleGraph_six
      hfree (U := S) hnot_uv (by dsimp only [d₀]; omega : 1 ≤ d₀) hd₀_le_k
      I hI_inj hI_A hI_ind hI_upper with
      hmirsky | ⟨hBge_card, hBge_drop⟩
    · right; left
      have hcl_SW : subCliqueNum G S ≤ subCliqueNum G W := subCliqueNum_mono hSW
      have hd₀_sub : d₀ - 1 = Nat.sqrt k := by dsimp only [d₀]; omega
      have hkΔ_le : Δ * k ≤ Δ * (4 * Nat.sqrt k * subCliqueNum G W) := by
        calc Δ * k = k * Δ := by ring
          _ ≤ 2 * S₁ := hkΔ_le_2S₁
          _ ≤ 2 * (2 * (d₀ - 1) * Δ * subCliqueNum G S) := Nat.mul_le_mul_left 2 hmirsky
          _ ≤ 2 * (2 * (d₀ - 1) * Δ * subCliqueNum G W) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hcl_SW)
          _ = Δ * (4 * (d₀ - 1) * subCliqueNum G W) := by ring
          _ = Δ * (4 * Nat.sqrt k * subCliqueNum G W) := by rw [hd₀_sub]
      have hk_le_4 : k ≤ 4 * Nat.sqrt k * subCliqueNum G W :=
        Nat.le_of_mul_le_mul_left hkΔ_le hΔ_pos
      have hsq_k : k ^ 2 ≤ 16 * k * (subCliqueNum G W) ^ 2 := by
        calc k ^ 2 ≤ (4 * Nat.sqrt k * subCliqueNum G W) ^ 2 := Nat.pow_le_pow_left hk_le_4 2
          _ = 16 * (Nat.sqrt k * Nat.sqrt k) * (subCliqueNum G W) ^ 2 := by ring
          _ ≤ 16 * k * (subCliqueNum G W) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Nat.sqrt_le k))
      have hk_le_16 : k ≤ 16 * (subCliqueNum G W) ^ 2 := by
        have : k * k ≤ k * (16 * (subCliqueNum G W) ^ 2) := by
          calc k * k = k ^ 2 := by ring
            _ ≤ 16 * k * (subCliqueNum G W) ^ 2 := hsq_k
            _ = k * (16 * (subCliqueNum G W) ^ 2) := by ring
        exact Nat.le_of_mul_le_mul_left this (by omega)
      omega
    · right; right
      let B_ge := B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)
      have hBge_W : B_ge ⊆ W :=
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hSW
      have hΔ_le_4Bge : Δ ≤ 4 * B_ge.card := by
        have h1 : k * Δ ≤ k * (4 * B_ge.card) := by
          calc k * Δ ≤ 2 * S₁ := hkΔ_le_2S₁
            _ ≤ 2 * (2 * k * B_ge.card) := Nat.mul_le_mul_left 2 hBge_card
            _ = k * (4 * B_ge.card) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have hBge_ne : B_ge.Nonempty := Finset.card_pos.mp (by omega)
      have hD3_le_Z : D ^ 3 ≤ 64 * a ^ 3 * L * W.card ^ 2 * B_ge.card := by
        calc D ^ 3 ≤ 16 * a ^ 3 * L * W.card * A_star.card * Δ := hD3_Astar_Δ
          _ ≤ 16 * a ^ 3 * L * W.card * W.card * (4 * B_ge.card) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hAstar_le_W) hΔ_le_4Bge
          _ = 64 * a ^ 3 * L * W.card ^ 2 * B_ge.card := by ring
      have hsqrt_le : Nat.sqrt (subIndepNum G W / 2) ≤ d₀ := by
        have hdiv_le : subIndepNum G W / 2 ≤ k := by omega
        exact (Nat.sqrt_le_sqrt hdiv_le).trans (Nat.le_succ _)
      have hdrop_W : subIndepNum G B_ge + Nat.sqrt (subIndepNum G W / 2) ≤ subIndepNum G W :=
        (Nat.add_le_add_left hsqrt_le _).trans (hBge_drop.trans (subIndepNum_mono hSW))
      exact ⟨B_ge, hBge_W, hBge_ne, hD3_le_Z, hdrop_W⟩

/-! ## Part 3: Hub-Neighborhood Persistence Closure, `s`-Step Iterated Hub-Cluster Pinning, and `P_{15}` Witness -/

/-- **General Constant-Fraction (`η`) Multiplicative-`α`-Drop Scale-Free Potential Closure Lemma**:
For any `0 < c`, `0 < η ≤ 1`, `0 < ρ < 1`, and exponent `E` satisfying
`(c * Real.log (1 / η)) / (- Real.log ρ) ≤ E`, every subset `Z ⊆ W` with
`η * (W.card : ℝ) ≤ (Z.card : ℝ)` and `(subIndepNum G Z : ℝ) ≤ ρ * (subIndepNum G W : ℝ)`
satisfies the exact active-potential closure inequality
`(W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E`. -/
theorem linearSlice_mulIndepDrop_closes_scaleFree_potential
    {V : Type*} (G : SimpleGraph V)
    {c η ρ E : ℝ} (hc_pos : 0 < c)
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1)
    (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hE_ge : (c * Real.log (1 / η)) / (- Real.log ρ) ≤ E)
    {W Z : Finset V}
    (hZ_card : η * (W.card : ℝ) ≤ (Z.card : ℝ))
    (hZ_drop : (subIndepNum G Z : ℝ) ≤ ρ * (subIndepNum G W : ℝ)) :
    (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
      (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
  by_cases hW0 : W.card = 0
  · have hZ_nn : (0 : ℝ) ≤ (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by positivity
    rw [hW0, Nat.cast_zero, Real.zero_rpow hc_pos.ne', zero_mul]
    exact hZ_nn
  · have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW0)
    have hZ_pos : (0 : ℝ) < (Z.card : ℝ) := lt_of_lt_of_le (mul_pos hη_pos hW_pos) hZ_card
    have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt1
    have hneg_logρ_pos : 0 < - Real.log ρ := neg_pos.mpr hlogρ_neg
    have h1_le_invη : 1 ≤ 1 / η := one_le_one_div hη_pos hη_le1
    have hlog_inv_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg h1_le_invη
    have hE_nn : 0 ≤ E :=
      le_trans (div_nonneg (mul_nonneg hc_pos.le hlog_inv_nn) hneg_logρ_pos.le) hE_ge
    -- `(1 / η) ^ c * ρ ^ E ≤ 1`
    have hprod_le1 : (1 / η) ^ c * (ρ ^ E) ≤ 1 := by
      let E₀ : ℝ := (c * Real.log (1 / η)) / (- Real.log ρ)
      have hρE_le : ρ ^ E ≤ ρ ^ E₀ :=
        Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt1.le hE_ge
      have hinv_pos : 0 < 1 / η := one_div_pos.mpr hη_pos
      have hprod_eq1 : (1 / η) ^ c * (ρ ^ E₀) = 1 := by
        rw [Real.rpow_def_of_pos hinv_pos, Real.rpow_def_of_pos hρ_pos, ← Real.exp_add]
        have hlogρ_ne : Real.log ρ ≠ 0 := hlogρ_neg.ne
        have hzero : Real.log (1 / η) * c + Real.log ρ * E₀ = 0 := by
          dsimp only [E₀]
          rw [mul_div_assoc', div_neg, mul_comm (Real.log ρ), mul_div_cancel_right₀ _ hlogρ_ne]
          ring
        rw [hzero, Real.exp_zero]
      calc (1 / η) ^ c * (ρ ^ E)
          ≤ (1 / η) ^ c * (ρ ^ E₀) := mul_le_mul_of_nonneg_left hρE_le (by positivity)
        _ = 1 := hprod_eq1
    have hW_le_invZ : (W.card : ℝ) ≤ (1 / η) * (Z.card : ℝ) := by
      have h1 : (W.card : ℝ) * η ≤ (Z.card : ℝ) := by linarith
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hη_pos]
      exact h1
    have hWc_le : (W.card : ℝ) ^ c ≤ (1 / η) ^ c * (Z.card : ℝ) ^ c := by
      calc (W.card : ℝ) ^ c
          ≤ ((1 / η) * (Z.card : ℝ)) ^ c :=
            Real.rpow_le_rpow (by positivity) hW_le_invZ hc_pos.le
        _ = (1 / η) ^ c * (Z.card : ℝ) ^ c :=
            Real.mul_rpow (by positivity) (by positivity)
    have hαE_le : (subIndepNum G Z : ℝ) ^ E ≤ ρ ^ E * (subIndepNum G W : ℝ) ^ E := by
      calc (subIndepNum G Z : ℝ) ^ E
          ≤ (ρ * (subIndepNum G W : ℝ)) ^ E :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hZ_drop hE_nn
        _ = ρ ^ E * (subIndepNum G W : ℝ) ^ E :=
            Real.mul_rpow hρ_pos.le (Nat.cast_nonneg _)
    calc (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E
        ≤ ((1 / η) ^ c * (Z.card : ℝ) ^ c) * (ρ ^ E * (subIndepNum G W : ℝ) ^ E) :=
          mul_le_mul hWc_le hαE_le (by positivity) (by positivity)
      _ = ((1 / η) ^ c * ρ ^ E) * ((Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) := by ring
      _ ≤ 1 * ((Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) :=
          mul_le_mul_of_nonneg_right hprod_le1 (by positivity)
      _ = (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := one_mul _

/-- **Macroscopic Hub-Neighborhood `(15 / 16)`-Drop Closure**:
If a Branch-B hub vertex `x₀ ∈ W` has macroscopic `G`-neighborhood `N₀ := W.filter (G.Adj x₀ ·)`
satisfying `(c_c4 ^ 2 / 1024) * (W.card : ℝ) < (N₀.card : ℝ)` and
`16 * subIndepNum G N₀ ≤ 15 * subIndepNum G W`, then `N₀` is a nonempty proper subset of `W`
that directly closes the scale-free active potential whenever
`(c * Real.log (1024 / c_c4 ^ 2)) / (- Real.log (15 / 16)) ≤ E`. -/
theorem hubNeighborhood_indepDrop_closes_scaleFree_potential
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {c E : ℝ} (hc_pos : 0 < c)
    (hE_hub :
      let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
      (c * Real.log (1024 / c_c4 ^ (2 : ℕ))) / (- Real.log (15 / 16)) ≤ E)
    {W : Finset V} {x₀ : V} (hx₀ : x₀ ∈ W)
    (hN_big :
      let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
      (c_c4 ^ (2 : ℕ) / 1024) * (W.card : ℝ) < ((W.filter (fun w => G.Adj x₀ w)).card : ℝ))
    (hN_drop : 16 * subIndepNum G (W.filter (fun w => G.Adj x₀ w)) ≤ 15 * subIndepNum G W) :
    let N₀ := W.filter (fun w => G.Adj x₀ w)
    N₀ ⊆ W ∧ N₀.Nonempty ∧ N₀.card < W.card ∧
      (W.card : ℝ) ^ c * (subIndepNum G N₀ : ℝ) ^ E ≤
        (N₀.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
  intro N₀
  let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
  let η : ℝ := c_c4 ^ (2 : ℕ) / 1024
  have hη_pos : 0 < η := by dsimp only [η, c_c4]; positivity
  have hη_le1 : η ≤ 1 := by dsimp only [η, c_c4]; norm_num
  have hW_ne : W.Nonempty := ⟨x₀, hx₀⟩
  have hW_pos_r : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW_ne.card_pos
  have hN_gt : η * (W.card : ℝ) < (N₀.card : ℝ) := hN_big
  have hN_ne : N₀.Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < (N₀.card : ℝ) := lt_trans (mul_pos hη_pos hW_pos_r) hN_gt
    exact_mod_cast this
  have hx₀_not_N₀ : x₀ ∉ N₀ := fun h => G.loopless.irrefl x₀ (Finset.mem_filter.mp h).2
  have hN_lt_W : N₀.card < W.card :=
    Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ W, fun heq => hx₀_not_N₀ (heq ▸ hx₀)⟩)
  have hdrop_r : (subIndepNum G N₀ : ℝ) ≤ (15 / 16 : ℝ) * (subIndepNum G W : ℝ) := by
    have : (16 : ℝ) * (subIndepNum G N₀ : ℝ) ≤ 15 * (subIndepNum G W : ℝ) := by
      exact_mod_cast hN_drop
    linarith
  have hinv_eq : 1 / η = 1024 / c_c4 ^ (2 : ℕ) := by
    dsimp only [η]; field_simp
  have hE_ge : (c * Real.log (1 / η)) / (- Real.log (15 / 16)) ≤ E := by
    rw [hinv_eq]; exact hE_hub
  refine ⟨Finset.filter_subset _ W, hN_ne, hN_lt_W,
    linearSlice_mulIndepDrop_closes_scaleFree_potential G hc_pos hη_pos hη_le1
      (by norm_num) (by norm_num) hE_ge hN_gt.le hdrop_r⟩

section ClassicalIteratedHubSection

open Classical

/-- **`s`-Step Iterated Positive-Density `(hardConflictGraph)ᶜ` Hub-Cluster Pinning Engine**:
Starting from any pairwise-disjoint `k`-independent block family `J : Fin T → Finset V` inside
`W₀` of an `InducedFree (cycleGraph 6)` graph `G`, for every depth `s : ℕ` satisfying
`1 ≤ (c_c4 / 256) ^ s * (T : ℝ)` and `1 ≤ c_c4 ^ s * (k : ℝ)` (`c_c4 = 1 / (2 * 10 ^ 24)`),
**either**:
1. **`s`-Step Nested Clique Extension (`s + 1 ≤ subCliqueNum G W₀`)**: `s` consecutive steps of
   positive-density `(hardConflictGraph)ᶜ` hub pinning succeed, producing a nonempty residual
   sub-bundle `U_s ⊆ W₀` with `((c_c4 ^ 2 / 256) ^ s) * (T * k : ℝ) ≤ (U_s.card : ℝ)`,
   `s + subCliqueNum G U_s ≤ subCliqueNum G W₀`, and `s + 1 ≤ subCliqueNum G W₀`, **or**
2. **Dense-`hardConflictGraph` (`G`-Sparse) Sub-Bundle at Depth `i < s`**: at some depth `i < s`,
   there exist `T_i ≥ 1`, `k_i ≥ 1`, and a pairwise-disjoint `k_i`-independent sub-bundle
   `J_i : Fin T_i → Finset V` inside `W₀` with
   `((c_c4 ^ 2 / 256) ^ i) * (T * k : ℝ) ≤ ((Finset.univ.biUnion J_i).card : ℝ)`,
   `256 * |nonHardPairs(J_i)| ≤ T_i ^ 2`, and global `G`-edge sparsity
   `128 * E_G(Finset.univ.biUnion J_i) ≤ (Finset.univ.biUnion J_i).card ^ 2`. -/
theorem iterated_hubPinning_clique_or_sparseCore_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    (s : ℕ) :
    let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
    ∀ {W₀ : Finset V} {T k : ℕ} (J : Fin T → Finset V),
      (∀ t : Fin T, J t ⊆ W₀) →
      ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J →
      (∀ t : Fin T, G.IsIndepSet ((J t) : Set V)) →
      (∀ t : Fin T, (J t).card = k) →
      1 ≤ (c_c4 / 256) ^ s * (T : ℝ) →
      1 ≤ c_c4 ^ s * (k : ℝ) →
      (∃ U_s ⊆ W₀, U_s.Nonempty ∧
        (c_c4 ^ (2 : ℕ) / 256) ^ s * ((T * k : ℕ) : ℝ) ≤ (U_s.card : ℝ) ∧
        s + subCliqueNum G U_s ≤ subCliqueNum G W₀ ∧
        s + 1 ≤ subCliqueNum G W₀) ∨
      (∃ (i T_i k_i : ℕ) (J_i : Fin T_i → Finset V),
        i < s ∧ 1 ≤ T_i ∧ 1 ≤ k_i ∧
        (∀ t : Fin T_i, J_i t ⊆ W₀ ∧ G.IsIndepSet ((J_i t) : Set V) ∧ (J_i t).card = k_i) ∧
        ((Finset.univ : Finset (Fin T_i)) : Set (Fin T_i)).PairwiseDisjoint J_i ∧
        (c_c4 ^ (2 : ℕ) / 256) ^ i * ((T * k : ℕ) : ℝ) ≤
          (((Finset.univ : Finset (Fin T_i)).biUnion J_i).card : ℝ) ∧
        128 * (∑ u ∈ (Finset.univ : Finset (Fin T_i)).biUnion J_i,
          (((Finset.univ : Finset (Fin T_i)).biUnion J_i).filter (fun w => G.Adj u w)).card) ≤
          ((Finset.univ : Finset (Fin T_i)).biUnion J_i).card ^ 2) := by
  intro c_c4
  have hc_pos : 0 < c_c4 := by dsimp only [c_c4]; positivity
  have hc_le1 : c_c4 ≤ 1 := by dsimp only [c_c4]; norm_num
  have hγT_le1 : c_c4 / 256 ≤ 1 := by dsimp only [c_c4]; norm_num
  induction s with
  | zero =>
    intro W₀ T k J hJW₀ hdisj hJ_ind hJ_card hT0 hk0
    left
    have hT_pos : 1 ≤ T := by
      have : (1 : ℝ) ≤ (T : ℝ) := by simpa using hT0
      exact_mod_cast this
    have hk_pos : 1 ≤ k := by
      have : (1 : ℝ) ≤ (k : ℝ) := by simpa using hk0
      exact_mod_cast this
    let U₀ := (Finset.univ : Finset (Fin T)).biUnion J
    have hU₀_sub : U₀ ⊆ W₀ := Finset.biUnion_subset.mpr (fun t _ => hJW₀ t)
    have hU₀_card : U₀.card = T * k := by
      rw [Finset.card_biUnion hdisj]; simp [hJ_card]
    have hU₀_ne : U₀.Nonempty :=
      Finset.card_pos.mp (by rw [hU₀_card]; exact Nat.mul_pos hT_pos hk_pos)
    have hcl_mono : subCliqueNum G U₀ ≤ subCliqueNum G W₀ := subCliqueNum_mono hU₀_sub
    have hcl1 : 1 ≤ subCliqueNum G U₀ := one_le_subCliqueNum hU₀_ne
    refine ⟨U₀, hU₀_sub, hU₀_ne, ?_, by omega, by omega⟩
    rw [hU₀_card]; simp
  | succ s ih =>
    intro W₀ T k J hJW₀ hdisj hJ_ind hJ_card hTs hks
    have hpowT_le1 : (c_c4 / 256) ^ (s + 1) ≤ 1 := pow_le_one₀ (by positivity) hγT_le1
    have hpowk_le1 : c_c4 ^ (s + 1) ≤ 1 := pow_le_one₀ hc_pos.le hc_le1
    have hT_pos : 1 ≤ T := by
      have h1 : (1 : ℝ) ≤ 1 * (T : ℝ) :=
        hTs.trans (mul_le_mul_of_nonneg_right hpowT_le1 (Nat.cast_nonneg T))
      rw [one_mul] at h1
      exact_mod_cast h1
    have hk_pos : 1 ≤ k := by
      have h1 : (1 : ℝ) ≤ 1 * (k : ℝ) :=
        hks.trans (mul_le_mul_of_nonneg_right hpowk_le1 (Nat.cast_nonneg k))
      rw [one_mul] at h1
      exact_mod_cast h1
    let nonHardP := ((Finset.univ : Finset (Fin T)).offDiag).filter
      (fun p : Fin T × Fin T => ¬ (hardConflictGraph G k J).Adj p.1 p.2)
    by_cases hsp : 256 * nonHardP.card ≤ T ^ 2
    · right
      let U₀ := (Finset.univ : Finset (Fin T)).biUnion J
      have hU₀_card : U₀.card = T * k := by
        rw [Finset.card_biUnion hdisj]; simp [hJ_card]
      have h128 := orderedEdges_biUnion_le_of_sparse_nonHard hfree hk_pos J hdisj hJ_ind hJ_card hsp
      refine ⟨0, T, k, J, Nat.zero_lt_succ s, hT_pos, hk_pos,
        fun t => ⟨hJW₀ t, hJ_ind t, hJ_card t⟩, hdisj, ?_, h128⟩
      change (c_c4 ^ (2 : ℕ) / 256) ^ 0 * ((T * k : ℕ) : ℝ) ≤ (U₀.card : ℝ)
      rw [hU₀_card]; simp
    · push Not at hsp
      obtain ⟨u₀, x₀, _A_hub, S_good, B_sub, hx₀J, _, _, _, hSg_gt, hSg_props, _, _⟩ :=
        positiveDensity_nonHard_hub_cluster_pinning_of_inducedFree_cycleGraph_six
          hfree hT_pos hk_pos J hJW₀ hdisj hJ_ind hJ_card hsp
      let T₁ := S_good.card
      let k₁ := Nat.ceil (c_c4 * (k : ℝ))
      have hT₁_ge : (c_c4 / 256) * (T : ℝ) ≤ (T₁ : ℝ) := hSg_gt.le
      have hk₁_ge : c_c4 * (k : ℝ) ≤ (k₁ : ℝ) := Nat.le_ceil _
      have hT₁_step : 1 ≤ (c_c4 / 256) ^ s * (T₁ : ℝ) := by
        calc (1 : ℝ) ≤ (c_c4 / 256) ^ (s + 1) * (T : ℝ) := hTs
          _ = (c_c4 / 256) ^ s * ((c_c4 / 256) * (T : ℝ)) := by rw [pow_succ']; ring
          _ ≤ (c_c4 / 256) ^ s * (T₁ : ℝ) :=
              mul_le_mul_of_nonneg_left hT₁_ge (by positivity)
      have hk₁_step : 1 ≤ c_c4 ^ s * (k₁ : ℝ) := by
        calc (1 : ℝ) ≤ c_c4 ^ (s + 1) * (k : ℝ) := hks
          _ = c_c4 ^ s * (c_c4 * (k : ℝ)) := by rw [pow_succ']; ring
          _ ≤ c_c4 ^ s * (k₁ : ℝ) :=
              mul_le_mul_of_nonneg_left hk₁_ge (by positivity)
      -- Trim each `B_sub v` (`v ∈ S_good`) to an exact `k₁`-element independent set inside `W₁`
      let W₁ := W₀.filter (fun w => G.Adj x₀ w)
      have hcard_Sg_eq : Fintype.card {v // v ∈ S_good} = T₁ := Fintype.card_coe S_good
      let eS : Fin T₁ ≃ {v // v ∈ S_good} :=
        (finCongr hcard_Sg_eq.symm).trans (Fintype.equivFin {v // v ∈ S_good}).symm
      have hex_trim : ∀ idx : Fin T₁,
          ∃ B' ⊆ B_sub (eS idx).1, B'.card = k₁ := by
        intro idx
        have hv := (eS idx).2
        have hBc : c_c4 * (k : ℝ) ≤ ((B_sub (eS idx).1).card : ℝ) :=
          (hSg_props (eS idx).1 hv).2.2.2.1
        have hk₁_le_B : k₁ ≤ (B_sub (eS idx).1).card := Nat.ceil_le.mpr hBc
        exact Finset.exists_subset_card_eq hk₁_le_B
      choose J₁ hJ₁_sub_B hJ₁_card using hex_trim
      have hJ₁_W₁ : ∀ idx : Fin T₁, J₁ idx ⊆ W₁ :=
        fun idx => (hJ₁_sub_B idx).trans (hSg_props (eS idx).1 (eS idx).2).2.2.2.2
      have hJ₁_ind : ∀ idx : Fin T₁, G.IsIndepSet ((J₁ idx) : Set V) := by
        intro idx
        have hsubJ : J₁ idx ⊆ J (eS idx).1 :=
          (hJ₁_sub_B idx).trans (hSg_props (eS idx).1 (eS idx).2).2.1
        exact (hJ_ind (eS idx).1).mono (Finset.coe_subset.mpr hsubJ)
      have hJ₁_disj : ((Finset.univ : Finset (Fin T₁)) : Set (Fin T₁)).PairwiseDisjoint J₁ := by
        intro idx₁ _ idx₂ _ hne
        have hve : (eS idx₁).1 ≠ (eS idx₂).1 :=
          fun h => hne (eS.injective (Subtype.ext h))
        have hsub1 : J₁ idx₁ ⊆ J (eS idx₁).1 :=
          (hJ₁_sub_B idx₁).trans (hSg_props (eS idx₁).1 (eS idx₁).2).2.1
        have hsub2 : J₁ idx₂ ⊆ J (eS idx₂).1 :=
          (hJ₁_sub_B idx₂).trans (hSg_props (eS idx₂).1 (eS idx₂).2).2.1
        exact Disjoint.mono hsub1 hsub2
          (hdisj (Finset.mem_univ _) (Finset.mem_univ _) hve)
      have hTk_step : (c_c4 ^ (2 : ℕ) / 256) * ((T * k : ℕ) : ℝ) ≤ ((T₁ * k₁ : ℕ) : ℝ) := by
        have h1 : ((c_c4 / 256) * (T : ℝ)) * (c_c4 * (k : ℝ)) ≤ (T₁ : ℝ) * (k₁ : ℝ) :=
          mul_le_mul hT₁_ge hk₁_ge (by positivity) (by positivity)
        have hL : (c_c4 ^ (2 : ℕ) / 256) * ((T * k : ℕ) : ℝ) =
            ((c_c4 / 256) * (T : ℝ)) * (c_c4 * (k : ℝ)) := by push_cast; ring
        have hR : ((T₁ * k₁ : ℕ) : ℝ) = (T₁ : ℝ) * (k₁ : ℝ) := by push_cast; ring
        rw [hL, hR]; exact h1
      have hx₀_W₀ : x₀ ∈ W₀ := hJW₀ u₀ hx₀J
      have hcl_W₁_W₀ : 1 + subCliqueNum G W₁ ≤ subCliqueNum G W₀ := by
        have h := subCliqueNum_neighbors_add_one_le G hx₀_W₀
        dsimp only [W₁]
        omega
      rcases ih J₁ hJ₁_W₁ hJ₁_disj hJ₁_ind hJ₁_card hT₁_step hk₁_step with
        ⟨U_s, hUs_W₁, hUs_ne, hUs_card, hUs_cl, _⟩ |
        ⟨i, T_i, k_i, J_i, hi_lt, hTi_pos, hki_pos, hJi_props, hJi_disj, hJi_card, hJi_128⟩
      · left
        have hUs_W₀ : U_s ⊆ W₀ := hUs_W₁.trans (Finset.filter_subset _ W₀)
        have hUs_cl1 : 1 ≤ subCliqueNum G U_s := one_le_subCliqueNum hUs_ne
        have hUs_le_W₁ : subCliqueNum G U_s ≤ subCliqueNum G W₁ := subCliqueNum_mono hUs_W₁
        have hcard_comb :
            (c_c4 ^ (2 : ℕ) / 256) ^ (s + 1) * ((T * k : ℕ) : ℝ) ≤ (U_s.card : ℝ) := by
          calc (c_c4 ^ (2 : ℕ) / 256) ^ (s + 1) * ((T * k : ℕ) : ℝ)
              = (c_c4 ^ (2 : ℕ) / 256) ^ s *
                  ((c_c4 ^ (2 : ℕ) / 256) * ((T * k : ℕ) : ℝ)) := by rw [pow_succ']; ring
            _ ≤ (c_c4 ^ (2 : ℕ) / 256) ^ s * ((T₁ * k₁ : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hTk_step (by positivity)
            _ ≤ (U_s.card : ℝ) := hUs_card
        refine ⟨U_s, hUs_W₀, hUs_ne, hcard_comb, by omega, by omega⟩
      · right
        have hcard_comb :
            (c_c4 ^ (2 : ℕ) / 256) ^ (i + 1) * ((T * k : ℕ) : ℝ) ≤
              (((Finset.univ : Finset (Fin T_i)).biUnion J_i).card : ℝ) := by
          calc (c_c4 ^ (2 : ℕ) / 256) ^ (i + 1) * ((T * k : ℕ) : ℝ)
              = (c_c4 ^ (2 : ℕ) / 256) ^ i *
                  ((c_c4 ^ (2 : ℕ) / 256) * ((T * k : ℕ) : ℝ)) := by rw [pow_succ']; ring
            _ ≤ (c_c4 ^ (2 : ℕ) / 256) ^ i * ((T₁ * k₁ : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hTk_step (by positivity)
            _ ≤ (((Finset.univ : Finset (Fin T_i)).biUnion J_i).card : ℝ) := hJi_card
        refine ⟨i + 1, T_i, k_i, J_i, Nat.succ_lt_succ hi_lt, hTi_pos, hki_pos,
          fun t => ⟨(hJi_props t).1.trans (Finset.filter_subset _ W₀),
            (hJi_props t).2.1, (hJi_props t).2.2⟩,
          hJi_disj, hcard_comb, hJi_128⟩

/-- **Unified Radius-`2` Sparse-BFS Domination & Hub-Neighborhood Persistence Reduction for
`HasErdosHajnalProperty (cycleGraph 6)`**:
Upgrades `hasErdosHajnalProperty_cycleGraph_six_of_decoupled_bfs_and_cluster_closure` by adding
the decoupled hub-drop exponent threshold
`(c * Real.log (1024 / c_c4 ^ 2)) / (- Real.log (15 / 16)) ≤ E`:
* In **Branch A (Connected Sparse-`H` Two-Layer BFS Core `U'`)**, simultaneously equips the giant
  component `C_star ⊆ U'` (`7 * U'.card < 8 * C_star.card`) with a **radius-`2` `2`-packing
  independent set `P_dom ⊆ C_star`** (`1 ≤ P_dom.card ≤ subIndepNum H W`, pairwise-disjoint
  `1`-balls, `C_star ⊆ P_dom.biUnion (B_2({·}))`) and a **heavy `2`-ball root `r_star ∈ P_dom`**
  satisfying **`C_star.card ≤ subIndepNum H W * (iteratedBall H U' {r_star} 2).card`**!
* In **Branch B (Positive-Density `(hardConflictGraph)ᶜ` Hub-Cluster Bundle)**, unconditionally
  eliminates the `(15 / 16)`-independence-drop case on `W.filter (H.Adj x₀ ·)` via
  `hubNeighborhood_indepDrop_closes_scaleFree_potential`, forcing **strict independence persistence
  `15 * subIndepNum H W < 16 * subIndepNum H (W.filter (H.Adj x₀ ·))`** inside `x₀`'s macroscopic
  `H`-neighborhood! -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_radiusTwoBfs_and_hubPersistence_closure
    {K K₀ M₁ : ℕ} (hK : 2 ≤ K) (hK₀ : 64 ≤ K₀) (hM₁ : 256 ≤ M₁)
    {c E : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3)
    (hKc_le2 : (K₀ : ℝ) ^ c ≤ 2)
    (hE_drop : (c * Real.log 4) / (- Real.log (15 / 16)) ≤ E)
    (hE_pure : (c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E)
    (hE_hub :
      let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
      (c * Real.log (1024 / c_c4 ^ (2 : ℕ))) / (- Real.log (15 / 16)) ≤ E)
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
            ((∃ (U' C_star P_dom : Finset (Fin m)) (r_star : Fin m),
                C_star ⊆ U' ∧ U' ⊆ Finset.univ.biUnion J ∧
                W.card < 8 * U'.card ∧ 7 * U'.card < 8 * C_star.card ∧
                (∀ u ∈ U', 32 * (U'.filter (fun w => H.Adj u w)).card < U'.card) ∧
                IsAnticompletePair H C_star (U' \ C_star) ∧
                (∀ r₀ ∈ C_star, ∃ t : ℕ, 2 ≤ t ∧ t ≤ U'.card ∧
                  8 * (iteratedBall H U' {r₀} (t - 1)).card < U'.card ∧
                  8 * (U' \ iteratedBall H U' {r₀} (t + 1)).card < U'.card ∧
                  3 * U'.card <
                    4 * (iteratedBall H U' {r₀} (t + 1) \ iteratedBall H U' {r₀} (t - 1)).card) ∧
                P_dom ⊆ C_star ∧ r_star ∈ P_dom ∧
                1 ≤ P_dom.card ∧ P_dom.card ≤ subIndepNum H W ∧
                H.IsIndepSet (P_dom : Set (Fin m)) ∧
                ((P_dom : Set (Fin m)).PairwiseDisjoint (fun u => iteratedBall H U' {u} 1)) ∧
                C_star ⊆ P_dom.biUnion (fun u => iteratedBall H U' {u} 2) ∧
                C_star.card ≤ subIndepNum H W * (iteratedBall H U' {r_star} 2).card) ∨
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
                1 + subCliqueNum H (S_good.biUnion B_sub) ≤ subCliqueNum H W ∧
                15 * subIndepNum H W < 16 * subIndepNum H (W.filter (fun w => H.Adj x₀ w)))) →
            (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
            (∃ r : ℕ, ∃ D' : Fin r → Finset (Fin m),
              2 ≤ r ∧ (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
              IsCompleteBlockade H D' ∧
              (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c)) ∨
            (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
              (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
                (Z.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E)) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  refine hasErdosHajnalProperty_cycleGraph_six_of_decoupled_bfs_and_cluster_closure
    hK (K₀ := K₀) (M₁ := M₁) hK₀ hM₁ hc_pos hc_le hKc_le2 hE_drop hE_pure ?_
  intro _δ _c_c4 m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
    W hW_M₁ hW_ind hW_act hloc_pure _k D_star T P_star S_star J
    hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
    hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6 hdich
  let k := Nat.floor ((15 / 16 : ℝ) * (subIndepNum H W : ℝ)) + 1
  rcases hdich with
    ⟨U', C_star, hCU', hU'_UJ, hW_8U', hC_giant, hU'_deg, hC_anti, htwo⟩ |
    ⟨hdense, u₀, x₀, A_hub, S_good, B_sub, hx₀J, hAhub_J, hu₀_not, hAhub_c, hSg_c,
      hSg_props, hunion_c, hcl_ext⟩
  · have hU'_W : U' ⊆ W :=
      hU'_UJ.trans (Finset.biUnion_subset.mpr (fun t _ => (hJ_props t).1.trans hPW))
    have hU'_ind : subIndepNum H U' ≤ subIndepNum H W := subIndepNum_mono hU'_W
    have hW256 : 256 ≤ W.card := hM₁.trans hW_M₁
    have hC_ne : C_star.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨P_dom, r_star, hPC, hrP, hP1, hPa, hP_ind, _, hP_disj1, _, hdom, _, hC_le_a⟩ :=
      exists_radiusTwo_dominating_indepSet_and_heavy_twoBall H hCU' hC_ne hU'_ind
    exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
      W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
      hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
      hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
      (Or.inl ⟨U', C_star, P_dom, r_star, hCU', hU'_UJ, hW_8U', hC_giant, hU'_deg, hC_anti,
        htwo, hPC, hrP, hP1, hPa, hP_ind, hP_disj1, hdom, hC_le_a⟩)
  · let N₀ := W.filter (fun w => H.Adj x₀ w)
    by_cases hdrop16 : 16 * subIndepNum H N₀ ≤ 15 * subIndepNum H W
    · -- `(15 / 16)`-drop on `N₀` immediately closes the active potential!
      right; right
      have hx₀W : x₀ ∈ W := hPW ((hJ_props u₀).1 hx₀J)
      have hJ_card_eq : ∀ t : Fin T, (J t).card = k := fun t => (hJ_props t).2.2
      have hUJ_card : (Finset.univ.biUnion J).card = T * k := by
        rw [Finset.card_biUnion hdisj]
        simp [hJ_card_eq]
      have hW_lt_4Tk : (W.card : ℝ) < 4 * ((T * k : ℕ) : ℝ) := by
        have hnat : W.card < 4 * (T * k) := by rwa [← hUJ_card]
        exact_mod_cast hnat
      have hUcl_sub_N₀ : S_good.biUnion B_sub ⊆ N₀ :=
        Finset.biUnion_subset.mpr (fun v hv => (hSg_props v hv).2.2.2.2)
      have hUcl_le_N₀ : ((S_good.biUnion B_sub).card : ℝ) ≤ (N₀.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hUcl_sub_N₀
      let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
      have hc4_pos : 0 < c_c4 := by dsimp only [c_c4]; positivity
      have hN₀_big : (c_c4 ^ (2 : ℕ) / 1024) * (W.card : ℝ) < (N₀.card : ℝ) := by
        have h1 : (c_c4 ^ (2 : ℕ) / 1024) * (W.card : ℝ) <
            (c_c4 ^ (2 : ℕ) / 256) * ((T * k : ℕ) : ℝ) := by
          have hmul := mul_lt_mul_of_pos_left hW_lt_4Tk
            (by positivity : 0 < c_c4 ^ (2 : ℕ) / 1024)
          linarith
        exact lt_of_lt_of_le (lt_trans h1 hunion_c) hUcl_le_N₀
      obtain ⟨hN₀_W, hN₀_ne, hN₀_lt, hN₀_pot⟩ :=
        hubNeighborhood_indepDrop_closes_scaleFree_potential H hc_pos hE_hub hx₀W hN₀_big hdrop16
      exact ⟨N₀, hN₀_W, hN₀_ne, hN₀_lt, hN₀_pot⟩
    · push Not at hdrop16
      exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
        W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
        hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
        hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
        (Or.inr ⟨hdense, u₀, x₀, A_hub, S_good, B_sub, hx₀J, hAhub_J, hu₀_not, hAhub_c, hSg_c,
          hSg_props, hunion_c, hcl_ext, hdrop16⟩)

end ClassicalIteratedHubSection

/-! ### Non-Vacuity Witness on `Fin 15`: Connected Diameter-`14` Path `P_{15}` Radius-`2` `2`-Packing -/

private def path15Graph : SimpleGraph (Fin 15) where
  Adj x y := x.1 + 1 = y.1 ∨ y.1 + 1 = x.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private instance instDecidablePath15Adj : DecidableRel path15Graph.Adj :=
  fun x y => by change Decidable (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1); infer_instance

private theorem c6_two_nbrs_spec (i : Fin 6) :
    let i₁ : Fin 6 := ⟨(i.1 + 1) % 6, by omega⟩
    let i₂ : Fin 6 := ⟨(i.1 + 5) % 6, by omega⟩
    i₁ ≠ i₂ ∧ (cycleGraph 6).Adj i i₁ ∧ (cycleGraph 6).Adj i i₂ := by
  fin_cases i <;> decide

private theorem path15_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) path15Graph := by
  refine ⟨fun emb => ?_⟩
  let S : Finset (Fin 15) := (Finset.univ : Finset (Fin 6)).image emb
  have hS_ne : S.Nonempty := ⟨emb 0, Finset.mem_image_of_mem emb (Finset.mem_univ 0)⟩
  let m := S.min' hS_ne
  have hm_S : m ∈ S := Finset.min'_mem S hS_ne
  obtain ⟨i, _, hmi⟩ := Finset.mem_image.mp hm_S
  let i₁ : Fin 6 := ⟨(i.1 + 1) % 6, by omega⟩
  let i₂ : Fin 6 := ⟨(i.1 + 5) % 6, by omega⟩
  obtain ⟨hne12, ha1, ha2⟩ := c6_two_nbrs_spec i
  have he1 : path15Graph.Adj m (emb i₁) := hmi ▸ emb.map_rel_iff.mpr ha1
  have he2 : path15Graph.Adj m (emb i₂) := hmi ▸ emb.map_rel_iff.mpr ha2
  have hmin1 : m ≤ emb i₁ := Finset.min'_le S (emb i₁)
    (Finset.mem_image_of_mem emb (Finset.mem_univ i₁))
  have hmin2 : m ≤ emb i₂ := Finset.min'_le S (emb i₂)
    (Finset.mem_image_of_mem emb (Finset.mem_univ i₂))
  have h1_val : (emb i₁).1 = m.1 + 1 := by
    change m.1 + 1 = (emb i₁).1 ∨ (emb i₁).1 + 1 = m.1 at he1
    have : m.1 ≤ (emb i₁).1 := hmin1
    omega
  have h2_val : (emb i₂).1 = m.1 + 1 := by
    change m.1 + 1 = (emb i₂).1 ∨ (emb i₂).1 + 1 = m.1 at he2
    have : m.1 ≤ (emb i₂).1 := hmin2
    omega
  exact hne12 (emb.injective (Fin.ext (h1_val.trans h2_val.symm)))

/-- **Connected Diameter-`14` Path `P_{15}` Witness on `Fin 15` for Radius-`2` `2`-Packing Domination**:
`path15Graph` is `InducedFree (cycleGraph 6)` and connected (`B_{15}({0}) = univ`), with `15`
distinct BFS layers from `0`, yet the `5`-vertex `2`-packing `P = {0, 3, 6, 9, 12}` is an
independent set whose `5` `1`-balls are pairwise disjoint (`∑_{u ∈ P} |B_1({u})| = 14 < 15`, so
radius `1` does not cover `Fin 15`) while its `2`-balls cover all of `Fin 15`
(`P.biUnion (B_2({·})) = univ`). -/
theorem path15_radiusTwo_packing_witness :
    ∃ (G : SimpleGraph (Fin 15)) (_ : DecidableRel G.Adj) (P : Finset (Fin 15)),
      InducedFree (cycleGraph 6) G ∧
      iteratedBall G Finset.univ {0} 15 = Finset.univ ∧
      P.card = 5 ∧
      G.IsIndepSet (P : Set (Fin 15)) ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → v ∉ iteratedBall G Finset.univ {u} 2) ∧
      (∑ u ∈ P, (iteratedBall G Finset.univ {u} 1).card) = 14 ∧
      P.biUnion (fun u => iteratedBall G Finset.univ {u} 2) = Finset.univ := by
  let P : Finset (Fin 15) := {0, 3, 6, 9, 12}
  have hconn : iteratedBall path15Graph Finset.univ {0} 15 = Finset.univ := by decide
  have hP_card : P.card = 5 := by decide
  have hP_ind : path15Graph.IsIndepSet (P : Set (Fin 15)) := by
    intro u hu v hv _ hadj
    change u ∈ P at hu
    change v ∈ P at hv
    revert u v
    decide
  have hP_pack : ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      v ∉ iteratedBall path15Graph Finset.univ {u} 2 := by
    decide
  have hsum1 : (∑ u ∈ P, (iteratedBall path15Graph Finset.univ {u} 1).card) = 14 := by decide
  have hdom2 : P.biUnion (fun u => iteratedBall path15Graph Finset.univ {u} 2) = Finset.univ := by
    decide
  exact ⟨path15Graph, instDecidablePath15Adj, P, path15_inducedFree_cycleGraph_six,
    hconn, hP_card, hP_ind, hP_pack, hsum1, hdom2⟩

end TruthMines.ErdosHajnal
