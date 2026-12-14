/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.Reductions

/-!
# Edge-Density Rödl Equivalence, Quantitative Blockades, and Single-Forbidden `C_6` Structure

This module advances the Erdős–Hajnal campaign (`ErdosHajnalConjecture`, Erdős Problem #61) in three
directions:

1. **Equivalence of Edge-Density and Maximum-Degree Polynomial Rödl Properties**
   (`IsEdgeDensityRestricted`, `exists_isRestrictedSubgraph_of_isEdgeDensityRestricted`,
   `HasEdgeDensityPolynomialRodlProperty`,
   `hasPolynomialRodlProperty_iff_hasEdgeDensityPolynomialRodlProperty`):
   proves that deleting high-degree vertices via Markov's inequality transforms any `ε`-edge-density
   restricted subset `S` into a `(4 * ε)`-maximum-degree restricted subset `S' ⊆ S` with
   `|S| ≤ 2 * |S'|`, establishing the exact equivalence between the maximum-degree formulation
   `HasPolynomialRodlProperty H` and the edge-density formulation used in Bucić–Fox–Pham
   (`arXiv:2403.08303`, 2024).
2. **Quantitative Nonempty Pure Blockades** (`IsQuantitativePureBlockade`,
   `mul_le_card_biUnion_of_isQuantitativePureBlockade`,
   `mul_le_cliqueNum_of_isCompleteBlockade`, `mul_le_indepNum_of_isAnticompleteBlockade`):
   enforces explicit length `k ≥ 2` and per-block cardinality `|B_i| ≥ L ≥ 1` lower bounds so no
   block can degenerate to `∅`.
3. **Single-Forbidden `C_6` (`cycleGraph 6`) Structural Theorems** (requiring **only**
   `InducedFree (cycleGraph 6) G`, with no assumption excluding `(cycleGraph 6)ᶜ`):
   * `cycleGraph_six_cliqueFree_three`: `cycleGraph 6` is triangle-free.
   * `embedding_cycleGraph_six_of_spec`: universal twin-free induced-`C_6` embedding detector
     (automatic vertex injectivity from the adjacency pattern alone).
   * `no_three_crown_of_inducedFree_cycleGraph_six`: between any two independent sets `A, B` in an
     induced-`C_6`-free graph `G`, no triples `a, b : Fin 3 → V` can form the `3 × 3` crown
     `G.Adj (a i) (b j) ↔ i ≠ j`.
   * `not_isShatteredBy_of_inducedFree_cycleGraph_six`: between any two independent sets `A, B` in
     an induced-`C_6`-free graph `G`, no subset `X ⊆ B` with `3 ≤ X.card` is shattered by
     neighborhoods from `A` (bipartite VC-dimension at most `2`), together with the dual 3-prism
     induced-matching obstruction on clique pairs (`no_three_matching_cliques_of_inducedFree_prism`).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Edge-Density vs. Maximum-Degree Polynomial Rödl Equivalence -/

/-- A subset `S ⊆ V(G)` is *`ε`-edge-density restricted* if `S = ∅` or the sum of internal degrees
inside `S` (twice the internal edge count) is strictly less than `ε * |S|²` in either `G` or `Gᶜ`.
Note that `2 * e(G[S]) < ε * |S|(|S| - 1)` implies `∑_{u ∈ S} deg_S(u) < ε * |S|²`. -/
def IsEdgeDensityRestricted {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (S : Finset V) : Prop :=
  S = ∅ ∨
  ((∑ u ∈ S, ((S.filter (fun v => G.Adj u v)).card : ℝ)) < ε * ((S.card : ℝ) ^ 2)) ∨
  ((∑ u ∈ S, ((S.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card : ℝ)) < ε * ((S.card : ℝ) ^ 2))

/-- Standard `|S|(|S| - 1)` edge-density condition implies `IsEdgeDensityRestricted`. -/
theorem isEdgeDensityRestricted_of_mul_sub_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 ≤ ε) {S : Finset V}
    (h : ((∑ u ∈ S, ((S.filter (fun v => G.Adj u v)).card : ℝ)) <
            ε * ((S.card : ℝ) * ((S.card : ℝ) - 1))) ∨
         ((∑ u ∈ S, ((S.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card : ℝ)) <
            ε * ((S.card : ℝ) * ((S.card : ℝ) - 1)))) :
    IsEdgeDensityRestricted G ε S := by
  rcases Finset.eq_empty_or_nonempty S with rfl | hS
  · exact Or.inl rfl
  · have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hle : ε * ((S.card : ℝ) * ((S.card : ℝ) - 1)) ≤ ε * ((S.card : ℝ) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hε
      nlinarith
    rcases h with h1 | h2
    · exact Or.inr (Or.inl (lt_of_lt_of_le h1 hle))
    · exact Or.inr (Or.inr (lt_of_lt_of_le h2 hle))

/-- Every `ε`-maximum-degree restricted subset is `ε`-edge-density restricted. -/
theorem isEdgeDensityRestricted_of_isRestrictedSubgraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} {S : Finset V}
    (h : IsRestrictedSubgraph G ε S) :
    IsEdgeDensityRestricted G ε S := by
  rcases Finset.eq_empty_or_nonempty S with rfl | hS
  · exact Or.inl rfl
  · rcases h with h1 | h2
    · refine Or.inr (Or.inl ?_)
      calc
        ∑ u ∈ S, ((S.filter (fun v => G.Adj u v)).card : ℝ)
            < ∑ _u ∈ S, (ε * (S.card : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty hS h1
        _ = ε * ((S.card : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
    · refine Or.inr (Or.inr ?_)
      calc
        ∑ u ∈ S, ((S.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card : ℝ)
            < ∑ _u ∈ S, (ε * (S.card : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty hS h2
        _ = ε * ((S.card : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Markov pruning helper for any symmetric nonneg vertex-pair relation `R` on `S`: if
`∑ u ∈ S, (S.filter (R u)).card < ε * |S|²` (`ε > 0`), then the low-degree subset
`S' = {u ∈ S | deg_S(u) < 2 * ε * |S|}` satisfies `|S| < 2 * |S'|` and every `u ∈ S'` has
`(S'.filter (R u)).card < (4 * ε) * |S'|`. -/
theorem exists_low_degree_subset_of_sum_lt {V : Type*} [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    {ε : ℝ} (hε : 0 < ε) {S : Finset V} (hS : S.Nonempty)
    (hsum : (∑ u ∈ S, ((S.filter (fun v => R u v)).card : ℝ)) < ε * ((S.card : ℝ) ^ 2)) :
    ∃ S' : Finset V,
      S' ⊆ S ∧
      (S.card : ℝ) < 2 * (S'.card : ℝ) ∧
      ∀ u ∈ S', ((S'.filter (fun v => R u v)).card : ℝ) < (4 * ε) * (S'.card : ℝ) := by
  classical
  let S' : Finset V := S.filter (fun u =>
    ((S.filter (fun v => R u v)).card : ℝ) < 2 * ε * (S.card : ℝ))
  let B : Finset V := S.filter (fun u =>
    ¬ (((S.filter (fun v => R u v)).card : ℝ) < 2 * ε * (S.card : ℝ)))
  have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
  have hB_sub : B ⊆ S := Finset.filter_subset _ S
  have hpart : S'.card + B.card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hB_bound : (B.card : ℝ) * (2 * ε * (S.card : ℝ)) < ε * ((S.card : ℝ) ^ 2) := by
    have h1 : (B.card : ℝ) * (2 * ε * (S.card : ℝ)) ≤
        ∑ u ∈ B, ((S.filter (fun v => R u v)).card : ℝ) := by
      calc
        (B.card : ℝ) * (2 * ε * (S.card : ℝ))
            = ∑ _u ∈ B, (2 * ε * (S.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ B, ((S.filter (fun v => R u v)).card : ℝ) := by
              refine Finset.sum_le_sum fun u hu => ?_
              exact not_lt.mp (Finset.mem_filter.mp hu).2
    have h2 : ∑ u ∈ B, ((S.filter (fun v => R u v)).card : ℝ) ≤
        ∑ u ∈ S, ((S.filter (fun v => R u v)).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hB_sub (fun _ _ _ => Nat.cast_nonneg _)
    exact lt_of_le_of_lt (h1.trans h2) hsum
  have h2B_lt : 2 * (B.card : ℝ) < (S.card : ℝ) := by
    have hεS_pos : 0 < ε * (S.card : ℝ) := mul_pos hε hS_pos
    nlinarith
  have hS_lt_2S' : (S.card : ℝ) < 2 * (S'.card : ℝ) := by
    have hpart_r : (S'.card : ℝ) + (B.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hpart
    linarith
  refine ⟨S', hS'_sub, hS_lt_2S', fun u hu => ?_⟩
  have hu_lt : ((S.filter (fun v => R u v)).card : ℝ) < 2 * ε * (S.card : ℝ) :=
    (Finset.mem_filter.mp hu).2
  have hsub_filt : S'.filter (fun v => R u v) ⊆ S.filter (fun v => R u v) :=
    Finset.filter_subset_filter _ hS'_sub
  have hle_card : ((S'.filter (fun v => R u v)).card : ℝ) ≤
      ((S.filter (fun v => R u v)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_filt
  calc
    ((S'.filter (fun v => R u v)).card : ℝ)
        < 2 * ε * (S.card : ℝ) := lt_of_le_of_lt hle_card hu_lt
    _ < 2 * ε * (2 * (S'.card : ℝ)) :=
          mul_lt_mul_of_pos_left hS_lt_2S' (by positivity)
    _ = (4 * ε) * (S'.card : ℝ) := by ring

/-- **Markov Degree-Pruning from Edge-Density to Maximum-Degree Restriction**:
Every nonempty `ε`-edge-density restricted subset `S` (`ε > 0`) contains a `(4 * ε)`-maximum-degree
restricted subset `S' ⊆ S` with `(S.card : ℝ) / 2 < (S'.card : ℝ)` (in particular `S'.Nonempty`). -/
theorem exists_isRestrictedSubgraph_of_isEdgeDensityRestricted {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε) {S : Finset V}
    (hS : S.Nonempty) (hed : IsEdgeDensityRestricted G ε S) :
    ∃ S' : Finset V,
      S' ⊆ S ∧ (S.card : ℝ) < 2 * (S'.card : ℝ) ∧ IsRestrictedSubgraph G (4 * ε) S' := by
  rcases hed with rfl | hG | hGc
  · exact absurd rfl hS.ne_empty
  · obtain ⟨S', hsub, hcard, hdeg⟩ :=
      exists_low_degree_subset_of_sum_lt (fun u v => G.Adj u v) hε hS hG
    exact ⟨S', hsub, hcard, Or.inl hdeg⟩
  · obtain ⟨S', hsub, hcard, hdeg⟩ :=
      exists_low_degree_subset_of_sum_lt (fun u v => u ≠ v ∧ ¬ G.Adj u v) hε hS hGc
    exact ⟨S', hsub, hcard, Or.inr hdeg⟩

/-- Edge-density formulation of the **polynomial Rödl property** (cf. Bucić, Fox, and Pham,
`arXiv:2403.08303`, 2024). -/
def HasEdgeDensityPolynomialRodlProperty {U : Type*} (H : SimpleGraph U) : Prop :=
  ∃ d : ℝ, 0 < d ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {ε : ℝ},
      0 < ε → ε < 1 / 2 → InducedFree H G →
      ∃ S : Finset (Fin n), ε ^ d * (n : ℝ) ≤ (S.card : ℝ) ∧ IsEdgeDensityRestricted G ε S

/-- **Equivalence of Maximum-Degree and Edge-Density Polynomial Rödl Properties**:
`HasPolynomialRodlProperty H ↔ HasEdgeDensityPolynomialRodlProperty H`. -/
theorem hasPolynomialRodlProperty_iff_hasEdgeDensityPolynomialRodlProperty
    {U : Type*} (H : SimpleGraph U) :
    HasPolynomialRodlProperty H ↔ HasEdgeDensityPolynomialRodlProperty H := by
  constructor
  · rintro ⟨d, hd_pos, hd⟩
    refine ⟨d, hd_pos, fun n G hdec ε hε hε_half hfree => ?_⟩
    obtain ⟨S, hS_card, hS_rest⟩ := @hd n G hdec ε hε hε_half hfree
    exact ⟨S, hS_card, isEdgeDensityRestricted_of_isRestrictedSubgraph G hS_rest⟩
  · rintro ⟨d, hd_pos, hd⟩
    refine ⟨3 * d + 1, by positivity, fun n G hdec ε hε hε_half hfree => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨∅, by simp, Or.inl (by simp)⟩
    · let ε' : ℝ := ε / 4
      have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
      have hε'_half : ε' < 1 / 2 := by dsimp only [ε']; linarith
      obtain ⟨S, hS_card, hS_ed⟩ := @hd n G hdec ε' hε'_pos hε'_half hfree
      have hS_ne : S.Nonempty := by
        refine Finset.card_pos.mp ?_
        have hpos : (0 : ℝ) < (S.card : ℝ) :=
          lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hε'_pos d) (Nat.cast_pos.mpr hn_pos))
            hS_card
        exact_mod_cast hpos
      obtain ⟨S', _, hS'_card, hS'_rest⟩ :=
        exists_isRestrictedSubgraph_of_isEdgeDensityRestricted G hε'_pos hS_ne hS_ed
      have h4ε' : 4 * ε' = ε := by dsimp only [ε']; ring
      rw [h4ε'] at hS'_rest
      refine ⟨S', ?_, hS'_rest⟩
      have hε3_le : ε ^ (3 : ℝ) ≤ ε' := by
        have hε_nat : ε ^ (3 : ℝ) = ε * ε * ε := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        rw [hε_nat]
        dsimp only [ε']
        nlinarith
      have hrpow_le : ε ^ (3 * d + 1) ≤ (1 / 2 : ℝ) * (ε' ^ d) := by
        calc
          ε ^ (3 * d + 1) = ε * (ε ^ (3 * d)) := by
            rw [Real.rpow_add_one hε.ne', mul_comm]
          _ = ε * ((ε ^ (3 : ℝ)) ^ d) := by
            rw [← Real.rpow_mul hε.le]
          _ ≤ (1 / 2 : ℝ) * (ε' ^ d) := by
            refine mul_le_mul hε_half.le
              (Real.rpow_le_rpow (by positivity) hε3_le hd_pos.le) (by positivity) (by norm_num)
      calc
        ε ^ (3 * d + 1) * (n : ℝ)
            ≤ ((1 / 2 : ℝ) * (ε' ^ d)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hrpow_le (Nat.cast_nonneg n)
        _ = (1 / 2 : ℝ) * (ε' ^ d * (n : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * (S.card : ℝ) := by linarith
        _ ≤ (S'.card : ℝ) := by linarith

/-! ## Part 2: Quantitative Nonempty Pure Blockades -/

/-- A *quantitative pure blockade* in `G` of length `k` and block-size lower bound `L` is a family
`B : Fin k → Finset V` with `2 ≤ k`, `1 ≤ L`, `L ≤ (B i).card` for every `i` (so no block is empty),
and either `IsCompleteBlockade G B` or `IsAnticompleteBlockade G B`. -/
def IsQuantitativePureBlockade {V : Type*} (G : SimpleGraph V) (k L : ℕ)
    (B : Fin k → Finset V) : Prop :=
  2 ≤ k ∧ 1 ≤ L ∧ (∀ i : Fin k, L ≤ (B i).card) ∧
    (IsCompleteBlockade G B ∨ IsAnticompleteBlockade G B)

theorem mul_le_card_biUnion_of_isQuantitativePureBlockade
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k L : ℕ} {B : Fin k → Finset V}
    (hB : IsQuantitativePureBlockade G k L B) :
    k * L ≤ (Finset.univ.biUnion B).card := by
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ∀ j ∈ (Finset.univ : Finset (Fin k)), i ≠ j → Disjoint (B i) (B j) := by
    intro i _ j _ hij
    rcases hB.2.2.2 with hcomp | hanti
    · exact (hcomp i j hij).1
    · exact (hanti i j hij).1
  rw [Finset.card_biUnion hdisj]
  calc
    k * L = ∑ _i : Fin k, L := by simp
    _ ≤ ∑ i : Fin k, (B i).card := Finset.sum_le_sum fun i _ => hB.2.2.1 i

theorem mul_le_cliqueNum_of_isCompleteBlockade
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k m : ℕ}
    {B : Fin k → Finset V} (hB : IsCompleteBlockade G B)
    (hcl : ∀ i : Fin k, ∃ C ⊆ B i, G.IsClique (C : Set V) ∧ m ≤ C.card) :
    k * m ≤ G.cliqueNum := by
  choose C hC_sub hC_cl hC_card using hcl
  calc
    k * m = ∑ _i : Fin k, m := by simp
    _ ≤ ∑ i : Fin k, (C i).card := Finset.sum_le_sum fun i _ => hC_card i
    _ ≤ G.cliqueNum := sum_card_clique_le_cliqueNum_of_isCompleteBlockade hB C hC_sub hC_cl

theorem mul_le_indepNum_of_isAnticompleteBlockade
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k m : ℕ}
    {B : Fin k → Finset V} (hB : IsAnticompleteBlockade G B)
    (hind : ∀ i : Fin k, ∃ I ⊆ B i, G.IsIndepSet (I : Set V) ∧ m ≤ I.card) :
    k * m ≤ G.indepNum := by
  choose I hI_sub hI_ind hI_card using hind
  calc
    k * m = ∑ _i : Fin k, m := by simp
    _ ≤ ∑ i : Fin k, (I i).card := Finset.sum_le_sum fun i _ => hI_card i
    _ ≤ G.indepNum := sum_card_indep_le_indepNum_of_isAnticompleteBlockade hB I hI_sub hI_ind

/-! ## Part 3: Single-Forbidden `C_6` (`cycleGraph 6`) Structural Theorems -/

/-- Decidable adjacency instance for `cycleGraph k`. -/
instance instDecidableRelCycleGraphAdj (k : ℕ) : DecidableRel (cycleGraph k).Adj :=
  fun i j => by unfold cycleGraph; dsimp only; infer_instance

/-- Explicit upper-triangular adjacency formula for `cycleGraph 6`: for `i, j : Fin 6` with
`i < j`, `(cycleGraph 6).Adj i j ↔ j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = 5)`. -/
theorem cycleGraph_six_adj_iff_of_lt {i j : Fin 6} (hij : i < j) :
    (cycleGraph 6).Adj i j ↔ (j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = 5)) := by
  revert hij
  fin_cases i <;> fin_cases j <;> decide

/-- `cycleGraph 6` is twin-free: no two distinct vertices in `C_6` share the same open
neighborhood. -/
theorem exists_adj_ne_of_ne_cycleGraph_six {i j : Fin 6} (hij : i ≠ j) :
    ∃ k : Fin 6, (cycleGraph 6).Adj i k ≠ (cycleGraph 6).Adj j k := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    first
    | exact ⟨0, by decide⟩
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩

/-- `cycleGraph 6` is triangle-free (`CliqueFree 3`). -/
theorem cycleGraph_six_cliqueFree_three : (cycleGraph 6).CliqueFree 3 := by
  rintro s ⟨hcl, hcard⟩
  rw [Finset.card_eq_three] at hcard
  rcases hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have h1 := hcl (by simp) (by simp) hab
  have h2 := hcl (by simp) (by simp) hac
  have h3 := hcl (by simp) (by simp) hbc
  revert hab hac hbc h1 h2 h3
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- **Universal Induced-`C_6` Embedding Detector**:
Because `cycleGraph 6` is twin-free, any 6-tuple `v : Fin 6 → V` satisfying
`G.Adj (v i) (v j) ↔ (cycleGraph 6).Adj i j` for all `i < j` is automatically injective and
defines an induced embedding `cycleGraph 6 ↪g G`. -/
def embedding_cycleGraph_six_of_spec {V : Type*} {G : SimpleGraph V} (v : Fin 6 → V)
    (hadj : ∀ {i j : Fin 6}, i < j →
      (G.Adj (v i) (v j) ↔ (j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = 5)))) :
    cycleGraph 6 ↪g G where
  toFun := v
  inj' := by
    have hiff_all : ∀ i j : Fin 6, G.Adj (v i) (v j) ↔ (cycleGraph 6).Adj i j := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [hadj hij, cycleGraph_six_adj_iff_of_lt hij]
      · simp
      · rw [adj_comm G, hadj hji, adj_comm (cycleGraph 6), cycleGraph_six_adj_iff_of_lt hji]
    intro i j hveq
    by_contra hij
    obtain ⟨k, hk⟩ := exists_adj_ne_of_ne_cycleGraph_six hij
    have h1 := (hiff_all i k).mp
    have h2 := (hiff_all i k).mpr
    have h3 := (hiff_all j k).mp
    have h4 := (hiff_all j k).mpr
    rw [hveq] at h1 h2
    tauto
  map_rel_iff' := by
    intro i j
    change G.Adj (v i) (v j) ↔ (cycleGraph 6).Adj i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hadj hij, cycleGraph_six_adj_iff_of_lt hij]
    · simp
    · rw [adj_comm G, hadj hji, adj_comm (cycleGraph 6), cycleGraph_six_adj_iff_of_lt hji]

/-- **Bipartite `3 × 3` Crown (`J₃ - I₃`) Obstruction in Single-Forbidden Induced-`C_6`-Free Graphs**:
In **every** induced-`C_6`-free graph `G` (requiring only `InducedFree (cycleGraph 6) G`, with zero
assumption on `(cycleGraph 6)ᶜ`), between any two independent sets `A, B ⊆ V(G)`, there cannot exist
triples `a, b : Fin 3 → V` with `a i ∈ A`, `b j ∈ B`, and `G.Adj (a i) (b j) ↔ i ≠ j`. -/
theorem no_three_crown_of_inducedFree_cycleGraph_six {V : Type*} {G : SimpleGraph V}
    (hfree : InducedFree (cycleGraph 6) G)
    {A B : Set V} (hA : G.IsIndepSet A) (hB : G.IsIndepSet B)
    (a b : Fin 3 → V)
    (ha : ∀ i, a i ∈ A) (hb : ∀ j, b j ∈ B)
    (hcrown : ∀ i j : Fin 3, G.Adj (a i) (b j) ↔ i ≠ j) :
    False := by
  have ha_inj : Function.Injective a := by
    intro i i' heq
    by_contra hii'
    have h1 : G.Adj (a i) (b i') := (hcrown i i').mpr hii'
    rw [heq] at h1
    exact ((hcrown i' i').mp h1) rfl
  have hb_inj : Function.Injective b := by
    intro j j' heq
    by_contra hjj'
    have h1 : G.Adj (a j') (b j) := (hcrown j' j).mpr (Ne.symm hjj')
    rw [heq] at h1
    exact ((hcrown j' j').mp h1) rfl
  -- Order the 6 vertices around the cycle: `(a 0, b 2, a 1, b 0, a 2, b 1)`
  let v : Fin 6 → V
    | ⟨0, _⟩ => a 0
    | ⟨1, _⟩ => b 2
    | ⟨2, _⟩ => a 1
    | ⟨3, _⟩ => b 0
    | ⟨4, _⟩ => a 2
    | ⟨5, _⟩ => b 1
  have emb : cycleGraph 6 ↪g G := embedding_cycleGraph_six_of_spec v (by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      try (exfalso; revert hij; decide)
    -- Remaining 15 pairs `i < j`:
    · -- (0, 1): a 0, b 2 -> True
      simpa [v] using (hcrown 0 2).mpr (by decide)
    · -- (0, 2): a 0, a 1 -> False
      simpa [v] using hA (ha 0) (ha 1) (ha_inj.ne (by decide))
    · -- (0, 3): a 0, b 0 -> False
      simpa [v] using (hcrown 0 0).not.mpr (by decide)
    · -- (0, 4): a 0, a 2 -> False
      simpa [v] using hA (ha 0) (ha 2) (ha_inj.ne (by decide))
    · -- (0, 5): a 0, b 1 -> True
      simpa [v] using (hcrown 0 1).mpr (by decide)
    · -- (1, 2): b 2, a 1 -> True
      simpa [v, adj_comm G] using (hcrown 1 2).mpr (by decide)
    · -- (1, 3): b 2, b 0 -> False
      simpa [v] using hB (hb 2) (hb 0) (hb_inj.ne (by decide))
    · -- (1, 4): b 2, a 2 -> False
      simpa [v, adj_comm G] using (hcrown 2 2).not.mpr (by decide)
    · -- (1, 5): b 2, b 1 -> False
      simpa [v] using hB (hb 2) (hb 1) (hb_inj.ne (by decide))
    · -- (2, 3): a 1, b 0 -> True
      simpa [v] using (hcrown 1 0).mpr (by decide)
    · -- (2, 4): a 1, a 2 -> False
      simpa [v] using hA (ha 1) (ha 2) (ha_inj.ne (by decide))
    · -- (2, 5): a 1, b 1 -> False
      simpa [v] using (hcrown 1 1).not.mpr (by decide)
    · -- (3, 4): b 0, a 2 -> True
      simpa [v, adj_comm G] using (hcrown 2 0).mpr (by decide)
    · -- (3, 5): b 0, b 1 -> False
      simpa [v] using hB (hb 0) (hb 1) (hb_inj.ne (by decide))
    · -- (4, 5): a 2, b 1 -> True
      simpa [v] using (hcrown 2 1).mpr (by decide))
  exact hfree.false emb

/-- A finite subset `X ⊆ V(G)` is *shattered* by neighborhood intersections from `A ⊆ V(G)` if every
subset `Y ⊆ X` is realized as `{x ∈ X | G.Adj a x}` for some vertex `a ∈ A`. -/
def IsShatteredBy {V : Type*} (G : SimpleGraph V) (A : Set V) (X : Finset V) : Prop :=
  ∀ Y ⊆ X, ∃ a ∈ A, ∀ x ∈ X, G.Adj a x ↔ x ∈ Y

/-- **Bipartite VC-Dimension at Most `2` Between Independent Sets in Induced-`C_6`-Free Graphs**:
In any induced-`C_6`-free graph `G` (requiring only `InducedFree (cycleGraph 6) G`), if `A` and `B`
are independent sets in `G`, then no finite subset `X ⊆ B` with `3 ≤ X.card` can be shattered by
neighborhoods from `A`. -/
theorem not_isShatteredBy_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hfree : InducedFree (cycleGraph 6) G)
    {A B : Set V} (hA : G.IsIndepSet A) (hB : G.IsIndepSet B)
    {X : Finset V} (hXB : (X : Set V) ⊆ B) (hcard : 3 ≤ X.card) :
    ¬ IsShatteredBy G A X := by
  intro hshat
  obtain ⟨X₃, hX₃_sub, hX₃_card⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin 3 ≃ X₃ := (Fintype.equivFinOfCardEq (by simp [hX₃_card])).symm
  let b : Fin 3 → V := fun j => (e j).1
  have hb_X : ∀ j : Fin 3, b j ∈ X := fun j => hX₃_sub (e j).2
  have hb_B : ∀ j : Fin 3, b j ∈ B := fun j => hXB (hb_X j)
  have hb_inj : Function.Injective b := fun j₁ j₂ h => e.injective (Subtype.ext h)
  -- For each `i : Fin 3`, shatter the 2-element subset `Y i = (Finset.univ.erase i).image b ⊆ X`
  have hY : ∀ i : Fin 3, ∃ a ∈ A, ∀ j : Fin 3, G.Adj a (b j) ↔ i ≠ j := by
    intro i
    let Y : Finset V := (Finset.univ.erase i).image b
    have hYX : Y ⊆ X := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact hb_X j
    obtain ⟨a, haA, haY⟩ := hshat Y hYX
    refine ⟨a, haA, fun j => ?_⟩
    rw [haY (b j) (hb_X j)]
    simp only [Y, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨j', hj'i, hbj⟩
      have hjj' := hb_inj hbj
      exact (hjj' ▸ hj'i).symm
    · intro hij
      exact ⟨j, hij.symm, rfl⟩
  choose a haA hcrown using hY
  exact no_three_crown_of_inducedFree_cycleGraph_six hfree hA hB a b haA hb_B hcrown

/-- **Dual 3-Prism (`(cycleGraph 6)ᶜ`) Induced-Matching Obstruction on Disjoint Cliques**:
By complement duality (`inducedFree_compl_iff`), in any `(cycleGraph 6)ᶜ`-free graph `G`, between
any two disjoint cliques `K₁, K₂`, no triples `a, b : Fin 3 → V` (`a i ∈ K₁`, `b j ∈ K₂`) can
induce a 3-edge matching `G.Adj (a i) (b j) ↔ i = j`. -/
theorem no_three_matching_cliques_of_inducedFree_prism {V : Type*} {G : SimpleGraph V}
    (hfree : InducedFree (cycleGraph 6)ᶜ G)
    {K₁ K₂ : Set V} (hK₁ : G.IsClique K₁) (hK₂ : G.IsClique K₂)
    (hdisj : Disjoint K₁ K₂)
    (a b : Fin 3 → V) (ha : ∀ i, a i ∈ K₁) (hb : ∀ j, b j ∈ K₂)
    (hmatch : ∀ i j : Fin 3, G.Adj (a i) (b j) ↔ i = j) :
    False := by
  have hfree_c : InducedFree (cycleGraph 6) Gᶜ := by
    have h1 := (inducedFree_compl_iff (cycleGraph 6)ᶜ G).mpr hfree
    rwa [compl_compl] at h1
  have hK₁_c : Gᶜ.IsIndepSet K₁ := by rwa [isIndepSet_compl]
  have hK₂_c : Gᶜ.IsIndepSet K₂ := by rwa [isIndepSet_compl]
  have hcrown_c : ∀ i j : Fin 3, Gᶜ.Adj (a i) (b j) ↔ i ≠ j := by
    intro i j
    have hne_ab : a i ≠ b j := fun h =>
      (Set.disjoint_left.mp hdisj (ha i)) (h ▸ hb j)
    simp [compl_adj, hne_ab, hmatch i j]
  exact no_three_crown_of_inducedFree_cycleGraph_six hfree_c hK₁_c hK₂_c a b ha hb hcrown_c

end TruthMines.ErdosHajnal
