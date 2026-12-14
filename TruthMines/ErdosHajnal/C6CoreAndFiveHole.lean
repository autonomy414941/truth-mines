/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6CographBlockade

/-!
# High-Density Core Closure, `5`-Hole Double-Drop Structure, Chain-Graph Pure Pairs, and Dyadic Blockade Flattening for Single-Forbidden `C_6`

This module advances the **single-forbidden `C_6` (`cycleGraph 6`)** campaign by closing the bridge
between the **bounded- or sublinear-independence high-density core `R`**, the **`5`-hole
(`cycleGraph 5`) regime**, and **multi-stage dyadic pure-blockade flattening** (requiring **only**
`InducedFree (cycleGraph 6) G`, with zero assumption on `(cycleGraph 6)ᶜ`):

1. **Non-Edge Private Chain-Graph Structure and Exact `1/2 × 1/2` Linear Pure Pairs**
   (`no_two_matching_of_nonadj_private_indepSets_of_inducedFree_cycleGraph_six`,
   `nested_neighborhoods_of_no_two_matching`, `exists_half_purePair_of_no_two_matching`,
   `exists_half_purePair_of_nonadj_private_indepSets_of_inducedFree_cycleGraph_six`,
   `exists_linear_pure_fan_of_nonadj_private_indep_family_of_inducedFree_cycleGraph_six`):
   * Around **any** non-edge `u ≁ v` (`u ≠ v`) in a single-forbidden `C_6`-free graph `G`, any two
     independent sets `A ⊆ N(u) \ N(v)` and `B ⊆ N(v) \ N(u)` forbid an induced `2K_2` matching
     (hence induce a bipartite chain graph of VC-dimension `≤ 1` with nested neighborhoods) and
     therefore contain an **exact `1/2 × 1/2` linear pure pair** `A' ⊆ A, B' ⊆ B`
     (`|A| ≤ 2 * |A'|`, `|B| ≤ 2 * |B'|`, `IsPurePair G A' B'`), completely eliminating the `1/5`
     exponent loss across `k`-block pure fans (`|A| ≤ 2 ^ k * |A★|`, `|B_i| ≤ 2 * |B★_i|`).
2. **`5`-Hole (`cycleGraph 5`) Double-Drop Structure and `5`-Hole-Free Separation**
   (`HasInducedC5`, `hasInducedC5_iff_not_inducedFree_cycleGraph_five`,
   `c5_cyclic_anticomplete_wings_of_inducedFree_cycleGraph_six`,
   `exists_half_purePair_c5_consecutive_clone_indepSets_of_inducedFree_cycleGraph_six`,
   `exists_double_drop_of_hasInducedC5`,
   `upgraded_linear_decomposition_of_inducedFree_cycleGraph_six`):
   * Every subset `U` (`24 ≤ |U|`) containing an induced `cycleGraph 5` admits a `(2 / 25)`-linear
     subset `Z ⊆ U` (`2 * |U| ≤ 25 * |Z|`) where **either `subCliqueNum` drops by `≥ 2` or
     `subIndepNum` drops by `≥ 2`**, alongside cyclic anticomplete wing pairs and `1/2 × 1/2`
     chain-graph pure pairs between consecutive clone independent sets.
   * Separating `HasInducedC5 G U` upfront upgrades the cograph-or-`P_4` decomposition so that the
     `+ 1` interior-pivot branch occurs **only** on genuinely **`5`-hole-free** subcores
     (`InducedFree (cycleGraph 5) (induceFinGraph G U)`), sharpening its linear density from `3/16`
     to `1/4`.
3. **Two-Color Dyadic Pure-Blockade Flattening Engine**
   (`exists_dyadic_pureBlockade_or_fallback`):
   * Composes `exists_flattened_completeBlockade` and `exists_flattened_anticompleteBlockade` across
     a binary pure-pair splitting tree of depth `p + q` to extract either a fallback subcore `W ⊆ U`
     of size `|U| ≤ c ^ (p + q) * |W|`, an **exponential-length `2 ^ p` flattened complete blockade**,
     or an **exponential-length `2 ^ q` flattened anticomplete blockade**.
4. **Polynomial-in-`α` Complete-Blockade Closure on High-Density Cores & Subpolynomial-`α` Reduction**
   (`exists_pow_two_gt_and_le_two_mul`, `exists_turan_pivot_of_subIndepNum_le`,
   `completeBlockade_or_purePairFree_subcore_of_subIndepNum_le_of_inducedFree_cycleGraph_six`,
   `master_polynomial_blockade_dichotomy_of_inducedFree_cycleGraph_six`,
   `hasErdosHajnalProperty_cycleGraph_six_of_purePairFree_subpolynomialIndep`):
   * On any core `R` with `subIndepNum G R ≤ a` (`a ≥ 1`, including polynomial `a = n ^ β`), setting
     `a < 2 ^ q ≤ 2 * a` collapses `8 ^ q ≤ 8 * a ^ 3` to a **cubic polynomial in `a`** and
     completely eliminates the anticomplete-blockade branch, extracting either a **`2 ^ p`-block
     flattened complete blockade** of block sizes `≥ |R| / (8 * a ^ 3 * 8 ^ p)` (`2 ^ p ≤ ω(G[R])`)
     or a polynomial-sized pure-pair-free subcore `W ⊆ R` forced directly into a `5`-hole
     double-drop or a `5`-hole-free induced-`P_4` subcore.
   * Formally reduces the **unconditional Erdős–Hajnal property for single-forbidden `C_6`**
     (`HasErdosHajnalProperty (cycleGraph 6)`) to `(1 / 8)`-pure-pair-free induced-`C_6`-free graphs
     `H` whose independence number is already bounded by `|V(H)| ^ δ` for an **arbitrarily small**
     `δ > 0`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Non-Edge Private Chain-Graph Structure & Exact `1/2 × 1/2` Linear Pure Pairs -/

/-- **Non-Edge Private Chain-Graph Theorem for Single-Forbidden `C_6`**:
In any graph `G` forbidding **only** `C_6` (`InducedFree (cycleGraph 6) G`), let `u ≠ v` be two
non-adjacent vertices (`¬ G.Adj u v`), and let `A, B` be independent sets with `A` private to `u`
(`∀ a ∈ A, G.Adj u a ∧ ¬ G.Adj v a`) and `B` private to `v` (`∀ b ∈ B, G.Adj v b ∧ ¬ G.Adj u b`).
Then `(A, B)` contains **no induced `2K_2`** (no `a₁, a₂ ∈ A` and `b₁, b₂ ∈ B` with `a₁ ~ b₁`,
`a₂ ~ b₂`, `a₁ ≁ b₂`, `a₂ ≁ b₁`), because `(u, a₁, b₁, v, b₂, a₂)` would induce `cycleGraph 6`. -/
theorem no_two_matching_of_nonadj_private_indepSets_of_inducedFree_cycleGraph_six
    {V : Type*} {G : SimpleGraph V}
    (hfree : InducedFree (cycleGraph 6) G)
    {u v : V} (_huv : u ≠ v) (hnot_uv : ¬ G.Adj u v)
    {A B : Set V} (hA_ind : G.IsIndepSet A) (hB_ind : G.IsIndepSet B)
    (hA_priv : ∀ a ∈ A, G.Adj u a ∧ ¬ G.Adj v a)
    (hB_priv : ∀ b ∈ B, G.Adj v b ∧ ¬ G.Adj u b)
    {a₁ a₂ b₁ b₂ : V}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) :
    ¬ (G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ ∧ ¬ G.Adj a₁ b₂ ∧ ¬ G.Adj a₂ b₁) := by
  rintro ⟨h11, h22, h12, h21⟩
  have ha12_ne : a₁ ≠ a₂ := fun heq => h21 (heq ▸ h11)
  have hb12_ne : b₁ ≠ b₂ := fun heq => h12 (heq ▸ h11)
  have hnot_a12 : ¬ G.Adj a₁ a₂ := hA_ind ha₁ ha₂ ha12_ne
  have hnot_b12 : ¬ G.Adj b₁ b₂ := hB_ind hb₁ hb₂ hb12_ne
  let w : Fin 6 → V
    | ⟨0, _⟩ => u
    | ⟨1, _⟩ => a₁
    | ⟨2, _⟩ => b₁
    | ⟨3, _⟩ => v
    | ⟨4, _⟩ => b₂
    | ⟨5, _⟩ => a₂
  have emb : cycleGraph 6 ↪g G := embedding_cycleGraph_six_of_spec w (by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      try (exfalso; revert hij; decide)
    · -- (0, 1): u, a₁ -> True
      simpa [w] using (hA_priv a₁ ha₁).1
    · -- (0, 2): u, b₁ -> False
      simpa [w] using (hB_priv b₁ hb₁).2
    · -- (0, 3): u, v -> False
      simpa [w] using hnot_uv
    · -- (0, 4): u, b₂ -> False
      simpa [w] using (hB_priv b₂ hb₂).2
    · -- (0, 5): u, a₂ -> True
      simpa [w] using (hA_priv a₂ ha₂).1
    · -- (1, 2): a₁, b₁ -> True
      simpa [w] using h11
    · -- (1, 3): a₁, v -> False
      simpa [w, adj_comm G] using (hA_priv a₁ ha₁).2
    · -- (1, 4): a₁, b₂ -> False
      simpa [w] using h12
    · -- (1, 5): a₁, a₂ -> False
      simpa [w] using hnot_a12
    · -- (2, 3): b₁, v -> True
      simpa [w, adj_comm G] using (hB_priv b₁ hb₁).1
    · -- (2, 4): b₁, b₂ -> False
      simpa [w] using hnot_b12
    · -- (2, 5): b₁, a₂ -> False
      simpa [w, adj_comm G] using h21
    · -- (3, 4): v, b₂ -> True
      simpa [w] using (hB_priv b₂ hb₂).1
    · -- (3, 5): v, a₂ -> False
      simpa [w] using (hA_priv a₂ ha₂).2
    · -- (4, 5): b₂, a₂ -> True
      simpa [w, adj_comm G] using h22)
  exact hfree.false emb

/-- In any bipartite pair `(A, B)` without an induced `2K_2`, the `B`-neighborhoods of any two
vertices `a₁, a₂ ∈ A` are nested under `⊆`. -/
theorem nested_neighborhoods_of_no_two_matching
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V}
    (hno : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B,
      ¬ (G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ ∧ ¬ G.Adj a₁ b₂ ∧ ¬ G.Adj a₂ b₁))
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) :
    B.filter (fun b => G.Adj a₁ b) ⊆ B.filter (fun b => G.Adj a₂ b) ∨
    B.filter (fun b => G.Adj a₂ b) ⊆ B.filter (fun b => G.Adj a₁ b) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnot12, hnot21⟩ := hnot
  rw [Finset.not_subset] at hnot12 hnot21
  obtain ⟨b₁, hb₁_in, hb₁_out⟩ := hnot12
  obtain ⟨b₂, hb₂_in, hb₂_out⟩ := hnot21
  obtain ⟨hb₁B, ha₁b₁⟩ := Finset.mem_filter.mp hb₁_in
  obtain ⟨hb₂B, ha₂b₂⟩ := Finset.mem_filter.mp hb₂_in
  have ha₂b₁ : ¬ G.Adj a₂ b₁ := fun h => hb₁_out (Finset.mem_filter.mpr ⟨hb₁B, h⟩)
  have ha₁b₂ : ¬ G.Adj a₁ b₂ := fun h => hb₂_out (Finset.mem_filter.mpr ⟨hb₂B, h⟩)
  exact hno a₁ ha₁ a₂ ha₂ b₁ hb₁B b₂ hb₂B ⟨ha₁b₁, ha₂b₂, ha₁b₂, ha₂b₁⟩

/-- **Chain-Graph Exact `1/2 × 1/2` Linear Pure-Pair Theorem**:
Every disjoint pair `(A, B)` of nonempty finite vertex sets without an induced `2K_2` contains a
pure pair `A' ⊆ A`, `B' ⊆ B` (`IsPurePair G A' B'`) of sizes `A.card ≤ 2 * A'.card` and
`B.card ≤ 2 * B'.card`. -/
theorem exists_half_purePair_of_no_two_matching
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B) (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hno : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B,
      ¬ (G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ ∧ ¬ G.Adj a₁ b₂ ∧ ¬ G.Adj a₂ b₁)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      A'.Nonempty ∧ B'.Nonempty ∧
      A.card ≤ 2 * A'.card ∧ B.card ≤ 2 * B'.card ∧ IsPurePair G A' B' := by
  let degB : V → ℕ := fun a => (B.filter (fun b => G.Adj a b)).card
  let A_heavy : Finset V := A.filter (fun a => B.card ≤ 2 * degB a)
  let A_light : Finset V := A.filter (fun a => ¬ (B.card ≤ 2 * degB a))
  have hpartA : A_heavy.card + A_light.card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (fun a => B.card ≤ 2 * degB a)
  have hB_pos : 1 ≤ B.card := hB_ne.card_pos
  have hA_pos : 1 ≤ A.card := hA_ne.card_pos
  by_cases hheavy : A.card ≤ 2 * A_heavy.card
  · -- Heavy majority: choose `a★ ∈ A_heavy` of minimum `degB a★`
    have hAh_ne : A_heavy.Nonempty := Finset.card_pos.mp (by omega)
    have hex_k : ∃ k : ℕ, ∃ a ∈ A_heavy, degB a = k :=
      let ⟨a₀, ha₀⟩ := hAh_ne; ⟨degB a₀, a₀, ha₀, rfl⟩
    let k₀ : ℕ := Nat.find hex_k
    obtain ⟨a_star, ha_star_h, ha_star_deg⟩ := Nat.find_spec hex_k
    have ha_star_A : a_star ∈ A := (Finset.mem_filter.mp ha_star_h).1
    have ha_star_big : B.card ≤ 2 * degB a_star := (Finset.mem_filter.mp ha_star_h).2
    let B' : Finset V := B.filter (fun b => G.Adj a_star b)
    have hB'_sub : B' ⊆ B := Finset.filter_subset _ B
    have hB'_big : B.card ≤ 2 * B'.card := ha_star_big
    have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨A_heavy, Finset.filter_subset _ A, B', hB'_sub,
      hAh_ne, hB'_ne, hheavy, hB'_big,
      Or.inl ⟨hdisj.mono (Finset.filter_subset _ A) hB'_sub, ?_⟩⟩
    intro a ha b hb
    have haA : a ∈ A := (Finset.mem_filter.mp ha).1
    have hmin_le : degB a_star ≤ degB a := by
      rw [ha_star_deg]
      exact Nat.find_min' hex_k ⟨a, ha, rfl⟩
    rcases nested_neighborhoods_of_no_two_matching hno ha_star_A haA with hsub | hsup
    · exact (Finset.mem_filter.mp (hsub hb)).2
    · have heq := Finset.eq_of_subset_of_card_le hsup hmin_le
      have hb' : b ∈ B.filter (fun x => G.Adj a x) := by
        rw [heq]; exact hb
      exact (Finset.mem_filter.mp hb').2
  · -- Light majority: every `a ∈ A_light` has `B.card ≤ 2 * nondegB a`, choose minimum `nondegB`
    have hlight : A.card ≤ 2 * A_light.card := by omega
    have hAl_ne : A_light.Nonempty := Finset.card_pos.mp (by omega)
    let nondegB : V → ℕ := fun a => (B.filter (fun b => ¬ G.Adj a b)).card
    have hex_k : ∃ k : ℕ, ∃ a ∈ A_light, nondegB a = k :=
      let ⟨a₀, ha₀⟩ := hAl_ne; ⟨nondegB a₀, a₀, ha₀, rfl⟩
    let k₀ : ℕ := Nat.find hex_k
    obtain ⟨a_star, ha_star_l, ha_star_ndeg⟩ := Nat.find_spec hex_k
    have ha_star_A : a_star ∈ A := (Finset.mem_filter.mp ha_star_l).1
    have ha_star_lt : 2 * degB a_star < B.card := not_le.mp (Finset.mem_filter.mp ha_star_l).2
    have hsum_star : degB a_star + nondegB a_star = B.card :=
      Finset.card_filter_add_card_filter_not (s := B) (fun b => G.Adj a_star b)
    let B' : Finset V := B.filter (fun b => ¬ G.Adj a_star b)
    have hB'_sub : B' ⊆ B := Finset.filter_subset _ B
    have hB'_big : B.card ≤ 2 * B'.card := by change B.card ≤ 2 * nondegB a_star; omega
    have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨A_light, Finset.filter_subset _ A, B', hB'_sub,
      hAl_ne, hB'_ne, hlight, hB'_big,
      Or.inr ⟨hdisj.mono (Finset.filter_subset _ A) hB'_sub, ?_⟩⟩
    intro a ha b hb
    have haA : a ∈ A := (Finset.mem_filter.mp ha).1
    have hmin_le : nondegB a_star ≤ nondegB a := by
      rw [ha_star_ndeg]
      exact Nat.find_min' hex_k ⟨a, ha, rfl⟩
    have hsum_a : degB a + nondegB a = B.card :=
      Finset.card_filter_add_card_filter_not (s := B) (fun x => G.Adj a x)
    rcases nested_neighborhoods_of_no_two_matching hno haA ha_star_A with hsub | hsup
    · -- `N_B(a) ⊆ N_B(a_star)` implies `B' = M_B(a_star) ⊆ M_B(a)`!
      obtain ⟨hbB, hnot_star⟩ := Finset.mem_filter.mp hb
      exact fun hadj => hnot_star (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hbB, hadj⟩))).2
    · -- `N_B(a_star) ⊆ N_B(a)` implies `M_B(a) ⊆ M_B(a_star)`, and `nondegB a_star ≤ nondegB a`
      have hM_sub : B.filter (fun x => ¬ G.Adj a x) ⊆ B' := by
        intro x hx
        obtain ⟨hxB, hnot_a⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨hxB, fun hadj_s => ?_⟩
        exact hnot_a (Finset.mem_filter.mp (hsup (Finset.mem_filter.mpr ⟨hxB, hadj_s⟩))).2
      have heq := Finset.eq_of_subset_of_card_le hM_sub hmin_le
      have hb' : b ∈ B.filter (fun x => ¬ G.Adj a x) := by
        rw [heq]; exact hb
      exact (Finset.mem_filter.mp hb').2

/-- **Exact `1/2 × 1/2` Linear Pure-Pair Theorem Across Non-Edge Private Independent Sets in
Single-Forbidden `C_6`-Free Graphs**:
For any `u ≠ v` with `¬ G.Adj u v` in `InducedFree (cycleGraph 6) G` and any nonempty independent
sets `A ⊆ N(u) \ N(v)` and `B ⊆ N(v) \ N(u)`, `(A, B)` contains an exact pure pair `A' ⊆ A`,
`B' ⊆ B` of sizes `A.card ≤ 2 * A'.card` and `B.card ≤ 2 * B'.card`. -/
theorem exists_half_purePair_of_nonadj_private_indepSets_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {u v : V} (huv : u ≠ v) (hnot_uv : ¬ G.Adj u v)
    {A B : Finset V}
    (hA_ind : G.IsIndepSet (A : Set V)) (hB_ind : G.IsIndepSet (B : Set V))
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_priv : ∀ a ∈ A, G.Adj u a ∧ ¬ G.Adj v a)
    (hB_priv : ∀ b ∈ B, G.Adj v b ∧ ¬ G.Adj u b) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      A'.Nonempty ∧ B'.Nonempty ∧
      A.card ≤ 2 * A'.card ∧ B.card ≤ 2 * B'.card ∧ IsPurePair G A' B' := by
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    exact (hB_priv z hzB).2 (hA_priv z hzA).1
  exact exists_half_purePair_of_no_two_matching G hdisj hA_ne hB_ne
    (fun a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ =>
      no_two_matching_of_nonadj_private_indepSets_of_inducedFree_cycleGraph_six
        hfree huv hnot_uv hA_ind hB_ind
        (fun a ha => hA_priv a ha) (fun b hb => hB_priv b hb) ha₁ ha₂ hb₁ hb₂)

/-- **Exponent-Loss-Free Multi-Block Linear Pure-Fan Extraction Across Non-Edge Private Independent
Sets in Single-Forbidden `C_6`-Free Graphs**:
Given an independent set `A ⊆ N(u) \ N(v)` and `k` nonempty independent sets `B i ⊆ N(v) \ N(u)`
around any non-edge `u ≁ v` in `InducedFree (cycleGraph 6) G`, there exist `A★ ⊆ A` and
`B★ i ⊆ B i` such that `A.card ≤ 2 ^ k * A★.card`, **`(B i).card ≤ 2 * (B★ i).card` (linear on all
`k` target blocks simultaneously!)**, and `IsPurePair G A★ (B★ i)` for every `i : Fin k`. -/
theorem exists_linear_pure_fan_of_nonadj_private_indep_family_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {u v : V} (huv : u ≠ v) (hnot_uv : ¬ G.Adj u v)
    {A : Finset V} (hA_ind : G.IsIndepSet (A : Set V)) (hA_ne : A.Nonempty)
    (hA_priv : ∀ a ∈ A, G.Adj u a ∧ ¬ G.Adj v a) :
    ∀ (k : ℕ) (B : Fin k → Finset V),
      (∀ i : Fin k, G.IsIndepSet ((B i) : Set V)) →
      (∀ i : Fin k, (B i).Nonempty) →
      (∀ i : Fin k, ∀ b ∈ B i, G.Adj v b ∧ ¬ G.Adj u b) →
      ∃ (A_star : Finset V) (B_star : Fin k → Finset V),
        A_star ⊆ A ∧ A_star.Nonempty ∧
        (∀ i : Fin k, B_star i ⊆ B i ∧ (B_star i).Nonempty) ∧
        A.card ≤ 2 ^ k * A_star.card ∧
        (∀ i : Fin k, (B i).card ≤ 2 * (B_star i).card) ∧
        (∀ i : Fin k, IsPurePair G A_star (B_star i)) := by
  intro k
  induction k with
  | zero =>
    intro B _ _ _
    exact ⟨A, Fin.elim0, Finset.Subset.refl A, hA_ne, fun i => i.elim0,
      by simp, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro B hB_ind hB_ne hB_priv
    obtain ⟨A₀, B₀, hA₀_sub, hA₀_ne, hB₀_sub, hA₀_card, hB₀_card, hpure₀⟩ :=
      ih (fun i : Fin k => B i.castSucc)
        (fun i => hB_ind i.castSucc) (fun i => hB_ne i.castSucc)
        (fun i => hB_priv i.castSucc)
    have hA₀_ind : G.IsIndepSet (A₀ : Set V) := hA_ind.mono (Finset.coe_subset.mpr hA₀_sub)
    have hA₀_priv : ∀ a ∈ A₀, G.Adj u a ∧ ¬ G.Adj v a := fun a ha => hA_priv a (hA₀_sub ha)
    obtain ⟨A_star, hAs_sub, B_last, hBl_sub, hAs_ne, hBl_ne, hAs_card, hBl_card, hpure_last⟩ :=
      exists_half_purePair_of_nonadj_private_indepSets_of_inducedFree_cycleGraph_six
        hfree huv hnot_uv hA₀_ind (hB_ind (Fin.last k)) hA₀_ne (hB_ne (Fin.last k))
        hA₀_priv (hB_priv (Fin.last k))
    let B_star : Fin (k + 1) → Finset V :=
      fun i => if h : i.1 < k then B₀ ⟨i.1, h⟩ else B_last
    refine ⟨A_star, B_star, hAs_sub.trans hA₀_sub, hAs_ne, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [B_star]
      split_ifs with h
      · exact hB₀_sub ⟨i.1, h⟩
      · have hi_lt := i.2
        have hi_eq : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hi_eq
        exact ⟨hBl_sub, hBl_ne⟩
    · calc
        A.card ≤ 2 ^ k * A₀.card := hA₀_card
        _ ≤ 2 ^ k * (2 * A_star.card) := Nat.mul_le_mul_left _ hAs_card
        _ = 2 ^ (k + 1) * A_star.card := by rw [pow_succ]; ring
    · intro i
      dsimp only [B_star]
      split_ifs with h
      · exact hB₀_card ⟨i.1, h⟩
      · have hi_lt := i.2
        have hi_eq : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hi_eq
        exact hBl_card
    · intro i
      dsimp only [B_star]
      split_ifs with h
      · exact isPurePair_mono hAs_sub (Finset.Subset.refl _) (hpure₀ ⟨i.1, h⟩)
      · exact hpure_last

/-! ## Part 2: `5`-Hole (`cycleGraph 5`) Double-Drop Structure & `5`-Hole-Free Separation -/

/-- `HasInducedC5 G U` holds when `U` contains five vertices `(v₀, v₁, v₂, v₃, v₄)` inducing a
chordless 5-cycle (`5`-hole) `v₀ ~ v₁ ~ v₂ ~ v₃ ~ v₄ ~ v₀` with non-edges `v₀ ≁ v₂`, `v₀ ≁ v₃`,
`v₁ ≁ v₃`, `v₁ ≁ v₄`, `v₂ ≁ v₄` (all 10 pairwise distinctness conditions follow automatically). -/
def HasInducedC5 {V : Type*} (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∃ v₀ ∈ U, ∃ v₁ ∈ U, ∃ v₂ ∈ U, ∃ v₃ ∈ U, ∃ v₄ ∈ U,
    G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧ G.Adj v₄ v₀ ∧
    ¬ G.Adj v₀ v₂ ∧ ¬ G.Adj v₀ v₃ ∧ ¬ G.Adj v₁ v₃ ∧ ¬ G.Adj v₁ v₄ ∧ ¬ G.Adj v₂ v₄

instance instDecidableHasInducedC5 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    Decidable (HasInducedC5 G U) := by
  unfold HasInducedC5
  infer_instance

theorem HasInducedC5.mono {V : Type*} {G : SimpleGraph V} {U₁ U₂ : Finset V}
    (h : U₁ ⊆ U₂) (hc5 : HasInducedC5 G U₁) : HasInducedC5 G U₂ := by
  obtain ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, v₃, hv₃, v₄, hv₄,
    h01, h12, h23, h34, h40, h02, h03, h13, h14, h24⟩ := hc5
  exact ⟨v₀, h hv₀, v₁, h hv₁, v₂, h hv₂, v₃, h hv₃, v₄, h hv₄,
    h01, h12, h23, h34, h40, h02, h03, h13, h14, h24⟩

/-- Exact equivalence between `HasInducedC5 G U` and the failure of `InducedFree (cycleGraph 5)` on
`induceFinGraph G U`. -/
theorem hasInducedC5_iff_not_inducedFree_cycleGraph_five
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) :
    HasInducedC5 G U ↔ ¬ InducedFree (cycleGraph 5) (induceFinGraph G U) := by
  constructor
  · rintro ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, v₃, hv₃, v₄, hv₄,
      h01, h12, h23, h34, h40, h02, h03, h13, h14, h24⟩
    exact not_inducedFree_cycleGraph_five_of_endpointBridge
      hv₀ hv₁ hv₂ hv₃ hv₄ h01 h12 h23 h02 h03 h13 h40 h34.symm
      (fun h => h14 h.symm) (fun h => h24 h.symm)
  · intro hnot
    rw [InducedFree, not_isEmpty_iff] at hnot
    obtain ⟨φ⟩ := hnot
    let u : Fin 5 → ↥U := fun i => induceFinEquiv U (φ i)
    refine ⟨(u 0).1, (u 0).2, (u 1).1, (u 1).2, (u 2).1, (u 2).2,
      (u 3).1, (u 3).2, (u 4).1, (u 4).2,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact φ.map_rel_iff.mpr (by decide : (cycleGraph 5).Adj 0 1)
    · exact φ.map_rel_iff.mpr (by decide : (cycleGraph 5).Adj 1 2)
    · exact φ.map_rel_iff.mpr (by decide : (cycleGraph 5).Adj 2 3)
    · exact φ.map_rel_iff.mpr (by decide : (cycleGraph 5).Adj 3 4)
    · exact φ.map_rel_iff.mpr (by decide : (cycleGraph 5).Adj 4 0)
    · intro h; exact (by decide : ¬ (cycleGraph 5).Adj 0 2) (φ.map_rel_iff.mp h)
    · intro h; exact (by decide : ¬ (cycleGraph 5).Adj 0 3) (φ.map_rel_iff.mp h)
    · intro h; exact (by decide : ¬ (cycleGraph 5).Adj 1 3) (φ.map_rel_iff.mp h)
    · intro h; exact (by decide : ¬ (cycleGraph 5).Adj 1 4) (φ.map_rel_iff.mp h)
    · intro h; exact (by decide : ¬ (cycleGraph 5).Adj 2 4) (φ.map_rel_iff.mp h)

/-- Cyclic `C_5` wing anticomplete-pair theorem: around any induced `5`-hole
`(v₀, v₁, v₂, v₃, v₄)` in a single-forbidden `C_6`-free graph `G`, omitting `v₃` leaves the
induced `P_4` `(v₂, v₁, v₀, v₄)`, so the combined fibers `L = S₁(2) ∪ E₂(2)` and
`R = S₁(4) ∪ E₂(3)` (allowing arbitrary adjacency to `v₃`) form an **exact anticomplete pair**
(`IsAnticompletePair G L R`). -/
theorem c5_cyclic_anticomplete_wings_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (_h23 : G.Adj v₂ v₃)
    (_h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (h02 : ¬ G.Adj v₀ v₂) (_h03 : ¬ G.Adj v₀ v₃) (_h13 : ¬ G.Adj v₁ v₃)
    (h14 : ¬ G.Adj v₁ v₄) (h24 : ¬ G.Adj v₂ v₄)
    (U : Finset V) :
    let H₅ : Finset V := {v₀, v₁, v₂, v₃, v₄}
    let L := U.filter (fun x =>
      x ∉ H₅ ∧ G.Adj x v₂ ∧ ¬ G.Adj x v₁ ∧ ¬ G.Adj x v₀ ∧ ¬ G.Adj x v₄)
    let R := U.filter (fun y =>
      y ∉ H₅ ∧ G.Adj y v₄ ∧ ¬ G.Adj y v₂ ∧ ¬ G.Adj y v₁ ∧ ¬ G.Adj y v₀)
    IsAnticompletePair G L R := by
  intro H₅ L R
  -- Apply `isAnticompletePair_privateNeighbors_of_induced_P4_of_inducedFree_cycleGraph_six`
  -- to the induced `P_4` `(v₂, v₁, v₀, v₄)` and restrict via `L ⊆ X₁`, `R ⊆ X₄`
  have hpair := isAnticompletePair_privateNeighbors_of_induced_P4_of_inducedFree_cycleGraph_six
    hfree h12.symm h01.symm h40.symm (fun h => h02 h.symm) h24 h14 U
  have hL_sub : L ⊆ U.filter (fun x =>
      x ∉ ({v₂, v₁, v₀, v₄} : Finset V) ∧
      G.Adj x v₂ ∧ ¬ G.Adj x v₁ ∧ ¬ G.Adj x v₀ ∧ ¬ G.Adj x v₄) := by
    intro x hx
    obtain ⟨hxU, hxH, h2, h1, h0, h4⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxU, ?_, h2, h1, h0, h4⟩
    intro hmem
    apply hxH
    simp only [H₅, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl <;> simp
  have hR_sub : R ⊆ U.filter (fun y =>
      y ∉ ({v₂, v₁, v₀, v₄} : Finset V) ∧
      G.Adj y v₄ ∧ ¬ G.Adj y v₂ ∧ ¬ G.Adj y v₁ ∧ ¬ G.Adj y v₀) := by
    intro y hy
    obtain ⟨hyU, hyH, h4, h2, h1, h0⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hyU, ?_, h4, h2, h1, h0⟩
    intro hmem
    apply hyH
    simp only [H₅, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl <;> simp
  exact ⟨hpair.1.mono hL_sub hR_sub,
    fun x hx y hy => hpair.2 x (hL_sub hx) y (hR_sub hy)⟩

/-- Consecutive clone fibers `K₀` (clones of `v₀`, adjacent to `v₄, v₁` and non-adjacent to
`v₀, v₂, v₃`) and `K₁` (clones of `v₁`, adjacent to `v₀, v₂` and non-adjacent to `v₁, v₃, v₄`) on
an induced `5`-hole induce a chain graph on any independent subsets `A ⊆ K₀`, `B ⊆ K₁`, yielding an
exact `1/2 × 1/2` linear pure pair in any single-forbidden `C_6`-free graph `G`. -/
theorem exists_half_purePair_c5_consecutive_clone_indepSets_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {v₀ v₁ v₂ v₃ v₄ : V}
    (_h01 : G.Adj v₀ v₁) (_h12 : G.Adj v₁ v₂) (_h23 : G.Adj v₂ v₃)
    (_h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (h02 : ¬ G.Adj v₀ v₂) (_h03 : ¬ G.Adj v₀ v₃) (_h13 : ¬ G.Adj v₁ v₃)
    (_h14 : ¬ G.Adj v₁ v₄) (h24 : ¬ G.Adj v₂ v₄)
    {A B : Finset V}
    (hA_ind : G.IsIndepSet (A : Set V)) (hB_ind : G.IsIndepSet (B : Set V))
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_clone : ∀ a ∈ A, G.Adj a v₄ ∧ ¬ G.Adj a v₂)
    (hB_clone : ∀ b ∈ B, G.Adj b v₂ ∧ ¬ G.Adj b v₄) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      A'.Nonempty ∧ B'.Nonempty ∧
      A.card ≤ 2 * A'.card ∧ B.card ≤ 2 * B'.card ∧ IsPurePair G A' B' := by
  have hne42 : v₄ ≠ v₂ := fun heq => h02 (heq ▸ h40).symm
  exact exists_half_purePair_of_nonadj_private_indepSets_of_inducedFree_cycleGraph_six
    hfree hne42 (fun h => h24 h.symm) hA_ind hB_ind hA_ne hB_ne
    (fun a ha => ⟨(hA_clone a ha).1.symm, fun h => (hA_clone a ha).2 h.symm⟩)
    (fun b hb => ⟨(hB_clone b hb).1.symm, fun h => (hB_clone b hb).2 h.symm⟩)

/-- For any edge `a ~ b` inside `U`, the common neighborhood `T = {z ∈ U | z ~ a ∧ z ~ b}` satisfies
`subCliqueNum G T + 2 ≤ subCliqueNum G U`. -/
theorem subCliqueNum_add_two_le_of_common_neighbors_edge
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {a b : V} (ha : a ∈ U) (hb : b ∈ U) (hab : G.Adj a b) :
    subCliqueNum G (U.filter (fun z => G.Adj z a ∧ G.Adj z b)) + 2 ≤ subCliqueNum G U := by
  let T : Finset V := U.filter (fun z => G.Adj z a ∧ G.Adj z b)
  obtain ⟨C, hCT, hC_cl, hC_eq⟩ := exists_isClique_card_eq_subCliqueNum G T
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have ha_not_C : a ∉ C := fun h => G.loopless.irrefl a (Finset.mem_filter.mp (hCT h)).2.1
  have hb_not_C : b ∉ C := fun h => G.loopless.irrefl b (Finset.mem_filter.mp (hCT h)).2.2
  have hdisj : Disjoint ({a, b} : Finset V) C := by
    rw [Finset.disjoint_left]
    intro x hx hC
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha_not_C hC
    · rw [Finset.mem_singleton.mp hx'] at hC
      exact hb_not_C hC
  have hunion_U : ({a, b} : Finset V) ∪ C ⊆ U :=
    Finset.union_subset (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha
      · rw [Finset.mem_singleton.mp hx']; exact hb)
      (hCT.trans (Finset.filter_subset _ U))
  have hunion_cl : G.IsClique ((({a, b} : Finset V) ∪ C : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with (rfl | rfl) | hxC <;> rcases hy with (rfl | rfl) | hyC
    · exact (hxy rfl).elim
    · exact hab
    · exact ((Finset.mem_filter.mp (hCT hyC)).2.1).symm
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact ((Finset.mem_filter.mp (hCT hyC)).2.2).symm
    · exact (Finset.mem_filter.mp (hCT hxC)).2.1
    · exact (Finset.mem_filter.mp (hCT hxC)).2.2
    · exact hC_cl hxC hyC hxy
  have hle := card_le_subCliqueNum_of_subset hunion_U hunion_cl
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne_ab, hC_eq, add_comm] at hle
  exact hle

/-- **`5`-Hole 10-Zone Strict Double-Drop Theorem**:
Every finite vertex subset `U` with `24 ≤ U.card` containing an induced `5`-hole
(`HasInducedC5 G U`, equivalently `¬ InducedFree (cycleGraph 5) (induceFinGraph G U)`) contains a
`(2 / 25)`-linear subset `Z ⊆ U` (`2 * U.card ≤ 25 * Z.card`) on which **either**
`subCliqueNum G Z + 2 ≤ subCliqueNum G U` **or** `subIndepNum G Z + 2 ≤ subIndepNum G U`. -/
theorem exists_double_drop_of_hasInducedC5
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hU24 : 24 ≤ U.card) (hc5 : HasInducedC5 G U) :
    ∃ Z ⊆ U, 2 * U.card ≤ 25 * Z.card ∧
      (subCliqueNum G Z + 2 ≤ subCliqueNum G U ∨
       subIndepNum G Z + 2 ≤ subIndepNum G U) := by
  obtain ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, v₃, hv₃, v₄, hv₄,
    h01, h12, h23, h34, h40, h02, h03, h13, h14, h24⟩ := hc5
  have hne02 : v₀ ≠ v₂ := fun heq => h03 (heq ▸ h23)
  have hne13 : v₁ ≠ v₃ := fun heq => h14 (heq ▸ h34)
  have hne24 : v₂ ≠ v₄ := fun heq => h02 (heq ▸ h40).symm
  have hne30 : v₃ ≠ v₀ := fun heq => h02 (heq ▸ h23).symm
  have hne41 : v₄ ≠ v₁ := fun heq => h13 (heq ▸ h34).symm
  let H₅ : Finset V := {v₀, v₁, v₂, v₃, v₄}
  have hH₅_card : H₅.card ≤ 5 := by
    dsimp only [H₅]
    have c1 := Finset.card_insert_le v₀ ({v₁, v₂, v₃, v₄} : Finset V)
    have c2 := Finset.card_insert_le v₁ ({v₂, v₃, v₄} : Finset V)
    have c3 := Finset.card_insert_le v₂ ({v₃, v₄} : Finset V)
    have c4 := Finset.card_insert_le v₃ ({v₄} : Finset V)
    rw [Finset.card_singleton] at c4
    omega
  let T₀ : Finset V := U.filter (fun z => G.Adj z v₀ ∧ G.Adj z v₁)
  let T₁ : Finset V := U.filter (fun z => G.Adj z v₁ ∧ G.Adj z v₂)
  let T₂ : Finset V := U.filter (fun z => G.Adj z v₂ ∧ G.Adj z v₃)
  let T₃ : Finset V := U.filter (fun z => G.Adj z v₃ ∧ G.Adj z v₄)
  let T₄ : Finset V := U.filter (fun z => G.Adj z v₄ ∧ G.Adj z v₀)
  let W₀ : Finset V := U.filter (fun z => z ∉ H₅ ∧ ¬ G.Adj z v₀ ∧ ¬ G.Adj z v₂)
  let W₁ : Finset V := U.filter (fun z => z ∉ H₅ ∧ ¬ G.Adj z v₁ ∧ ¬ G.Adj z v₃)
  let W₂ : Finset V := U.filter (fun z => z ∉ H₅ ∧ ¬ G.Adj z v₂ ∧ ¬ G.Adj z v₄)
  let W₃ : Finset V := U.filter (fun z => z ∉ H₅ ∧ ¬ G.Adj z v₃ ∧ ¬ G.Adj z v₀)
  let W₄ : Finset V := U.filter (fun z => z ∉ H₅ ∧ ¬ G.Adj z v₄ ∧ ¬ G.Adj z v₁)
  have hcov : U ⊆ H₅ ∪ (T₀ ∪ (T₁ ∪ (T₂ ∪ (T₃ ∪ (T₄ ∪ (W₀ ∪ (W₁ ∪ (W₂ ∪ (W₃ ∪ W₄))))))))) := by
    intro z hzU
    by_cases hzH : z ∈ H₅
    · exact Finset.mem_union_left _ hzH
    · refine Finset.mem_union_right _ ?_
      by_cases h01_z : G.Adj z v₀ ∧ G.Adj z v₁
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzU, h01_z⟩)
      · refine Finset.mem_union_right _ ?_
        by_cases h12_z : G.Adj z v₁ ∧ G.Adj z v₂
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzU, h12_z⟩)
        · refine Finset.mem_union_right _ ?_
          by_cases h23_z : G.Adj z v₂ ∧ G.Adj z v₃
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzU, h23_z⟩)
          · refine Finset.mem_union_right _ ?_
            by_cases h34_z : G.Adj z v₃ ∧ G.Adj z v₄
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzU, h34_z⟩)
            · refine Finset.mem_union_right _ ?_
              by_cases h40_z : G.Adj z v₄ ∧ G.Adj z v₀
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzU, h40_z⟩)
              · refine Finset.mem_union_right _ ?_
                by_cases ha0 : G.Adj z v₀
                · -- `ha0` with `¬ h01_z` and `¬ h40_z` forces `¬ G.Adj z v₁` and `¬ G.Adj z v₄` -> `W₄`
                  have hnot1 : ¬ G.Adj z v₁ := fun h1 => h01_z ⟨ha0, h1⟩
                  have hnot4 : ¬ G.Adj z v₄ := fun h4 => h40_z ⟨h4, ha0⟩
                  exact Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨hzU, hzH, hnot4, hnot1⟩))))
                · by_cases ha2 : G.Adj z v₂
                  · -- `ha2` with `¬ h23_z` and `¬ ha0` forces `¬ G.Adj z v₃ ∧ ¬ G.Adj z v₀` -> `W₃`
                    have hnot3 : ¬ G.Adj z v₃ := fun h3 => h23_z ⟨ha2, h3⟩
                    exact Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_right _ (Finset.mem_union_left _
                        (Finset.mem_filter.mpr ⟨hzU, hzH, hnot3, ha0⟩))))
                  · -- `¬ ha0 ∧ ¬ ha2` -> `W₀`
                    exact Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨hzU, hzH, ha0, ha2⟩)
  have hcard_cov : U.card ≤ H₅.card + T₀.card + T₁.card + T₂.card + T₃.card + T₄.card +
      W₀.card + W₁.card + W₂.card + W₃.card + W₄.card := by
    have u1 := (Finset.card_le_card hcov).trans (Finset.card_union_le H₅ _)
    have u2 := Finset.card_union_le T₀ (T₁ ∪ (T₂ ∪ (T₃ ∪ (T₄ ∪ (W₀ ∪ (W₁ ∪ (W₂ ∪ (W₃ ∪ W₄))))))))
    have u3 := Finset.card_union_le T₁ (T₂ ∪ (T₃ ∪ (T₄ ∪ (W₀ ∪ (W₁ ∪ (W₂ ∪ (W₃ ∪ W₄)))))))
    have u4 := Finset.card_union_le T₂ (T₃ ∪ (T₄ ∪ (W₀ ∪ (W₁ ∪ (W₂ ∪ (W₃ ∪ W₄))))))
    have u5 := Finset.card_union_le T₃ (T₄ ∪ (W₀ ∪ (W₁ ∪ (W₂ ∪ (W₃ ∪ W₄)))))
    have u6 := Finset.card_union_le T₄ (W₀ ∪ (W₁ ∪ (W₂ ∪ (W₃ ∪ W₄))))
    have u7 := Finset.card_union_le W₀ (W₁ ∪ (W₂ ∪ (W₃ ∪ W₄)))
    have u8 := Finset.card_union_le W₁ (W₂ ∪ (W₃ ∪ W₄))
    have u9 := Finset.card_union_le W₂ (W₃ ∪ W₄)
    have u10 := Finset.card_union_le W₃ W₄
    omega
  -- Helper for each `Wᵢ`
  have hW_drop : ∀ {a b : V}, a ∈ U → b ∈ U → a ∈ H₅ → b ∈ H₅ → a ≠ b → ¬ G.Adj a b →
      subIndepNum G (U.filter (fun z => z ∉ H₅ ∧ ¬ G.Adj z a ∧ ¬ G.Adj z b)) + 2 ≤
        subIndepNum G U := by
    intro a b haU hbU haH hbH hab hnot_ab
    refine subIndepNum_add_two_le_of_anticomplete_indep_pair G
      (Finset.filter_subset _ U) haU hbU hab hnot_ab ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hz
      have hxH : x ∈ H₅ := by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact haH
        · rw [Finset.mem_singleton.mp hx']; exact hbH
      exact (Finset.mem_filter.mp hz).2.1 hxH
    · intro x hx z hz hadj
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (Finset.mem_filter.mp hz).2.2.1 hadj.symm
      · rw [Finset.mem_singleton.mp hx'] at hadj
        exact (Finset.mem_filter.mp hz).2.2.2 hadj.symm
  have hv₀H : v₀ ∈ H₅ := by simp [H₅]
  have hv₁H : v₁ ∈ H₅ := by simp [H₅]
  have hv₂H : v₂ ∈ H₅ := by simp [H₅]
  have hv₃H : v₃ ∈ H₅ := by simp [H₅]
  have hv₄H : v₄ ∈ H₅ := by simp [H₅]
  by_cases hT0 : 2 * U.card ≤ 25 * T₀.card
  · exact ⟨T₀, Finset.filter_subset _ U, hT0,
      Or.inl (subCliqueNum_add_two_le_of_common_neighbors_edge G hv₀ hv₁ h01)⟩
  · by_cases hT1 : 2 * U.card ≤ 25 * T₁.card
    · exact ⟨T₁, Finset.filter_subset _ U, hT1,
        Or.inl (subCliqueNum_add_two_le_of_common_neighbors_edge G hv₁ hv₂ h12)⟩
    · by_cases hT2 : 2 * U.card ≤ 25 * T₂.card
      · exact ⟨T₂, Finset.filter_subset _ U, hT2,
          Or.inl (subCliqueNum_add_two_le_of_common_neighbors_edge G hv₂ hv₃ h23)⟩
      · by_cases hT3 : 2 * U.card ≤ 25 * T₃.card
        · exact ⟨T₃, Finset.filter_subset _ U, hT3,
            Or.inl (subCliqueNum_add_two_le_of_common_neighbors_edge G hv₃ hv₄ h34)⟩
        · by_cases hT4 : 2 * U.card ≤ 25 * T₄.card
          · exact ⟨T₄, Finset.filter_subset _ U, hT4,
              Or.inl (subCliqueNum_add_two_le_of_common_neighbors_edge G hv₄ hv₀ h40)⟩
          · by_cases hW0 : 2 * U.card ≤ 25 * W₀.card
            · exact ⟨W₀, Finset.filter_subset _ U, hW0,
                Or.inr (hW_drop hv₀ hv₂ hv₀H hv₂H hne02 h02)⟩
            · by_cases hW1 : 2 * U.card ≤ 25 * W₁.card
              · exact ⟨W₁, Finset.filter_subset _ U, hW1,
                  Or.inr (hW_drop hv₁ hv₃ hv₁H hv₃H hne13 h13)⟩
              · by_cases hW2 : 2 * U.card ≤ 25 * W₂.card
                · exact ⟨W₂, Finset.filter_subset _ U, hW2,
                    Or.inr (hW_drop hv₂ hv₄ hv₂H hv₄H hne24 h24)⟩
                · by_cases hW3 : 2 * U.card ≤ 25 * W₃.card
                  · exact ⟨W₃, Finset.filter_subset _ U, hW3,
                      Or.inr (hW_drop hv₃ hv₀ hv₃H hv₀H hne30 (fun h => h03 h.symm))⟩
                  · have hW4 : 2 * U.card ≤ 25 * W₄.card := by omega
                    exact ⟨W₄, Finset.filter_subset _ U, hW4,
                      Or.inr (hW_drop hv₄ hv₁ hv₄H hv₁H hne41 (fun h => h14 h.symm))⟩

/-- **Upgraded `5`-Hole-Separated Linear Decomposition for Single-Forbidden `C_6`-Free Graphs**:
For every single-forbidden induced-`C_6`-free graph `G` (`InducedFree (cycleGraph 6) G`) and every
finite vertex subset `U` with `32 ≤ U.card`, **at least one** of the following three linear-scale
structural alternatives holds:
1. **`(1 / 8)`-Linear Pure Pair**: `U` contains `A ⊆ U` and `B ⊆ U` with `U.card ≤ 8 * A.card`,
   `U.card ≤ 8 * B.card`, and `IsPurePair G A B`.
2. **`(2 / 25)`-Linear Strict Double-Drop (`ω - 2` or `α - 2`)**: `U` contains `Z ⊆ U` with
   `2 * U.card ≤ 25 * Z.card` and either `subCliqueNum G Z + 2 ≤ subCliqueNum G U` or
   `subIndepNum G Z + 2 ≤ subIndepNum G U`.
3. **`5`-Hole-Free `(1 / 4)`-Linear Interior-Pivot Subcore**: `U` is **genuinely `5`-hole-free**
   (`InducedFree (cycleGraph 5) (induceFinGraph G U)`) and contains an interior `P_4` vertex
   `v ∈ U` whose neighborhood `N = U.filter (G.Adj v)` satisfies **`U.card ≤ 4 * N.card`** and
   `subCliqueNum G N + 1 ≤ subCliqueNum G U`. -/
theorem upgraded_linear_decomposition_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} (hU32 : 32 ≤ U.card) :
    (∃ A ⊆ U, ∃ B ⊆ U,
      U.card ≤ 8 * A.card ∧ U.card ≤ 8 * B.card ∧ IsPurePair G A B) ∨
    (∃ Z ⊆ U, 2 * U.card ≤ 25 * Z.card ∧
      (subCliqueNum G Z + 2 ≤ subCliqueNum G U ∨
       subIndepNum G Z + 2 ≤ subIndepNum G U)) ∨
    (InducedFree (cycleGraph 5) (induceFinGraph G U) ∧
      ∃ v ∈ U, U.card ≤ 4 * (U.filter (fun z => G.Adj v z)).card ∧
        subCliqueNum G (U.filter (fun z => G.Adj v z)) + 1 ≤ subCliqueNum G U) := by
  by_cases hc5 : HasInducedC5 G U
  · right; left
    exact exists_double_drop_of_hasInducedC5 G (by omega : 24 ≤ U.card) hc5
  · have hfree5 : InducedFree (cycleGraph 5) (induceFinGraph G U) := by
      by_contra hnot5
      exact hc5 ((hasInducedC5_iff_not_inducedFree_cycleGraph_five G U).mpr hnot5)
    by_cases hp4 : HasInducedP4 G U
    · obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, v₄, hv₄, h12, h23, h34, h13, h14, h24⟩ := hp4
      have hne13 : v₁ ≠ v₃ := fun heq => h14 (heq ▸ h34)
      have hne24 : v₂ ≠ v₄ := fun heq => h14 (heq ▸ h12)
      let P : Finset V := {v₁, v₂, v₃, v₄}
      have hP_card : P.card ≤ 4 := by
        dsimp only [P]
        have c1 := Finset.card_insert_le v₁ ({v₂, v₃, v₄} : Finset V)
        have c2 := Finset.card_insert_le v₂ ({v₃, v₄} : Finset V)
        have c3 := Finset.card_insert_le v₃ ({v₄} : Finset V)
        rw [Finset.card_singleton] at c3
        omega
      let X₁ : Finset V := U.filter (fun x =>
        x ∉ P ∧ G.Adj x v₁ ∧ ¬ G.Adj x v₂ ∧ ¬ G.Adj x v₃ ∧ ¬ G.Adj x v₄)
      let X₄ : Finset V := U.filter (fun y =>
        y ∉ P ∧ G.Adj y v₄ ∧ ¬ G.Adj y v₁ ∧ ¬ G.Adj y v₂ ∧ ¬ G.Adj y v₃)
      let M₄ : Finset V := U.filter (fun z =>
        z ∉ P ∧ ¬ G.Adj z v₁ ∧ ¬ G.Adj z v₂ ∧ ¬ G.Adj z v₃ ∧ ¬ G.Adj z v₄)
      let N₂ : Finset V := U.filter (fun z => G.Adj v₂ z)
      let N₃ : Finset V := U.filter (fun z => G.Adj v₃ z)
      have hanti_X : IsAnticompletePair G X₁ X₄ :=
        isAnticompletePair_privateNeighbors_of_induced_P4_of_inducedFree_cycleGraph_six
          hfree h12 h23 h34 h13 h14 h24 U
      by_cases hX_bal : U.card ≤ 8 * X₁.card ∧ U.card ≤ 8 * X₄.card
      · left
        exact ⟨X₁, Finset.filter_subset _ U, X₄, Finset.filter_subset _ U,
          hX_bal.1, hX_bal.2, Or.inr hanti_X⟩
      · -- Since `U` is `5`-hole-free, no vertex in `U \ P` can be adjacent to `v₁` & `v₄` and
        -- non-adjacent to `v₂` & `v₃`!
        have hno_bridge : ∀ z ∈ U, z ∉ P → ¬ G.Adj z v₂ → ¬ G.Adj z v₃ →
            ¬ (G.Adj z v₁ ∧ G.Adj z v₄) := by
          rintro z hzU _ hzv2 hzv3 ⟨hzv1, hzv4⟩
          exact not_inducedFree_cycleGraph_five_of_endpointBridge
            hv₁ hv₂ hv₃ hv₄ hzU h12 h23 h34 h13 h14 h24 hzv1 hzv4 hzv2 hzv3 hfree5
        have hX_unbal : 8 * X₁.card < U.card ∨ 8 * X₄.card < U.card := by omega
        rcases hX_unbal with hX₁_small | hX₄_small
        · let Z₄ : Finset V := X₄ ∪ M₄
          have hZ₄_U : Z₄ ⊆ U :=
            Finset.union_subset (Finset.filter_subset _ U) (Finset.filter_subset _ U)
          have hcov : U ⊆ P ∪ (X₁ ∪ (Z₄ ∪ (N₂ ∪ N₃))) := by
            intro z hzU
            by_cases hzP : z ∈ P
            · exact Finset.mem_union_left _ hzP
            · by_cases hzv₂ : G.Adj z v₂
              · exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨hzU, hzv₂.symm⟩))))
              · by_cases hzv₃ : G.Adj z v₃
                · exact Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨hzU, hzv₃.symm⟩))))
                · by_cases hzv₁ : G.Adj z v₁
                  · have hzv₄ : ¬ G.Adj z v₄ := fun h4 =>
                      hno_bridge z hzU hzP hzv₂ hzv₃ ⟨hzv₁, h4⟩
                    exact Finset.mem_union_right _ (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨hzU, hzP, hzv₁, hzv₂, hzv₃, hzv₄⟩))
                  · by_cases hzv₄ : G.Adj z v₄
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _
                        (Finset.mem_union_left _ (Finset.mem_union_left _
                          (Finset.mem_filter.mpr ⟨hzU, hzP, hzv₄, hzv₁, hzv₂, hzv₃⟩))))
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _
                        (Finset.mem_union_left _ (Finset.mem_union_right _
                          (Finset.mem_filter.mpr ⟨hzU, hzP, hzv₁, hzv₂, hzv₃, hzv₄⟩))))
          have hcard_cov : U.card ≤ P.card + X₁.card + Z₄.card + N₂.card + N₃.card := by
            have c1 := (Finset.card_le_card hcov).trans (Finset.card_union_le P _)
            have c2 := Finset.card_union_le X₁ (Z₄ ∪ (N₂ ∪ N₃))
            have c3 := Finset.card_union_le Z₄ (N₂ ∪ N₃)
            have c4 := Finset.card_union_le N₂ N₃
            omega
          by_cases hZ₄_big : U.card ≤ 4 * Z₄.card
          · right; left
            refine ⟨Z₄, hZ₄_U, by omega, Or.inr
              (subIndepNum_add_two_le_of_anticomplete_indep_pair G hZ₄_U hv₁ hv₃ hne13 h13 ?_)⟩
            refine ⟨?_, ?_⟩
            · rw [Finset.disjoint_left]
              intro a ha hb
              have haP : a ∈ P := by
                rcases Finset.mem_insert.mp ha with rfl | ha'
                · exact Finset.mem_insert_self a _
                · rw [Finset.mem_singleton.mp ha']
                  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_self v₃ _))
              rcases Finset.mem_union.mp hb with hbX | hbM
              · exact (Finset.mem_filter.mp hbX).2.1 haP
              · exact (Finset.mem_filter.mp hbM).2.1 haP
            · intro a ha z hz hadj
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · rcases Finset.mem_union.mp hz with hzX | hzM
                · exact (Finset.mem_filter.mp hzX).2.2.2.1 hadj.symm
                · exact (Finset.mem_filter.mp hzM).2.2.1 hadj.symm
              · rw [Finset.mem_singleton.mp ha'] at hadj
                rcases Finset.mem_union.mp hz with hzX | hzM
                · exact (Finset.mem_filter.mp hzX).2.2.2.2.2 hadj.symm
                · exact (Finset.mem_filter.mp hzM).2.2.2.2.1 hadj.symm
          · by_cases hN₂_big : U.card ≤ 4 * N₂.card
            · right; right
              exact ⟨hfree5, v₂, hv₂, hN₂_big, subCliqueNum_neighbors_add_one_le G hv₂⟩
            · have hN₃_big : U.card ≤ 4 * N₃.card := by omega
              right; right
              exact ⟨hfree5, v₃, hv₃, hN₃_big, subCliqueNum_neighbors_add_one_le G hv₃⟩
        · let Z₁ : Finset V := X₁ ∪ M₄
          have hZ₁_U : Z₁ ⊆ U :=
            Finset.union_subset (Finset.filter_subset _ U) (Finset.filter_subset _ U)
          have hcov : U ⊆ P ∪ (X₄ ∪ (Z₁ ∪ (N₂ ∪ N₃))) := by
            intro z hzU
            by_cases hzP : z ∈ P
            · exact Finset.mem_union_left _ hzP
            · by_cases hzv₂ : G.Adj z v₂
              · exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨hzU, hzv₂.symm⟩))))
              · by_cases hzv₃ : G.Adj z v₃
                · exact Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨hzU, hzv₃.symm⟩))))
                · by_cases hzv₄ : G.Adj z v₄
                  · have hzv₁ : ¬ G.Adj z v₁ := fun h1 =>
                      hno_bridge z hzU hzP hzv₂ hzv₃ ⟨h1, hzv₄⟩
                    exact Finset.mem_union_right _ (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨hzU, hzP, hzv₄, hzv₁, hzv₂, hzv₃⟩))
                  · by_cases hzv₁ : G.Adj z v₁
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _
                        (Finset.mem_union_left _ (Finset.mem_union_left _
                          (Finset.mem_filter.mpr ⟨hzU, hzP, hzv₁, hzv₂, hzv₃, hzv₄⟩))))
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _
                        (Finset.mem_union_left _ (Finset.mem_union_right _
                          (Finset.mem_filter.mpr ⟨hzU, hzP, hzv₁, hzv₂, hzv₃, hzv₄⟩))))
          have hcard_cov : U.card ≤ P.card + X₄.card + Z₁.card + N₂.card + N₃.card := by
            have c1 := (Finset.card_le_card hcov).trans (Finset.card_union_le P _)
            have c2 := Finset.card_union_le X₄ (Z₁ ∪ (N₂ ∪ N₃))
            have c3 := Finset.card_union_le Z₁ (N₂ ∪ N₃)
            have c4 := Finset.card_union_le N₂ N₃
            omega
          by_cases hZ₁_big : U.card ≤ 4 * Z₁.card
          · right; left
            refine ⟨Z₁, hZ₁_U, by omega, Or.inr
              (subIndepNum_add_two_le_of_anticomplete_indep_pair G hZ₁_U hv₂ hv₄ hne24 h24 ?_)⟩
            refine ⟨?_, ?_⟩
            · rw [Finset.disjoint_left]
              intro a ha hb
              have haP : a ∈ P := by
                rcases Finset.mem_insert.mp ha with rfl | ha'
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_self a _)
                · rw [Finset.mem_singleton.mp ha']
                  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₄)))
              rcases Finset.mem_union.mp hb with hbX | hbM
              · exact (Finset.mem_filter.mp hbX).2.1 haP
              · exact (Finset.mem_filter.mp hbM).2.1 haP
            · intro a ha z hz hadj
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · rcases Finset.mem_union.mp hz with hzX | hzM
                · exact (Finset.mem_filter.mp hzX).2.2.2.1 hadj.symm
                · exact (Finset.mem_filter.mp hzM).2.2.2.1 hadj.symm
              · rw [Finset.mem_singleton.mp ha'] at hadj
                rcases Finset.mem_union.mp hz with hzX | hzM
                · exact (Finset.mem_filter.mp hzX).2.2.2.2.2 hadj.symm
                · exact (Finset.mem_filter.mp hzM).2.2.2.2.2 hadj.symm
          · by_cases hN₂_big : U.card ≤ 4 * N₂.card
            · right; right
              exact ⟨hfree5, v₂, hv₂, hN₂_big, subCliqueNum_neighbors_add_one_le G hv₂⟩
            · have hN₃_big : U.card ≤ 4 * N₃.card := by omega
              right; right
              exact ⟨hfree5, v₃, hv₃, hN₃_big, subCliqueNum_neighbors_add_one_le G hv₃⟩
    · left
      obtain ⟨A, hAU, B, hBU, hA4, hB4, hpure⟩ :=
        exists_quarter_purePair_of_not_hasInducedP4 G (by omega : 2 ≤ U.card) hp4
      exact ⟨A, hAU, B, hBU, by omega, by omega, hpure⟩

/-! ## Part 3: Two-Color Dyadic Pure-Blockade Flattening Engine -/

/-- **Two-Color Dyadic Pure-Blockade Flattening Engine**:
Let `2 ≤ c` and let `P : Finset V → Prop` be any fallback predicate. Across a depth-`(p + q)` binary
pure-pair splitting tree starting from a nonempty subset `U`, if every nonempty subcore `W ⊆ U` of
size `U.card ≤ c ^ (p + q) * W.card` either satisfies `P W` or splits into a `(1 / c)`-linear pure
pair `(A, B)`, then **at least one** of the following three outcomes holds:
1. **Fallback Subcore**: `U` contains a nonempty `W ⊆ U` with `U.card ≤ c ^ (p + q) * W.card` and
   `P W`,
2. **Exponential-Length Flattened Complete Blockade**: `U` contains a complete blockade
   `F : Fin (2 ^ p) → Finset V` of nonempty subsets each of size `U.card ≤ c ^ (p + q) * (F i).card`,
3. **Exponential-Length Flattened Anticomplete Blockade**: `U` contains an anticomplete blockade
   `F : Fin (2 ^ q) → Finset V` of nonempty subsets each of size
   `U.card ≤ c ^ (p + q) * (F i).card`. -/
theorem exists_dyadic_pureBlockade_or_fallback
    {V : Type*} {G : SimpleGraph V}
    {c : ℕ} (hc : 2 ≤ c) (P : Finset V → Prop) :
    ∀ (p q : ℕ) {U : Finset V} (_hU : U.Nonempty),
      (∀ W ⊆ U, W.Nonempty → U.card ≤ c ^ (p + q) * W.card →
        P W ∨
        ∃ A ⊆ W, ∃ B ⊆ W, A.Nonempty ∧ B.Nonempty ∧
          W.card ≤ c * A.card ∧ W.card ≤ c * B.card ∧ IsPurePair G A B) →
      (∃ W ⊆ U, W.Nonempty ∧ U.card ≤ c ^ (p + q) * W.card ∧ P W) ∨
      (∃ F : Fin (2 ^ p) → Finset V,
        (∀ i, F i ⊆ U ∧ (F i).Nonempty ∧ U.card ≤ c ^ (p + q) * (F i).card) ∧
        IsCompleteBlockade G F) ∨
      (∃ F : Fin (2 ^ q) → Finset V,
        (∀ i, F i ⊆ U ∧ (F i).Nonempty ∧ U.card ≤ c ^ (p + q) * (F i).card) ∧
        IsAnticompleteBlockade G F) := by
  intro p q
  induction hsum : p + q using Nat.strong_induction_on generalizing p q with
  | h s ih =>
    subst hsum
    intro U hU hsplit
    have hc_pos : 1 ≤ c := by omega
    rcases p with _ | p
    · -- Base `p = 0`: `2 ^ 0 = 1`, single block `U` is vacuously a complete blockade
      right; left
      have hpow : 1 ≤ c ^ (0 + q) := Nat.one_le_pow _ c hc_pos
      refine ⟨fun _ => U, fun _ => ⟨Finset.Subset.refl U, hU, ?_⟩, ?_⟩
      · nlinarith
      · intro i j hij
        exact (hij (Fin.ext (by omega))).elim
    · rcases q with _ | q
      · -- Base `q = 0`: `2 ^ 0 = 1`, single block `U` is vacuously an anticomplete blockade
        right; right
        have hpow : 1 ≤ c ^ (p + 1 + 0) := Nat.one_le_pow _ c hc_pos
        refine ⟨fun _ => U, fun _ => ⟨Finset.Subset.refl U, hU, ?_⟩, ?_⟩
        · nlinarith
        · intro i j hij
          exact (hij (Fin.ext (by omega))).elim
      · -- Inductive step `(p + 1, q + 1)`
        have hpow_top : 1 ≤ c ^ ((p + 1) + (q + 1)) := Nat.one_le_pow _ c hc_pos
        have hU_self : U.card ≤ c ^ ((p + 1) + (q + 1)) * U.card := by nlinarith
        rcases hsplit U (Finset.Subset.refl U) hU hU_self with
          hPU | ⟨A, hAU, B, hBU, hA_ne, hB_ne, hUA, hUB, hpure⟩
        · left
          exact ⟨U, Finset.Subset.refl U, hU, hU_self, hPU⟩
        · have hexp_eq1 : (p + 1) + (q + 1) = (p + (q + 1)) + 1 := by omega
          have hexp_eq2 : (p + 1) + (q + 1) = ((p + 1) + q) + 1 := by omega
          have hscaleA : ∀ {m : ℕ} {k : ℕ}, (p + 1) + (q + 1) = k + 1 →
              A.card ≤ c ^ k * m → U.card ≤ c ^ ((p + 1) + (q + 1)) * m := by
            intro m k hk hAm
            rw [hk, pow_succ', mul_assoc]
            exact hUA.trans (Nat.mul_le_mul_left c hAm)
          have hscaleB : ∀ {m : ℕ} {k : ℕ}, (p + 1) + (q + 1) = k + 1 →
              B.card ≤ c ^ k * m → U.card ≤ c ^ ((p + 1) + (q + 1)) * m := by
            intro m k hk hBm
            rw [hk, pow_succ', mul_assoc]
            exact hUB.trans (Nat.mul_le_mul_left c hBm)
          rcases hpure with hcompAB | hantiAB
          · -- Complete split `(A, B)`: recurse with `(p, q + 1)` on both `A` and `B`
            have hihA := ih (p + (q + 1)) (by omega) p (q + 1) rfl hA_ne
              (fun W hWA hW_ne hAW => hsplit W (hWA.trans hAU) hW_ne (hscaleA hexp_eq1 hAW))
            rcases hihA with
              ⟨W, hWA, hW_ne, hAW, hPW⟩ |
              ⟨FA, hFA_props, hFA_comp⟩ |
              ⟨FA, hFA_props, hFA_anti⟩
            · left
              exact ⟨W, hWA.trans hAU, hW_ne, hscaleA hexp_eq1 hAW, hPW⟩
            · -- `A` gave a complete blockade `FA : Fin (2 ^ p) → Finset V`; now check `B`
              have hihB := ih (p + (q + 1)) (by omega) p (q + 1) rfl hB_ne
                (fun W hWB hW_ne hBW => hsplit W (hWB.trans hBU) hW_ne (hscaleB hexp_eq1 hBW))
              rcases hihB with
                ⟨W, hWB, hW_ne, hBW, hPW⟩ |
                ⟨FB, hFB_props, hFB_comp⟩ |
                ⟨FB, hFB_props, hFB_anti⟩
              · left
                exact ⟨W, hWB.trans hBU, hW_ne, hscaleB hexp_eq1 hBW, hPW⟩
              · -- Both `A` and `B` gave complete blockades of length `2 ^ p` -> flatten to `2 ^ (p + 1)`!
                right; left
                let outer : Fin 2 → Finset V := fun r => if r.1 = 0 then A else B
                let inner : Fin 2 → Fin (2 ^ p) → Finset V :=
                  fun r j => if r.1 = 0 then FA j else FB j
                have houter_comp : IsCompleteBlockade G outer := by
                  intro r₁ r₂ hne
                  fin_cases r₁ <;> fin_cases r₂ <;> try contradiction
                  · simpa [outer] using hcompAB
                  · exact ⟨hcompAB.1.symm, fun b hb a ha => (hcompAB.2 a ha b hb).symm⟩
                have hinner_sub : ∀ (r : Fin 2) (j : Fin (2 ^ p)), inner r j ⊆ outer r := by
                  intro r j
                  fin_cases r
                  · exact (hFA_props j).1
                  · exact (hFB_props j).1
                have hinner_comp : ∀ r : Fin 2, IsCompleteBlockade G (inner r) := by
                  intro r
                  fin_cases r
                  · exact hFA_comp
                  · exact hFB_comp
                obtain ⟨F₀, hF₀_rep, _, hF₀_comp⟩ :=
                  exists_flattened_completeBlockade (Nat.pos_of_ne_zero (by positivity))
                    houter_comp hinner_sub hinner_comp
                let e : Fin (2 ^ (p + 1)) ≃ Fin (2 * 2 ^ p) :=
                  finCongr (by rw [pow_succ'])
                let F : Fin (2 ^ (p + 1)) → Finset V := fun idx => F₀ (e idx)
                refine ⟨F, fun idx => ?_, fun i₁ i₂ hne =>
                  hF₀_comp (e i₁) (e i₂) (fun h => hne (e.injective h))⟩
                obtain ⟨r, j, hrj⟩ := hF₀_rep (e idx)
                change F₀ (e idx) ⊆ U ∧ (F₀ (e idx)).Nonempty ∧
                  U.card ≤ c ^ ((p + 1) + (q + 1)) * (F₀ (e idx)).card
                rw [hrj]
                fin_cases r
                · dsimp only [inner]; simp only [↓reduceIte]
                  exact ⟨(hFA_props j).1.trans hAU, (hFA_props j).2.1,
                    hscaleA hexp_eq1 (hFA_props j).2.2⟩
                · dsimp only [inner]; simp only [Nat.one_ne_zero, ↓reduceIte]
                  exact ⟨(hFB_props j).1.trans hBU, (hFB_props j).2.1,
                    hscaleB hexp_eq1 (hFB_props j).2.2⟩
              · right; right
                exact ⟨FB, fun j => ⟨(hFB_props j).1.trans hBU, (hFB_props j).2.1,
                  hscaleB hexp_eq1 (hFB_props j).2.2⟩, hFB_anti⟩
            · right; right
              exact ⟨FA, fun j => ⟨(hFA_props j).1.trans hAU, (hFA_props j).2.1,
                hscaleA hexp_eq1 (hFA_props j).2.2⟩, hFA_anti⟩
          · -- Anticomplete split `(A, B)`: recurse with `(p + 1, q)` on both `A` and `B`
            have hihA := ih ((p + 1) + q) (by omega) (p + 1) q rfl hA_ne
              (fun W hWA hW_ne hAW => hsplit W (hWA.trans hAU) hW_ne (hscaleA hexp_eq2 hAW))
            rcases hihA with
              ⟨W, hWA, hW_ne, hAW, hPW⟩ |
              ⟨FA, hFA_props, hFA_comp⟩ |
              ⟨FA, hFA_props, hFA_anti⟩
            · left
              exact ⟨W, hWA.trans hAU, hW_ne, hscaleA hexp_eq2 hAW, hPW⟩
            · right; left
              exact ⟨FA, fun j => ⟨(hFA_props j).1.trans hAU, (hFA_props j).2.1,
                hscaleA hexp_eq2 (hFA_props j).2.2⟩, hFA_comp⟩
            · -- `A` gave an anticomplete blockade `FA : Fin (2 ^ q) → Finset V`; now check `B`
              have hihB := ih ((p + 1) + q) (by omega) (p + 1) q rfl hB_ne
                (fun W hWB hW_ne hBW => hsplit W (hWB.trans hBU) hW_ne (hscaleB hexp_eq2 hBW))
              rcases hihB with
                ⟨W, hWB, hW_ne, hBW, hPW⟩ |
                ⟨FB, hFB_props, hFB_comp⟩ |
                ⟨FB, hFB_props, hFB_anti⟩
              · left
                exact ⟨W, hWB.trans hBU, hW_ne, hscaleB hexp_eq2 hBW, hPW⟩
              · right; left
                exact ⟨FB, fun j => ⟨(hFB_props j).1.trans hBU, (hFB_props j).2.1,
                  hscaleB hexp_eq2 (hFB_props j).2.2⟩, hFB_comp⟩
              · -- Both `A` and `B` gave anticomplete blockades of length `2 ^ q` -> flatten to `2 ^ (q + 1)`!
                right; right
                let outer : Fin 2 → Finset V := fun r => if r.1 = 0 then A else B
                let inner : Fin 2 → Fin (2 ^ q) → Finset V :=
                  fun r j => if r.1 = 0 then FA j else FB j
                have houter_anti : IsAnticompleteBlockade G outer := by
                  intro r₁ r₂ hne
                  fin_cases r₁ <;> fin_cases r₂ <;> try contradiction
                  · simpa [outer] using hantiAB
                  · exact ⟨hantiAB.1.symm, fun b hb a ha hadj => hantiAB.2 a ha b hb hadj.symm⟩
                have hinner_sub : ∀ (r : Fin 2) (j : Fin (2 ^ q)), inner r j ⊆ outer r := by
                  intro r j
                  fin_cases r
                  · exact (hFA_props j).1
                  · exact (hFB_props j).1
                have hinner_anti : ∀ r : Fin 2, IsAnticompleteBlockade G (inner r) := by
                  intro r
                  fin_cases r
                  · exact hFA_anti
                  · exact hFB_anti
                obtain ⟨F₀, hF₀_rep, _, hF₀_anti⟩ :=
                  exists_flattened_anticompleteBlockade (Nat.pos_of_ne_zero (by positivity))
                    houter_anti hinner_sub hinner_anti
                let e : Fin (2 ^ (q + 1)) ≃ Fin (2 * 2 ^ q) :=
                  finCongr (by rw [pow_succ'])
                let F : Fin (2 ^ (q + 1)) → Finset V := fun idx => F₀ (e idx)
                refine ⟨F, fun idx => ?_, fun i₁ i₂ hne =>
                  hF₀_anti (e i₁) (e i₂) (fun h => hne (e.injective h))⟩
                obtain ⟨r, j, hrj⟩ := hF₀_rep (e idx)
                change F₀ (e idx) ⊆ U ∧ (F₀ (e idx)).Nonempty ∧
                  U.card ≤ c ^ ((p + 1) + (q + 1)) * (F₀ (e idx)).card
                rw [hrj]
                fin_cases r
                · dsimp only [inner]; simp only [↓reduceIte]
                  exact ⟨(hFA_props j).1.trans hAU, (hFA_props j).2.1,
                    hscaleA hexp_eq2 (hFA_props j).2.2⟩
                · dsimp only [inner]; simp only [Nat.one_ne_zero, ↓reduceIte]
                  exact ⟨(hFB_props j).1.trans hBU, (hFB_props j).2.1,
                    hscaleB hexp_eq2 (hFB_props j).2.2⟩

/-! ## Part 4: Polynomial-in-`α` Complete-Blockade Closure on High-Density Cores & Master Dichotomy -/

/-- For every `a ≥ 1`, there exists `q : ℕ` with `a < 2 ^ q` and `2 ^ q ≤ 2 * a`. -/
theorem exists_pow_two_gt_and_le_two_mul :
    ∀ {a : ℕ}, 1 ≤ a → ∃ q : ℕ, a < 2 ^ q ∧ 2 ^ q ≤ 2 * a := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    rcases eq_or_lt_of_le ha with rfl | ha_gt1
    · exact ⟨1, by norm_num, by norm_num⟩
    · have ha2_pos : 1 ≤ a / 2 := by omega
      have ha2_lt : a / 2 < a := Nat.div_lt_self (by omega) (by norm_num)
      obtain ⟨q', hgt', hle'⟩ := ih (a / 2) ha2_lt ha2_pos
      refine ⟨q' + 1, ?_, ?_⟩
      · rw [pow_succ']
        omega
      · rw [pow_succ']
        omega

/-- **Turán Degree-Pivot Retention Lemma on Bounded- or Sublinear-Independence Cores**:
On any nonempty vertex subset `R` with `subIndepNum G R ≤ a` (`1 ≤ a`), there exists a pivot vertex
`v ∈ R` whose neighborhood inside `R` satisfies `R.card ≤ a * ((R.filter (G.Adj v)).card + 1)`. -/
theorem exists_turan_pivot_of_subIndepNum_le
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Finset V} (hR_ne : R.Nonempty) {a : ℕ} (ha : 1 ≤ a) (hα : subIndepNum G R ≤ a) :
    ∃ v ∈ R, R.card ≤ a * ((R.filter (fun z => G.Adj v z)).card + 1) := by
  obtain ⟨v, hvR, hv_max⟩ := Finset.exists_mem_eq_sup R hR_ne
    (fun u => (R.filter (fun z => G.Adj u z)).card)
  let D : ℕ := (R.filter (fun z => G.Adj v z)).card + 1
  have hdeg_lt : ∀ u ∈ R, (R.filter (fun z => G.Adj u z)).card < D := by
    intro u huR
    have hle : (R.filter (fun z => G.Adj u z)).card ≤
        R.sup (fun w => (R.filter (fun z => G.Adj w z)).card) :=
      Finset.le_sup (f := fun w => (R.filter (fun z => G.Adj w z)).card) huR
    rw [hv_max] at hle
    dsimp only [D]
    omega
  obtain ⟨I, hIR, hI_ind, hR_le⟩ :=
    exists_indepSet_subset_of_deg_lt G R (by dsimp only [D]; omega) hdeg_lt
  have hI_le_a : I.card ≤ a := (card_le_subIndepNum_of_subset hIR hI_ind).trans hα
  have hmul : I.card * D ≤ a * D := Nat.mul_le_mul_right D hI_le_a
  have hpos := ha
  exact ⟨v, hvR, hR_le.trans hmul⟩

/-- **Cubic-`α` Complete-Blockade vs. Pure-Pair-Free Subcore Closure Theorem on High-Density Cores
in Single-Forbidden `C_6`-Free Graphs**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, let `R` be any nonempty vertex subset with
`subIndepNum G R ≤ a` (`1 ≤ a`), and let `p : ℕ` be any target dyadic complete-blockade exponent.
Then **either**:
1. **Polynomial-Length Flattened Complete Blockade**: `R` contains a complete blockade
   `F : Fin (2 ^ p) → Finset V` (`IsCompleteBlockade G F`, forcing `2 ^ p ≤ subCliqueNum G R`) of
   nonempty blocks `F i ⊆ R` each satisfying
   `R.card ≤ 8 * a ^ 3 * 8 ^ p * (F i).card`, **or**
2. **Bounded Core Bound**: `R.card ≤ 248 * a ^ 3 * 8 ^ p`, **or**
3. **Polynomial-Sized `(1 / 8)`-Pure-Pair-Free Subcore**: `R` contains a subcore `W ⊆ R` with
   `32 ≤ W.card`, `subIndepNum G W ≤ a`, and `R.card ≤ 8 * a ^ 3 * 8 ^ p * W.card` that admits
   **no `(1 / 8)`-linear pure pair** and therefore satisfies **either**:
   * a `(2 / 25)`-linear **strict double-drop** `Z ⊆ W` (`2 * W.card ≤ 25 * Z.card`,
     `subCliqueNum G Z + 2 ≤ subCliqueNum G W` or `subIndepNum G Z + 2 ≤ subIndepNum G W`), **or**
   * **`5`-hole-freeness (`InducedFree (cycleGraph 5) (induceFinGraph G W)`)** with a `(1 / 4)`-linear
     interior-pivot neighborhood `N = W.filter (G.Adj v)` (`W.card ≤ 4 * N.card`,
     `subCliqueNum G N + 1 ≤ subCliqueNum G W`). -/
theorem completeBlockade_or_purePairFree_subcore_of_subIndepNum_le_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {R : Finset V} (hR_ne : R.Nonempty)
    {a : ℕ} (ha : 1 ≤ a) (hα : subIndepNum G R ≤ a) (p : ℕ) :
    (∃ F : Fin (2 ^ p) → Finset V,
      (∀ i, F i ⊆ R ∧ (F i).Nonempty ∧ R.card ≤ 8 * a ^ 3 * 8 ^ p * (F i).card) ∧
      IsCompleteBlockade G F ∧
      2 ^ p ≤ subCliqueNum G R) ∨
    R.card ≤ 248 * a ^ 3 * 8 ^ p ∨
    (∃ W ⊆ R,
      32 ≤ W.card ∧
      subIndepNum G W ≤ a ∧
      R.card ≤ 8 * a ^ 3 * 8 ^ p * W.card ∧
      (¬ ∃ A ⊆ W, ∃ B ⊆ W, W.card ≤ 8 * A.card ∧ W.card ≤ 8 * B.card ∧ IsPurePair G A B) ∧
      ((∃ Z ⊆ W, 2 * W.card ≤ 25 * Z.card ∧
          (subCliqueNum G Z + 2 ≤ subCliqueNum G W ∨
           subIndepNum G Z + 2 ≤ subIndepNum G W)) ∨
       (InducedFree (cycleGraph 5) (induceFinGraph G W) ∧
        ∃ v ∈ W, W.card ≤ 4 * (W.filter (fun z => G.Adj v z)).card ∧
          subCliqueNum G (W.filter (fun z => G.Adj v z)) + 1 ≤ subCliqueNum G W))) := by
  obtain ⟨q, hq_gt, hq_le⟩ := exists_pow_two_gt_and_le_two_mul ha
  have h8_pq_le : 8 ^ (p + q) ≤ 8 * a ^ 3 * 8 ^ p := by
    have h8q : 8 ^ q = (2 ^ q) ^ 3 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm, pow_mul]
    have hq3 : (2 ^ q) ^ 3 ≤ 8 * a ^ 3 := by
      calc
        (2 ^ q) ^ 3 ≤ (2 * a) ^ 3 := Nat.pow_le_pow_left hq_le 3
        _ = 8 * a ^ 3 := by ring
    calc
      8 ^ (p + q) = 8 ^ q * 8 ^ p := by rw [pow_add, mul_comm]
      _ = (2 ^ q) ^ 3 * 8 ^ p := by rw [h8q]
      _ ≤ (8 * a ^ 3) * 8 ^ p := Nat.mul_le_mul_right (8 ^ p) hq3
  let P : Finset V → Prop := fun W =>
    ¬ ∃ A ⊆ W, ∃ B ⊆ W, A.Nonempty ∧ B.Nonempty ∧
      W.card ≤ 8 * A.card ∧ W.card ≤ 8 * B.card ∧ IsPurePair G A B
  have htaut : ∀ W ⊆ R, W.Nonempty → R.card ≤ 8 ^ (p + q) * W.card →
      P W ∨ ∃ A ⊆ W, ∃ B ⊆ W, A.Nonempty ∧ B.Nonempty ∧
        W.card ≤ 8 * A.card ∧ W.card ≤ 8 * B.card ∧ IsPurePair G A B := by
    intro W _ _ _
    by_cases h : ∃ A ⊆ W, ∃ B ⊆ W, A.Nonempty ∧ B.Nonempty ∧
        W.card ≤ 8 * A.card ∧ W.card ≤ 8 * B.card ∧ IsPurePair G A B
    · exact Or.inr h
    · exact Or.inl h
  rcases exists_dyadic_pureBlockade_or_fallback (G := G) (by norm_num : 2 ≤ 8) P p q hR_ne htaut with
    ⟨W, hWR, hW_ne, hRW, hPW⟩ |
    ⟨F, hF_props, hF_comp⟩ |
    ⟨F, hF_props, hF_anti⟩
  · -- Fallback subcore `W ⊆ R`
    have hRW' : R.card ≤ 8 * a ^ 3 * 8 ^ p * W.card :=
      hRW.trans (Nat.mul_le_mul_right W.card h8_pq_le)
    by_cases hW32 : 32 ≤ W.card
    · right; right
      have hno_pure8 :
          ¬ ∃ A ⊆ W, ∃ B ⊆ W, W.card ≤ 8 * A.card ∧ W.card ≤ 8 * B.card ∧ IsPurePair G A B := by
        rintro ⟨A, hAW, B, hBW, hA8, hB8, hpure⟩
        have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
        have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
        exact hPW ⟨A, hAW, B, hBW, hA_ne, hB_ne, hA8, hB8, hpure⟩
      rcases upgraded_linear_decomposition_of_inducedFree_cycleGraph_six hfree hW32 with
        hpure8 | hdouble | h5free
      · exact (hno_pure8 hpure8).elim
      · exact ⟨W, hWR, hW32, (subIndepNum_mono hWR).trans hα, hRW', hno_pure8, Or.inl hdouble⟩
      · exact ⟨W, hWR, hW32, (subIndepNum_mono hWR).trans hα, hRW', hno_pure8, Or.inr h5free⟩
    · -- `W.card ≤ 31`, so `R.card ≤ 248 * a ^ 3 * 8 ^ p`
      right; left
      have hW31 : W.card ≤ 31 := by omega
      calc
        R.card ≤ (8 * a ^ 3 * 8 ^ p) * W.card := hRW'
        _ ≤ (8 * a ^ 3 * 8 ^ p) * 31 := Nat.mul_le_mul_left _ hW31
        _ = 248 * a ^ 3 * 8 ^ p := by ring
  · -- Complete blockade `F : Fin (2 ^ p) → Finset V` inside `R`
    left
    have hcl : 2 ^ p ≤ subCliqueNum G R := by
      have h1 := sum_subCliqueNum_le_of_isCompleteBlockade (fun i => (hF_props i).1) hF_comp
      have h2 : ∑ _i : Fin (2 ^ p), (1 : ℕ) ≤ ∑ i : Fin (2 ^ p), subCliqueNum G (F i) :=
        Finset.sum_le_sum fun i _ => one_le_subCliqueNum (hF_props i).2.1
      simpa using h2.trans h1
    refine ⟨F, fun i => ⟨(hF_props i).1, (hF_props i).2.1,
      (hF_props i).2.2.trans (Nat.mul_le_mul_right _ h8_pq_le)⟩, hF_comp, hcl⟩
  · -- Anticomplete blockade `F : Fin (2 ^ q) → Finset V` inside `R` contradicts `a < 2 ^ q`!
    exfalso
    have h1 := sum_subIndepNum_le_of_isAnticompleteBlockade (fun i => (hF_props i).1) hF_anti
    have h2 : ∑ _i : Fin (2 ^ q), (1 : ℕ) ≤ ∑ i : Fin (2 ^ q), subIndepNum G (F i) :=
      Finset.sum_le_sum fun i _ => one_le_subIndepNum (hF_props i).2.1
    have h2q_le : 2 ^ q ≤ subIndepNum G R := by simpa using h2.trans h1
    omega

/-- **Master End-to-End Polynomial Blockade & High-Density Core Closure Dichotomy for
Single-Forbidden `C_6`**:
For every `n`-vertex graph `G` (`1 ≤ n`) forbidding **only** `C_6` (`InducedFree (cycleGraph 6) G`),
every independence threshold `a ≥ 1`, every core dyadic blockade exponent `p_core : ℕ`, and every
independent-set Ramsey parameters `(p_ind, q_ind : ℕ)`, **at least one** of the following five
global outcomes holds in `G`:
1. **High-Density Dyadic Complete Blockade (`2 ^ p_core` blocks)**: `G` contains a complete blockade
   `F : Fin (2 ^ p_core) → Finset (Fin n)` (`2 ^ p_core ≤ G.cliqueNum`) of nonempty subsets each of
   size `n ≤ 16 * a ^ 3 * 8 ^ p_core * (F i).card`.
2. **Bounded Graph Size**: `n ≤ 496 * a ^ 3 * 8 ^ p_core` or
   `n < 2 * ramseyBlockCount p_ind q_ind * (a + 1)`.
3. **High-Density Pure-Pair-Free Subcore (`5`-Hole Double-Drop or `5`-Hole-Free `P_4` Pivot)**: `G`
   contains `W` (`32 ≤ W.card`, `subIndepNum G W ≤ a`, `n ≤ 16 * a ^ 3 * 8 ^ p_core * W.card`) with
   no `(1 / 8)`-linear pure pair, forced into either a `(2 / 25)`-linear strict double-drop (`ω - 2`
   or `α - 2`) or a `5`-hole-free `(1 / 4)`-linear interior-pivot neighborhood.
4. **Independent-Set Complete `(p_ind + 1)`-Partite Cograph Blockade**: `G` contains
   `D : Fin (p_ind + 1) → Finset (Fin n)` (`IsCompleteBlockade G D`, `p_ind + 1 ≤ G.cliqueNum`,
   `¬ HasInducedP4 G (Finset.univ.biUnion D)`) of nonempty independent sets each of size
   `≥ ramseyConst p_ind q_ind * (a + 1) ^ (ramseyExpon p_ind q_ind)` (and `0`-sparse Rödl for all
   `ε > 0`).
5. **Coalesced Polynomial Independent Set**: `G` contains an independent set `I_coal` of size
   `≥ (q_ind + 1) * ramseyConst p_ind q_ind * (a + 1) ^ (ramseyExpon p_ind q_ind)` (and `0`-sparse
   Rödl for all `ε > 0`). -/
theorem master_polynomial_blockade_dichotomy_of_inducedFree_cycleGraph_six
    {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {a : ℕ} (ha : 1 ≤ a) (p_core p_ind q_ind : ℕ) :
    (∃ F : Fin (2 ^ p_core) → Finset (Fin n),
      (∀ i, (F i).Nonempty ∧ n ≤ 16 * a ^ 3 * 8 ^ p_core * (F i).card) ∧
      IsCompleteBlockade G F ∧
      2 ^ p_core ≤ G.cliqueNum) ∨
    (n ≤ 496 * a ^ 3 * 8 ^ p_core ∨ n < 2 * ramseyBlockCount p_ind q_ind * (a + 1)) ∨
    (∃ W : Finset (Fin n),
      32 ≤ W.card ∧
      subIndepNum G W ≤ a ∧
      n ≤ 16 * a ^ 3 * 8 ^ p_core * W.card ∧
      (¬ ∃ A ⊆ W, ∃ B ⊆ W, W.card ≤ 8 * A.card ∧ W.card ≤ 8 * B.card ∧ IsPurePair G A B) ∧
      ((∃ Z ⊆ W, 2 * W.card ≤ 25 * Z.card ∧
          (subCliqueNum G Z + 2 ≤ subCliqueNum G W ∨
           subIndepNum G Z + 2 ≤ subIndepNum G W)) ∨
       (InducedFree (cycleGraph 5) (induceFinGraph G W) ∧
        ∃ v ∈ W, W.card ≤ 4 * (W.filter (fun z => G.Adj v z)).card ∧
          subCliqueNum G (W.filter (fun z => G.Adj v z)) + 1 ≤ subCliqueNum G W))) ∨
    (∃ D : Fin (p_ind + 1) → Finset (Fin n),
      (∀ r, (D r).Nonempty ∧ G.IsIndepSet ((D r) : Set (Fin n)) ∧
        ramseyConst p_ind q_ind * (((a + 1 : ℕ) : ℝ) ^ ramseyExpon p_ind q_ind) ≤
          ((D r).card : ℝ)) ∧
      IsCompleteBlockade G D ∧
      ¬ HasInducedP4 G (Finset.univ.biUnion D) ∧
      p_ind + 1 ≤ G.cliqueNum) ∨
    (∃ I_coal : Finset (Fin n),
      G.IsIndepSet (I_coal : Set (Fin n)) ∧
      ((q_ind + 1 : ℕ) : ℝ) *
        (ramseyConst p_ind q_ind * (((a + 1 : ℕ) : ℝ) ^ ramseyExpon p_ind q_ind)) ≤
          (I_coal.card : ℝ)) := by
  obtain ⟨r, R, I, _, hR_α, hI_props, hI_disj, hcard_eq⟩ :=
    exists_indep_packing_and_bounded_residual G (s := a + 1) (by omega)
      (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at hcard_eq
  rw [Nat.add_sub_cancel] at hR_α
  by_cases hR_half : n ≤ 2 * R.card
  · have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
    rcases completeBlockade_or_purePairFree_subcore_of_subIndepNum_le_of_inducedFree_cycleGraph_six
      hfree hR_ne ha hR_α p_core with
      ⟨F, hF_props, hF_comp, hcl_R⟩ | hR_small | ⟨W, _, hW32, hW_α, hRW, hno_pure, hW_str⟩
    · left
      refine ⟨F, fun i => ⟨(hF_props i).2.1, ?_⟩, hF_comp,
        hcl_R.trans (subCliqueNum_le_cliqueNum G R)⟩
      have hFi := (hF_props i).2.2
      nlinarith
    · right; left; left
      nlinarith
    · right; right; left
      refine ⟨W, hW32, hW_α, ?_, hno_pure, hW_str⟩
      nlinarith
  · -- `2 * R.card < n`, so `n < 2 * (r * (a + 1))`
    by_cases hr_lt : r < ramseyBlockCount p_ind q_ind
    · right; left; right
      have hN1 := one_le_ramseyBlockCount p_ind q_ind
      have hle : r * (a + 1) ≤ (ramseyBlockCount p_ind q_ind - 1) * (a + 1) :=
        Nat.mul_le_mul_right (a + 1) (by omega)
      nlinarith
    · right; right; right
      have hr_ge : ramseyBlockCount p_ind q_ind ≤ r := not_lt.mp hr_lt
      let I₀ : Fin (ramseyBlockCount p_ind q_ind) → Finset (Fin n) :=
        fun i => I ⟨i.1, lt_of_lt_of_le i.2 hr_ge⟩
      have ha1_ge1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ a + 1 by omega)
      have hI₀_disj :
          ∀ i j : Fin (ramseyBlockCount p_ind q_ind), i ≠ j → Disjoint (I₀ i) (I₀ j) := by
        intro i j hij
        refine hI_disj _ _ ?_
        intro heq
        apply hij
        have hv := congr_arg Fin.val heq
        dsimp only at hv
        exact Fin.ext hv
      rcases exists_ramsey_pureBlockade_of_indep_family_of_inducedFree_cycleGraph_six
        hfree p_ind q_ind ha1_ge1 I₀ hI₀_disj
        (fun i => (hI_props _).2.2.1)
        (fun i => by dsimp only [I₀]; rw [(hI_props _).2.2.2]) with
        ⟨D, hD_props, hD_comp⟩ | ⟨D, hD_props, hD_anti⟩
      · left
        have hcl_ge : p_ind + 1 ≤ G.cliqueNum := by
          have h1 := sum_subCliqueNum_le_of_isCompleteBlockade
            (U := (Finset.univ : Finset (Fin n))) (fun idx => Finset.subset_univ (D idx)) hD_comp
          have h2 :
              ∑ _idx : Fin (p_ind + 1), (1 : ℕ) ≤
                ∑ idx : Fin (p_ind + 1), subCliqueNum G (D idx) :=
            Finset.sum_le_sum fun idx _ => one_le_subCliqueNum (hD_props idx).2.1
          have h3 : p_ind + 1 ≤ subCliqueNum G (Finset.univ : Finset (Fin n)) := by
            simpa using h2.trans h1
          exact h3.trans (subCliqueNum_le_cliqueNum G Finset.univ)
        exact ⟨D, fun idx => ⟨(hD_props idx).2.1, (hD_props idx).2.2.1, (hD_props idx).2.2.2⟩,
          hD_comp,
          not_hasInducedP4_biUnion_of_isCompleteBlockade_of_isIndepSet
            (fun idx => (hD_props idx).2.2.1) hD_comp,
          hcl_ge⟩
      · right
        obtain ⟨hind_bi, hcard_bi⟩ :=
          isIndepSet_biUnion_of_isAnticompleteBlockade (fun idx => (hD_props idx).2.2.1) hD_anti
        refine ⟨Finset.univ.biUnion D, hind_bi, ?_⟩
        rw [hcard_bi, Nat.cast_sum]
        calc
          ((q_ind + 1 : ℕ) : ℝ) *
              (ramseyConst p_ind q_ind * (((a + 1 : ℕ) : ℝ) ^ ramseyExpon p_ind q_ind))
              = ∑ _idx : Fin (q_ind + 1),
                  (ramseyConst p_ind q_ind * (((a + 1 : ℕ) : ℝ) ^ ramseyExpon p_ind q_ind)) := by
                simp
          _ ≤ ∑ idx : Fin (q_ind + 1), ((D idx).card : ℝ) :=
                Finset.sum_le_sum fun idx _ => (hD_props idx).2.2.2

/-- **Subpolynomial-Independence & Pure-Pair-Free Reduction Theorem for `HasErdosHajnalProperty (cycleGraph 6)`**:
Let `δ > 0` be **arbitrarily small** (e.g. `δ = 10⁻¹⁰⁰`). If there exist `c₀ > 0` and `M₀ : ℕ`
such that every `m`-vertex induced-`C_6`-free graph `H` (`M₀ ≤ m`) satisfying **both**:
1. **Sub-`m ^ δ` Independence Number**: `(H.indepNum : ℝ) ≤ (m : ℝ) ^ δ`, and
2. **No `(1 / 8)`-Linear Pure Pair**: `H` admits no `A, B : Finset (Fin m)` with
   `m ≤ 8 * A.card`, `m ≤ 8 * B.card`, and `IsPurePair H A B`,
satisfies `(m : ℝ) ^ c₀ ≤ (homogNum H : ℝ)`, then **`HasErdosHajnalProperty (cycleGraph 6)` holds
unconditionally for all finite graphs**. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_purePairFree_subpolynomialIndep
    {δ c₀ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) {M₀ : ℕ}
    (hcore : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      M₀ ≤ m →
      InducedFree (cycleGraph 6) H →
      (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ →
      (¬ ∃ A B : Finset (Fin m),
        m ≤ 8 * A.card ∧ m ≤ 8 * B.card ∧ IsPurePair H A B) →
      (m : ℝ) ^ c₀ ≤ (homogNum H : ℝ)) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  let β : ℝ := min (1 / 16) (δ / 4)
  have hβ_pos : 0 < β := lt_min (by norm_num) (by linarith)
  have hβ_le16 : β ≤ 1 / 16 := min_le_left _ _
  have hβ_le_δ4 : β ≤ δ / 4 := min_le_right _ _
  -- Threshold `N_th ≥ 2` above which `64 * n^(3/8)` is `< n^(1/2)`, `1984 * n^(3/8) < n`, and `M₀ ≤ n^(1/2)`
  let K : ℝ := max 2000 ((M₀ : ℝ) + 2)
  have hK_gt1 : 1 < K := by dsimp only [K]; linarith [le_max_left (2000 : ℝ) ((M₀ : ℝ) + 2)]
  let N_th : ℝ := K ^ (8 : ℕ)
  have hNth_gt1 : 1 < N_th := one_lt_pow₀ hK_gt1 (by norm_num)
  have hlogNth_pos : 0 < Real.log N_th := Real.log_pos hNth_gt1
  let c : ℝ := min (min β (c₀ / 2)) (Real.log 2 / Real.log N_th)
  have hc_pos : 0 < c :=
    lt_min (lt_min hβ_pos (by positivity)) (div_pos (Real.log_pos (by norm_num)) hlogNth_pos)
  refine ⟨c, hc_pos, fun n G hfree => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [Real.zero_rpow hc_pos.ne']
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with hn1 | hn_ge2
    · subst hn1
      simpa using (by exact_mod_cast one_le_homogNum le_rfl G : (1 : ℝ) ≤ (homogNum G : ℝ))
    · by_cases hlarge : N_th ≤ (n : ℝ)
      · have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hn_r_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        -- `K ≤ n ^ (1 / 8)` since `K ^ 8 ≤ n`
        have hK_le_n18 : K ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
          have hr := Real.rpow_le_rpow (by positivity) hlarge (by norm_num : (0 : ℝ) ≤ 1 / 8)
          have hK8 : (N_th) ^ (1 / 8 : ℝ) = K := by
            dsimp only [N_th]
            rw [← Real.rpow_natCast K 8, ← Real.rpow_mul (by linarith)]
            norm_num
          rwa [hK8] at hr
        have h2000_le_n18 : (2000 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
          (le_max_left 2000 ((M₀ : ℝ) + 2)).trans hK_le_n18
        have hM₀_le_n18 : (M₀ : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
          have h1 : (M₀ : ℝ) ≤ (M₀ : ℝ) + 2 := by linarith
          exact (h1.trans (le_max_right 2000 _)).trans hK_le_n18
        let a : ℕ := Nat.floor ((n : ℝ) ^ β)
        have ha_ge1 : 1 ≤ a :=
          Nat.le_floor (by simpa using Real.one_le_rpow hn_r_ge1 hβ_pos.le)
        have ha_le_r : (a : ℝ) ≤ (n : ℝ) ^ β :=
          Nat.floor_le (Real.rpow_nonneg hn_r_pos.le β)
        have hnβ_lt_a1 : (n : ℝ) ^ β < ((a + 1 : ℕ) : ℝ) := by
          simpa [a] using Nat.lt_floor_add_one ((n : ℝ) ^ β)
        by_cases hind_big : a + 1 ≤ G.indepNum
        · -- `G` already has an independent set of size `≥ a + 1 > n ^ β`
          have hc_le_β : c ≤ β := (min_le_left _ _).trans (min_le_left _ _)
          calc
            (n : ℝ) ^ c ≤ (n : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hn_r_ge1 hc_le_β
            _ ≤ ((a + 1 : ℕ) : ℝ) := hnβ_lt_a1.le
            _ ≤ (G.indepNum : ℝ) := by exact_mod_cast hind_big
            _ ≤ (homogNum G : ℝ) := by exact_mod_cast le_max_right G.cliqueNum G.indepNum
        · -- `G.indepNum ≤ a`: run dyadic complete-blockade closure on `Finset.univ`!
          have hα_le : subIndepNum G (Finset.univ : Finset (Fin n)) ≤ a :=
            (subIndepNum_le_indepNum G Finset.univ).trans (by omega)
          obtain ⟨p_core, hp_gt, hp_le⟩ := exists_pow_two_gt_and_le_two_mul ha_ge1
          have h8p_le : 8 ^ p_core ≤ 8 * a ^ 3 := by
            have h1 : 8 ^ p_core = (2 ^ p_core) ^ 3 := by
              rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm, pow_mul]
            rw [h1]
            calc
              (2 ^ p_core) ^ 3 ≤ (2 * a) ^ 3 := Nat.pow_le_pow_left hp_le 3
              _ = 8 * a ^ 3 := by ring
          have ha6_le : (a : ℝ) ^ (6 : ℕ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by
            have ha_n16 : (a : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
              ha_le_r.trans (Real.rpow_le_rpow_of_exponent_le hn_r_ge1 hβ_le16)
            calc
              (a : ℝ) ^ (6 : ℕ) ≤ ((n : ℝ) ^ (1 / 16 : ℝ)) ^ (6 : ℕ) :=
                pow_le_pow_left₀ (Nat.cast_nonneg a) ha_n16 6
              _ = (n : ℝ) ^ (3 / 8 : ℝ) := by
                rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 16 : ℝ)) 6,
                  ← Real.rpow_mul hn_r_pos.le]
                norm_num
          have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
            ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
          rcases completeBlockade_or_purePairFree_subcore_of_subIndepNum_le_of_inducedFree_cycleGraph_six
            hfree huniv_ne ha_ge1 hα_le p_core with
            ⟨F, _, _, hcl_u⟩ | hsmall_u | ⟨W, _, _, hW_α, hUW, hW_nopure, _⟩
          · -- Branch 1: `a + 1 ≤ 2 ^ p_core ≤ G.cliqueNum`
            have hcl_big : a + 1 ≤ G.cliqueNum :=
              (Nat.succ_le_of_lt hp_gt).trans (hcl_u.trans (subCliqueNum_le_cliqueNum G Finset.univ))
            have hc_le_β : c ≤ β := (min_le_left _ _).trans (min_le_left _ _)
            calc
              (n : ℝ) ^ c ≤ (n : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hn_r_ge1 hc_le_β
              _ ≤ ((a + 1 : ℕ) : ℝ) := hnβ_lt_a1.le
              _ ≤ (G.cliqueNum : ℝ) := by exact_mod_cast hcl_big
              _ ≤ (homogNum G : ℝ) := by exact_mod_cast le_max_left G.cliqueNum G.indepNum
          · -- Branch 2: `n ≤ 248 * a^3 * 8^p_core ≤ 1984 * a^6 ≤ 1984 * n^(3/8) < n`, impossible!
            exfalso
            rw [Finset.card_univ, Fintype.card_fin] at hsmall_u
            have hn_le_1984 : n ≤ 1984 * a ^ 6 := by
              calc
                n ≤ 248 * a ^ 3 * 8 ^ p_core := hsmall_u
                _ ≤ 248 * a ^ 3 * (8 * a ^ 3) := Nat.mul_le_mul_left _ h8p_le
                _ = 1984 * a ^ 6 := by ring
            have hr_le : (n : ℝ) ≤ 1984 * ((n : ℝ) ^ (3 / 8 : ℝ)) := by
              have h1 : (n : ℝ) ≤ 1984 * ((a : ℝ) ^ (6 : ℕ)) := by exact_mod_cast hn_le_1984
              exact h1.trans (mul_le_mul_of_nonneg_left ha6_le (by norm_num))
            -- Yet `n = n^(5/8) * n^(3/8)` and `n^(5/8) ≥ n^(1/8) ≥ 2000 > 1984`!
            have hn58_ge : (2000 : ℝ) ≤ (n : ℝ) ^ (5 / 8 : ℝ) :=
              h2000_le_n18.trans (Real.rpow_le_rpow_of_exponent_le hn_r_ge1 (by norm_num))
            have hn_split : (n : ℝ) = (n : ℝ) ^ (5 / 8 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) := by
              rw [← Real.rpow_add hn_r_pos]
              norm_num
            have hpos38 : (0 : ℝ) < (n : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hn_r_pos _
            nlinarith
          · -- Branch 3: pure-pair-free subcore `W` of size `n ≤ 64 * a^6 * W.card`
            rw [Finset.card_univ, Fintype.card_fin] at hUW
            have hn_le_64 : n ≤ 64 * a ^ 6 * W.card := by
              have h1 : 8 * a ^ 3 * 8 ^ p_core ≤ 64 * a ^ 6 := by
                calc
                  8 * a ^ 3 * 8 ^ p_core ≤ 8 * a ^ 3 * (8 * a ^ 3) :=
                    Nat.mul_le_mul_left _ h8p_le
                  _ = 64 * a ^ 6 := by ring
              exact hUW.trans (Nat.mul_le_mul_right W.card h1)
            -- Show `(n : ℝ) ^ (1 / 2) ≤ (W.card : ℝ)`
            have hsqrt_le_W : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (W.card : ℝ) := by
              have hr1 : (n : ℝ) ≤ 64 * ((a : ℝ) ^ (6 : ℕ)) * (W.card : ℝ) := by
                exact_mod_cast hn_le_64
              have hr2 : (n : ℝ) ≤ 64 * ((n : ℝ) ^ (3 / 8 : ℝ)) * (W.card : ℝ) :=
                hr1.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ha6_le (by norm_num)) (Nat.cast_nonneg _))
              have h64_le : (64 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by linarith
              have hr3 : 64 * ((n : ℝ) ^ (3 / 8 : ℝ)) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
                calc
                  64 * ((n : ℝ) ^ (3 / 8 : ℝ))
                      ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (3 / 8 : ℝ)) :=
                        mul_le_mul_of_nonneg_right h64_le (by positivity)
                  _ = (n : ℝ) ^ (1 / 2 : ℝ) := by
                        rw [← Real.rpow_add hn_r_pos]; norm_num
              have hr4 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤
                  (n : ℝ) ^ (1 / 2 : ℝ) * (W.card : ℝ) := by
                have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
                  rw [← Real.rpow_add hn_r_pos]; norm_num
                rw [hsq]
                exact hr2.trans (mul_le_mul_of_nonneg_right hr3 (Nat.cast_nonneg _))
              exact le_of_mul_le_mul_left hr4 (Real.rpow_pos_of_pos hn_r_pos _)
            let m : ℕ := W.card
            let H : SimpleGraph (Fin m) := induceFinGraph G W
            have hM₀_le_m : M₀ ≤ m := by
              have hr : (M₀ : ℝ) ≤ (m : ℝ) :=
                (hM₀_le_n18.trans (Real.rpow_le_rpow_of_exponent_le hn_r_ge1 (by norm_num))).trans
                  hsqrt_le_W
              exact_mod_cast hr
            have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) :=
              (Real.one_le_rpow hn_r_ge1 (by norm_num)).trans hsqrt_le_W
            have hfreeH : InducedFree (cycleGraph 6) H := inducedFree_induceFinGraph hfree W
            let emb : Fin m ↪ Fin n :=
              ⟨fun i => (induceFinEquiv W i).1,
                fun i j h => (induceFinEquiv W).injective (Subtype.ext h)⟩
            have hmap_W : ∀ S : Finset (Fin m), S.map emb ⊆ W := by
              intro S x hx
              obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
              exact (induceFinEquiv W i).2
            -- `H.indepNum ≤ subIndepNum G W ≤ a` and `H.cliqueNum ≤ subCliqueNum G W`
            have hH_ind_le : H.indepNum ≤ subIndepNum G W := by
              unfold SimpleGraph.indepNum
              refine csSup_le ⟨0, ⟨∅, ⟨by simp, rfl⟩⟩⟩ ?_
              rintro k ⟨S, hS_ind, rfl⟩
              have hmap_ind : G.IsIndepSet ((S.map emb : Finset (Fin n)) : Set (Fin n)) := by
                intro x hx y hy hxy
                rw [Finset.mem_coe] at hx hy
                obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp hx
                obtain ⟨j, hjS, rfl⟩ := Finset.mem_map.mp hy
                exact hS_ind hiS hjS (fun hij => hxy (congr_arg emb hij))
              simpa using card_le_subIndepNum_of_subset (hmap_W S) hmap_ind
            have hH_cl_le : H.cliqueNum ≤ subCliqueNum G W := by
              unfold SimpleGraph.cliqueNum
              refine csSup_le ⟨0, ⟨∅, by simp⟩⟩ ?_
              rintro k ⟨S, hS_cl, rfl⟩
              have hmap_cl : G.IsClique ((S.map emb : Finset (Fin n)) : Set (Fin n)) := by
                intro x hx y hy hxy
                rw [Finset.mem_coe] at hx hy
                obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp hx
                obtain ⟨j, hjS, rfl⟩ := Finset.mem_map.mp hy
                exact hS_cl hiS hjS (fun hij => hxy (congr_arg emb hij))
              simpa using card_le_subCliqueNum_of_subset (hmap_W S) hmap_cl
            have hhom_H_le : homogNum H ≤ homogNum G :=
              max_le
                ((hH_cl_le.trans (subCliqueNum_le_cliqueNum G W)).trans (le_max_left _ _))
                ((hH_ind_le.trans (subIndepNum_le_indepNum G W)).trans (le_max_right _ _))
            -- Verify `(H.indepNum : ℝ) ≤ (m : ℝ) ^ δ`
            have hH_ind_mδ : (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ := by
              have h1 : (H.indepNum : ℝ) ≤ (a : ℝ) := by
                exact_mod_cast hH_ind_le.trans hW_α
              have h2 : (n : ℝ) ^ β = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * β) := by
                rw [← Real.rpow_mul hn_r_pos.le]
                ring_nf
              have h3 : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * β) ≤ (m : ℝ) ^ (2 * β) :=
                Real.rpow_le_rpow (by positivity) hsqrt_le_W (by positivity)
              have h4 : (m : ℝ) ^ (2 * β) ≤ (m : ℝ) ^ δ :=
                Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
              exact ((h1.trans ha_le_r).trans (h2 ▸ h3)).trans h4
            -- Verify `H` has no `(1 / 8)`-linear pure pair
            have hH_nopure :
                ¬ ∃ A' B' : Finset (Fin m),
                  m ≤ 8 * A'.card ∧ m ≤ 8 * B'.card ∧ IsPurePair H A' B' := by
              rintro ⟨A', B', hA'8, hB'8, hpure'⟩
              refine hW_nopure ⟨A'.map emb, hmap_W A', B'.map emb, hmap_W B',
                by simpa [m] using hA'8, by simpa [m] using hB'8, ?_⟩
              have hdisj_map : ∀ {S₁ S₂ : Finset (Fin m)},
                  Disjoint S₁ S₂ → Disjoint (S₁.map emb) (S₂.map emb) := by
                intro S₁ S₂ h12
                rw [Finset.disjoint_left]
                intro x hx₁ hx₂
                obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_map.mp hx₁
                obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_map.mp hx₂
                have : i₁ = i₂ := emb.injective heq.symm
                subst this
                exact Finset.disjoint_left.mp h12 hi₁ hi₂
              rcases hpure' with hcomp' | hanti'
              · left
                refine ⟨hdisj_map hcomp'.1, ?_⟩
                intro x hx y hy
                obtain ⟨ix, hix, rfl⟩ := Finset.mem_map.mp hx
                obtain ⟨jy, hjy, rfl⟩ := Finset.mem_map.mp hy
                exact hcomp'.2 ix hix jy hjy
              · right
                refine ⟨hdisj_map hanti'.1, ?_⟩
                intro x hx y hy
                obtain ⟨ix, hix, rfl⟩ := Finset.mem_map.mp hx
                obtain ⟨jy, hjy, rfl⟩ := Finset.mem_map.mp hy
                exact hanti'.2 ix hix jy hjy
            have hH_eh := hcore m H hM₀_le_m hfreeH hH_ind_mδ hH_nopure
            have hc_le_c₀2 : c ≤ c₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
            calc
              (n : ℝ) ^ c ≤ (n : ℝ) ^ (c₀ / 2) :=
                Real.rpow_le_rpow_of_exponent_le hn_r_ge1 hc_le_c₀2
              _ = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ c₀ := by
                rw [← Real.rpow_mul hn_r_pos.le]; ring_nf
              _ ≤ (m : ℝ) ^ c₀ :=
                Real.rpow_le_rpow (by positivity) hsqrt_le_W hc₀.le
              _ ≤ (homogNum H : ℝ) := hH_eh
              _ ≤ (homogNum G : ℝ) := by exact_mod_cast hhom_H_le
      · -- Small `2 ≤ n < N_th`: `(n : ℝ) ^ c ≤ N_th ^ c ≤ 2 ≤ homogNum G`
        have hn_lt : (n : ℝ) ≤ N_th := (not_le.mp hlarge).le
        have h2_le : (2 : ℝ) ≤ (homogNum G : ℝ) := by exact_mod_cast two_le_homogNum hn_ge2 G
        calc
          (n : ℝ) ^ c ≤ N_th ^ c := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_lt hc_pos.le
          _ ≤ N_th ^ (Real.log 2 / Real.log N_th) :=
            Real.rpow_le_rpow_of_exponent_le hNth_gt1.le (min_le_right _ _)
          _ = 2 := by
            rw [Real.rpow_def_of_pos (by positivity),
              mul_div_cancel₀ _ hlogNth_pos.ne', Real.exp_log (by norm_num)]
          _ ≤ (homogNum G : ℝ) := h2_le

end TruthMines.ErdosHajnal
