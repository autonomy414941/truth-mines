/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6CoreAndFiveHole

/-!
# Wagon's `2K_2`-Free and `C_4`-Free Clique Bounds, Induced-`2K_2` Double-Drop Structure, High-Density Co-Sparse Rödl Orientation, and Core Reduction for Single-Forbidden `C_6`

This module analyzes the final target isolated by
`hasErdosHajnalProperty_cycleGraph_six_of_purePairFree_subpolynomialIndep` (`C6CoreAndFiveHole.lean`)
— namely `(1 / 8)`-pure-pair-free induced-`C_6`-free graphs `H` whose independence number is already
bounded by `|V(H)| ^ δ` (`0 < δ < 1 / 2`) — together with `5`-hole-free subcores:

1. **Wagon's `2K_2`-Free Quadratic Clique Bound and Dual `C_4`-Free Linear Clique Bound**
   (`twoK2Graph`, `HasInducedTwoK2`, `hasInducedTwoK2_iff_not_inducedFree_twoK2Graph`,
   `hasInducedTwoK2_compl_iff_not_inducedFree_cycleGraph_four`,
   `two_mul_card_le_subCliqueNum_mul_succ_mul_subIndepNum_of_not_hasInducedTwoK2`,
   `hasErdosHajnalProperty_twoK2Graph`, `hasErdosHajnalProperty_cycleGraph_four`,
   `two_mul_card_le_subIndepNum_mul_succ_mul_subCliqueNum_of_inducedFree_cycleGraph_four`):
   * Formalizes Wagon's theorem (*J. Combin. Theory Ser. B* **29**, 345–346, 1980): every finite
     `2K_2`-free subset `U` satisfies
     `2 * |U| ≤ subCliqueNum G U * (subCliqueNum G U + 1) * subIndepNum G U`, and dually every
     `C_4`-free subset `U` satisfies
     `2 * |U| ≤ subIndepNum G U * (subIndepNum G U + 1) * subCliqueNum G U`.
   * On any graph `H` with `H.indepNum ≤ m ^ δ` (`0 < δ < 1 / 2`), both `2K_2`-freeness and
     `C_4`-freeness unconditionally force polynomial cliques (`m ^ ((1 - δ) / 2) ≤ H.cliqueNum` and
     `m ^ (1 - 2 * δ) ≤ H.cliqueNum`, respectively).
2. **Induced-`2K_2` Dual Complete-Pair & `(1 / 6)`-Linear Strict Double-Drop Decomposition and Iteration**
   (`isCompletePair_both_crossBridges_of_induced_twoK2_of_inducedFree_cycleGraph_six`,
   `wagon_or_completePair_or_sixth_double_drop_of_inducedFree_cycleGraph_six`,
   `iterated_wagon_or_completePair_or_sixth_double_drop_of_inducedFree_cycleGraph_six`):
   * Around **every** induced `2K_2` in a single-forbidden `C_6`-free graph `G`, both opposite
     cross-bridge pairs `(F₀₁₀₁, F₁₀₁₀)` and `(F₀₁₁₀, F₁₀₀₁)` are exact complete pairs, while
     whenever neither cross-bridge pair is `(1 / 8)`-balanced, 5 of the 6 zones (`T₁, T₂` with
     `ω - 2`, and `W₁..W₄` with `α - 2`) cover all remaining vertices outside one `< |U| / 8` fiber,
     yielding a `C_6`-specific `(1 / 6)`-linear strict double-drop with **zero `+ 1` bottleneck**
     even on `5`-hole-free subcores.
3. **High-Density Co-Sparse Polynomial-Rödl Orientation & Sharpened Core Reduction for `cycleGraph 6`**
   (`exists_clique_subset_of_nondeg_lt`,
   `coSparse_and_clique_of_isRestrictedSubgraph_of_subIndepNum_le`,
   `cliqueNum_ge_rpow_of_not_hasInducedTwoK2_of_indepNum_le`,
   `cliqueNum_ge_rpow_of_inducedFree_cycleGraph_four_of_indepNum_le`,
   `hasErdosHajnalProperty_cycleGraph_six_of_twoK2_and_c4_core`):
   * Proves that on any subset `S` of a core `U` with `subIndepNum G U ≤ a` (`a ≥ 1`), once
     `2 * ε * a ≤ 1` and `2 * a < |S|`, any `ε`-restricted Rödl subset `S` is forced to be
     `ε`-co-sparse and yields a clique `C ⊆ S` of size `min |S| (1 / (2 * ε)) ≤ |C|`.
   * Sharpens the reduction of `HasErdosHajnalProperty (cycleGraph 6)` to `m`-vertex induced-`C_6`-free
     graphs `H` with `H.indepNum ≤ m ^ δ` (`0 < δ < 1 / 2`), no `(1 / 8)`-linear pure pair, an
     induced `P_4`, an induced `2K_2`, **and** an induced `C_4`.
4. **`5`-Hole-Free Subcore Complete 4-Partite `2K_2` Blockade & `(1 / 5)`-Linear Double-Drop**
   (`isCompletePair_sharedBridge_of_induced_twoK2_of_not_hasInducedC5`,
   `isCompleteBlockade_four_crossBridges_of_induced_twoK2_of_fiveHoleFree_of_inducedFree_cycleGraph_six`,
   `fiveHoleFree_wagon_or_completePair_or_fifth_double_drop_of_inducedFree_cycleGraph_six`):
   * On any `5`-hole-free subcore `U` (`InducedFree (cycleGraph 5) (induceFinGraph G U)`) of a
     single-forbidden `C_6`-free graph `G`, **all four** cross-bridge fibers
     `![F₀₁₀₁, F₁₀₁₀, F₀₁₁₀, F₁₀₀₁]` around an induced `2K_2` form a complete 4-partite blockade
     (`IsCompleteBlockade`), upgrading the dichotomy for `42 ≤ U.card` to Wagon's `2K_2`-free bound,
     an explicit `(1 / 8)`-linear complete pair `(F₀₁₀₁ ∪ F₁₀₁₀, F₀₁₁₀ ∪ F₁₀₀₁)`, or a `(1 / 5)`-linear
     strict double-drop (`ω - 2` or `α - 2`).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Wagon's `2K_2`-Free Quadratic Clique Bound & Dual `C_4`-Free Linear Clique Bound -/

/-- The 4-vertex matching graph `2K_2` on `Fin 4`, with disjoint edges `{0, 1}` and `{2, 3}`. -/
def twoK2Graph : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩
  loopless := ⟨fun i h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> revert h2 <;> decide⟩

instance instDecidableRelTwoK2GraphAdj : DecidableRel twoK2Graph.Adj :=
  fun i j => inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)))

/-- `HasInducedTwoK2 G U` holds when `U` contains two anticomplete edges `{a₁, b₁}` and `{a₂, b₂}`
(all 6 pairwise distinctness conditions follow automatically). -/
def HasInducedTwoK2 {V : Type*} (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∃ a₁ ∈ U, ∃ b₁ ∈ U, ∃ a₂ ∈ U, ∃ b₂ ∈ U,
    G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ ∧
    ¬ G.Adj a₁ a₂ ∧ ¬ G.Adj a₁ b₂ ∧ ¬ G.Adj b₁ a₂ ∧ ¬ G.Adj b₁ b₂

instance instDecidableHasInducedTwoK2 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    Decidable (HasInducedTwoK2 G U) := by
  unfold HasInducedTwoK2
  infer_instance

theorem HasInducedTwoK2.mono {V : Type*} {G : SimpleGraph V} {U₁ U₂ : Finset V}
    (h : U₁ ⊆ U₂) (h2k2 : HasInducedTwoK2 G U₁) : HasInducedTwoK2 G U₂ := by
  obtain ⟨a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, hab₁, hab₂, h1, h2, h3, h4⟩ := h2k2
  exact ⟨a₁, h ha₁, b₁, h hb₁, a₂, h ha₂, b₂, h hb₂, hab₁, hab₂, h1, h2, h3, h4⟩

/-- Exact equivalence between `HasInducedTwoK2 G U` and `¬ InducedFree twoK2Graph (induceFinGraph G U)`. -/
theorem hasInducedTwoK2_iff_not_inducedFree_twoK2Graph
    {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    HasInducedTwoK2 G U ↔ ¬ InducedFree twoK2Graph (induceFinGraph G U) := by
  constructor
  · rintro ⟨a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, hab₁, hab₂, ha₁a₂, ha₁b₂, hb₁a₂, hb₁b₂⟩ hfree
    have hne_a1b1 : a₁ ≠ b₁ := G.ne_of_adj hab₁
    have hne_a2b2 : a₂ ≠ b₂ := G.ne_of_adj hab₂
    have hne_a1a2 : a₁ ≠ a₂ := fun heq => ha₁b₂ (heq ▸ hab₂)
    have hne_a1b2 : a₁ ≠ b₂ := fun heq => ha₁a₂ (heq ▸ hab₂.symm)
    have hne_b1a2 : b₁ ≠ a₂ := fun heq => hb₁b₂ (heq ▸ hab₂)
    have hne_b1b2 : b₁ ≠ b₂ := fun heq => hb₁a₂ (heq ▸ hab₂.symm)
    let w : Fin 4 → ↥U
      | ⟨0, _⟩ => ⟨a₁, ha₁⟩
      | ⟨1, _⟩ => ⟨b₁, hb₁⟩
      | ⟨2, _⟩ => ⟨a₂, ha₂⟩
      | ⟨3, _⟩ => ⟨b₂, hb₂⟩
    let f : Fin 4 → Fin U.card := fun i => (induceFinEquiv U).symm (w i)
    have hfw : ∀ i : Fin 4, (induceFinEquiv U (f i)).1 = (w i).1 := fun i => by simp [f]
    have emb : twoK2Graph ↪g induceFinGraph G U :=
      { toFun := f
        inj' := by
          intro i j hij
          have hv : (w i).1 = (w j).1 := by rw [← hfw i, ← hfw j, hij]
          fin_cases i <;> fin_cases j <;> dsimp only [w] at hv
          all_goals first | rfl |
            exact (hne_a1b1 hv).elim | exact (hne_a1b1 hv.symm).elim |
            exact (hne_a1a2 hv).elim | exact (hne_a1a2 hv.symm).elim |
            exact (hne_a1b2 hv).elim | exact (hne_a1b2 hv.symm).elim |
            exact (hne_b1a2 hv).elim | exact (hne_b1a2 hv.symm).elim |
            exact (hne_b1b2 hv).elim | exact (hne_b1b2 hv.symm).elim |
            exact (hne_a2b2 hv).elim | exact (hne_a2b2 hv.symm).elim
        map_rel_iff' := by
          intro i j
          change G.Adj (induceFinEquiv U (f i)).1 (induceFinEquiv U (f j)).1 ↔
            twoK2Graph.Adj i j
          rw [hfw i, hfw j]
          fin_cases i <;> fin_cases j <;> dsimp only [w]
          · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
              fun h => ((by decide : ¬ twoK2Graph.Adj 0 0) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => hab₁⟩
          · exact ⟨fun h => (ha₁a₂ h).elim,
              fun h => ((by decide : ¬ twoK2Graph.Adj 0 2) h).elim⟩
          · exact ⟨fun h => (ha₁b₂ h).elim,
              fun h => ((by decide : ¬ twoK2Graph.Adj 0 3) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => hab₁.symm⟩
          · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
              fun h => ((by decide : ¬ twoK2Graph.Adj 1 1) h).elim⟩
          · exact ⟨fun h => (hb₁a₂ h).elim,
              fun h => ((by decide : ¬ twoK2Graph.Adj 1 2) h).elim⟩
          · exact ⟨fun h => (hb₁b₂ h).elim,
              fun h => ((by decide : ¬ twoK2Graph.Adj 1 3) h).elim⟩
          · exact ⟨fun h => (ha₁a₂ h.symm).elim,
              fun h => ((by decide : ¬ twoK2Graph.Adj 2 0) h).elim⟩
          · exact ⟨fun h => (hb₁a₂ h.symm).elim,
              fun h => ((by decide : ¬ twoK2Graph.Adj 2 1) h).elim⟩
          · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
              fun h => ((by decide : ¬ twoK2Graph.Adj 2 2) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => hab₂⟩
          · exact ⟨fun h => (ha₁b₂ h.symm).elim,
              fun h => ((by decide : ¬ twoK2Graph.Adj 3 0) h).elim⟩
          · exact ⟨fun h => (hb₁b₂ h.symm).elim,
              fun h => ((by decide : ¬ twoK2Graph.Adj 3 1) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => hab₂.symm⟩
          · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
              fun h => ((by decide : ¬ twoK2Graph.Adj 3 3) h).elim⟩ }
    exact hfree.false emb
  · intro hnot
    rw [InducedFree, not_isEmpty_iff] at hnot
    obtain ⟨φ⟩ := hnot
    let u : Fin 4 → ↥U := fun i => induceFinEquiv U (φ i)
    refine ⟨(u 0).1, (u 0).2, (u 1).1, (u 1).2, (u 2).1, (u 2).2, (u 3).1, (u 3).2,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact φ.map_rel_iff.mpr (by decide : twoK2Graph.Adj 0 1)
    · exact φ.map_rel_iff.mpr (by decide : twoK2Graph.Adj 2 3)
    · intro h; exact (by decide : ¬ twoK2Graph.Adj 0 2) (φ.map_rel_iff.mp h)
    · intro h; exact (by decide : ¬ twoK2Graph.Adj 0 3) (φ.map_rel_iff.mp h)
    · intro h; exact (by decide : ¬ twoK2Graph.Adj 1 2) (φ.map_rel_iff.mp h)
    · intro h; exact (by decide : ¬ twoK2Graph.Adj 1 3) (φ.map_rel_iff.mp h)

/-- Complement duality `2K_2 = (C_4)ᶜ`: `Gᶜ` contains an induced `2K_2` on `U` iff `induceFinGraph G U`
contains an induced `cycleGraph 4` (`C_4`). -/
theorem hasInducedTwoK2_compl_iff_not_inducedFree_cycleGraph_four
    {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    HasInducedTwoK2 Gᶜ U ↔ ¬ InducedFree (cycleGraph 4) (induceFinGraph G U) := by
  constructor
  · rintro ⟨a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, hab₁, hab₂, ha₁a₂, ha₁b₂, hb₁a₂, hb₁b₂⟩ hfree4
    have hne_a1b1 : a₁ ≠ b₁ := hab₁.1
    have hne_a2b2 : a₂ ≠ b₂ := hab₂.1
    have hne_a1a2 : a₁ ≠ a₂ := fun heq => ha₁b₂ (heq ▸ hab₂)
    have hne_a1b2 : a₁ ≠ b₂ := fun heq => ha₁a₂ (heq ▸ hab₂.symm)
    have hne_b1a2 : b₁ ≠ a₂ := fun heq => hb₁b₂ (heq ▸ hab₂)
    have hne_b1b2 : b₁ ≠ b₂ := fun heq => hb₁a₂ (heq ▸ hab₂.symm)
    have ga1a2 : G.Adj a₁ a₂ := by by_contra h; exact ha₁a₂ ⟨hne_a1a2, h⟩
    have ga1b2 : G.Adj a₁ b₂ := by by_contra h; exact ha₁b₂ ⟨hne_a1b2, h⟩
    have gb1a2 : G.Adj b₁ a₂ := by by_contra h; exact hb₁a₂ ⟨hne_b1a2, h⟩
    have gb1b2 : G.Adj b₁ b₂ := by by_contra h; exact hb₁b₂ ⟨hne_b1b2, h⟩
    let w : Fin 4 → ↥U
      | ⟨0, _⟩ => ⟨a₁, ha₁⟩
      | ⟨1, _⟩ => ⟨a₂, ha₂⟩
      | ⟨2, _⟩ => ⟨b₁, hb₁⟩
      | ⟨3, _⟩ => ⟨b₂, hb₂⟩
    let f : Fin 4 → Fin U.card := fun i => (induceFinEquiv U).symm (w i)
    have hfw : ∀ i : Fin 4, (induceFinEquiv U (f i)).1 = (w i).1 := fun i => by simp [f]
    have emb : cycleGraph 4 ↪g induceFinGraph G U :=
      { toFun := f
        inj' := by
          intro i j hij
          have hv : (w i).1 = (w j).1 := by rw [← hfw i, ← hfw j, hij]
          fin_cases i <;> fin_cases j <;> dsimp only [w] at hv
          all_goals first | rfl |
            exact (hne_a1b1 hv).elim | exact (hne_a1b1 hv.symm).elim |
            exact (hne_a1a2 hv).elim | exact (hne_a1a2 hv.symm).elim |
            exact (hne_a1b2 hv).elim | exact (hne_a1b2 hv.symm).elim |
            exact (hne_b1a2 hv).elim | exact (hne_b1a2 hv.symm).elim |
            exact (hne_b1b2 hv).elim | exact (hne_b1b2 hv.symm).elim |
            exact (hne_a2b2 hv).elim | exact (hne_a2b2 hv.symm).elim
        map_rel_iff' := by
          intro i j
          change G.Adj (induceFinEquiv U (f i)).1 (induceFinEquiv U (f j)).1 ↔
            (cycleGraph 4).Adj i j
          rw [hfw i, hfw j]
          fin_cases i <;> fin_cases j <;> dsimp only [w]
          · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
              fun h => ((by decide : ¬ (cycleGraph 4).Adj 0 0) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => ga1a2⟩
          · exact ⟨fun h => (hab₁.2 h).elim,
              fun h => ((by decide : ¬ (cycleGraph 4).Adj 0 2) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => ga1b2⟩
          · exact ⟨fun _ => by decide, fun _ => ga1a2.symm⟩
          · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
              fun h => ((by decide : ¬ (cycleGraph 4).Adj 1 1) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => gb1a2.symm⟩
          · exact ⟨fun h => (hab₂.2 h).elim,
              fun h => ((by decide : ¬ (cycleGraph 4).Adj 1 3) h).elim⟩
          · exact ⟨fun h => (hab₁.2 h.symm).elim,
              fun h => ((by decide : ¬ (cycleGraph 4).Adj 2 0) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => gb1a2⟩
          · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
              fun h => ((by decide : ¬ (cycleGraph 4).Adj 2 2) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => gb1b2⟩
          · exact ⟨fun _ => by decide, fun _ => ga1b2.symm⟩
          · exact ⟨fun h => (hab₂.2 h.symm).elim,
              fun h => ((by decide : ¬ (cycleGraph 4).Adj 3 1) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => gb1b2.symm⟩
          · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
              fun h => ((by decide : ¬ (cycleGraph 4).Adj 3 3) h).elim⟩ }
    exact hfree4.false emb
  · intro hnot4
    rw [InducedFree, not_isEmpty_iff] at hnot4
    obtain ⟨φ⟩ := hnot4
    let u : Fin 4 → ↥U := fun i => induceFinEquiv U (φ i)
    have hne : ∀ {i j : Fin 4}, i ≠ j → (u i).1 ≠ (u j).1 := by
      intro i j hij heq
      exact hij (φ.injective ((induceFinEquiv U).injective (Subtype.ext heq)))
    refine ⟨(u 0).1, (u 0).2, (u 2).1, (u 2).2, (u 1).1, (u 1).2, (u 3).1, (u 3).2,
      ⟨hne (by decide), ?_⟩, ⟨hne (by decide), ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro h; exact (by decide : ¬ (cycleGraph 4).Adj 0 2) (φ.map_rel_iff.mp h)
    · intro h; exact (by decide : ¬ (cycleGraph 4).Adj 1 3) (φ.map_rel_iff.mp h)
    · intro hc; exact hc.2 (φ.map_rel_iff.mpr (by decide : (cycleGraph 4).Adj 0 1))
    · intro hc; exact hc.2 (φ.map_rel_iff.mpr (by decide : (cycleGraph 4).Adj 0 3))
    · intro hc; exact hc.2 (φ.map_rel_iff.mpr (by decide : (cycleGraph 4).Adj 2 1))
    · intro hc; exact hc.2 (φ.map_rel_iff.mpr (by decide : (cycleGraph 4).Adj 2 3))

private theorem two_mul_choose_two_add_two_mul (w : ℕ) :
    2 * w.choose 2 + 2 * w = w * (w + 1) := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hc : (w + 1).choose 2 = w + w.choose 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    rw [hc]
    linarith

/-- **Wagon's `2K_2`-Free Quadratic Clique Theorem**
(Wagon, *J. Combin. Theory Ser. B* **29**, 345–346, 1980):
For every graph `G` and every `2K_2`-free finite vertex subset `U` (`¬ HasInducedTwoK2 G U`),
`2 * U.card ≤ subCliqueNum G U * (subCliqueNum G U + 1) * subIndepNum G U`. -/
theorem two_mul_card_le_subCliqueNum_mul_succ_mul_subIndepNum_of_not_hasInducedTwoK2
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hno : ¬ HasInducedTwoK2 G U) :
    2 * U.card ≤ subCliqueNum G U * (subCliqueNum G U + 1) * subIndepNum G U := by
  rcases Finset.eq_empty_or_nonempty U with rfl | hU_ne
  · simp
  · obtain ⟨C, hCU, hC_cl, hC_eq⟩ := exists_isClique_card_eq_subCliqueNum G U
    let w : ℕ := subCliqueNum G U
    let a : ℕ := subIndepNum G U
    have hw_eq : C.card = w := hC_eq
    let J : V → Finset V := fun c =>
      (U \ C).filter (fun z => ¬ G.Adj z c ∧ ∀ c' ∈ C, c' ≠ c → G.Adj z c')
    let I : Finset V → Finset V := fun P =>
      (U \ C).filter (fun z => ∀ c ∈ P, ¬ G.Adj z c)
    have hJ_bound : ∀ c ∈ C, (J c).card + 1 ≤ a := by
      intro c hcC
      have hc_not_J : c ∉ J c := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hcC
      have hins_U : insert c (J c) ⊆ U :=
        Finset.insert_subset_iff.mpr ⟨hCU hcC,
          (Finset.filter_subset _ _).trans Finset.sdiff_subset⟩
      have hins_ind : G.IsIndepSet ((insert c (J c) : Finset V) : Set V) := by
        intro x hx y hy hxy hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hxJ <;> rcases hy with rfl | hyJ
        · exact hxy rfl
        · exact (Finset.mem_filter.mp hyJ).2.1 hadj.symm
        · exact (Finset.mem_filter.mp hxJ).2.1 hadj
        · have hx_not_C : x ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxJ).1).2
          have hy_not_C : y ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyJ).1).2
          let K : Finset V := insert x (insert y (C.erase c))
          have hx_not_rest : x ∉ insert y (C.erase c) := by
            intro hm
            rcases Finset.mem_insert.mp hm with heq | hce
            · exact hxy heq
            · exact hx_not_C (Finset.erase_subset c C hce)
          have hy_not_ce : y ∉ C.erase c := fun hce => hy_not_C (Finset.erase_subset c C hce)
          have hK_card : K.card = w + 1 := by
            dsimp only [K]
            rw [Finset.card_insert_of_notMem hx_not_rest,
              Finset.card_insert_of_notMem hy_not_ce]
            have hce_add := Finset.card_erase_add_one hcC
            omega
          have hK_U : K ⊆ U :=
            Finset.insert_subset_iff.mpr
              ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hxJ).1).1,
               Finset.insert_subset_iff.mpr
                 ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hyJ).1).1,
                  (Finset.erase_subset c C).trans hCU⟩⟩
          have hK_cl : G.IsClique (K : Set V) := by
            intro u₁ hu₁ u₂ hu₂ hne12
            simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu₁ hu₂
            rcases hu₁ with rfl | rfl | hu₁' <;> rcases hu₂ with rfl | rfl | hu₂'
            · exact (hne12 rfl).elim
            · exact hadj
            · exact (Finset.mem_filter.mp hxJ).2.2 u₂ (Finset.erase_subset c C hu₂')
                (Finset.ne_of_mem_erase hu₂')
            · exact hadj.symm
            · exact (hne12 rfl).elim
            · exact (Finset.mem_filter.mp hyJ).2.2 u₂ (Finset.erase_subset c C hu₂')
                (Finset.ne_of_mem_erase hu₂')
            · exact ((Finset.mem_filter.mp hxJ).2.2 u₁ (Finset.erase_subset c C hu₁')
                (Finset.ne_of_mem_erase hu₁')).symm
            · exact ((Finset.mem_filter.mp hyJ).2.2 u₁ (Finset.erase_subset c C hu₁')
                (Finset.ne_of_mem_erase hu₁')).symm
            · exact hC_cl (Finset.erase_subset c C hu₁') (Finset.erase_subset c C hu₂') hne12
          have hle_w : K.card ≤ w := card_le_subCliqueNum_of_subset hK_U hK_cl
          omega
      have hle := card_le_subIndepNum_of_subset hins_U hins_ind
      rwa [Finset.card_insert_of_notMem hc_not_J] at hle
    have hI_bound : ∀ P ∈ C.powersetCard 2, (I P).card ≤ a := by
      intro P hP
      obtain ⟨hPC, hP2⟩ := Finset.mem_powersetCard.mp hP
      obtain ⟨c₁, c₂, hc12, rfl⟩ := Finset.card_eq_two.mp hP2
      have hc₁C : c₁ ∈ C := hPC (by simp)
      have hc₂C : c₂ ∈ C := hPC (by simp)
      have hc_adj : G.Adj c₁ c₂ := hC_cl hc₁C hc₂C hc12
      have hI_U : I {c₁, c₂} ⊆ U := (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have hI_ind : G.IsIndepSet ((I {c₁, c₂} : Finset V) : Set V) := by
        intro z₁ hz₁ z₂ hz₂ _ hadj_z
        have hz₁' := Finset.mem_filter.mp hz₁
        have hz₂' := Finset.mem_filter.mp hz₂
        exact hno ⟨c₁, hCU hc₁C, c₂, hCU hc₂C, z₁, hI_U hz₁, z₂, hI_U hz₂,
          hc_adj, hadj_z,
          fun h => hz₁'.2 c₁ (by simp) h.symm,
          fun h => hz₂'.2 c₁ (by simp) h.symm,
          fun h => hz₁'.2 c₂ (by simp) h.symm,
          fun h => hz₂'.2 c₂ (by simp) h.symm⟩
      exact card_le_subIndepNum_of_subset hI_U hI_ind
    have hcov : U ⊆ C ∪ (C.biUnion J ∪ (C.powersetCard 2).biUnion I) := by
      intro z hzU
      by_cases hzC : z ∈ C
      · exact Finset.mem_union_left _ hzC
      · have hz_sdiff : z ∈ U \ C := Finset.mem_sdiff.mpr ⟨hzU, hzC⟩
        let Mz : Finset V := C.filter (fun c => ¬ G.Adj z c)
        have hMz_ne : Mz.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hall_adj : ∀ c ∈ C, G.Adj z c := by
            intro c hcC
            by_contra hnot_zc
            have hmem : c ∈ Mz := Finset.mem_filter.mpr ⟨hcC, hnot_zc⟩
            rw [hempty] at hmem
            exact Finset.notMem_empty c hmem
          have hins_cl : G.IsClique ((insert z C : Finset V) : Set V) := by
            intro x hx y hy hxy
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
            rcases hx with rfl | hxC <;> rcases hy with rfl | hyC
            · exact (hxy rfl).elim
            · exact hall_adj y hyC
            · exact (hall_adj x hxC).symm
            · exact hC_cl hxC hyC hxy
          have hle_w : (insert z C).card ≤ w :=
            card_le_subCliqueNum_of_subset (Finset.insert_subset_iff.mpr ⟨hzU, hCU⟩) hins_cl
          rw [Finset.card_insert_of_notMem hzC] at hle_w
          omega
        by_cases hMz1 : Mz.card = 1
        · obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hMz1
          have hc_in : c ∈ Mz := by rw [hc_eq]; simp
          obtain ⟨hcC, hnot_zc⟩ := Finset.mem_filter.mp hc_in
          refine Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_filter.mpr ⟨hz_sdiff, hnot_zc, ?_⟩⟩))
          intro c' hc'C hc'ne
          by_contra hnot_zc'
          have hc'_in : c' ∈ Mz := Finset.mem_filter.mpr ⟨hc'C, hnot_zc'⟩
          rw [hc_eq] at hc'_in
          exact hc'ne (Finset.mem_singleton.mp hc'_in)
        · have hMz2 : 2 ≤ Mz.card := by have := hMz_ne.card_pos; omega
          obtain ⟨P, hPMz, hP2⟩ := Finset.exists_subset_card_eq hMz2
          have hPC : P ⊆ C := hPMz.trans (Finset.filter_subset _ C)
          refine Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨hPC, hP2⟩,
              Finset.mem_filter.mpr ⟨hz_sdiff, fun c hcP =>
                (Finset.mem_filter.mp (hPMz hcP)).2⟩⟩))
    have hcard_le1 : U.card ≤ C.card + (C.biUnion J).card + ((C.powersetCard 2).biUnion I).card := by
      have c1 := (Finset.card_le_card hcov).trans (Finset.card_union_le C _)
      have c2 := Finset.card_union_le (C.biUnion J) ((C.powersetCard 2).biUnion I)
      omega
    have hsum_J : C.card + (C.biUnion J).card ≤ w * a := by
      have hbi : (C.biUnion J).card ≤ ∑ c ∈ C, (J c).card := Finset.card_biUnion_le
      have h1 : C.card + ∑ c ∈ C, (J c).card = ∑ c ∈ C, ((J c).card + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, add_comm]
      have h2 : ∑ c ∈ C, ((J c).card + 1) ≤ ∑ _c ∈ C, a := Finset.sum_le_sum hJ_bound
      rw [Finset.sum_const, smul_eq_mul, hw_eq] at h2
      omega
    have hsum_I : ((C.powersetCard 2).biUnion I).card ≤ w.choose 2 * a := by
      have hbi : ((C.powersetCard 2).biUnion I).card ≤ ∑ P ∈ C.powersetCard 2, (I P).card :=
        Finset.card_biUnion_le
      have h2 : ∑ P ∈ C.powersetCard 2, (I P).card ≤ ∑ _P ∈ C.powersetCard 2, a :=
        Finset.sum_le_sum hI_bound
      rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hw_eq] at h2
      exact hbi.trans h2
    have hcomb := two_mul_choose_two_add_two_mul w
    calc
      2 * U.card ≤ 2 * (w * a + w.choose 2 * a) := by omega
      _ = (2 * w.choose 2 + 2 * w) * a := by ring
      _ = w * (w + 1) * a := by rw [hcomb]

/-- Sub-clique / sub-independence invariance under graph complementation. -/
theorem subCliqueNum_compl {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    subCliqueNum Gᶜ U = subIndepNum G U := by
  apply le_antisymm
  · obtain ⟨C, hCU, hC_cl, hC_eq⟩ := exists_isClique_card_eq_subCliqueNum Gᶜ U
    rw [← hC_eq]
    refine card_le_subIndepNum_of_subset hCU ?_
    rwa [← isClique_compl]
  · obtain ⟨I, hIU, hI_ind, hI_eq⟩ := exists_isIndepSet_card_eq_subIndepNum G U
    rw [← hI_eq]
    refine card_le_subCliqueNum_of_subset hIU ?_
    rwa [isClique_compl]

theorem subIndepNum_compl {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    subIndepNum Gᶜ U = subCliqueNum G U := by
  have h := subCliqueNum_compl Gᶜ U
  rw [compl_compl] at h
  exact h.symm

/-- **Dual `C_4`-Free Linear Clique Lower Bound**:
For every finite vertex subset `U` whose induced graph is `C_4`-free
(`InducedFree (cycleGraph 4) (induceFinGraph G U)`),
`2 * U.card ≤ subIndepNum G U * (subIndepNum G U + 1) * subCliqueNum G U`. -/
theorem two_mul_card_le_subIndepNum_mul_succ_mul_subCliqueNum_of_inducedFree_cycleGraph_four
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hfree4 : InducedFree (cycleGraph 4) (induceFinGraph G U)) :
    2 * U.card ≤ subIndepNum G U * (subIndepNum G U + 1) * subCliqueNum G U := by
  classical
  have hno2k2 : ¬ HasInducedTwoK2 Gᶜ U := by
    rw [hasInducedTwoK2_compl_iff_not_inducedFree_cycleGraph_four, not_not]
    exact hfree4
  have hw := two_mul_card_le_subCliqueNum_mul_succ_mul_subIndepNum_of_not_hasInducedTwoK2 Gᶜ hno2k2
  rwa [subCliqueNum_compl, subIndepNum_compl] at hw

/-- Both `2K_2 = twoK2Graph` and `C_4 = cycleGraph 4` satisfy the Erdős–Hajnal property with
explicit exponent `c = 1 / 3`. -/
theorem hasErdosHajnalProperty_twoK2Graph : HasErdosHajnalProperty twoK2Graph := by
  refine ⟨1 / 3, by norm_num, fun n G hfree => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hno : ¬ HasInducedTwoK2 G (Finset.univ : Finset (Fin n)) := by
      rw [hasInducedTwoK2_iff_not_inducedFree_twoK2Graph, not_not]
      exact inducedFree_induceFinGraph hfree Finset.univ
    have hw := two_mul_card_le_subCliqueNum_mul_succ_mul_subIndepNum_of_not_hasInducedTwoK2 G hno
    rw [Finset.card_univ, Fintype.card_fin] at hw
    let h : ℕ := homogNum G
    have hh1 : 1 ≤ h := one_le_homogNum hn_pos G
    have hcl_h : subCliqueNum G Finset.univ ≤ h :=
      (subCliqueNum_le_cliqueNum G Finset.univ).trans (le_max_left _ _)
    have hind_h : subIndepNum G Finset.univ ≤ h :=
      (subIndepNum_le_indepNum G Finset.univ).trans (le_max_right _ _)
    have hn_le_h3 : n ≤ h ^ 3 := by
      have h1 : subCliqueNum G Finset.univ * (subCliqueNum G Finset.univ + 1) ≤ h * (2 * h) :=
        Nat.mul_le_mul hcl_h (by omega)
      have h2 : subCliqueNum G Finset.univ * (subCliqueNum G Finset.univ + 1) *
          subIndepNum G Finset.univ ≤ (h * (2 * h)) * h :=
        Nat.mul_le_mul h1 hind_h
      have h3 : 2 * n ≤ 2 * h ^ 3 := by
        calc
          2 * n ≤ (h * (2 * h)) * h := hw.trans h2
          _ = 2 * h ^ 3 := by ring
      omega
    have hr : (n : ℝ) ≤ (h : ℝ) ^ (3 : ℝ) := by
      have hnat : (n : ℝ) ≤ ((h : ℝ) ^ (3 : ℕ)) := by exact_mod_cast hn_le_h3
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hnat
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hr (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (Nat.cast_nonneg h)] at hrpow
    norm_num at hrpow
    exact hrpow

theorem hasErdosHajnalProperty_cycleGraph_four : HasErdosHajnalProperty (cycleGraph 4) := by
  refine ⟨1 / 3, by norm_num, fun n G hfree => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hw := two_mul_card_le_subIndepNum_mul_succ_mul_subCliqueNum_of_inducedFree_cycleGraph_four
      G (U := (Finset.univ : Finset (Fin n))) (inducedFree_induceFinGraph hfree Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin] at hw
    let h : ℕ := homogNum G
    have hh1 : 1 ≤ h := one_le_homogNum hn_pos G
    have hcl_h : subCliqueNum G Finset.univ ≤ h :=
      (subCliqueNum_le_cliqueNum G Finset.univ).trans (le_max_left _ _)
    have hind_h : subIndepNum G Finset.univ ≤ h :=
      (subIndepNum_le_indepNum G Finset.univ).trans (le_max_right _ _)
    have hn_le_h3 : n ≤ h ^ 3 := by
      have h1 : subIndepNum G Finset.univ * (subIndepNum G Finset.univ + 1) ≤ h * (2 * h) :=
        Nat.mul_le_mul hind_h (by omega)
      have h2 : subIndepNum G Finset.univ * (subIndepNum G Finset.univ + 1) *
          subCliqueNum G Finset.univ ≤ (h * (2 * h)) * h :=
        Nat.mul_le_mul h1 hcl_h
      have h3 : 2 * n ≤ 2 * h ^ 3 := by
        calc
          2 * n ≤ (h * (2 * h)) * h := hw.trans h2
          _ = 2 * h ^ 3 := by ring
      omega
    have hr : (n : ℝ) ≤ (h : ℝ) ^ (3 : ℝ) := by
      have hnat : (n : ℝ) ≤ ((h : ℝ) ^ (3 : ℕ)) := by exact_mod_cast hn_le_h3
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hnat
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hr (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (Nat.cast_nonneg h)] at hrpow
    norm_num at hrpow
    exact hrpow


/-! ## Part 2: Induced-`2K_2` Dual Complete-Pair & `(1 / 6)`-Linear Strict Double-Drop Structure -/

/-- Around **every** induced `2K_2` `({a₁ ~ b₁}, {a₂ ~ b₂})` in a single-forbidden `C_6`-free graph
`G`, **both** opposite cross-bridge pairs `(F₀₁₀₁, F₁₀₁₀)` and `(F₀₁₁₀, F₁₀₀₁)` over
`Q = {a₁, b₁, a₂, b₂}` are exact complete pairs. -/
theorem isCompletePair_both_crossBridges_of_induced_twoK2_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {a₁ b₁ a₂ b₂ : V}
    (hab₁ : G.Adj a₁ b₁) (hab₂ : G.Adj a₂ b₂)
    (ha₁a₂ : ¬ G.Adj a₁ a₂) (ha₁b₂ : ¬ G.Adj a₁ b₂)
    (hb₁a₂ : ¬ G.Adj b₁ a₂) (hb₁b₂ : ¬ G.Adj b₁ b₂)
    (U : Finset V) :
    let Q : Finset V := {a₁, b₁, a₂, b₂}
    let F₀₁₀₁ := U.filter (fun x =>
      x ∉ Q ∧ G.Adj x b₁ ∧ G.Adj x b₂ ∧ ¬ G.Adj x a₁ ∧ ¬ G.Adj x a₂)
    let F₁₀₁₀ := U.filter (fun y =>
      y ∉ Q ∧ G.Adj y a₁ ∧ G.Adj y a₂ ∧ ¬ G.Adj y b₁ ∧ ¬ G.Adj y b₂)
    let F₀₁₁₀ := U.filter (fun x =>
      x ∉ Q ∧ G.Adj x b₁ ∧ G.Adj x a₂ ∧ ¬ G.Adj x a₁ ∧ ¬ G.Adj x b₂)
    let F₁₀₀₁ := U.filter (fun y =>
      y ∉ Q ∧ G.Adj y a₁ ∧ G.Adj y b₂ ∧ ¬ G.Adj y b₁ ∧ ¬ G.Adj y a₂)
    IsCompletePair G F₀₁₀₁ F₁₀₁₀ ∧ IsCompletePair G F₀₁₁₀ F₁₀₀₁ := by
  intro Q F₀₁₀₁ F₁₀₁₀ F₀₁₁₀ F₁₀₀₁
  refine ⟨isCompletePair_crossBridges_of_induced_twoK2_of_inducedFree_cycleGraph_six
    hfree hab₁ hab₂ ha₁a₂ ha₁b₂ hb₁a₂ hb₁b₂ U, ?_⟩
  have hswap := isCompletePair_crossBridges_of_induced_twoK2_of_inducedFree_cycleGraph_six
    hfree hab₁ hab₂.symm ha₁b₂ ha₁a₂ hb₁b₂ hb₁a₂ U
  have hQ_eq : ({a₁, b₁, b₂, a₂} : Finset V) = Q := by
    ext z
    simp only [Q, Finset.mem_insert, Finset.mem_singleton]
    tauto
  dsimp only at hswap
  rwa [hQ_eq] at hswap

/-- Common non-neighbors of any non-edge `{u, v}` inside `U` (`u ≠ v`, `¬ G.Adj u v`) have
sub-independence number at most `subIndepNum G U - 2`. -/
theorem subIndepNum_add_two_le_of_common_nonneighbors_nonedge
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {u v : V} (hu : u ∈ U) (hv : v ∈ U)
    (huv_ne : u ≠ v) (huv_nonadj : ¬ G.Adj u v) :
    subIndepNum G (U.filter (fun z => z ≠ u ∧ z ≠ v ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z)) + 2 ≤
      subIndepNum G U := by
  let W : Finset V := U.filter (fun z => z ≠ u ∧ z ≠ v ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z)
  obtain ⟨I, hIW, hI_ind, hI_eq⟩ := exists_isIndepSet_card_eq_subIndepNum G W
  have hu_not_I : u ∉ I := fun h => (Finset.mem_filter.mp (hIW h)).2.1 rfl
  have hv_not_I : v ∉ I := fun h => (Finset.mem_filter.mp (hIW h)).2.2.1 rfl
  have hu_not_vI : u ∉ insert v I := by
    intro h
    rcases Finset.mem_insert.mp h with heq | h'
    · exact huv_ne heq
    · exact hu_not_I h'
  have hins_U : insert u (insert v I) ⊆ U :=
    Finset.insert_subset_iff.mpr ⟨hu,
      Finset.insert_subset_iff.mpr ⟨hv, hIW.trans (Finset.filter_subset _ U)⟩⟩
  have hins_ind : G.IsIndepSet ((insert u (insert v I) : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | rfl | ha' <;> rcases hb with rfl | rfl | hb'
    · exact (hab rfl).elim
    · exact huv_nonadj
    · exact (Finset.mem_filter.mp (hIW hb')).2.2.2.1
    · exact fun h => huv_nonadj h.symm
    · exact (hab rfl).elim
    · exact (Finset.mem_filter.mp (hIW hb')).2.2.2.2
    · exact fun h => (Finset.mem_filter.mp (hIW ha')).2.2.2.1 h.symm
    · exact fun h => (Finset.mem_filter.mp (hIW ha')).2.2.2.2 h.symm
    · exact hI_ind ha' hb' hab
  have hle := card_le_subIndepNum_of_subset hins_U hins_ind
  rw [Finset.card_insert_of_notMem hu_not_vI, Finset.card_insert_of_notMem hv_not_I, hI_eq] at hle
  omega

/-- **Wagon / Dual-Bridge Complete-Pair / `(1 / 6)`-Linear Strict Double-Drop Dichotomy**:
For every single-forbidden `C_6`-free graph `G` (`InducedFree (cycleGraph 6) G`) and every finite
vertex subset `U` with `74 ≤ U.card`, **at least one** of the following three structural
alternatives holds (with **zero single-drop `+ 1` bottleneck**, even on `5`-hole-free subcores):
1. **Wagon `2K_2`-Free Quadratic Clique Regime**: `¬ HasInducedTwoK2 G U` and
   `2 * U.card ≤ subCliqueNum G U * (subCliqueNum G U + 1) * subIndepNum G U`.
2. **Balanced `(1 / 8)`-Linear Complete Pair**: one of the two opposite cross-bridge pairs of an
   induced `2K_2` yields `A ⊆ U`, `B ⊆ U` with `U.card ≤ 8 * A.card`, `U.card ≤ 8 * B.card`, and
   `IsCompletePair G A B`.
3. **`(1 / 6)`-Linear Strict Double-Drop (`ω - 2` or `α - 2`)**: `U` contains `Z ⊆ U` with
   `U.card ≤ 6 * Z.card` and either `subCliqueNum G Z + 2 ≤ subCliqueNum G U` or
   `subIndepNum G Z + 2 ≤ subIndepNum G U`.
(Note: the density constant `1 / 6` genuinely requires `InducedFree (cycleGraph 6) G`; in general
graphs, 6 equal fibers over an induced `2K_2` with impure cross-bridges have max zone size `< |U| / 6`.) -/
theorem wagon_or_completePair_or_sixth_double_drop_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} (hU74 : 74 ≤ U.card) :
    (¬ HasInducedTwoK2 G U ∧
      2 * U.card ≤ subCliqueNum G U * (subCliqueNum G U + 1) * subIndepNum G U) ∨
    (∃ A ⊆ U, ∃ B ⊆ U,
      U.card ≤ 8 * A.card ∧ U.card ≤ 8 * B.card ∧ IsCompletePair G A B) ∨
    (∃ Z ⊆ U, U.card ≤ 6 * Z.card ∧
      (subCliqueNum G Z + 2 ≤ subCliqueNum G U ∨
       subIndepNum G Z + 2 ≤ subIndepNum G U)) := by
  by_cases h2k2 : HasInducedTwoK2 G U
  · obtain ⟨a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, hab₁, hab₂, ha₁a₂, ha₁b₂, hb₁a₂, hb₁b₂⟩ := h2k2
    have hne_a1a2 : a₁ ≠ a₂ := fun heq => ha₁b₂ (heq ▸ hab₂)
    have hne_a1b2 : a₁ ≠ b₂ := fun heq => ha₁a₂ (heq ▸ hab₂.symm)
    have hne_b1a2 : b₁ ≠ a₂ := fun heq => hb₁b₂ (heq ▸ hab₂)
    have hne_b1b2 : b₁ ≠ b₂ := fun heq => hb₁a₂ (heq ▸ hab₂.symm)
    let Q : Finset V := {a₁, b₁, a₂, b₂}
    have hQ_card : Q.card ≤ 4 := by
      dsimp only [Q]
      have c1 := Finset.card_insert_le a₁ ({b₁, a₂, b₂} : Finset V)
      have c2 := Finset.card_insert_le b₁ ({a₂, b₂} : Finset V)
      have c3 := Finset.card_insert_le a₂ ({b₂} : Finset V)
      rw [Finset.card_singleton] at c3
      omega
    let F₀₁₀₁ := U.filter (fun x =>
      x ∉ Q ∧ G.Adj x b₁ ∧ G.Adj x b₂ ∧ ¬ G.Adj x a₁ ∧ ¬ G.Adj x a₂)
    let F₁₀₁₀ := U.filter (fun y =>
      y ∉ Q ∧ G.Adj y a₁ ∧ G.Adj y a₂ ∧ ¬ G.Adj y b₁ ∧ ¬ G.Adj y b₂)
    let F₀₁₁₀ := U.filter (fun x =>
      x ∉ Q ∧ G.Adj x b₁ ∧ G.Adj x a₂ ∧ ¬ G.Adj x a₁ ∧ ¬ G.Adj x b₂)
    let F₁₀₀₁ := U.filter (fun y =>
      y ∉ Q ∧ G.Adj y a₁ ∧ G.Adj y b₂ ∧ ¬ G.Adj y b₁ ∧ ¬ G.Adj y a₂)
    obtain ⟨hcomp12, hcomp34⟩ :=
      isCompletePair_both_crossBridges_of_induced_twoK2_of_inducedFree_cycleGraph_six
        hfree hab₁ hab₂ ha₁a₂ ha₁b₂ hb₁a₂ hb₁b₂ U
    by_cases hbal12 : U.card ≤ 8 * F₀₁₀₁.card ∧ U.card ≤ 8 * F₁₀₁₀.card
    · exact Or.inr (Or.inl ⟨F₀₁₀₁, Finset.filter_subset _ U, F₁₀₁₀, Finset.filter_subset _ U,
        hbal12.1, hbal12.2, hcomp12⟩)
    · by_cases hbal34 : U.card ≤ 8 * F₀₁₁₀.card ∧ U.card ≤ 8 * F₁₀₀₁.card
      · exact Or.inr (Or.inl ⟨F₀₁₁₀, Finset.filter_subset _ U, F₁₀₀₁, Finset.filter_subset _ U,
          hbal34.1, hbal34.2, hcomp34⟩)
      · right; right
        let T₁ : Finset V := U.filter (fun z => G.Adj z a₁ ∧ G.Adj z b₁)
        let T₂ : Finset V := U.filter (fun z => G.Adj z a₂ ∧ G.Adj z b₂)
        let W₁ : Finset V := U.filter (fun z => z ∉ Q ∧ ¬ G.Adj z a₁ ∧ ¬ G.Adj z a₂)
        let W₂ : Finset V := U.filter (fun z => z ∉ Q ∧ ¬ G.Adj z a₁ ∧ ¬ G.Adj z b₂)
        let W₃ : Finset V := U.filter (fun z => z ∉ Q ∧ ¬ G.Adj z b₁ ∧ ¬ G.Adj z a₂)
        let W₄ : Finset V := U.filter (fun z => z ∉ Q ∧ ¬ G.Adj z b₁ ∧ ¬ G.Adj z b₂)
        have hW_drop : ∀ {u v : V}, u ∈ U → v ∈ U → u ∈ Q → v ∈ Q → u ≠ v → ¬ G.Adj u v →
            subIndepNum G (U.filter (fun z => z ∉ Q ∧ ¬ G.Adj z u ∧ ¬ G.Adj z v)) + 2 ≤
              subIndepNum G U := by
          intro u v hu hv huQ hvQ hne hnon
          have hsub : U.filter (fun z => z ∉ Q ∧ ¬ G.Adj z u ∧ ¬ G.Adj z v) ⊆
              U.filter (fun z => z ≠ u ∧ z ≠ v ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z) := by
            intro z hz
            obtain ⟨hzU, hzQ, h1, h2⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr
              ⟨hzU, ⟨fun heq => hzQ (heq ▸ huQ), fun heq => hzQ (heq ▸ hvQ),
                fun h => h1 h.symm, fun h => h2 h.symm⟩⟩
          exact (Nat.add_le_add_right (subIndepNum_mono hsub) 2).trans
            (subIndepNum_add_two_le_of_common_nonneighbors_nonedge G hu hv hne hnon)
        have ha₁Q : a₁ ∈ Q := by simp [Q]
        have hb₁Q : b₁ ∈ Q := by simp [Q]
        have ha₂Q : a₂ ∈ Q := by simp [Q]
        have hb₂Q : b₂ ∈ Q := by simp [Q]
        by_cases hT1 : U.card ≤ 6 * T₁.card
        · exact ⟨T₁, Finset.filter_subset _ U, hT1,
            Or.inl (subCliqueNum_add_two_le_of_common_neighbors_edge G ha₁ hb₁ hab₁)⟩
        · by_cases hT2 : U.card ≤ 6 * T₂.card
          · exact ⟨T₂, Finset.filter_subset _ U, hT2,
              Or.inl (subCliqueNum_add_two_le_of_common_neighbors_edge G ha₂ hb₂ hab₂)⟩
          · by_cases hW1 : U.card ≤ 6 * W₁.card
            · exact ⟨W₁, Finset.filter_subset _ U, hW1,
                Or.inr (hW_drop ha₁ ha₂ ha₁Q ha₂Q hne_a1a2 ha₁a₂)⟩
            · by_cases hW4 : U.card ≤ 6 * W₄.card
              · exact ⟨W₄, Finset.filter_subset _ U, hW4,
                  Or.inr (hW_drop hb₁ hb₂ hb₁Q hb₂Q hne_b1b2 hb₁b₂)⟩
              · by_cases hF3 : U.card ≤ 8 * F₀₁₁₀.card
                · have hF4_lt : 8 * F₁₀₀₁.card < U.card := by omega
                  have hcov1 : U ⊆ Q ∪ (T₁ ∪ (T₂ ∪ (W₁ ∪ (W₄ ∪ (W₂ ∪ F₁₀₀₁))))) := by
                    intro z hzU
                    by_cases hzQ : z ∈ Q
                    · exact Finset.mem_union_left _ hzQ
                    · by_cases hzT1 : G.Adj z a₁ ∧ G.Adj z b₁
                      · exact Finset.mem_union_right _ (Finset.mem_union_left _
                          (Finset.mem_filter.mpr ⟨hzU, hzT1⟩))
                      · by_cases hzT2 : G.Adj z a₂ ∧ G.Adj z b₂
                        · exact Finset.mem_union_right _ (Finset.mem_union_right _
                            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzU, hzT2⟩)))
                        · by_cases hzW1 : ¬ G.Adj z a₁ ∧ ¬ G.Adj z a₂
                          · exact Finset.mem_union_right _ (Finset.mem_union_right _
                              (Finset.mem_union_right _ (Finset.mem_union_left _
                                (Finset.mem_filter.mpr ⟨hzU, hzQ, hzW1⟩))))
                          · by_cases hzW4 : ¬ G.Adj z b₁ ∧ ¬ G.Adj z b₂
                            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                                (Finset.mem_union_right _ (Finset.mem_union_right _
                                  (Finset.mem_union_left _
                                    (Finset.mem_filter.mpr ⟨hzU, hzQ, hzW4⟩)))))
                            · by_cases hzW2 : ¬ G.Adj z a₁ ∧ ¬ G.Adj z b₂
                              · exact Finset.mem_union_right _ (Finset.mem_union_right _
                                  (Finset.mem_union_right _ (Finset.mem_union_right _
                                    (Finset.mem_union_right _ (Finset.mem_union_left _
                                      (Finset.mem_filter.mpr ⟨hzU, hzQ, hzW2⟩))))))
                              · have ha1z : G.Adj z a₁ := by
                                  by_contra hna1
                                  by_cases ha2 : G.Adj z a₂
                                  · exact hzW2 ⟨hna1, fun hb2 => hzT2 ⟨ha2, hb2⟩⟩
                                  · exact hzW1 ⟨hna1, ha2⟩
                                have hnb1z : ¬ G.Adj z b₁ := fun hb1 => hzT1 ⟨ha1z, hb1⟩
                                have hb2z : G.Adj z b₂ := by
                                  by_contra hnb2
                                  exact hzW4 ⟨hnb1z, hnb2⟩
                                have hna2z : ¬ G.Adj z a₂ := fun ha2 => hzT2 ⟨ha2, hb2z⟩
                                exact Finset.mem_union_right _ (Finset.mem_union_right _
                                  (Finset.mem_union_right _ (Finset.mem_union_right _
                                    (Finset.mem_union_right _ (Finset.mem_union_right _
                                      (Finset.mem_filter.mpr
                                        ⟨hzU, hzQ, ha1z, hb2z, hnb1z, hna2z⟩))))))
                  have hsum1 : U.card ≤
                      Q.card + T₁.card + T₂.card + W₁.card + W₄.card + W₂.card + F₁₀₀₁.card := by
                    have c0 := (Finset.card_le_card hcov1).trans (Finset.card_union_le Q _)
                    have c1 := Finset.card_union_le T₁ (T₂ ∪ (W₁ ∪ (W₄ ∪ (W₂ ∪ F₁₀₀₁))))
                    have c2 := Finset.card_union_le T₂ (W₁ ∪ (W₄ ∪ (W₂ ∪ F₁₀₀₁)))
                    have c3 := Finset.card_union_le W₁ (W₄ ∪ (W₂ ∪ F₁₀₀₁))
                    have c4 := Finset.card_union_le W₄ (W₂ ∪ F₁₀₀₁)
                    have c5 := Finset.card_union_le W₂ F₁₀₀₁
                    omega
                  have hW2 : U.card ≤ 6 * W₂.card := by omega
                  exact ⟨W₂, Finset.filter_subset _ U, hW2,
                    Or.inr (hW_drop ha₁ hb₂ ha₁Q hb₂Q hne_a1b2 ha₁b₂)⟩
                · have hF3_lt : 8 * F₀₁₁₀.card < U.card := by omega
                  have hcov2 : U ⊆ Q ∪ (T₁ ∪ (T₂ ∪ (W₁ ∪ (W₄ ∪ (W₃ ∪ F₀₁₁₀))))) := by
                    intro z hzU
                    by_cases hzQ : z ∈ Q
                    · exact Finset.mem_union_left _ hzQ
                    · by_cases hzT1 : G.Adj z a₁ ∧ G.Adj z b₁
                      · exact Finset.mem_union_right _ (Finset.mem_union_left _
                          (Finset.mem_filter.mpr ⟨hzU, hzT1⟩))
                      · by_cases hzT2 : G.Adj z a₂ ∧ G.Adj z b₂
                        · exact Finset.mem_union_right _ (Finset.mem_union_right _
                            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzU, hzT2⟩)))
                        · by_cases hzW1 : ¬ G.Adj z a₁ ∧ ¬ G.Adj z a₂
                          · exact Finset.mem_union_right _ (Finset.mem_union_right _
                              (Finset.mem_union_right _ (Finset.mem_union_left _
                                (Finset.mem_filter.mpr ⟨hzU, hzQ, hzW1⟩))))
                          · by_cases hzW4 : ¬ G.Adj z b₁ ∧ ¬ G.Adj z b₂
                            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                                (Finset.mem_union_right _ (Finset.mem_union_right _
                                  (Finset.mem_union_left _
                                    (Finset.mem_filter.mpr ⟨hzU, hzQ, hzW4⟩)))))
                            · by_cases hzW3 : ¬ G.Adj z b₁ ∧ ¬ G.Adj z a₂
                              · exact Finset.mem_union_right _ (Finset.mem_union_right _
                                  (Finset.mem_union_right _ (Finset.mem_union_right _
                                    (Finset.mem_union_right _ (Finset.mem_union_left _
                                      (Finset.mem_filter.mpr ⟨hzU, hzQ, hzW3⟩))))))
                              · have hb1z : G.Adj z b₁ := by
                                  by_contra hnb1
                                  by_cases ha2 : G.Adj z a₂
                                  · exact hzW4 ⟨hnb1, fun hb2 => hzT2 ⟨ha2, hb2⟩⟩
                                  · exact hzW3 ⟨hnb1, ha2⟩
                                have hna1z : ¬ G.Adj z a₁ := fun ha1 => hzT1 ⟨ha1, hb1z⟩
                                have ha2z : G.Adj z a₂ := by
                                  by_contra hna2
                                  exact hzW1 ⟨hna1z, hna2⟩
                                have hnb2z : ¬ G.Adj z b₂ := fun hb2 => hzT2 ⟨ha2z, hb2⟩
                                exact Finset.mem_union_right _ (Finset.mem_union_right _
                                  (Finset.mem_union_right _ (Finset.mem_union_right _
                                    (Finset.mem_union_right _ (Finset.mem_union_right _
                                      (Finset.mem_filter.mpr
                                        ⟨hzU, hzQ, hb1z, ha2z, hna1z, hnb2z⟩))))))
                  have hsum2 : U.card ≤
                      Q.card + T₁.card + T₂.card + W₁.card + W₄.card + W₃.card + F₀₁₁₀.card := by
                    have c0 := (Finset.card_le_card hcov2).trans (Finset.card_union_le Q _)
                    have c1 := Finset.card_union_le T₁ (T₂ ∪ (W₁ ∪ (W₄ ∪ (W₃ ∪ F₀₁₁₀))))
                    have c2 := Finset.card_union_le T₂ (W₁ ∪ (W₄ ∪ (W₃ ∪ F₀₁₁₀)))
                    have c3 := Finset.card_union_le W₁ (W₄ ∪ (W₃ ∪ F₀₁₁₀))
                    have c4 := Finset.card_union_le W₄ (W₃ ∪ F₀₁₁₀)
                    have c5 := Finset.card_union_le W₃ F₀₁₁₀
                    omega
                  have hW3 : U.card ≤ 6 * W₃.card := by omega
                  exact ⟨W₃, Finset.filter_subset _ U, hW3,
                    Or.inr (hW_drop hb₁ ha₂ hb₁Q ha₂Q hne_b1a2 hb₁a₂)⟩
  · exact Or.inl ⟨h2k2,
      two_mul_card_le_subCliqueNum_mul_succ_mul_subIndepNum_of_not_hasInducedTwoK2 G h2k2⟩

/-- **`t`-Step Iterated Wagon / Dual-Bridge Complete-Pair / `(1 / 6)`-Double-Drop Decomposition**:
Iterating `wagon_or_completePair_or_sixth_double_drop_of_inducedFree_cycleGraph_six` for `t` steps
from any `U₀` in a single-forbidden `C_6`-free graph `G` yields **at least one** of:
1. A bounded subcore `U ⊆ U₀` (`U.card < 74`) of density `U₀.card ≤ 6 ^ s * U.card` (`s ≤ t`),
2. A `2K_2`-free Wagon subcore `U ⊆ U₀` (`U₀.card ≤ 6 ^ s * U.card`, `s ≤ t`) satisfying
   `2 * U.card ≤ subCliqueNum G U * (subCliqueNum G U + 1) * subIndepNum G U`,
3. An explicit `(1 / 8)`-balanced **complete pair** `(A, B)` inside a `6⁻ˢ`-dense subcore `U ⊆ U₀`
   (`s < t`), or
4. A `6⁻ᵗ`-dense subcore `U ⊆ U₀` whose total homogeneous capacity `ω(U) + α(U)` has dropped by at
   least `2 * t` (`subCliqueNum G U + subIndepNum G U + 2 * t ≤ subCliqueNum G U₀ + subIndepNum G U₀`). -/
theorem iterated_wagon_or_completePair_or_sixth_double_drop_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    (U₀ : Finset V) (t : ℕ) :
    (∃ U ⊆ U₀, ∃ s ≤ t, U₀.card ≤ 6 ^ s * U.card ∧ U.card < 74) ∨
    (∃ U ⊆ U₀, ∃ s ≤ t, U₀.card ≤ 6 ^ s * U.card ∧ ¬ HasInducedTwoK2 G U ∧
      2 * U.card ≤ subCliqueNum G U * (subCliqueNum G U + 1) * subIndepNum G U) ∨
    (∃ U ⊆ U₀, ∃ s < t, U₀.card ≤ 6 ^ s * U.card ∧
      ∃ A ⊆ U, ∃ B ⊆ U, U.card ≤ 8 * A.card ∧ U.card ≤ 8 * B.card ∧ IsCompletePair G A B) ∨
    (∃ U ⊆ U₀, U₀.card ≤ 6 ^ t * U.card ∧
      subCliqueNum G U + subIndepNum G U + 2 * t ≤ subCliqueNum G U₀ + subIndepNum G U₀) := by
  induction t with
  | zero =>
    exact Or.inr (Or.inr (Or.inr ⟨U₀, Finset.Subset.refl _, by simp, by simp⟩))
  | succ t ih =>
    rcases ih with ⟨U, hUU₀, s, hst, hcard, hlt74⟩ |
        ⟨U, hUU₀, s, hst, hcard, hno2k2, hwagon⟩ |
        ⟨U, hUU₀, s, hst, hcard, A, hAU, B, hBU, hA8, hB8, hcomp⟩ |
        ⟨U, hUU₀, hcard, hdrop⟩
    · exact Or.inl ⟨U, hUU₀, s, Nat.le_succ_of_le hst, hcard, hlt74⟩
    · exact Or.inr (Or.inl ⟨U, hUU₀, s, Nat.le_succ_of_le hst, hcard, hno2k2, hwagon⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨U, hUU₀, s, Nat.lt_succ_of_lt hst, hcard, A, hAU, B, hBU, hA8, hB8, hcomp⟩))
    · by_cases hlt74 : U.card < 74
      · exact Or.inl ⟨U, hUU₀, t, Nat.le_succ t, hcard, hlt74⟩
      · rcases wagon_or_completePair_or_sixth_double_drop_of_inducedFree_cycleGraph_six
            hfree (not_lt.mp hlt74) with
          ⟨hno2k2, hwagon⟩ | ⟨A, hAU, B, hBU, hA8, hB8, hcomp⟩ | ⟨Z, hZU, hUZ, hZdrop⟩
        · exact Or.inr (Or.inl ⟨U, hUU₀, t, Nat.le_succ t, hcard, hno2k2, hwagon⟩)
        · exact Or.inr (Or.inr (Or.inl
            ⟨U, hUU₀, t, Nat.lt_succ_self t, hcard, A, hAU, B, hBU, hA8, hB8, hcomp⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨Z, hZU.trans hUU₀, ?_, ?_⟩))
          · calc
              U₀.card ≤ 6 ^ t * U.card := hcard
              _ ≤ 6 ^ t * (6 * Z.card) := Nat.mul_le_mul_left _ hUZ
              _ = 6 ^ (t + 1) * Z.card := by rw [pow_succ]; ring
          · have hcl_mono : subCliqueNum G Z ≤ subCliqueNum G U := subCliqueNum_mono hZU
            have hind_mono : subIndepNum G Z ≤ subIndepNum G U := subIndepNum_mono hZU
            rcases hZdrop with hcl2 | hind2 <;> omega

/-! ## Part 3: Forced Co-Sparse Rödl Orientation & Sharpened `2K_2 ∧ C_4` Core Reduction -/

/-- Constructive greedy clique extraction on a co-sparse finite vertex subset `S`: if `1 ≤ D` and
every `u ∈ S` has strictly fewer than `D` non-neighbors inside `S`, then `S` contains a clique
`C ⊆ S` with `S.card ≤ C.card * D`. -/
theorem exists_clique_subset_of_nondeg_lt {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {D : ℕ} (hD : 1 ≤ D)
    (hnondeg : ∀ u ∈ S, (S.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card < D) :
    ∃ C : Finset V, C ⊆ S ∧ G.IsClique (C : Set V) ∧ S.card ≤ C.card * D := by
  classical
  have hdeg_compl : ∀ u ∈ S, (S.filter (fun v => Gᶜ.Adj u v)).card < D := by
    intro u hu
    have hfilt : S.filter (fun v => Gᶜ.Adj u v) =
        S.filter (fun v => u ≠ v ∧ ¬ G.Adj u v) := by
      ext v
      simp [compl_adj]
    rw [hfilt]
    exact hnondeg u hu
  obtain ⟨C, hCS, hC_ind_c, hSC⟩ := exists_indepSet_subset_of_deg_lt Gᶜ S hD hdeg_compl
  have hC_cl : G.IsClique (C : Set V) := by
    rwa [isIndepSet_compl] at hC_ind_c
  exact ⟨C, hCS, hC_cl, hSC⟩

/-- **Forced Co-Sparse Orientation & Polynomial Clique Extraction on Bounded-Independence Cores**:
Let `U` satisfy `subIndepNum G U ≤ a`. Whenever `S ⊆ U` is an `ε`-restricted Rödl subset
(`IsRestrictedSubgraph G ε S`, `0 < ε`) with `2 * ε * (a : ℝ) ≤ 1` and `2 * a < S.card`, the
`ε`-sparse alternative is impossible: `S` is **forced to be `ε`-co-sparse** and explicitly contains
a **clique** `C ⊆ S` of size `min (S.card : ℝ) (1 / (2 * ε)) ≤ (C.card : ℝ)`. -/
theorem coSparse_and_clique_of_isRestrictedSubgraph_of_subIndepNum_le
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U S : Finset V} (hSU : S ⊆ U) {a : ℕ} (hα : subIndepNum G U ≤ a)
    {ε : ℝ} (hε : 0 < ε) (h2εa : 2 * ε * (a : ℝ) ≤ 1) (h2aS : 2 * a < S.card)
    (hrest : IsRestrictedSubgraph G ε S) :
    (∀ u ∈ S, ((S.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card : ℝ) < ε * (S.card : ℝ)) ∧
    ∃ C ⊆ S, G.IsClique (C : Set V) ∧ min (S.card : ℝ) (1 / (2 * ε)) ≤ (C.card : ℝ) := by
  let D : ℕ := Nat.floor (ε * (S.card : ℝ)) + 1
  have hD_ge1 : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have hS_pos_nat : 0 < S.card := by omega
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos_nat
  have hεS_nn : 0 ≤ ε * (S.card : ℝ) := by positivity
  have hD_le : (D : ℝ) ≤ ε * (S.card : ℝ) + 1 := by
    dsimp only [D]
    push_cast
    linarith [Nat.floor_le hεS_nn]
  have hlt_D : ∀ m : ℕ, (m : ℝ) < ε * (S.card : ℝ) → m < D :=
    fun _ hm => Nat.lt_succ_of_le (Nat.le_floor hm.le)
  rcases hrest with hsparseG | hsparseGc
  · exfalso
    obtain ⟨I, hIS, hI_ind, hSI⟩ := exists_indepSet_subset_of_deg_lt G S hD_ge1
      (fun u hu => hlt_D _ (hsparseG u hu))
    have hI_le_a : I.card ≤ a :=
      (card_le_subIndepNum_of_subset (hIS.trans hSU) hI_ind).trans hα
    have hSI_a : S.card ≤ a * D := hSI.trans (Nat.mul_le_mul_right D hI_le_a)
    have hSI_r : (S.card : ℝ) ≤ (a : ℝ) * (D : ℝ) := by exact_mod_cast hSI_a
    have h2a_lt_r : 2 * (a : ℝ) < (S.card : ℝ) := by exact_mod_cast h2aS
    have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hmul : (S.card : ℝ) ≤ (a : ℝ) * (ε * (S.card : ℝ) + 1) :=
      hSI_r.trans (mul_le_mul_of_nonneg_left hD_le ha_nn)
    nlinarith
  · refine ⟨hsparseGc, ?_⟩
    obtain ⟨C, hCS, hC_cl, hSC⟩ := exists_clique_subset_of_nondeg_lt G S hD_ge1
      (fun u hu => hlt_D _ (hsparseGc u hu))
    refine ⟨C, hCS, hC_cl, ?_⟩
    have hSC_r : (S.card : ℝ) ≤ (C.card : ℝ) * (D : ℝ) := by exact_mod_cast hSC
    by_cases hlt1 : ε * (S.card : ℝ) < 1
    · have hfl0 : Nat.floor (ε * (S.card : ℝ)) = 0 := (Nat.floor_eq_zero).mpr hlt1
      have hD1 : D = 1 := by dsimp only [D]; omega
      rw [hD1, Nat.cast_one, mul_one] at hSC_r
      exact (min_le_left _ _).trans hSC_r
    · have hge1 : 1 ≤ ε * (S.card : ℝ) := not_lt.mp hlt1
      have hD_2 : (D : ℝ) ≤ 2 * (ε * (S.card : ℝ)) := by linarith
      have hmul : (S.card : ℝ) ≤ (C.card : ℝ) * (2 * (ε * (S.card : ℝ))) :=
        hSC_r.trans (mul_le_mul_of_nonneg_left hD_2 (Nat.cast_nonneg _))
      have hdiv : 1 / (2 * ε) ≤ (C.card : ℝ) := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * ε)]
        nlinarith
      exact (min_le_right _ _).trans hdiv

/-- **Polynomial Clique Extraction on `2K_2`-Free Sub-`m ^ δ` Independence Cores**:
Every `m`-vertex `2K_2`-free graph `H` (`1 ≤ m`, `¬ HasInducedTwoK2 H Finset.univ`) whose
independence number satisfies `(H.indepNum : ℝ) ≤ (m : ℝ) ^ δ` contains a clique of size at least
`(m : ℝ) ^ ((1 - δ) / 2)`. -/
theorem cliqueNum_ge_rpow_of_not_hasInducedTwoK2_of_indepNum_le
    {m : ℕ} (hm : 1 ≤ m) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {δ : ℝ} (hind : (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ)
    (hno2k2 : ¬ HasInducedTwoK2 H (Finset.univ : Finset (Fin m))) :
    (m : ℝ) ^ ((1 - δ) / 2) ≤ (H.cliqueNum : ℝ) := by
  have hw := two_mul_card_le_subCliqueNum_mul_succ_mul_subIndepNum_of_not_hasInducedTwoK2 H hno2k2
  rw [Finset.card_univ, Fintype.card_fin] at hw
  have hcl_le : subCliqueNum H Finset.univ ≤ H.cliqueNum :=
    subCliqueNum_le_cliqueNum H Finset.univ
  have hind_le : subIndepNum H Finset.univ ≤ H.indepNum :=
    subIndepNum_le_indepNum H Finset.univ
  have hcl_ge1 : 1 ≤ H.cliqueNum := by
    let v₀ : Fin m := ⟨0, by omega⟩
    have hcl0 : H.IsClique (({v₀} : Finset (Fin m)) : Set (Fin m)) := by simp
    simpa using card_le_cliqueNum_of_isClique hcl0
  have hm_le : m ≤ H.cliqueNum ^ 2 * H.indepNum := by
    have h1 : subCliqueNum H Finset.univ * (subCliqueNum H Finset.univ + 1) ≤
        H.cliqueNum * (2 * H.cliqueNum) :=
      Nat.mul_le_mul hcl_le (by omega)
    have h2 : subCliqueNum H Finset.univ * (subCliqueNum H Finset.univ + 1) *
        subIndepNum H Finset.univ ≤ (H.cliqueNum * (2 * H.cliqueNum)) * H.indepNum :=
      Nat.mul_le_mul h1 hind_le
    have h3 : 2 * m ≤ 2 * (H.cliqueNum ^ 2 * H.indepNum) := by
      calc
        2 * m ≤ (H.cliqueNum * (2 * H.cliqueNum)) * H.indepNum := hw.trans h2
        _ = 2 * (H.cliqueNum ^ 2 * H.indepNum) := by ring
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : (m : ℝ) ≤ ((H.cliqueNum : ℝ) ^ (2 : ℕ)) * (H.indepNum : ℝ) := by
    exact_mod_cast hm_le
  have hr2 : (m : ℝ) ≤ ((H.cliqueNum : ℝ) ^ (2 : ℕ)) * (m : ℝ) ^ δ :=
    hr1.trans (mul_le_mul_of_nonneg_left hind (by positivity))
  have hsplit : (m : ℝ) = (m : ℝ) ^ (1 - δ) * (m : ℝ) ^ δ := by
    rw [← Real.rpow_add hm_pos]
    ring_nf
    exact (Real.rpow_one (m : ℝ)).symm
  have hmδ_pos : (0 : ℝ) < (m : ℝ) ^ δ := Real.rpow_pos_of_pos hm_pos δ
  have hsq_ge : (m : ℝ) ^ (1 - δ) ≤ (H.cliqueNum : ℝ) ^ (2 : ℝ) := by
    have hmul : (m : ℝ) ^ (1 - δ) * (m : ℝ) ^ δ ≤
        ((H.cliqueNum : ℝ) ^ (2 : ℕ)) * (m : ℝ) ^ δ := by
      rwa [← hsplit]
    have hnat : (m : ℝ) ^ (1 - δ) ≤ (H.cliqueNum : ℝ) ^ (2 : ℕ) :=
      le_of_mul_le_mul_right hmul hmδ_pos
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hnat
  have hrpow := Real.rpow_le_rpow (by positivity) hsq_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul hm_pos.le, ← Real.rpow_mul (Nat.cast_nonneg H.cliqueNum)] at hrpow
  have hexp : (1 - δ) * (1 / 2 : ℝ) = (1 - δ) / 2 := by ring
  rw [hexp] at hrpow
  norm_num at hrpow
  exact hrpow

/-- **Polynomial Clique Extraction on `C_4`-Free Sub-`m ^ δ` Independence Cores**:
Every `m`-vertex `C_4`-free graph `H` (`1 ≤ m`, `InducedFree (cycleGraph 4) H`) whose independence
number satisfies `(H.indepNum : ℝ) ≤ (m : ℝ) ^ δ` contains a clique of size at least
`(m : ℝ) ^ (1 - 2 * δ)`. -/
theorem cliqueNum_ge_rpow_of_inducedFree_cycleGraph_four_of_indepNum_le
    {m : ℕ} (hm : 1 ≤ m) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {δ : ℝ} (hind : (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ)
    (hfree4 : InducedFree (cycleGraph 4) H) :
    (m : ℝ) ^ (1 - 2 * δ) ≤ (H.cliqueNum : ℝ) := by
  have hw := two_mul_card_le_subIndepNum_mul_succ_mul_subCliqueNum_of_inducedFree_cycleGraph_four
    H (U := (Finset.univ : Finset (Fin m))) (inducedFree_induceFinGraph hfree4 Finset.univ)
  rw [Finset.card_univ, Fintype.card_fin] at hw
  have hcl_le : subCliqueNum H Finset.univ ≤ H.cliqueNum :=
    subCliqueNum_le_cliqueNum H Finset.univ
  have hind_le : subIndepNum H Finset.univ ≤ H.indepNum :=
    subIndepNum_le_indepNum H Finset.univ
  have hind_ge1 : 1 ≤ H.indepNum := by
    let v₀ : Fin m := ⟨0, by omega⟩
    have hind0 : H.IsIndepSet (({v₀} : Finset (Fin m)) : Set (Fin m)) := by simp
    simpa using card_le_indepNum_of_isIndepSet hind0
  have hm_le : m ≤ H.indepNum ^ 2 * H.cliqueNum := by
    have h1 : subIndepNum H Finset.univ * (subIndepNum H Finset.univ + 1) ≤
        H.indepNum * (2 * H.indepNum) :=
      Nat.mul_le_mul hind_le (by omega)
    have h2 : subIndepNum H Finset.univ * (subIndepNum H Finset.univ + 1) *
        subCliqueNum H Finset.univ ≤ (H.indepNum * (2 * H.indepNum)) * H.cliqueNum :=
      Nat.mul_le_mul h1 hcl_le
    have h3 : 2 * m ≤ 2 * (H.indepNum ^ 2 * H.cliqueNum) := by
      calc
        2 * m ≤ (H.indepNum * (2 * H.indepNum)) * H.cliqueNum := hw.trans h2
        _ = 2 * (H.indepNum ^ 2 * H.cliqueNum) := by ring
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : (m : ℝ) ≤ ((H.indepNum : ℝ) ^ (2 : ℕ)) * (H.cliqueNum : ℝ) := by
    exact_mod_cast hm_le
  have ha2_le : ((H.indepNum : ℝ) ^ (2 : ℕ)) ≤ (m : ℝ) ^ (2 * δ) := by
    calc
      ((H.indepNum : ℝ) ^ (2 : ℕ)) ≤ ((m : ℝ) ^ δ) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hind 2
      _ = ((m : ℝ) ^ δ) ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ = (m : ℝ) ^ (2 * δ) := by rw [← Real.rpow_mul hm_pos.le]; ring_nf
  have hr2 : (m : ℝ) ≤ (m : ℝ) ^ (2 * δ) * (H.cliqueNum : ℝ) :=
    hr1.trans (mul_le_mul_of_nonneg_right ha2_le (Nat.cast_nonneg _))
  have hsplit : (m : ℝ) = (m : ℝ) ^ (2 * δ) * (m : ℝ) ^ (1 - 2 * δ) := by
    rw [← Real.rpow_add hm_pos]
    ring_nf
    exact (Real.rpow_one (m : ℝ)).symm
  have hm2δ_pos : (0 : ℝ) < (m : ℝ) ^ (2 * δ) := Real.rpow_pos_of_pos hm_pos (2 * δ)
  have hmul : (m : ℝ) ^ (2 * δ) * (m : ℝ) ^ (1 - 2 * δ) ≤
      (m : ℝ) ^ (2 * δ) * (H.cliqueNum : ℝ) := by
    rwa [← hsplit]
  exact le_of_mul_le_mul_left hmul hm2δ_pos

/-- **Sharpened `P_4 ∧ 2K_2 ∧ C_4` High-Density Core Reduction for `HasErdosHajnalProperty (cycleGraph 6)`**:
Let `0 < δ < 1 / 2` be arbitrarily small (e.g. `δ = 10⁻¹⁰⁰`). If there exist `c₀ > 0` and
`M₀ : ℕ` such that every `m`-vertex single-forbidden `C_6`-free graph `H` (`M₀ ≤ m`) satisfying:
1. `(H.indepNum : ℝ) ≤ (m : ℝ) ^ δ`,
2. `H` admits no `(1 / 8)`-linear pure pair,
3. `HasInducedP4 H Finset.univ` (`H` contains an induced `P_4`),
4. `HasInducedTwoK2 H Finset.univ` (`H` contains an induced `2K_2`), **and**
5. `¬ InducedFree (cycleGraph 4) H` (`H` contains an induced `C_4`),
satisfies `(m : ℝ) ^ c₀ ≤ (homogNum H : ℝ)`, then **`HasErdosHajnalProperty (cycleGraph 6)` holds
unconditionally for all finite graphs**. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_twoK2_and_c4_core
    {δ c₀ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2) (hc₀ : 0 < c₀) {M₀ : ℕ}
    (hcore : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      M₀ ≤ m →
      InducedFree (cycleGraph 6) H →
      (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ →
      (¬ ∃ A B : Finset (Fin m),
        m ≤ 8 * A.card ∧ m ≤ 8 * B.card ∧ IsPurePair H A B) →
      HasInducedP4 H (Finset.univ : Finset (Fin m)) →
      HasInducedTwoK2 H (Finset.univ : Finset (Fin m)) →
      ¬ InducedFree (cycleGraph 4) H →
      (m : ℝ) ^ c₀ ≤ (homogNum H : ℝ)) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  let c₁ : ℝ := min c₀ (min ((1 - δ) / 2) (1 - 2 * δ))
  have hc₁_pos : 0 < c₁ :=
    lt_min hc₀ (lt_min (by linarith) (by linarith))
  refine hasErdosHajnalProperty_cycleGraph_six_of_purePairFree_subpolynomialIndep
    hδ_pos hc₁_pos (M₀ := max M₀ 2) ?_
  intro m H _ hM_le hfreeH hindH hnopureH
  have hM₀_le : M₀ ≤ m := (le_max_left M₀ 2).trans hM_le
  have hm_ge2 : 2 ≤ m := (le_max_right M₀ 2).trans hM_le
  have hm_ge1 : 1 ≤ m := by omega
  have hm_r_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
  have hp4 : HasInducedP4 H (Finset.univ : Finset (Fin m)) := by
    by_contra hnotp4
    obtain ⟨A, _, B, _, hA4, hB4, hpure⟩ :=
      exists_quarter_purePair_of_not_hasInducedP4 H
        (by simpa using hm_ge2) hnotp4
    rw [Finset.card_univ, Fintype.card_fin] at hA4 hB4
    exact hnopureH ⟨A, B, by omega, by omega, hpure⟩
  by_cases h2k2 : HasInducedTwoK2 H (Finset.univ : Finset (Fin m))
  · by_cases hfree4 : InducedFree (cycleGraph 4) H
    · have hcl := cliqueNum_ge_rpow_of_inducedFree_cycleGraph_four_of_indepNum_le
        hm_ge1 H hindH hfree4
      have hc₁_le : c₁ ≤ 1 - 2 * δ := (min_le_right _ _).trans (min_le_right _ _)
      exact (Real.rpow_le_rpow_of_exponent_le hm_r_ge1 hc₁_le).trans
        (hcl.trans (by exact_mod_cast le_max_left H.cliqueNum H.indepNum))
    · have hcore_val := hcore m H hM₀_le hfreeH hindH hnopureH hp4 h2k2 hfree4
      exact (Real.rpow_le_rpow_of_exponent_le hm_r_ge1 (min_le_left _ _)).trans hcore_val
  · have hcl := cliqueNum_ge_rpow_of_not_hasInducedTwoK2_of_indepNum_le
      hm_ge1 H hindH h2k2
    have hc₁_le : c₁ ≤ (1 - δ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact (Real.rpow_le_rpow_of_exponent_le hm_r_ge1 hc₁_le).trans
      (hcl.trans (by exact_mod_cast le_max_left H.cliqueNum H.indepNum))

/-! ## Part 4: `5`-Hole-Free Subcore Complete 4-Partite `2K_2` Blockade & `(1 / 5)`-Double-Drop -/

/-- In any `5`-hole-free subset `U` (`¬ HasInducedC5 G U`), two cross-bridge fibers sharing one
endpoint of an induced `2K_2` `({a₁ ~ b₁}, {a₂ ~ b₂})` in `U` (specifically `(a₁, a₂)`-bridges vs.
`(b₁, a₂)`-bridges) form an exact complete pair, because any non-edge `x ≁ y` closes the `5`-hole
`(a₁, b₁, y, a₂, x)`. -/
theorem isCompletePair_sharedBridge_of_induced_twoK2_of_not_hasInducedC5
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} (hno5 : ¬ HasInducedC5 G U)
    {a₁ b₁ a₂ b₂ : V} (ha₁ : a₁ ∈ U) (hb₁ : b₁ ∈ U) (ha₂ : a₂ ∈ U)
    (hab₁ : G.Adj a₁ b₁)
    (ha₁a₂ : ¬ G.Adj a₁ a₂) (hb₁a₂ : ¬ G.Adj b₁ a₂) :
    let Q : Finset V := {a₁, b₁, a₂, b₂}
    let F_aa := U.filter (fun x =>
      x ∉ Q ∧ G.Adj x a₁ ∧ G.Adj x a₂ ∧ ¬ G.Adj x b₁ ∧ ¬ G.Adj x b₂)
    let F_ba := U.filter (fun y =>
      y ∉ Q ∧ G.Adj y b₁ ∧ G.Adj y a₂ ∧ ¬ G.Adj y a₁ ∧ ¬ G.Adj y b₂)
    IsCompletePair G F_aa F_ba := by
  intro Q F_aa F_ba
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    exact (Finset.mem_filter.mp hz₂).2.2.2.2.1 (Finset.mem_filter.mp hz₁).2.2.1
  · intro x hx y hy
    by_contra hnot_xy
    obtain ⟨hxU, _, hxa₁, hxa₂, hxb₁, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyU, _, hyb₁, hya₂, hya₁, _⟩ := Finset.mem_filter.mp hy
    exact hno5 ⟨a₁, ha₁, b₁, hb₁, y, hyU, a₂, ha₂, x, hxU,
      hab₁, hyb₁.symm, hya₂, hxa₂.symm, hxa₁,
      fun h => hya₁ h.symm, ha₁a₂, hb₁a₂, fun h => hxb₁ h.symm, fun h => hnot_xy h.symm⟩

private theorem isCompletePair_symm {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (h : IsCompletePair G A B) : IsCompletePair G B A :=
  ⟨h.1.symm, fun b hb a ha => (h.2 a ha b hb).symm⟩

/-- **Complete 4-Partite `2K_2` Cross-Bridge Blockade on `5`-Hole-Free Subcores**:
Let `G` be single-forbidden `C_6`-free (`InducedFree (cycleGraph 6) G`) and let `U` be a
`5`-hole-free subset (`InducedFree (cycleGraph 5) (induceFinGraph G U)`). Around **every** induced
`2K_2` `({a₁ ~ b₁}, {a₂ ~ b₂})` in `U`, **all four** cross-bridge fibers
`![F₀₁₀₁, F₁₀₁₀, F₀₁₁₀, F₁₀₀₁]` are pairwise complete (`IsCompleteBlockade`): opposite pairs are
complete by `C_6`-freeness and adjacent pairs are complete by `C_5`-freeness. -/
theorem isCompleteBlockade_four_crossBridges_of_induced_twoK2_of_fiveHoleFree_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} (hfree5 : InducedFree (cycleGraph 5) (induceFinGraph G U))
    {a₁ b₁ a₂ b₂ : V} (ha₁ : a₁ ∈ U) (hb₁ : b₁ ∈ U) (ha₂ : a₂ ∈ U) (hb₂ : b₂ ∈ U)
    (hab₁ : G.Adj a₁ b₁) (hab₂ : G.Adj a₂ b₂)
    (ha₁a₂ : ¬ G.Adj a₁ a₂) (ha₁b₂ : ¬ G.Adj a₁ b₂)
    (hb₁a₂ : ¬ G.Adj b₁ a₂) (hb₁b₂ : ¬ G.Adj b₁ b₂) :
    let Q : Finset V := {a₁, b₁, a₂, b₂}
    let F₀₁₀₁ := U.filter (fun x =>
      x ∉ Q ∧ G.Adj x b₁ ∧ G.Adj x b₂ ∧ ¬ G.Adj x a₁ ∧ ¬ G.Adj x a₂)
    let F₁₀₁₀ := U.filter (fun y =>
      y ∉ Q ∧ G.Adj y a₁ ∧ G.Adj y a₂ ∧ ¬ G.Adj y b₁ ∧ ¬ G.Adj y b₂)
    let F₀₁₁₀ := U.filter (fun x =>
      x ∉ Q ∧ G.Adj x b₁ ∧ G.Adj x a₂ ∧ ¬ G.Adj x a₁ ∧ ¬ G.Adj x b₂)
    let F₁₀₀₁ := U.filter (fun y =>
      y ∉ Q ∧ G.Adj y a₁ ∧ G.Adj y b₂ ∧ ¬ G.Adj y b₁ ∧ ¬ G.Adj y a₂)
    let B : Fin 4 → Finset V := ![F₀₁₀₁, F₁₀₁₀, F₀₁₁₀, F₁₀₀₁]
    IsCompleteBlockade G B := by
  intro Q F₀₁₀₁ F₁₀₁₀ F₀₁₁₀ F₁₀₀₁ B
  have hno5 : ¬ HasInducedC5 G U := fun hc5 =>
    (hasInducedC5_iff_not_inducedFree_cycleGraph_five G U).mp hc5 hfree5
  obtain ⟨hc01, hc23⟩ :=
    isCompletePair_both_crossBridges_of_induced_twoK2_of_inducedFree_cycleGraph_six
      hfree hab₁ hab₂ ha₁a₂ ha₁b₂ hb₁a₂ hb₁b₂ U
  -- `hc12 : IsCompletePair G F₁₀₁₀ F₀₁₁₀`
  have hc12 : IsCompletePair G F₁₀₁₀ F₀₁₁₀ :=
    isCompletePair_sharedBridge_of_induced_twoK2_of_not_hasInducedC5
      hno5 ha₁ hb₁ ha₂ hab₁ ha₁a₂ hb₁a₂
  -- `hc30 : IsCompletePair G F₁₀₀₁ F₀₁₀₁` (swap `a₂ ↔ b₂`)
  have hc30 : IsCompletePair G F₁₀₀₁ F₀₁₀₁ := by
    have h := isCompletePair_sharedBridge_of_induced_twoK2_of_not_hasInducedC5
      (b₂ := a₂) hno5 ha₁ hb₁ hb₂ hab₁ ha₁b₂ hb₁b₂
    have hQ : ({a₁, b₁, b₂, a₂} : Finset V) = Q := by
      ext z; simp only [Q, Finset.mem_insert, Finset.mem_singleton]; tauto
    dsimp only at h
    rwa [hQ] at h
  -- `hc13 : IsCompletePair G F₁₀₁₀ F₁₀₀₁` (swap edges `(a₁, b₁) ↔ (a₂, b₂)`)
  have hc13 : IsCompletePair G F₁₀₁₀ F₁₀₀₁ := by
    have h := isCompletePair_sharedBridge_of_induced_twoK2_of_not_hasInducedC5
      (b₂ := b₁) hno5 ha₂ hb₂ ha₁ hab₂ (fun h => ha₁a₂ h.symm) (fun h => ha₁b₂ h.symm)
    have hF1 : U.filter (fun x =>
        x ∉ ({a₂, b₂, a₁, b₁} : Finset V) ∧ G.Adj x a₂ ∧ G.Adj x a₁ ∧ ¬ G.Adj x b₂ ∧ ¬ G.Adj x b₁) =
        F₁₀₁₀ := by
      ext z; simp only [F₁₀₁₀, Q, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hF3 : U.filter (fun y =>
        y ∉ ({a₂, b₂, a₁, b₁} : Finset V) ∧ G.Adj y b₂ ∧ G.Adj y a₁ ∧ ¬ G.Adj y a₂ ∧ ¬ G.Adj y b₁) =
        F₁₀₀₁ := by
      ext z; simp only [F₁₀₀₁, Q, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; tauto
    dsimp only at h
    rwa [hF1, hF3] at h
  -- `hc20 : IsCompletePair G F₀₁₁₀ F₀₁₀₁` (apply to `(a₂, b₂)` and `b₁`)
  have hc20 : IsCompletePair G F₀₁₁₀ F₀₁₀₁ := by
    have h := isCompletePair_sharedBridge_of_induced_twoK2_of_not_hasInducedC5
      (b₂ := a₁) hno5 ha₂ hb₂ hb₁ hab₂ (fun h => hb₁a₂ h.symm) (fun h => hb₁b₂ h.symm)
    have hF2 : U.filter (fun x =>
        x ∉ ({a₂, b₂, b₁, a₁} : Finset V) ∧ G.Adj x a₂ ∧ G.Adj x b₁ ∧ ¬ G.Adj x b₂ ∧ ¬ G.Adj x a₁) =
        F₀₁₁₀ := by
      ext z; simp only [F₀₁₁₀, Q, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hF0 : U.filter (fun y =>
        y ∉ ({a₂, b₂, b₁, a₁} : Finset V) ∧ G.Adj y b₂ ∧ G.Adj y b₁ ∧ ¬ G.Adj y a₂ ∧ ¬ G.Adj y a₁) =
        F₀₁₀₁ := by
      ext z; simp only [F₀₁₀₁, Q, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; tauto
    dsimp only at h
    rwa [hF2, hF0] at h
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · exact hc01
  · exact isCompletePair_symm hc20
  · exact isCompletePair_symm hc30
  · exact isCompletePair_symm hc01
  · exact hc12
  · exact hc13
  · exact hc20
  · exact isCompletePair_symm hc12
  · exact hc23
  · exact hc30
  · exact isCompletePair_symm hc13
  · exact isCompletePair_symm hc23

/-- **Upgraded `5`-Hole-Free Subcore Dichotomy: Wagon / 4-Bridge `(1 / 8)`-Complete Pair / `(1 / 5)`-Double-Drop**:
On every `5`-hole-free vertex subset `U` (`InducedFree (cycleGraph 5) (induceFinGraph G U)`) with
`42 ≤ U.card` of a single-forbidden `C_6`-free graph `G` (`InducedFree (cycleGraph 6) G`), **at least
one** of the following three upgraded structural alternatives holds:
1. **Wagon `2K_2`-Free Quadratic Clique Regime**: `¬ HasInducedTwoK2 G U` and
   `2 * U.card ≤ subCliqueNum G U * (subCliqueNum G U + 1) * subIndepNum G U`.
2. **Balanced `(1 / 8)`-Linear Complete Pair**: pairing `(F₀₁₀₁ ∪ F₁₀₁₀)` against `(F₀₁₁₀ ∪ F₁₀₀₁)`
   in the complete 4-partite cross-bridge blockade yields `A ⊆ U`, `B ⊆ U` with
   `U.card ≤ 8 * A.card`, `U.card ≤ 8 * B.card`, and `IsCompletePair G A B`.
3. **`(1 / 5)`-Linear Strict Double-Drop (`ω - 2` or `α - 2`)**: `U` contains `Z ⊆ U` with
   `U.card ≤ 5 * Z.card` and either `subCliqueNum G Z + 2 ≤ subCliqueNum G U` or
   `subIndepNum G Z + 2 ≤ subIndepNum G U`. -/
theorem fiveHoleFree_wagon_or_completePair_or_fifth_double_drop_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} (hfree5 : InducedFree (cycleGraph 5) (induceFinGraph G U))
    (hU42 : 42 ≤ U.card) :
    (¬ HasInducedTwoK2 G U ∧
      2 * U.card ≤ subCliqueNum G U * (subCliqueNum G U + 1) * subIndepNum G U) ∨
    (∃ A ⊆ U, ∃ B ⊆ U,
      U.card ≤ 8 * A.card ∧ U.card ≤ 8 * B.card ∧ IsCompletePair G A B) ∨
    (∃ Z ⊆ U, U.card ≤ 5 * Z.card ∧
      (subCliqueNum G Z + 2 ≤ subCliqueNum G U ∨
       subIndepNum G Z + 2 ≤ subIndepNum G U)) := by
  by_cases h2k2 : HasInducedTwoK2 G U
  · obtain ⟨a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, hab₁, hab₂, ha₁a₂, ha₁b₂, hb₁a₂, hb₁b₂⟩ := h2k2
    have hne_a1a2 : a₁ ≠ a₂ := fun heq => ha₁b₂ (heq ▸ hab₂)
    have hne_a1b2 : a₁ ≠ b₂ := fun heq => ha₁a₂ (heq ▸ hab₂.symm)
    have hne_b1a2 : b₁ ≠ a₂ := fun heq => hb₁b₂ (heq ▸ hab₂)
    have hne_b1b2 : b₁ ≠ b₂ := fun heq => hb₁a₂ (heq ▸ hab₂.symm)
    let Q : Finset V := {a₁, b₁, a₂, b₂}
    have hQ_card : Q.card ≤ 4 := by
      dsimp only [Q]
      have c1 := Finset.card_insert_le a₁ ({b₁, a₂, b₂} : Finset V)
      have c2 := Finset.card_insert_le b₁ ({a₂, b₂} : Finset V)
      have c3 := Finset.card_insert_le a₂ ({b₂} : Finset V)
      rw [Finset.card_singleton] at c3
      omega
    let F₀₁₀₁ := U.filter (fun x =>
      x ∉ Q ∧ G.Adj x b₁ ∧ G.Adj x b₂ ∧ ¬ G.Adj x a₁ ∧ ¬ G.Adj x a₂)
    let F₁₀₁₀ := U.filter (fun y =>
      y ∉ Q ∧ G.Adj y a₁ ∧ G.Adj y a₂ ∧ ¬ G.Adj y b₁ ∧ ¬ G.Adj y b₂)
    let F₀₁₁₀ := U.filter (fun x =>
      x ∉ Q ∧ G.Adj x b₁ ∧ G.Adj x a₂ ∧ ¬ G.Adj x a₁ ∧ ¬ G.Adj x b₂)
    let F₁₀₀₁ := U.filter (fun y =>
      y ∉ Q ∧ G.Adj y a₁ ∧ G.Adj y b₂ ∧ ¬ G.Adj y b₁ ∧ ¬ G.Adj y a₂)
    have hblk :=
      isCompleteBlockade_four_crossBridges_of_induced_twoK2_of_fiveHoleFree_of_inducedFree_cycleGraph_six
        hfree hfree5 ha₁ hb₁ ha₂ hb₂ hab₁ hab₂ ha₁a₂ ha₁b₂ hb₁a₂ hb₁b₂
    have hc02 : IsCompletePair G F₀₁₀₁ F₀₁₁₀ := hblk 0 2 (by decide)
    have hc03 : IsCompletePair G F₀₁₀₁ F₁₀₀₁ := hblk 0 3 (by decide)
    have hc12 : IsCompletePair G F₁₀₁₀ F₀₁₁₀ := hblk 1 2 (by decide)
    have hc13 : IsCompletePair G F₁₀₁₀ F₁₀₀₁ := hblk 1 3 (by decide)
    let A_pair : Finset V := F₀₁₀₁ ∪ F₁₀₁₀
    let B_pair : Finset V := F₀₁₁₀ ∪ F₁₀₀₁
    have hcomp_AB : IsCompletePair G A_pair B_pair := by
      refine ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hc02.1, hc03.1⟩,
         Finset.disjoint_union_right.mpr ⟨hc12.1, hc13.1⟩⟩, ?_⟩
      intro x hx y hy
      rcases Finset.mem_union.mp hx with hx0 | hx1 <;>
        rcases Finset.mem_union.mp hy with hy2 | hy3
      · exact hc02.2 x hx0 y hy2
      · exact hc03.2 x hx0 y hy3
      · exact hc12.2 x hx1 y hy2
      · exact hc13.2 x hx1 y hy3
    by_cases hbalAB : U.card ≤ 8 * A_pair.card ∧ U.card ≤ 8 * B_pair.card
    · exact Or.inr (Or.inl ⟨A_pair,
        Finset.union_subset (Finset.filter_subset _ U) (Finset.filter_subset _ U),
        B_pair,
        Finset.union_subset (Finset.filter_subset _ U) (Finset.filter_subset _ U),
        hbalAB.1, hbalAB.2, hcomp_AB⟩)
    · right; right
      let T₁ : Finset V := U.filter (fun z => G.Adj z a₁ ∧ G.Adj z b₁)
      let T₂ : Finset V := U.filter (fun z => G.Adj z a₂ ∧ G.Adj z b₂)
      let W₁ : Finset V := U.filter (fun z => z ∉ Q ∧ ¬ G.Adj z a₁ ∧ ¬ G.Adj z a₂)
      let W₂ : Finset V := U.filter (fun z => z ∉ Q ∧ ¬ G.Adj z a₁ ∧ ¬ G.Adj z b₂)
      let W₃ : Finset V := U.filter (fun z => z ∉ Q ∧ ¬ G.Adj z b₁ ∧ ¬ G.Adj z a₂)
      let W₄ : Finset V := U.filter (fun z => z ∉ Q ∧ ¬ G.Adj z b₁ ∧ ¬ G.Adj z b₂)
      have hW_drop : ∀ {u v : V}, u ∈ U → v ∈ U → u ∈ Q → v ∈ Q → u ≠ v → ¬ G.Adj u v →
          subIndepNum G (U.filter (fun z => z ∉ Q ∧ ¬ G.Adj z u ∧ ¬ G.Adj z v)) + 2 ≤
            subIndepNum G U := by
        intro u v hu hv huQ hvQ hne hnon
        have hsub : U.filter (fun z => z ∉ Q ∧ ¬ G.Adj z u ∧ ¬ G.Adj z v) ⊆
            U.filter (fun z => z ≠ u ∧ z ≠ v ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z) := by
          intro z hz
          obtain ⟨hzU, hzQ, h1, h2⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr
            ⟨hzU, ⟨fun heq => hzQ (heq ▸ huQ), fun heq => hzQ (heq ▸ hvQ),
              fun h => h1 h.symm, fun h => h2 h.symm⟩⟩
        exact (Nat.add_le_add_right (subIndepNum_mono hsub) 2).trans
          (subIndepNum_add_two_le_of_common_nonneighbors_nonedge G hu hv hne hnon)
      have ha₁Q : a₁ ∈ Q := by simp [Q]
      have hb₁Q : b₁ ∈ Q := by simp [Q]
      have ha₂Q : a₂ ∈ Q := by simp [Q]
      have hb₂Q : b₂ ∈ Q := by simp [Q]
      by_cases hT1 : U.card ≤ 5 * T₁.card
      · exact ⟨T₁, Finset.filter_subset _ U, hT1,
          Or.inl (subCliqueNum_add_two_le_of_common_neighbors_edge G ha₁ hb₁ hab₁)⟩
      · by_cases hT2 : U.card ≤ 5 * T₂.card
        · exact ⟨T₂, Finset.filter_subset _ U, hT2,
            Or.inl (subCliqueNum_add_two_le_of_common_neighbors_edge G ha₂ hb₂ hab₂)⟩
        · by_cases hA_big : U.card ≤ 8 * A_pair.card
          · have hB_lt : 8 * B_pair.card < U.card := by omega
            have hcovB : U ⊆ Q ∪ (T₁ ∪ (T₂ ∪ (W₁ ∪ (W₄ ∪ B_pair)))) := by
              intro z hzU
              by_cases hzQ : z ∈ Q
              · exact Finset.mem_union_left _ hzQ
              · by_cases hzT1 : G.Adj z a₁ ∧ G.Adj z b₁
                · exact Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨hzU, hzT1⟩))
                · by_cases hzT2 : G.Adj z a₂ ∧ G.Adj z b₂
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzU, hzT2⟩)))
                  · by_cases hzW1 : ¬ G.Adj z a₁ ∧ ¬ G.Adj z a₂
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _
                        (Finset.mem_union_right _ (Finset.mem_union_left _
                          (Finset.mem_filter.mpr ⟨hzU, hzQ, hzW1⟩))))
                    · by_cases hzW4 : ¬ G.Adj z b₁ ∧ ¬ G.Adj z b₂
                      · exact Finset.mem_union_right _ (Finset.mem_union_right _
                          (Finset.mem_union_right _ (Finset.mem_union_right _
                            (Finset.mem_union_left _
                              (Finset.mem_filter.mpr ⟨hzU, hzQ, hzW4⟩)))))
                      · refine Finset.mem_union_right _ (Finset.mem_union_right _
                          (Finset.mem_union_right _ (Finset.mem_union_right _
                            (Finset.mem_union_right _ ?_))))
                        by_cases ha1z : G.Adj z a₁
                        · have hnb1z : ¬ G.Adj z b₁ := fun hb1 => hzT1 ⟨ha1z, hb1⟩
                          have hb2z : G.Adj z b₂ := by by_contra hnb2; exact hzW4 ⟨hnb1z, hnb2⟩
                          have hna2z : ¬ G.Adj z a₂ := fun ha2 => hzT2 ⟨ha2, hb2z⟩
                          exact Finset.mem_union_right _
                            (Finset.mem_filter.mpr ⟨hzU, hzQ, ha1z, hb2z, hnb1z, hna2z⟩)
                        · have ha2z : G.Adj z a₂ := by by_contra hna2; exact hzW1 ⟨ha1z, hna2⟩
                          have hnb2z : ¬ G.Adj z b₂ := fun hb2 => hzT2 ⟨ha2z, hb2⟩
                          have hb1z : G.Adj z b₁ := by by_contra hnb1; exact hzW4 ⟨hnb1, hnb2z⟩
                          exact Finset.mem_union_left _
                            (Finset.mem_filter.mpr ⟨hzU, hzQ, hb1z, ha2z, ha1z, hnb2z⟩)
            have hsumB : U.card ≤
                Q.card + T₁.card + T₂.card + W₁.card + W₄.card + B_pair.card := by
              have c0 := (Finset.card_le_card hcovB).trans (Finset.card_union_le Q _)
              have c1 := Finset.card_union_le T₁ (T₂ ∪ (W₁ ∪ (W₄ ∪ B_pair)))
              have c2 := Finset.card_union_le T₂ (W₁ ∪ (W₄ ∪ B_pair))
              have c3 := Finset.card_union_le W₁ (W₄ ∪ B_pair)
              have c4 := Finset.card_union_le W₄ B_pair
              omega
            by_cases hW1 : U.card ≤ 5 * W₁.card
            · exact ⟨W₁, Finset.filter_subset _ U, hW1,
                Or.inr (hW_drop ha₁ ha₂ ha₁Q ha₂Q hne_a1a2 ha₁a₂)⟩
            · have hW4 : U.card ≤ 5 * W₄.card := by omega
              exact ⟨W₄, Finset.filter_subset _ U, hW4,
                Or.inr (hW_drop hb₁ hb₂ hb₁Q hb₂Q hne_b1b2 hb₁b₂)⟩
          · have hA_lt : 8 * A_pair.card < U.card := by omega
            have hcovA : U ⊆ Q ∪ (T₁ ∪ (T₂ ∪ (W₂ ∪ (W₃ ∪ A_pair)))) := by
              intro z hzU
              by_cases hzQ : z ∈ Q
              · exact Finset.mem_union_left _ hzQ
              · by_cases hzT1 : G.Adj z a₁ ∧ G.Adj z b₁
                · exact Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨hzU, hzT1⟩))
                · by_cases hzT2 : G.Adj z a₂ ∧ G.Adj z b₂
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzU, hzT2⟩)))
                  · by_cases hzW2 : ¬ G.Adj z a₁ ∧ ¬ G.Adj z b₂
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _
                        (Finset.mem_union_right _ (Finset.mem_union_left _
                          (Finset.mem_filter.mpr ⟨hzU, hzQ, hzW2⟩))))
                    · by_cases hzW3 : ¬ G.Adj z b₁ ∧ ¬ G.Adj z a₂
                      · exact Finset.mem_union_right _ (Finset.mem_union_right _
                          (Finset.mem_union_right _ (Finset.mem_union_right _
                            (Finset.mem_union_left _
                              (Finset.mem_filter.mpr ⟨hzU, hzQ, hzW3⟩)))))
                      · refine Finset.mem_union_right _ (Finset.mem_union_right _
                          (Finset.mem_union_right _ (Finset.mem_union_right _
                            (Finset.mem_union_right _ ?_))))
                        by_cases ha1z : G.Adj z a₁
                        · have hnb1z : ¬ G.Adj z b₁ := fun hb1 => hzT1 ⟨ha1z, hb1⟩
                          have ha2z : G.Adj z a₂ := by by_contra hna2; exact hzW3 ⟨hnb1z, hna2⟩
                          have hnb2z : ¬ G.Adj z b₂ := fun hb2 => hzT2 ⟨ha2z, hb2⟩
                          exact Finset.mem_union_right _
                            (Finset.mem_filter.mpr ⟨hzU, hzQ, ha1z, ha2z, hnb1z, hnb2z⟩)
                        · have hb2z : G.Adj z b₂ := by by_contra hnb2; exact hzW2 ⟨ha1z, hnb2⟩
                          have hna2z : ¬ G.Adj z a₂ := fun ha2 => hzT2 ⟨ha2, hb2z⟩
                          have hb1z : G.Adj z b₁ := by by_contra hnb1; exact hzW3 ⟨hnb1, hna2z⟩
                          exact Finset.mem_union_left _
                            (Finset.mem_filter.mpr ⟨hzU, hzQ, hb1z, hb2z, ha1z, hna2z⟩)
            have hsumA : U.card ≤
                Q.card + T₁.card + T₂.card + W₂.card + W₃.card + A_pair.card := by
              have c0 := (Finset.card_le_card hcovA).trans (Finset.card_union_le Q _)
              have c1 := Finset.card_union_le T₁ (T₂ ∪ (W₂ ∪ (W₃ ∪ A_pair)))
              have c2 := Finset.card_union_le T₂ (W₂ ∪ (W₃ ∪ A_pair))
              have c3 := Finset.card_union_le W₂ (W₃ ∪ A_pair)
              have c4 := Finset.card_union_le W₃ A_pair
              omega
            by_cases hW2 : U.card ≤ 5 * W₂.card
            · exact ⟨W₂, Finset.filter_subset _ U, hW2,
                Or.inr (hW_drop ha₁ hb₂ ha₁Q hb₂Q hne_a1b2 ha₁b₂)⟩
            · have hW3 : U.card ≤ 5 * W₃.card := by omega
              exact ⟨W₃, Finset.filter_subset _ U, hW3,
                Or.inr (hW_drop hb₁ ha₂ hb₁Q ha₂Q hne_b1a2 hb₁a₂)⟩
  · exact Or.inl ⟨h2k2,
      two_mul_card_le_subCliqueNum_mul_succ_mul_subIndepNum_of_not_hasInducedTwoK2 G h2k2⟩

/-! ## Part 5: Non-Vacuous Satisfiability & Independence Witnesses in `{C_5, C_6}`-Free Graphs -/

/-- Any graph on `m < k` vertices is vacuously `cycleGraph k`-free by pigeonhole injectivity. -/
theorem inducedFree_cycleGraph_of_card_lt {m k : ℕ} (hmk : m < k) (G : SimpleGraph (Fin m)) :
    InducedFree (cycleGraph k) G :=
  ⟨fun emb => by
    have h := Fintype.card_le_of_injective emb emb.injective
    simp only [Fintype.card_fin] at h
    omega⟩

/-- Explicit `{C_4, C_5, C_6}`-free witness containing an induced `2K_2`: `twoK2Graph` is
simultaneously `C_4`-free, `C_5`-free, and `C_6`-free while realizing `HasInducedTwoK2`. -/
theorem twoK2Graph_satisfiability_witness :
    InducedFree (cycleGraph 6) twoK2Graph ∧
    InducedFree (cycleGraph 5) twoK2Graph ∧
    InducedFree (cycleGraph 4) twoK2Graph ∧
    HasInducedTwoK2 twoK2Graph (Finset.univ : Finset (Fin 4)) := by
  refine ⟨inducedFree_cycleGraph_of_card_lt (by norm_num) twoK2Graph,
    inducedFree_cycleGraph_of_card_lt (by norm_num) twoK2Graph, ?_, ?_⟩
  · refine ⟨fun emb => ?_⟩
    have huniq : ∀ u v w : Fin 4, twoK2Graph.Adj u v → twoK2Graph.Adj u w → v = w := by decide
    have h01 : twoK2Graph.Adj (emb 0) (emb 1) := emb.map_rel_iff.mpr (by decide)
    have h03 : twoK2Graph.Adj (emb 0) (emb 3) := emb.map_rel_iff.mpr (by decide)
    have h13 : (1 : Fin 4) = 3 := emb.injective (huniq (emb 0) (emb 1) (emb 3) h01 h03)
    exact (by decide : (1 : Fin 4) ≠ 3) h13
  · exact ⟨0, by simp, 1, by simp, 2, by simp, 3, by simp,
      by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Dual `{2K_2, C_5, C_6}`-free witness containing an induced `C_4`: `cycleGraph 4` is
simultaneously `2K_2`-free, `C_5`-free, and `C_6`-free while containing an induced `C_4`,
confirming that the `2K_2`-free and `C_4`-free eliminations in
`hasErdosHajnalProperty_cycleGraph_six_of_twoK2_and_c4_core` handle genuinely distinct regimes. -/
theorem cycleGraph_four_satisfiability_witness :
    InducedFree (cycleGraph 6) (cycleGraph 4) ∧
    InducedFree (cycleGraph 5) (cycleGraph 4) ∧
    ¬ HasInducedTwoK2 (cycleGraph 4) (Finset.univ : Finset (Fin 4)) ∧
    ¬ InducedFree (cycleGraph 4) (cycleGraph 4) :=
  ⟨inducedFree_cycleGraph_of_card_lt (by norm_num) (cycleGraph 4),
   inducedFree_cycleGraph_of_card_lt (by norm_num) (cycleGraph 4),
   by decide,
   fun h => h.false (RelEmbedding.refl _)⟩

end TruthMines.ErdosHajnal
