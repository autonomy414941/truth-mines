/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.BipartitePurePairs

/-!
# Iterative Sparsification, Multi-Block `C_6` Pure Fans, and the Multiplicative Blockade Engine

This module combines our single-forbidden `C_6` (`cycleGraph 6`) bipartite pure-pair extraction
(`BipartitePurePairs.lean`) with global sparse-vs-dense iterative sparsification and the asymmetric
multiplicative polynomial-blockade induction engine:

1. **Balanced-Pivot vs. Half-Sized `(2 * ε)`-Restricted Dichotomy and Iterative Sparsification**
   (`exists_half_restricted_or_balanced_pivot`, `exists_restricted_or_clique_of_iterated_pivots`,
   `exists_restricted_or_indep_of_iterated_pivots`, `hasPolynomialRodlProperty_top`,
   `hasErdosHajnalProperty_top`, `hasErdosHajnalProperty_bot`):
   for every nonempty `U ⊆ V(G)` and `ε > 0`, either `U` contains a `(2 * ε)`-maximum-degree
   restricted subset `S ⊆ U` of size `|U| ≤ 2 * |S|`, or `U` has a balanced pivot vertex `v ∈ U`
   with both `|N_U(v)| ≥ ε |U|` and `|M_U(v)| ≥ ε |U|`. Iterating `t` steps either produces a
   `(2 * ε)`-restricted subset of size `≥ (ε ^ t / 2) * |U|` or constructs a `(t + 1)`-clique (along
   neighborhoods) / `(t + 1)`-independent set (along non-neighborhoods), yielding unconditional
   satisfiability witnesses for `HasPolynomialRodlProperty` and `HasErdosHajnalProperty`.
2. **Multi-Block Pure-Fan and Monochromatic Coalescence Across Independent Sets in Single-Forbidden
   `C_6`-Free Graphs**
   (`isIndepSet_union_of_isAnticompletePair`,
   `exists_pure_fan_of_indep_family_of_inducedFree_cycleGraph_six`,
   `exists_monochromatic_fan_of_indep_family_of_inducedFree_cycleGraph_six`):
   iterates the linear-by-polynomial orientation
   (`exists_linearLeft_purePair_of_indepSet_of_inducedFree_cycleGraph_six`) across `k` independent
   sets `B₀, …, B_{k-1}` against a hub independent set `A` in any induced-`C_6`-free graph `G`
   (requiring **only** `InducedFree (cycleGraph 6) G`), retaining `|A| / 4 ^ k ≤ |A★|` on the hub
   and polynomial size `|B_i| ^ (1 / 5) / 34 ≤ |B★_i|` on **every** target block simultaneously, and
   coalescing at least `k / 2` blocks into a monochromatic complete or anticomplete fan.
3. **Asymmetric Multiplicative Polynomial-Blockade Induction Engine**
   (`subCliqueNum`, `subIndepNum`, `card_le_mul_subCliqueNum_rpow_subIndepNum_rpow`,
   `induceFinGraph`, `hasErdosHajnalProperty_of_polynomialBlockade`,
   `hasErdosHajnalProperty_of_linearPurePair`):
   proves that if every `m`-vertex induced-`H`-free graph either satisfies
   `m ≤ M * ω(G')^D * α(G')^D` or contains a pure blockade of some dynamic length `k ≥ 2` with block
   sizes `≥ m / k^D`, then every `n`-vertex induced-`H`-free graph satisfies
   `n ≤ M * ω(G)^D * α(G)^D`, establishing `HasErdosHajnalProperty H`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Balanced-Pivot Dichotomy and Iterative Neighborhood Sparsification -/

/-- **Balanced-Pivot vs. Half-Sized `(2 * ε)`-Restricted Subset Dichotomy**:
For every graph `G`, nonempty finite vertex set `U ⊆ V(G)`, and `ε > 0`, either:
1. `U` contains a subset `S ⊆ U` with `U.card ≤ 2 * S.card` that is `(2 * ε)`-restricted
   (`IsRestrictedSubgraph G (2 * ε) S`), or
2. `U` contains a balanced pivot vertex `v ∈ U` whose neighborhood and non-neighborhood inside `U`
   each have cardinality at least `ε * |U|`. -/
theorem exists_half_restricted_or_balanced_pivot
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (_hU : U.Nonempty) {ε : ℝ} (_hε : 0 < ε) :
    (∃ S : Finset V, S ⊆ U ∧ U.card ≤ 2 * S.card ∧ IsRestrictedSubgraph G (2 * ε) S) ∨
    (∃ v ∈ U,
      ε * (U.card : ℝ) ≤ ((U.filter (fun w => G.Adj v w)).card : ℝ) ∧
      ε * (U.card : ℝ) ≤ ((U.filter (fun w => v ≠ w ∧ ¬ G.Adj v w)).card : ℝ)) := by
  classical
  by_cases hpiv : ∃ v ∈ U,
      ε * (U.card : ℝ) ≤ ((U.filter (fun w => G.Adj v w)).card : ℝ) ∧
      ε * (U.card : ℝ) ≤ ((U.filter (fun w => v ≠ w ∧ ¬ G.Adj v w)).card : ℝ)
  · exact Or.inr hpiv
  · left
    let U_low : Finset V := U.filter (fun v =>
      ((U.filter (fun w => G.Adj v w)).card : ℝ) < ε * (U.card : ℝ))
    let U_high : Finset V := U.filter (fun v =>
      ((U.filter (fun w => v ≠ w ∧ ¬ G.Adj v w)).card : ℝ) < ε * (U.card : ℝ))
    have hcov : U ⊆ U_low ∪ U_high := by
      intro v hv
      by_cases hlow : ((U.filter (fun w => G.Adj v w)).card : ℝ) < ε * (U.card : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hlow⟩)
      · have hhigh : ((U.filter (fun w => v ≠ w ∧ ¬ G.Adj v w)).card : ℝ) < ε * (U.card : ℝ) := by
          by_contra hnhigh
          exact hpiv ⟨v, hv, not_lt.mp hlow, not_lt.mp hnhigh⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hhigh⟩)
    have hsum_card : U.card ≤ U_low.card + U_high.card :=
      (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    by_cases hmaj : U.card ≤ 2 * U_low.card
    · refine ⟨U_low, Finset.filter_subset _ U, hmaj, Or.inl (fun u hu => ?_)⟩
      have hu_lt : ((U.filter (fun w => G.Adj u w)).card : ℝ) < ε * (U.card : ℝ) :=
        (Finset.mem_filter.mp hu).2
      have hsub : U_low.filter (fun w => G.Adj u w) ⊆ U.filter (fun w => G.Adj u w) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ U)
      have hle : ((U_low.filter (fun w => G.Adj u w)).card : ℝ) ≤
          ((U.filter (fun w => G.Adj u w)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hmaj_r : (U.card : ℝ) ≤ 2 * (U_low.card : ℝ) := by exact_mod_cast hmaj
      calc
        ((U_low.filter (fun w => G.Adj u w)).card : ℝ)
            < ε * (U.card : ℝ) := lt_of_le_of_lt hle hu_lt
        _ ≤ ε * (2 * (U_low.card : ℝ)) := by nlinarith
        _ = (2 * ε) * (U_low.card : ℝ) := by ring
    · have hhigh_ge : U.card ≤ 2 * U_high.card := by omega
      refine ⟨U_high, Finset.filter_subset _ U, hhigh_ge, Or.inr (fun u hu => ?_)⟩
      have hu_lt : ((U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card : ℝ) < ε * (U.card : ℝ) :=
        (Finset.mem_filter.mp hu).2
      have hsub : U_high.filter (fun w => u ≠ w ∧ ¬ G.Adj u w) ⊆
          U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ U)
      have hle : ((U_high.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card : ℝ) ≤
          ((U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hmaj_r : (U.card : ℝ) ≤ 2 * (U_high.card : ℝ) := by exact_mod_cast hhigh_ge
      calc
        ((U_high.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card : ℝ)
            < ε * (U.card : ℝ) := lt_of_le_of_lt hle hu_lt
        _ ≤ ε * (2 * (U_high.card : ℝ)) := by nlinarith
        _ = (2 * ε) * (U_high.card : ℝ) := by ring

/-- **`t`-Step Iterative Neighborhood Sparsification vs. `(t + 1)`-Clique Construction**:
For any `t : ℕ`, `0 < ε ≤ 1`, and `U ⊆ V(G)` with `(1 : ℝ) ≤ ε ^ t * |U|`, either `U` contains a
`(2 * ε)`-restricted subset `S ⊆ U` of size `(ε ^ t / 2) * |U| ≤ |S|`, or `U` contains a clique `C`
of size `C.card = t + 1`. -/
theorem exists_restricted_or_clique_of_iterated_pivots
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ {U : Finset V}, (1 : ℝ) ≤ ε ^ t * (U.card : ℝ) →
      (∃ S : Finset V, S ⊆ U ∧ (ε ^ t / 2) * (U.card : ℝ) ≤ (S.card : ℝ) ∧
        IsRestrictedSubgraph G (2 * ε) S) ∨
      (∃ C : Finset V, C ⊆ U ∧ G.IsClique (C : Set V) ∧ C.card = t + 1) := by
  induction t with
  | zero =>
    intro U hU_card
    right
    have hU_ne : U.Nonempty := by
      refine Finset.card_pos.mp ?_
      have : (1 : ℝ) ≤ (U.card : ℝ) := by simpa using hU_card
      exact_mod_cast this
    obtain ⟨v, hv⟩ := hU_ne
    exact ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, Finset.card_singleton v⟩
  | succ t ih =>
    intro U hU_card
    have hU_ne : U.Nonempty := by
      refine Finset.card_pos.mp ?_
      have hpos : (0 : ℝ) < ε ^ (t + 1) * (U.card : ℝ) :=
        lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hU_card
      have hU_pos : (0 : ℝ) < (U.card : ℝ) := pos_of_mul_pos_right hpos (by positivity)
      exact_mod_cast hU_pos
    rcases exists_half_restricted_or_balanced_pivot G hU_ne hε with
      ⟨S, hSU, hS_half, hS_rest⟩ | ⟨v, hvU, hv_nbr, _⟩
    · left
      refine ⟨S, hSU, ?_, hS_rest⟩
      have hpow_le1 : ε ^ (t + 1) ≤ 1 := pow_le_one₀ hε.le hε1
      have hS_r : (U.card : ℝ) / 2 ≤ (S.card : ℝ) := by
        have hr : (U.card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hS_half
        linarith
      calc
        (ε ^ (t + 1) / 2) * (U.card : ℝ)
            ≤ ((1 / 2 : ℝ)) * (U.card : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
        _ = (U.card : ℝ) / 2 := by ring
        _ ≤ (S.card : ℝ) := hS_r
    · let N : Finset V := U.filter (fun w => G.Adj v w)
      have hN_sub : N ⊆ U := Finset.filter_subset _ U
      have hN_card : (1 : ℝ) ≤ ε ^ t * (N.card : ℝ) := by
        calc
          (1 : ℝ) ≤ ε ^ (t + 1) * (U.card : ℝ) := hU_card
          _ = ε ^ t * (ε * (U.card : ℝ)) := by rw [pow_succ]; ring
          _ ≤ ε ^ t * (N.card : ℝ) :=
            mul_le_mul_of_nonneg_left hv_nbr (by positivity)
      rcases ih hN_card with ⟨S, hSN, hS_card, hS_rest⟩ | ⟨C, hCN, hC_cl, hC_card⟩
      · left
        refine ⟨S, hSN.trans hN_sub, ?_, hS_rest⟩
        calc
          (ε ^ (t + 1) / 2) * (U.card : ℝ)
              = (ε ^ t / 2) * (ε * (U.card : ℝ)) := by rw [pow_succ]; ring
          _ ≤ (ε ^ t / 2) * (N.card : ℝ) :=
            mul_le_mul_of_nonneg_left hv_nbr (by positivity)
          _ ≤ (S.card : ℝ) := hS_card
      · right
        have hv_not_C : v ∉ C := by
          intro hvC
          exact G.loopless.irrefl v (Finset.mem_filter.mp (hCN hvC)).2
        refine ⟨insert v C, Finset.insert_subset_iff.mpr ⟨hvU, hCN.trans hN_sub⟩, ?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
          · exact (hxy rfl).elim
          · exact (Finset.mem_filter.mp (hCN hy')).2
          · exact ((Finset.mem_filter.mp (hCN hx')).2).symm
          · exact hC_cl hx' hy' hxy
        · rw [Finset.card_insert_of_notMem hv_not_C, hC_card]

/-- Dual **`t`-Step Iterative Non-Neighborhood Sparsification vs. `(t + 1)`-Independent-Set
Construction**. -/
theorem exists_restricted_or_indep_of_iterated_pivots
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {U : Finset V} (hU_card : (1 : ℝ) ≤ ε ^ t * (U.card : ℝ)) :
    (∃ S : Finset V, S ⊆ U ∧ (ε ^ t / 2) * (U.card : ℝ) ≤ (S.card : ℝ) ∧
      IsRestrictedSubgraph G (2 * ε) S) ∨
    (∃ I : Finset V, I ⊆ U ∧ G.IsIndepSet (I : Set V) ∧ I.card = t + 1) := by
  classical
  have hrest_compl : ∀ S : Finset V,
      IsRestrictedSubgraph Gᶜ (2 * ε) S → IsRestrictedSubgraph G (2 * ε) S := by
    intro S h
    have hfilt : ∀ u : V,
        S.filter (fun v => Gᶜ.Adj u v) = S.filter (fun v => u ≠ v ∧ ¬ G.Adj u v) := by
      intro u; ext v; simp [compl_adj]
    have hfiltc : ∀ u : V,
        S.filter (fun v => u ≠ v ∧ ¬ Gᶜ.Adj u v) = S.filter (fun v => G.Adj u v) := by
      intro u; ext v
      simp only [Finset.mem_filter, compl_adj, not_and, not_not]
      constructor
      · rintro ⟨hvS, hne, himp⟩
        exact ⟨hvS, himp hne⟩
      · rintro ⟨hvS, hadj⟩
        exact ⟨hvS, G.ne_of_adj hadj, fun _ => hadj⟩
    rcases h with h1 | h2
    · refine Or.inr (fun u hu => ?_)
      simpa only [hfilt u] using h1 u hu
    · refine Or.inl (fun u hu => ?_)
      simpa only [hfiltc u] using h2 u hu
  rcases exists_restricted_or_clique_of_iterated_pivots Gᶜ t hε hε1 hU_card with
    ⟨S, hSU, hS_card, hS_rest⟩ | ⟨C, hCU, hC_cl, hC_card⟩
  · exact Or.inl ⟨S, hSU, hS_card, hrest_compl S hS_rest⟩
  · refine Or.inr ⟨C, hCU, ?_, hC_card⟩
    rwa [isClique_compl] at hC_cl

/-- **Satisfiability Witness (`REVIEW.md` Item 3): Every Complete Graph `K_k` (`k ≥ 1`) Satisfies
the Polynomial Rödl Property (`HasPolynomialRodlProperty`)** via iterative neighborhood
sparsification. -/
theorem hasPolynomialRodlProperty_top (k : ℕ) (hk : 1 ≤ k) :
    HasPolynomialRodlProperty (⊤ : SimpleGraph (Fin k)) := by
  let t : ℕ := k - 1
  have ht : t + 1 = k := by omega
  refine ⟨((2 * t + 1 : ℕ) : ℝ), by positivity, fun n G hdec ε hε hε_half hfree => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨∅, by simp, Or.inl (by simp)⟩
  · let ε₀ : ℝ := ε / 2
    have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
    have hε₀_le1 : ε₀ ≤ 1 := by dsimp only [ε₀]; linarith
    have hε2_le : ε ^ 2 ≤ ε₀ := by dsimp only [ε₀]; nlinarith
    have hε2t_le : ε ^ (2 * t) ≤ ε₀ ^ t := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hε2_le t
    by_cases hsmall : ε₀ ^ t * (n : ℝ) < 1
    · -- Singleton `{0}` is vacuously `ε`-restricted and has size `1 > ε^(2t+1) * n`
      let v₀ : Fin n := ⟨0, hn_pos⟩
      refine ⟨{v₀}, ?_, Or.inl (fun u hu => ?_)⟩
      · rw [Finset.card_singleton, Nat.cast_one, Real.rpow_natCast]
        have hε_le1 : ε ≤ 1 := by linarith
        calc
          ε ^ (2 * t + 1) * (n : ℝ)
              ≤ ε ^ (2 * t) * (n : ℝ) := by
                rw [pow_succ]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_of_le_one_right (pow_nonneg hε.le (2 * t)) hε_le1) (Nat.cast_nonneg n)
          _ ≤ ε₀ ^ t * (n : ℝ) := mul_le_mul_of_nonneg_right hε2t_le (Nat.cast_nonneg n)
          _ ≤ 1 := hsmall.le
      · rw [Finset.mem_singleton] at hu
        subst hu
        have hempty : ({v₀} : Finset (Fin n)).filter (fun v => G.Adj v₀ v) = ∅ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          rintro rfl
          exact G.loopless.irrefl v₀
        rw [hempty, Finset.card_empty, Finset.card_singleton]
        simpa using hε
    · have hge1 : (1 : ℝ) ≤ ε₀ ^ t * ((Finset.univ : Finset (Fin n)).card : ℝ) := by
        simpa using (not_lt.mp hsmall)
      rcases exists_restricted_or_clique_of_iterated_pivots G t hε₀_pos hε₀_le1 hge1 with
        ⟨S, _, hS_card, hS_rest⟩ | ⟨C, _, hC_cl, hC_card⟩
      · have h2ε₀ : 2 * ε₀ = ε := by dsimp only [ε₀]; ring
        rw [h2ε₀] at hS_rest
        refine ⟨S, ?_, hS_rest⟩
        rw [Real.rpow_natCast]
        have hCard : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by simp
        rw [hCard] at hS_card
        have hε_lt : ε * ε ^ (2 * t) ≤ ε₀ ^ t / 2 := by
          calc
            ε * ε ^ (2 * t) ≤ ((1 / 2 : ℝ)) * ε₀ ^ t :=
              mul_le_mul hε_half.le hε2t_le (by positivity) (by norm_num)
            _ = ε₀ ^ t / 2 := by ring
        calc
          ε ^ (2 * t + 1) * (n : ℝ)
              = (ε * ε ^ (2 * t)) * (n : ℝ) := by rw [pow_succ]; ring
          _ ≤ (ε₀ ^ t / 2) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hε_lt (Nat.cast_nonneg n)
          _ ≤ (S.card : ℝ) := hS_card
      · exfalso
        have hC_card_k : C.card = k := hC_card.trans ht
        let e : Fin k ≃ C := (Fintype.equivFinOfCardEq (by simp [hC_card_k])).symm
        let emb : (⊤ : SimpleGraph (Fin k)) ↪g G :=
          { toFun := fun i => (e i).1
            inj' := fun i j h => e.injective (Subtype.ext h)
            map_rel_iff' := by
              intro i j
              change G.Adj (e i).1 (e j).1 ↔ (⊤ : SimpleGraph (Fin k)).Adj i j
              rw [top_adj]
              constructor
              · intro hadj h_eq
                subst h_eq
                exact G.loopless.irrefl _ hadj
              · intro hne
                exact hC_cl (e i).2 (e j).2 fun hval => hne (e.injective (Subtype.ext hval)) }
        exact hfree.false emb

/-- Every complete graph `K_k` (`k ≥ 1`) satisfies `HasErdosHajnalProperty`. -/
theorem hasErdosHajnalProperty_top (k : ℕ) (hk : 1 ≤ k) :
    HasErdosHajnalProperty (⊤ : SimpleGraph (Fin k)) :=
  hasErdosHajnalProperty_of_hasPolynomialRodlProperty (hasPolynomialRodlProperty_top k hk)

/-- Every edgeless graph `⊥` on `Fin k` (`k ≥ 1`) satisfies `HasErdosHajnalProperty`. -/
theorem hasErdosHajnalProperty_bot (k : ℕ) (hk : 1 ≤ k) :
    HasErdosHajnalProperty (⊥ : SimpleGraph (Fin k)) := by
  have htop := (hasErdosHajnalProperty_compl_iff (⊤ : SimpleGraph (Fin k))).mpr
    (hasErdosHajnalProperty_top k hk)
  simpa using htop

/-! ## Part 2: Multi-Block Pure-Fan and Coalescence Across Independent Sets in `C_6`-Free Graphs -/

/-- Restriction of `IsPurePair` to subsets (`A' ⊆ A`, `B' ⊆ B`). -/
theorem isPurePair_mono {V : Type*} {G : SimpleGraph V} {A B A' B' : Finset V}
    (hAA' : A' ⊆ A) (hBB' : B' ⊆ B) (hp : IsPurePair G A B) :
    IsPurePair G A' B' := by
  rcases hp with ⟨hd, hc⟩ | ⟨hd, ha⟩
  · exact Or.inl ⟨hd.mono hAA' hBB', fun a ha' b hb' => hc a (hAA' ha') b (hBB' hb')⟩
  · exact Or.inr ⟨hd.mono hAA' hBB', fun a ha' b hb' => ha a (hAA' ha') b (hBB' hb')⟩

/-- Merging two anticomplete independent sets yields an independent set of additive size. -/
theorem isIndepSet_union_of_isAnticompletePair
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hanti : IsAnticompletePair G A B) :
    G.IsIndepSet ((A ∪ B : Finset V) : Set V) ∧ (A ∪ B).card = A.card + B.card := by
  refine ⟨?_, Finset.card_union_of_disjoint hanti.1⟩
  intro x hx y hy hxy
  rw [Finset.coe_union, Set.mem_union] at hx hy
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · exact hA hxA hyA hxy
  · exact hanti.2 x hxA y hyB
  · exact fun hadj => hanti.2 y hyA x hxB hadj.symm
  · exact hB hxB hyB hxy

/-- **Multi-Block Pure-Fan Extraction Across Disjoint Independent Sets in Single-Forbidden
Induced-`C_6`-Free Graphs**:
Given `InducedFree (cycleGraph 6) G` (with **no** assumption on `(cycleGraph 6)ᶜ`), a nonempty
independent set `A`, and `k` nonempty independent sets `B₀, …, B_{k-1}` each disjoint from `A`,
iterating the linear-by-polynomial pure-pair extraction produces a nonempty hub `A_star ⊆ A` with
`|A| / 4 ^ k ≤ |A_star|` and nonempty subsets `B_star i ⊆ B i` with
`(|B i|) ^ (1 / 5) / 34 ≤ |B_star i|` such that `A_star` is pure to **every** `B_star i`
simultaneously. -/
theorem exists_pure_fan_of_indep_family_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {A : Finset V} (hA_ind : G.IsIndepSet (A : Set V)) (hA_ne : A.Nonempty)
    (k : ℕ) (B : Fin k → Finset V)
    (hdisj : ∀ i : Fin k, Disjoint A (B i))
    (hB_ind : ∀ i : Fin k, G.IsIndepSet ((B i) : Set V))
    (hB_ne : ∀ i : Fin k, (B i).Nonempty) :
    ∃ (A_star : Finset V) (B_star : Fin k → Finset V),
      A_star ⊆ A ∧ A_star.Nonempty ∧
      (∀ i : Fin k, B_star i ⊆ B i ∧ (B_star i).Nonempty) ∧
      (A.card : ℝ) / ((4 : ℝ) ^ k) ≤ (A_star.card : ℝ) ∧
      (∀ i : Fin k, ((B i).card : ℝ) ^ (1 / 5 : ℝ) / 34 ≤ ((B_star i).card : ℝ)) ∧
      (∀ i : Fin k, IsPurePair G A_star (B_star i)) := by
  induction k with
  | zero =>
    refine ⟨A, Fin.elim0, Finset.Subset.refl A, hA_ne, fun i => i.elim0, ?_,
      fun i => i.elim0, fun i => i.elim0⟩
    simp
  | succ k ih =>
    obtain ⟨A₀, B₀, hA₀A, hA₀_ne, hB₀_sub, hA₀_card, hB₀_card, hB₀_pure⟩ :=
      ih (fun i => B i.castSucc) (fun i => hdisj i.castSucc)
        (fun i => hB_ind i.castSucc) (fun i => hB_ne i.castSucc)
    have hA₀_ind : G.IsIndepSet (A₀ : Set V) :=
      hA_ind.mono (Finset.coe_subset.mpr hA₀A)
    have hdisj_last : Disjoint A₀ (B (Fin.last k)) :=
      (hdisj (Fin.last k)).mono_left hA₀A
    obtain ⟨A_star, B_last, hAsA₀, hBlB, hAs_ne, hBl_ne, hAs_card, hBl_card, hpure_last⟩ :=
      exists_linearLeft_purePair_of_indepSet_of_inducedFree_cycleGraph_six hfree
        hdisj_last hA₀_ind (hB_ind (Fin.last k)) hA₀_ne (hB_ne (Fin.last k))
    let B_star : Fin (k + 1) → Finset V := fun i =>
      if h : i.1 < k then B₀ ⟨i.1, h⟩ else B_last
    have hlast_eq : ∀ {i : Fin (k + 1)}, ¬ (i.1 < k) → i = Fin.last k := by
      intro i hi
      ext
      simp only [Fin.val_last]
      omega
    refine ⟨A_star, B_star, hAsA₀.trans hA₀A, hAs_ne, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [B_star]
      split_ifs with h
      · exact hB₀_sub ⟨i.1, h⟩
      · rw [hlast_eq h]
        exact ⟨hBlB, hBl_ne⟩
    · calc
        (A.card : ℝ) / ((4 : ℝ) ^ (k + 1))
            = ((A.card : ℝ) / ((4 : ℝ) ^ k)) / 4 := by rw [pow_succ]; ring
        _ ≤ (A₀.card : ℝ) / 4 := div_le_div_of_nonneg_right hA₀_card (by norm_num)
        _ ≤ (A_star.card : ℝ) := hAs_card
    · intro i
      dsimp only [B_star]
      split_ifs with h
      · exact hB₀_card ⟨i.1, h⟩
      · rw [hlast_eq h]
        exact hBl_card
    · intro i
      dsimp only [B_star]
      split_ifs with h
      · exact isPurePair_mono hAsA₀ (Finset.Subset.refl _) (hB₀_pure ⟨i.1, h⟩)
      · exact hpure_last

/-- **Monochromatic Half-Fan Coalescence Across Pairwise Disjoint Independent Sets in
Single-Forbidden Induced-`C_6`-Free Graphs**:
Among `k` pairwise disjoint nonempty independent sets `B₀, …, B_{k-1}` disjoint from `A` in an
induced-`C_6`-free graph `G`, at least half of the refined blocks (`k ≤ 2 * J.card`) coalesce into
a single union `J.biUnion B_star` that is uniformly **complete** or uniformly **anticomplete** to
`A_star`. -/
theorem exists_monochromatic_fan_of_indep_family_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {A : Finset V} (hA_ind : G.IsIndepSet (A : Set V)) (hA_ne : A.Nonempty)
    (k : ℕ) (B : Fin k → Finset V)
    (hdisjA : ∀ i : Fin k, Disjoint A (B i))
    (_hdisjB : ∀ i j : Fin k, i ≠ j → Disjoint (B i) (B j))
    (hB_ind : ∀ i : Fin k, G.IsIndepSet ((B i) : Set V))
    (hB_ne : ∀ i : Fin k, (B i).Nonempty) :
    ∃ (A_star : Finset V) (B_star : Fin k → Finset V) (J : Finset (Fin k)),
      A_star ⊆ A ∧ A_star.Nonempty ∧
      (∀ i : Fin k, B_star i ⊆ B i ∧ (B_star i).Nonempty) ∧
      (A.card : ℝ) / ((4 : ℝ) ^ k) ≤ (A_star.card : ℝ) ∧
      (∀ i : Fin k, ((B i).card : ℝ) ^ (1 / 5 : ℝ) / 34 ≤ ((B_star i).card : ℝ)) ∧
      k ≤ 2 * J.card ∧
      IsPurePair G A_star (J.biUnion B_star) := by
  classical
  obtain ⟨A_star, B_star, hAsA, hAs_ne, hBs_sub, hAs_card, hBs_card, hpure⟩ :=
    exists_pure_fan_of_indep_family_of_inducedFree_cycleGraph_six hfree hA_ind hA_ne k B
      hdisjA hB_ind hB_ne
  let J_comp : Finset (Fin k) :=
    (Finset.univ : Finset (Fin k)).filter (fun i => IsCompletePair G A_star (B_star i))
  let J_anti : Finset (Fin k) :=
    (Finset.univ : Finset (Fin k)).filter (fun i => ¬ IsCompletePair G A_star (B_star i))
  have hpart : J_comp.card + J_anti.card = k := by
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun i => IsCompletePair G A_star (B_star i))
  by_cases hmaj : k ≤ 2 * J_comp.card
  · refine ⟨A_star, B_star, J_comp, hAsA, hAs_ne, hBs_sub, hAs_card, hBs_card, hmaj, Or.inl ⟨?_, ?_⟩⟩
    · rw [Finset.disjoint_biUnion_right]
      intro i _
      exact (hdisjA i).mono hAsA (hBs_sub i).1
    · intro a ha b hb
      obtain ⟨i, hiJ, hbi⟩ := Finset.mem_biUnion.mp hb
      exact (Finset.mem_filter.mp hiJ).2.2 a ha b hbi
  · have hanti_ge : k ≤ 2 * J_anti.card := by omega
    refine ⟨A_star, B_star, J_anti, hAsA, hAs_ne, hBs_sub, hAs_card, hBs_card, hanti_ge,
      Or.inr ⟨?_, ?_⟩⟩
    · rw [Finset.disjoint_biUnion_right]
      intro i _
      exact (hdisjA i).mono hAsA (hBs_sub i).1
    · intro a ha b hb
      obtain ⟨i, hiJ, hbi⟩ := Finset.mem_biUnion.mp hb
      have hnot_comp := (Finset.mem_filter.mp hiJ).2
      rcases hpure i with hci | hai
      · exact (hnot_comp hci).elim
      · exact hai.2 a ha b hbi

/-! ## Part 3: Asymmetric Multiplicative Polynomial-Blockade Induction Engine -/

open Classical in
/-- Maximum cardinality of a clique of `G` contained inside a finite vertex subset `U`. -/
noncomputable def subCliqueNum {V : Type*}
    (G : SimpleGraph V) (U : Finset V) : ℕ :=
  (U.powerset.filter (fun s : Finset V => G.IsClique (s : Set V))).sup Finset.card

open Classical in
/-- Maximum cardinality of an independent set of `G` contained inside a finite vertex subset `U`. -/
noncomputable def subIndepNum {V : Type*}
    (G : SimpleGraph V) (U : Finset V) : ℕ :=
  (U.powerset.filter (fun s : Finset V => G.IsIndepSet (s : Set V))).sup Finset.card

theorem card_le_subCliqueNum_of_subset {V : Type*}
    {G : SimpleGraph V} {C U : Finset V} (hCU : C ⊆ U) (hC : G.IsClique (C : Set V)) :
    C.card ≤ subCliqueNum G U := by
  classical
  unfold subCliqueNum
  convert Finset.le_sup (s := U.powerset.filter (fun s : Finset V => G.IsClique (s : Set V)))
    (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCU, hC⟩)

theorem card_le_subIndepNum_of_subset {V : Type*}
    {G : SimpleGraph V} {I U : Finset V} (hIU : I ⊆ U) (hI : G.IsIndepSet (I : Set V)) :
    I.card ≤ subIndepNum G U := by
  classical
  unfold subIndepNum
  convert Finset.le_sup (s := U.powerset.filter (fun s : Finset V => G.IsIndepSet (s : Set V)))
    (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIU, hI⟩)

theorem one_le_subCliqueNum {V : Type*}
    {G : SimpleGraph V} {U : Finset V} (hU : U.Nonempty) :
    1 ≤ subCliqueNum G U := by
  obtain ⟨u, hu⟩ := hU
  simpa using card_le_subCliqueNum_of_subset (Finset.singleton_subset_iff.mpr hu)
    (by simp : G.IsClique (({u} : Finset V) : Set V))

theorem one_le_subIndepNum {V : Type*}
    {G : SimpleGraph V} {U : Finset V} (hU : U.Nonempty) :
    1 ≤ subIndepNum G U := by
  obtain ⟨u, hu⟩ := hU
  simpa using card_le_subIndepNum_of_subset (Finset.singleton_subset_iff.mpr hu)
    (by simp : G.IsIndepSet (({u} : Finset V) : Set V))

theorem exists_isClique_card_eq_subCliqueNum {V : Type*}
    (G : SimpleGraph V) (U : Finset V) :
    ∃ C ⊆ U, G.IsClique (C : Set V) ∧ C.card = subCliqueNum G U := by
  classical
  let ℱ : Finset (Finset V) := U.powerset.filter (fun s : Finset V => G.IsClique (s : Set V))
  have hne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset U, by simp⟩⟩
  obtain ⟨C, hCℱ, hsup⟩ := Finset.exists_mem_eq_sup ℱ hne Finset.card
  obtain ⟨hCU, hC_cl⟩ := Finset.mem_filter.mp hCℱ
  refine ⟨C, Finset.mem_powerset.mp hCU, hC_cl, ?_⟩
  unfold subCliqueNum
  convert hsup.symm

theorem exists_isIndepSet_card_eq_subIndepNum {V : Type*}
    (G : SimpleGraph V) (U : Finset V) :
    ∃ I ⊆ U, G.IsIndepSet (I : Set V) ∧ I.card = subIndepNum G U := by
  classical
  let ℱ : Finset (Finset V) := U.powerset.filter (fun s : Finset V => G.IsIndepSet (s : Set V))
  have hne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset U, by simp⟩⟩
  obtain ⟨I, hIℱ, hsup⟩ := Finset.exists_mem_eq_sup ℱ hne Finset.card
  obtain ⟨hIU, hI_ind⟩ := Finset.mem_filter.mp hIℱ
  refine ⟨I, Finset.mem_powerset.mp hIU, hI_ind, ?_⟩
  unfold subIndepNum
  convert hsup.symm

theorem subCliqueNum_mono {V : Type*}
    {G : SimpleGraph V} {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    subCliqueNum G U₁ ≤ subCliqueNum G U₂ := by
  obtain ⟨C, hCU₁, hC_cl, hC_eq⟩ := exists_isClique_card_eq_subCliqueNum G U₁
  rw [← hC_eq]
  exact card_le_subCliqueNum_of_subset (hCU₁.trans h) hC_cl

theorem subIndepNum_mono {V : Type*}
    {G : SimpleGraph V} {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    subIndepNum G U₁ ≤ subIndepNum G U₂ := by
  obtain ⟨I, hIU₁, hI_ind, hI_eq⟩ := exists_isIndepSet_card_eq_subIndepNum G U₁
  rw [← hI_eq]
  exact card_le_subIndepNum_of_subset (hIU₁.trans h) hI_ind

theorem subCliqueNum_le_cliqueNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (U : Finset V) :
    subCliqueNum G U ≤ G.cliqueNum := by
  obtain ⟨C, _, hC_cl, hC_eq⟩ := exists_isClique_card_eq_subCliqueNum G U
  rw [← hC_eq]
  exact card_le_cliqueNum_of_isClique hC_cl

theorem subIndepNum_le_indepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (U : Finset V) :
    subIndepNum G U ≤ G.indepNum := by
  obtain ⟨I, _, hI_ind, hI_eq⟩ := exists_isIndepSet_card_eq_subIndepNum G U
  rw [← hI_eq]
  exact card_le_indepNum_of_isIndepSet hI_ind

/-- Clique-number superadditivity across a complete blockade contained inside `U`. -/
theorem sum_subCliqueNum_le_of_isCompleteBlockade
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {k : ℕ} {B : Fin k → Finset V}
    (hBU : ∀ i : Fin k, B i ⊆ U) (hB : IsCompleteBlockade G B) :
    (∑ i : Fin k, subCliqueNum G (B i)) ≤ subCliqueNum G U := by
  have hC : ∀ i : Fin k, ∃ C ⊆ B i, G.IsClique (C : Set V) ∧ C.card = subCliqueNum G (B i) :=
    fun i => exists_isClique_card_eq_subCliqueNum G (B i)
  choose C hCB hC_cl hC_card using hC
  let C_tot : Finset V := Finset.univ.biUnion C
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ∀ j ∈ (Finset.univ : Finset (Fin k)), i ≠ j → Disjoint (C i) (C j) :=
    fun i _ j _ hij => (hB i j hij).1.mono (hCB i) (hCB j)
  have hC_tot_sub : C_tot ⊆ U := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hBU i (hCB i hxi)
  have hC_tot_cl : G.IsClique (C_tot : Set V) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hy
    by_cases hij : i = j
    · subst hij
      exact hC_cl i hxi hyj hxy
    · exact (hB i j hij).2 x (hCB i hxi) y (hCB j hyj)
  calc
    ∑ i : Fin k, subCliqueNum G (B i)
        = ∑ i : Fin k, (C i).card := Finset.sum_congr rfl fun i _ => (hC_card i).symm
    _ = C_tot.card := (Finset.card_biUnion hdisj).symm
    _ ≤ subCliqueNum G U := card_le_subCliqueNum_of_subset hC_tot_sub hC_tot_cl

/-- Independence-number superadditivity across an anticomplete blockade contained inside `U`. -/
theorem sum_subIndepNum_le_of_isAnticompleteBlockade
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {k : ℕ} {B : Fin k → Finset V}
    (hBU : ∀ i : Fin k, B i ⊆ U) (hB : IsAnticompleteBlockade G B) :
    (∑ i : Fin k, subIndepNum G (B i)) ≤ subIndepNum G U := by
  have hI : ∀ i : Fin k, ∃ I ⊆ B i, G.IsIndepSet (I : Set V) ∧ I.card = subIndepNum G (B i) :=
    fun i => exists_isIndepSet_card_eq_subIndepNum G (B i)
  choose I hIB hI_ind hI_card using hI
  let I_tot : Finset V := Finset.univ.biUnion I
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ∀ j ∈ (Finset.univ : Finset (Fin k)), i ≠ j → Disjoint (I i) (I j) :=
    fun i _ j _ hij => (hB i j hij).1.mono (hIB i) (hIB j)
  have hI_tot_sub : I_tot ⊆ U := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hBU i (hIB i hxi)
  have hI_tot_ind : G.IsIndepSet (I_tot : Set V) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hy
    by_cases hij : i = j
    · subst hij
      exact hI_ind i hxi hyj hxy
    · exact (hB i j hij).2 x (hIB i hxi) y (hIB j hyj)
  calc
    ∑ i : Fin k, subIndepNum G (B i)
        = ∑ i : Fin k, (I i).card := Finset.sum_congr rfl fun i _ => (hI_card i).symm
    _ = I_tot.card := (Finset.card_biUnion hdisj).symm
    _ ≤ subIndepNum G U := card_le_subIndepNum_of_subset hI_tot_sub hI_tot_ind

/-- **Asymmetric Multiplicative Polynomial-Blockade Bound**:
Let `1 ≤ D` and `1 ≤ M`. If every vertex subset `U' ⊆ U₀` with `M < |U'|` either already satisfies
`|U'| ≤ M * ω(G[U'])^D * α(G[U'])^D` or contains a pure blockade `B : Fin k → Finset V` of some
length `k ≥ 2` with nonempty blocks `B i ⊆ U'` of strictly smaller size `|B i| < |U'|` satisfying
`|U'| ≤ k^D * |B i|`, then every nonempty `U ⊆ U₀` satisfies
`|U| ≤ M * ω(G[U])^D * α(G[U])^D`. -/
theorem card_le_mul_subCliqueNum_rpow_subIndepNum_rpow
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {D M : ℝ} (hD : 1 ≤ D) (hM : 1 ≤ M)
    {U₀ : Finset V}
    (hstep : ∀ U' ⊆ U₀, M < (U'.card : ℝ) →
      (U'.card : ℝ) ≤ M * ((subCliqueNum G U' : ℝ) ^ D) * ((subIndepNum G U' : ℝ) ^ D) ∨
      ∃ (k : ℕ) (B : Fin k → Finset V),
        2 ≤ k ∧
        (∀ i : Fin k, B i ⊆ U' ∧ (B i).Nonempty ∧ (B i).card < U'.card ∧
          (U'.card : ℝ) ≤ ((k : ℝ) ^ D) * ((B i).card : ℝ)) ∧
        (IsCompleteBlockade G B ∨ IsAnticompleteBlockade G B)) :
    ∀ {U : Finset V}, U ⊆ U₀ → U.Nonempty →
      (U.card : ℝ) ≤ M * ((subCliqueNum G U : ℝ) ^ D) * ((subIndepNum G U : ℝ) ^ D) := by
  intro U
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | h m ih =>
    intro hUU₀ hU_ne
    rw [← hn]
    have hcl_ge1 : (1 : ℝ) ≤ (subCliqueNum G U : ℝ) := by
      exact_mod_cast one_le_subCliqueNum hU_ne
    have hind_ge1 : (1 : ℝ) ≤ (subIndepNum G U : ℝ) := by
      exact_mod_cast one_le_subIndepNum hU_ne
    have hD_pos : 0 < D := by linarith
    by_cases hsmall : (U.card : ℝ) ≤ M
    · have hcl_pow : (1 : ℝ) ≤ (subCliqueNum G U : ℝ) ^ D :=
        Real.one_le_rpow hcl_ge1 hD_pos.le
      have hind_pow : (1 : ℝ) ≤ (subIndepNum G U : ℝ) ^ D :=
        Real.one_le_rpow hind_ge1 hD_pos.le
      calc
        (U.card : ℝ) ≤ M := hsmall
        _ = M * 1 * 1 := by ring
        _ ≤ M * ((subCliqueNum G U : ℝ) ^ D) * ((subIndepNum G U : ℝ) ^ D) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcl_pow (by linarith)) hind_pow
            zero_le_one (by positivity)
    · rcases hstep U hUU₀ (not_le.mp hsmall) with hbase | ⟨k, B, hk2, hB_props, hB_pure⟩
      · exact hbase
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hkD_pos : (0 : ℝ) < (k : ℝ) ^ D := Real.rpow_pos_of_pos hk_pos D
        have hfin_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        rcases hB_pure with hcomp | hanti
        · -- Complete blockade: average `subCliqueNum G (B i)` over `i : Fin k`
          have hsum : ∑ i : Fin k, (subCliqueNum G (B i) : ℝ) ≤ (subCliqueNum G U : ℝ) := by
            exact_mod_cast sum_subCliqueNum_le_of_isCompleteBlockade (fun i => (hB_props i).1) hcomp
          have hex_i : ∃ i ∈ (Finset.univ : Finset (Fin k)),
              (subCliqueNum G (B i) : ℝ) ≤ (subCliqueNum G U : ℝ) / (k : ℝ) := by
            by_contra hnot
            push Not at hnot
            have hlt := Finset.sum_lt_sum_of_nonempty hfin_ne hnot
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel₀ _ hk_pos.ne'] at hlt
            linarith
          obtain ⟨i₀, _, hi₀_le⟩ := hex_i
          obtain ⟨hBi₀_U, hBi₀_ne, hBi₀_lt, hU_le_kB⟩ := hB_props i₀
          have hih := ih (B i₀).card (by rw [← hn]; exact hBi₀_lt) rfl (hBi₀_U.trans hUU₀) hBi₀_ne
          have hcl_pow : (subCliqueNum G (B i₀) : ℝ) ^ D ≤
              ((subCliqueNum G U : ℝ) ^ D) / ((k : ℝ) ^ D) := by
            rw [← Real.div_rpow (by positivity) hk_pos.le]
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) hi₀_le hD_pos.le
          have hind_pow : (subIndepNum G (B i₀) : ℝ) ^ D ≤ (subIndepNum G U : ℝ) ^ D :=
            Real.rpow_le_rpow (Nat.cast_nonneg _)
              (by exact_mod_cast subIndepNum_mono hBi₀_U) hD_pos.le
          calc
            (U.card : ℝ) ≤ ((k : ℝ) ^ D) * ((B i₀).card : ℝ) := hU_le_kB
            _ ≤ ((k : ℝ) ^ D) *
                (M * ((subCliqueNum G (B i₀) : ℝ) ^ D) * ((subIndepNum G (B i₀) : ℝ) ^ D)) :=
              mul_le_mul_of_nonneg_left hih hkD_pos.le
            _ ≤ ((k : ℝ) ^ D) *
                (M * (((subCliqueNum G U : ℝ) ^ D) / ((k : ℝ) ^ D)) *
                  ((subIndepNum G U : ℝ) ^ D)) := by
              refine mul_le_mul_of_nonneg_left ?_ hkD_pos.le
              have h1 : M * ((subCliqueNum G (B i₀) : ℝ) ^ D) ≤
                  M * (((subCliqueNum G U : ℝ) ^ D) / ((k : ℝ) ^ D)) :=
                mul_le_mul_of_nonneg_left hcl_pow (by linarith)
              exact mul_le_mul h1 hind_pow (by positivity) (by positivity)
            _ = M * ((subCliqueNum G U : ℝ) ^ D) * ((subIndepNum G U : ℝ) ^ D) := by
              field_simp [hkD_pos.ne']
        · -- Anticomplete blockade: average `subIndepNum G (B i)` over `i : Fin k`
          have hsum : ∑ i : Fin k, (subIndepNum G (B i) : ℝ) ≤ (subIndepNum G U : ℝ) := by
            exact_mod_cast sum_subIndepNum_le_of_isAnticompleteBlockade
              (fun i => (hB_props i).1) hanti
          have hex_i : ∃ i ∈ (Finset.univ : Finset (Fin k)),
              (subIndepNum G (B i) : ℝ) ≤ (subIndepNum G U : ℝ) / (k : ℝ) := by
            by_contra hnot
            push Not at hnot
            have hlt := Finset.sum_lt_sum_of_nonempty hfin_ne hnot
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel₀ _ hk_pos.ne'] at hlt
            linarith
          obtain ⟨i₀, _, hi₀_le⟩ := hex_i
          obtain ⟨hBi₀_U, hBi₀_ne, hBi₀_lt, hU_le_kB⟩ := hB_props i₀
          have hih := ih (B i₀).card (by rw [← hn]; exact hBi₀_lt) rfl (hBi₀_U.trans hUU₀) hBi₀_ne
          have hind_pow : (subIndepNum G (B i₀) : ℝ) ^ D ≤
              ((subIndepNum G U : ℝ) ^ D) / ((k : ℝ) ^ D) := by
            rw [← Real.div_rpow (by positivity) hk_pos.le]
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) hi₀_le hD_pos.le
          have hcl_pow : (subCliqueNum G (B i₀) : ℝ) ^ D ≤ (subCliqueNum G U : ℝ) ^ D :=
            Real.rpow_le_rpow (Nat.cast_nonneg _)
              (by exact_mod_cast subCliqueNum_mono hBi₀_U) hD_pos.le
          calc
            (U.card : ℝ) ≤ ((k : ℝ) ^ D) * ((B i₀).card : ℝ) := hU_le_kB
            _ ≤ ((k : ℝ) ^ D) *
                (M * ((subCliqueNum G (B i₀) : ℝ) ^ D) * ((subIndepNum G (B i₀) : ℝ) ^ D)) :=
              mul_le_mul_of_nonneg_left hih hkD_pos.le
            _ ≤ ((k : ℝ) ^ D) *
                (M * ((subCliqueNum G U : ℝ) ^ D) *
                  (((subIndepNum G U : ℝ) ^ D) / ((k : ℝ) ^ D))) := by
              refine mul_le_mul_of_nonneg_left ?_ hkD_pos.le
              have h1 : M * ((subCliqueNum G (B i₀) : ℝ) ^ D) ≤
                  M * ((subCliqueNum G U : ℝ) ^ D) :=
                mul_le_mul_of_nonneg_left hcl_pow (by linarith)
              exact mul_le_mul h1 hind_pow (by positivity) (by positivity)
            _ = M * ((subCliqueNum G U : ℝ) ^ D) * ((subIndepNum G U : ℝ) ^ D) := by
              field_simp [hkD_pos.ne']

/-- Canonical induced `SimpleGraph (Fin U.card)` associated with a finite subset `U : Finset V`. -/
noncomputable def induceFinEquiv {V : Type*} (U : Finset V) : Fin U.card ≃ ↥U :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm

noncomputable def induceFinGraph {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    SimpleGraph (Fin U.card) :=
  SimpleGraph.comap (fun i : Fin U.card => (induceFinEquiv U i).1) G

theorem inducedFree_induceFinGraph {U_H V : Type*} {H : SimpleGraph U_H} {G : SimpleGraph V}
    (hfree : InducedFree H G) (U : Finset V) :
    InducedFree H (induceFinGraph G U) := by
  refine ⟨fun φ => hfree.false ?_⟩
  exact
    { toFun := fun x => (induceFinEquiv U (φ x)).1
      inj' := fun x y h => φ.injective ((induceFinEquiv U).injective (Subtype.ext h))
      map_rel_iff' := fun {x y} => φ.map_rel_iff }

/-- **Global Polynomial-Blockade Criterion for the Erdős–Hajnal Property**:
If there exist `D ≥ 1` and `M ≥ 2` such that every `m`-vertex induced-`H`-free graph `G'` with
`M < m` either already satisfies `m ≤ M * ω(G')^D * α(G')^D` or admits a complete or anticomplete
blockade `B : Fin k → Finset (Fin m)` (`2 ≤ k`) of nonempty proper subsets (`|B i| < m`) with
`m ≤ k^D * |B i|`, then `HasErdosHajnalProperty H` holds. -/
theorem hasErdosHajnalProperty_of_polynomialBlockade
    {U_H : Type*} {H : SimpleGraph U_H}
    {D M : ℝ} (hD : 1 ≤ D) (hM : 2 ≤ M)
    (hblock : ∀ (m : ℕ) (G' : SimpleGraph (Fin m)),
      InducedFree H G' → M < (m : ℝ) →
        (m : ℝ) ≤ M * ((G'.cliqueNum : ℝ) ^ D) * ((G'.indepNum : ℝ) ^ D) ∨
        ∃ (k : ℕ) (B : Fin k → Finset (Fin m)),
          2 ≤ k ∧
          (∀ i : Fin k, (B i).Nonempty ∧ (B i).card < m ∧
            (m : ℝ) ≤ ((k : ℝ) ^ D) * ((B i).card : ℝ)) ∧
          (IsCompleteBlockade G' B ∨ IsAnticompleteBlockade G' B)) :
    HasErdosHajnalProperty H := by
  -- First deduce `(n : ℝ) ≤ M * ω(G)^D * α(G)^D` for every `n ≥ 1` and induced-`H`-free `G`
  have hmult : ∀ (n : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      InducedFree H G →
        (n : ℝ) ≤ M * ((G.cliqueNum : ℝ) ^ D) * ((G.indepNum : ℝ) ^ D) := by
    intro n hn G hfree
    have hM1 : 1 ≤ M := by linarith
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hmain := card_le_mul_subCliqueNum_rpow_subIndepNum_rpow G hD hM1
      (U₀ := Finset.univ) ?_ (Finset.Subset.refl Finset.univ) huniv_ne
    · have hcard : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by simp
      rw [hcard] at hmain
      have hD_nn : 0 ≤ D := by linarith
      have hcl_le : (subCliqueNum G Finset.univ : ℝ) ^ D ≤ (G.cliqueNum : ℝ) ^ D :=
        Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast subCliqueNum_le_cliqueNum G Finset.univ) hD_nn
      have hind_le : (subIndepNum G Finset.univ : ℝ) ^ D ≤ (G.indepNum : ℝ) ^ D :=
        Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast subIndepNum_le_indepNum G Finset.univ) hD_nn
      calc
        (n : ℝ) ≤ M * ((subCliqueNum G Finset.univ : ℝ) ^ D) *
            ((subIndepNum G Finset.univ : ℝ) ^ D) := hmain
        _ ≤ M * ((G.cliqueNum : ℝ) ^ D) * ((G.indepNum : ℝ) ^ D) := by
          have h1 : M * ((subCliqueNum G Finset.univ : ℝ) ^ D) ≤
              M * ((G.cliqueNum : ℝ) ^ D) :=
            mul_le_mul_of_nonneg_left hcl_le (by linarith)
          exact mul_le_mul h1 hind_le (by positivity) (by positivity)
    · -- Transport `hblock` along `induceFinEquiv U'` from `Fin U'.card` to `U' ⊆ Fin n`
      intro U' _ hMU'
      let G' : SimpleGraph (Fin U'.card) := induceFinGraph G U'
      have hfree' : InducedFree H G' := inducedFree_induceFinGraph hfree U'
      let emb : Fin U'.card ↪ Fin n :=
        ⟨fun i => (induceFinEquiv U' i).1,
          fun i j h => (induceFinEquiv U').injective (Subtype.ext h)⟩
      have hmap_sub : ∀ S : Finset (Fin U'.card), S.map emb ⊆ U' := by
        intro S x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact (induceFinEquiv U' i).2
      have hcl_le' : G'.cliqueNum ≤ subCliqueNum G U' := by
        unfold SimpleGraph.cliqueNum
        refine csSup_le ⟨0, ⟨∅, by simp⟩⟩ ?_
        rintro r ⟨S, hS_cl, rfl⟩
        have hmap_cl : G.IsClique ((S.map emb : Finset (Fin n)) : Set (Fin n)) := by
          intro x hx y hy hxy
          rw [Finset.mem_coe] at hx hy
          obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨j, hjS, rfl⟩ := Finset.mem_map.mp hy
          exact hS_cl hiS hjS (fun hij => hxy (congr_arg emb hij))
        simpa using card_le_subCliqueNum_of_subset (hmap_sub S) hmap_cl
      have hind_le' : G'.indepNum ≤ subIndepNum G U' := by
        unfold SimpleGraph.indepNum
        refine csSup_le ⟨0, ⟨∅, ⟨by simp, rfl⟩⟩⟩ ?_
        rintro r ⟨S, hS_ind, rfl⟩
        have hmap_ind : G.IsIndepSet ((S.map emb : Finset (Fin n)) : Set (Fin n)) := by
          intro x hx y hy hxy
          rw [Finset.mem_coe] at hx hy
          obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨j, hjS, rfl⟩ := Finset.mem_map.mp hy
          exact hS_ind hiS hjS (fun hij => hxy (congr_arg emb hij))
        simpa using card_le_subIndepNum_of_subset (hmap_sub S) hmap_ind
      rcases hblock U'.card G' hfree' hMU' with hbase' | ⟨k, B', hk2, hB'_props, hB'_pure⟩
      · left
        have hD_nn : 0 ≤ D := by linarith
        have h1 : (G'.cliqueNum : ℝ) ^ D ≤ (subCliqueNum G U' : ℝ) ^ D :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hcl_le') hD_nn
        have h2 : (G'.indepNum : ℝ) ^ D ≤ (subIndepNum G U' : ℝ) ^ D :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hind_le') hD_nn
        calc
          (U'.card : ℝ) ≤ M * ((G'.cliqueNum : ℝ) ^ D) * ((G'.indepNum : ℝ) ^ D) := hbase'
          _ ≤ M * ((subCliqueNum G U' : ℝ) ^ D) * ((subIndepNum G U' : ℝ) ^ D) := by
            have hm1 : M * ((G'.cliqueNum : ℝ) ^ D) ≤ M * ((subCliqueNum G U' : ℝ) ^ D) :=
              mul_le_mul_of_nonneg_left h1 (by linarith)
            exact mul_le_mul hm1 h2 (by positivity) (by positivity)
      · right
        let B : Fin k → Finset (Fin n) := fun i => (B' i).map emb
        refine ⟨k, B, hk2, fun i => ?_, ?_⟩
        · obtain ⟨hne, hlt, hge⟩ := hB'_props i
          refine ⟨hmap_sub (B' i), hne.map, ?_, ?_⟩
          · simpa [B] using hlt
          · simpa [B] using hge
        · have hdisj_map : ∀ {S₁ S₂ : Finset (Fin U'.card)},
              Disjoint S₁ S₂ → Disjoint (S₁.map emb) (S₂.map emb) := by
            intro S₁ S₂ h12
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_map.mp hx₁
            obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_map.mp hx₂
            have : i₁ = i₂ := emb.injective heq.symm
            subst this
            exact Finset.disjoint_left.mp h12 hi₁ hi₂
          rcases hB'_pure with hcomp' | hanti'
          · left
            intro i j hij
            refine ⟨hdisj_map (hcomp' i j hij).1, ?_⟩
            intro x hx y hy
            obtain ⟨ix, hix, rfl⟩ := Finset.mem_map.mp hx
            obtain ⟨jy, hjy, rfl⟩ := Finset.mem_map.mp hy
            exact (hcomp' i j hij).2 ix hix jy hjy
          · right
            intro i j hij
            refine ⟨hdisj_map (hanti' i j hij).1, ?_⟩
            intro x hx y hy
            obtain ⟨ix, hix, rfl⟩ := Finset.mem_map.mp hx
            obtain ⟨jy, hjy, rfl⟩ := Finset.mem_map.mp hy
            exact (hanti' i j hij).2 ix hix jy hjy
  -- Convert `n ≤ M * homogNum(G)^(2 * D)` into `n ^ c ≤ homogNum G` for all `n : ℕ`
  have hM2_gt1 : 1 < M ^ 2 := by nlinarith
  have hlogM2_pos : 0 < Real.log (M ^ 2) := Real.log_pos hM2_gt1
  let c : ℝ := min (1 / (4 * D)) (Real.log 2 / Real.log (M ^ 2))
  have hc_pos : 0 < c := lt_min (by positivity) (div_pos (Real.log_pos (by norm_num)) hlogM2_pos)
  refine ⟨c, hc_pos, fun n G hfree => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [Real.zero_rpow hc_pos.ne']
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with hn1 | hn_ge2
    · subst hn1
      simpa using (by exact_mod_cast one_le_homogNum le_rfl G : (1 : ℝ) ≤ (homogNum G : ℝ))
    · by_cases hlarge : M ^ 2 ≤ (n : ℝ)
      · have hD_nn : 0 ≤ D := by linarith
        have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hn_r_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have h1 := hmult n hn_pos G hfree
        have hcl_h : (G.cliqueNum : ℝ) ^ D ≤ (homogNum G : ℝ) ^ D :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast le_max_left _ _) hD_nn
        have hind_h : (G.indepNum : ℝ) ^ D ≤ (homogNum G : ℝ) ^ D :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast le_max_right _ _) hD_nn
        have hhom_2D : (n : ℝ) ≤ M * ((homogNum G : ℝ) ^ (2 * D)) := by
          have hmul_hom : ((homogNum G : ℝ) ^ D) * ((homogNum G : ℝ) ^ D) =
              (homogNum G : ℝ) ^ (2 * D) := by
            rw [← Real.rpow_add (by
              have := one_le_homogNum hn_pos G
              have hr : (1 : ℝ) ≤ (homogNum G : ℝ) := by exact_mod_cast this
              linarith)]
            ring_nf
          have hstep1 : M * ((G.cliqueNum : ℝ) ^ D) * ((G.indepNum : ℝ) ^ D) ≤
              M * ((homogNum G : ℝ) ^ D) * ((homogNum G : ℝ) ^ D) := by
            have ha : M * ((G.cliqueNum : ℝ) ^ D) ≤ M * ((homogNum G : ℝ) ^ D) :=
              mul_le_mul_of_nonneg_left hcl_h (by linarith)
            exact mul_le_mul ha hind_h (by positivity) (by positivity)
          calc
            (n : ℝ) ≤ M * ((G.cliqueNum : ℝ) ^ D) * ((G.indepNum : ℝ) ^ D) := h1
            _ ≤ M * ((homogNum G : ℝ) ^ D) * ((homogNum G : ℝ) ^ D) := hstep1
            _ = M * (((homogNum G : ℝ) ^ D) * ((homogNum G : ℝ) ^ D)) := by ring
            _ = M * ((homogNum G : ℝ) ^ (2 * D)) := by rw [hmul_hom]
        -- Since `M ^ 2 ≤ n`, `M ≤ n ^ (1 / 2)`, so `n ^ (1 / 2) ≤ (homogNum G) ^ (2 * D)`
        have hM_le_sqrt : M ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          have hr : (M ^ 2) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hlarge (by norm_num)
          have hM_eq : (M ^ 2) ^ (1 / 2 : ℝ) = M := by
            rw [← Real.rpow_natCast M 2, ← Real.rpow_mul (by linarith)]
            norm_num
          rwa [hM_eq] at hr
        have hsqrt_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (homogNum G : ℝ) ^ (2 * D) := by
          have hprod : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
            rw [← Real.rpow_add hn_r_pos]
            norm_num
          have hpos_sq : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_r_pos _
          have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤
              (n : ℝ) ^ (1 / 2 : ℝ) * ((homogNum G : ℝ) ^ (2 * D)) := by
            rw [hprod]
            exact hhom_2D.trans (mul_le_mul_of_nonneg_right hM_le_sqrt (by positivity))
          exact le_of_mul_le_mul_left hmul hpos_sq
        have h4D : (n : ℝ) ^ (1 / (4 * D)) ≤ (homogNum G : ℝ) := by
          have hr := Real.rpow_le_rpow (by positivity) hsqrt_le
            (show 0 ≤ 1 / (2 * D) by positivity)
          rw [← Real.rpow_mul hn_r_pos.le, ← Real.rpow_mul (Nat.cast_nonneg _)] at hr
          have he1 : (1 / 2 : ℝ) * (1 / (2 * D)) = 1 / (4 * D) := by ring
          have he2 : (2 * D) * (1 / (2 * D)) = 1 := by field_simp [show 2 * D ≠ 0 by positivity]
          rw [he1, he2, Real.rpow_one] at hr
          exact hr
        exact (Real.rpow_le_rpow_of_exponent_le hn_r_ge1 (min_le_left _ _)).trans h4D
      · -- Small `2 ≤ n < M ^ 2`: `n ^ c ≤ (M ^ 2) ^ c ≤ 2 ≤ homogNum G`
        have hn_lt : (n : ℝ) ≤ M ^ 2 := (not_le.mp hlarge).le
        have h2_le : (2 : ℝ) ≤ (homogNum G : ℝ) := by
          exact_mod_cast two_le_homogNum hn_ge2 G
        calc
          (n : ℝ) ^ c ≤ (M ^ 2) ^ c :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hn_lt hc_pos.le
          _ ≤ (M ^ 2) ^ (Real.log 2 / Real.log (M ^ 2)) :=
            Real.rpow_le_rpow_of_exponent_le hM2_gt1.le (min_le_right _ _)
          _ = 2 := by
            rw [Real.rpow_def_of_pos (by positivity),
              mul_div_cancel₀ _ hlogM2_pos.ne', Real.exp_log (by norm_num)]
          _ ≤ (homogNum G : ℝ) := h2_le

/-- **Alon–Pach–Solymosi / Cograph-Pair Special Case (`hasErdosHajnalProperty_of_linearPurePair`)**:
If there exists `δ ∈ (0, 1/2]` and `M ≥ 2` such that every `m`-vertex induced-`H`-free graph `G'`
with `M < m` contains a linear-sized pure pair `IsPurePair G' A B` (`δ * m ≤ |A|`, `δ * m ≤ |B|`,
with `|A| < m` and `|B| < m`), then `HasErdosHajnalProperty H` holds. -/
theorem hasErdosHajnalProperty_of_linearPurePair
    {U_H : Type*} {H : SimpleGraph U_H}
    {δ M : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hM : 2 ≤ M)
    (hpure : ∀ (m : ℕ) (G' : SimpleGraph (Fin m)),
      InducedFree H G' → M < (m : ℝ) →
        ∃ A B : Finset (Fin m),
          A.card < m ∧ B.card < m ∧
          δ * (m : ℝ) ≤ (A.card : ℝ) ∧ δ * (m : ℝ) ≤ (B.card : ℝ) ∧
          IsPurePair G' A B) :
    HasErdosHajnalProperty H := by
  -- Set `D = log(1 / δ) / log 2 ≥ 1`, so `2 ^ D = 1 / δ`
  have hinv_ge2 : 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D : ℝ := Real.log (1 / δ) / Real.log 2
  have hD_ge1 : 1 ≤ D := by
    dsimp only [D]
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) hinv_ge2
  have h2D : (2 : ℝ) ^ D = 1 / δ := by
    dsimp only [D]
    rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog2_pos.ne',
      Real.exp_log (by positivity)]
  refine hasErdosHajnalProperty_of_polynomialBlockade hD_ge1 hM (fun m G' hfree hMm => ?_)
  right
  obtain ⟨A, B, hAm, hBm, hA_card, hB_card, hAB_pure⟩ := hpure m G' hfree hMm
  let blk : Fin 2 → Finset (Fin m) := fun i => if i.1 = 0 then A else B
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hA_ne : A.Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (mul_pos hδ0 hm_pos) hA_card
    exact_mod_cast this
  have hB_ne : B.Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (mul_pos hδ0 hm_pos) hB_card
    exact_mod_cast this
  refine ⟨2, blk, le_rfl, fun i => ?_, ?_⟩
  · fin_cases i
    · dsimp only [blk]; simp only [↓reduceIte]
      refine ⟨hA_ne, hAm, ?_⟩
      rw [Nat.cast_two, h2D, one_div_mul_eq_div, le_div_iff₀' hδ0]
      exact hA_card
    · dsimp only [blk]; simp only [Nat.one_ne_zero, ↓reduceIte]
      refine ⟨hB_ne, hBm, ?_⟩
      rw [Nat.cast_two, h2D, one_div_mul_eq_div, le_div_iff₀' hδ0]
      exact hB_card
  · rcases hAB_pure with hcomp | hanti
    · left
      intro i j hij
      fin_cases i <;> fin_cases j <;> try contradiction
      · dsimp only [blk]; simp only [↓reduceIte, Nat.one_ne_zero]
        exact hcomp
      · dsimp only [blk]; simp only [↓reduceIte, Nat.one_ne_zero]
        exact ⟨hcomp.1.symm, fun b hb a ha => (hcomp.2 a ha b hb).symm⟩
    · right
      intro i j hij
      fin_cases i <;> fin_cases j <;> try contradiction
      · dsimp only [blk]; simp only [↓reduceIte, Nat.one_ne_zero]
        exact hanti
      · dsimp only [blk]; simp only [↓reduceIte, Nat.one_ne_zero]
        exact ⟨hanti.1.symm, fun b hb a ha hadj => hanti.2 a ha b hb hadj.symm⟩

end TruthMines.ErdosHajnal
