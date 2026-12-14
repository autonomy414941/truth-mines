/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6SpernerLayerBlockade

/-!
# Co-Degeneracy `D`-Cores, Supersaturated Wagon `2K_2` Cross-Non-Edge Forcing, Dyadic Regularization, and Zero-Co-Degree Elimination for Single-Forbidden `C_6`

This module resolves the global **zero-co-degree persistence (`B₀`) escape route** identified in
`C6SpernerLayerBlockade.lean` by proving that in any subset `W` not already containing a polynomial
co-degeneracy clique, global Turán + Cauchy–Schwarz supersaturation of induced `2K_2` quadruples
(dually, induced `C_4`'s in the 3-prism-free complement `F = Gᶜ`) unconditionally forces a
non-edge `u ≁ v` with dense cross-private non-edges between `A_{u,v} = N(v) \ N[u]` and
`B_{u,v} = N(u) \ N[v]`:

1. **Co-Degeneracy Clique Bound & Minimum-Non-Degree `(D + 1)`-Core Dichotomy**
   (`IsCoDegenerate`, `card_le_succ_mul_subCliqueNum_of_isCoDegenerate`,
   `exists_partition_coDegenerate_and_minNondeg_core`,
   `degeneracy_clique_or_minNondeg_core`):
   * Every finite vertex subset `W` partitions into a `D`-co-degenerate peeled set `W \ S` and a
     minimum-non-degree `(D + 1)`-core `S ⊆ W`, forcing **either** a greedy clique
     `W.card ≤ 2 * (D + 1) * subCliqueNum G W` **or** a surviving core `S ⊆ W` with
     `W.card < 2 * S.card` where **every** vertex `u ∈ S` has `D + 1 ≤ nondeg_S(u)`.
2. **Exact Turán Ordered-Edge Supersaturation & Four-Fold Induced-`2K_2` Cross-Non-Edge Theorem**
   (`turan_ordered_edges_ge_of_subIndepNum_le`,
   `exists_nonedge_crossNonedges_ge_of_minNondeg_core`):
   * Proves `X.card ^ 2 ≤ a * E_ord(X) + a * X.card` whenever `subIndepNum G X ≤ a`, establishes an
     exact 1-to-1 ordered-quadruple double-counting identity equating cross-private non-edges
     `E_non(A_S(u, v), B_S(u, v))` across all ordered non-edges `(u, v)` of `S` with ordered
     edges inside common non-neighborhoods `M_S(u) ∩ M_S(b)` across all ordered edges `(u, b)` of
     `S`, and proves that whenever `2 * a ≤ D` and `4 * a ^ 2 * S.card ≤ D ^ 2`, there **always**
     exists a non-edge `u ≁ v` in `S` with
     `D ^ 3 ≤ 8 * a ^ 3 * S.card * E_non(A_S(u, v), B_S(u, v))` — refuting global `B₀` persistence.
3. **Dyadic Non-Degree Regularization & Grand Supersaturated Sperner/Chain-Drop Dichotomy**
   (`exists_dyadic_regularized_probe_zone`,
   `global_supersaturated_dichotomy_of_inducedFree_cycleGraph_six`,
   `supersaturated_sqrtClique_or_sqrtChainDrop_of_inducedFree_cycleGraph_six`):
   * Regularizes `A_S(u, v)` into a heavy dyadic slice `A_⋆` where every vertex has non-degree in
     `[Δ / 2, Δ]` into `B_S(u, v)` with `D ^ 3 ≤ 32 * a ^ 3 * W.card ^ 2 * Δ`, feeding directly
     into `C6SpernerLayerBlockade.lean` to yield either a `(1 / 2)`-multiplicative `α`-drop on
     `A_⋆`, an `r`-block coalesced complete blockade of blocks `≥ Δ` in `B \ B₀`, or a `(3 / 4)`- /
     `d₀`-chain-drop of size `≥ Δ / 4` in `B \ B₀`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Co-Degeneracy Clique Extraction & Minimum-Non-Degree `(D + 1)`-Core Dichotomy -/

/-- A finite vertex set `P : Finset V` is `D`-co-degenerate in `G` (equivalently, `D`-degenerate in
the complement graph `Gᶜ`) if every nonempty subset `Q ⊆ P` contains a vertex with at most `D`
non-neighbors inside `Q`. -/
def IsCoDegenerate {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (P : Finset V) : Prop :=
  ∀ Q : Finset V, Q ⊆ P → Q.Nonempty →
    ∃ x ∈ Q, (Q.filter (fun w => x ≠ w ∧ ¬ G.Adj x w)).card ≤ D

/-- **Greedy Clique Lower Bound on `D`-Co-Degenerate Vertex Sets**:
Every `D`-co-degenerate finite set `P` satisfies `P.card ≤ (D + 1) * subCliqueNum G P`. -/
theorem card_le_succ_mul_subCliqueNum_of_isCoDegenerate
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} {P : Finset V} (hdeg : IsCoDegenerate G D P) :
    P.card ≤ (D + 1) * subCliqueNum G P := by
  have hrec : ∀ (n : ℕ) (Q : Finset V), Q.card = n → Q ⊆ P →
      Q.card ≤ (D + 1) * subCliqueNum G Q := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro Q hQn hQP
      by_cases hQ_ne : Q.Nonempty
      · obtain ⟨x, hxQ, hxD⟩ := hdeg Q hQP hQ_ne
        let N_Q := Q.filter (fun w => G.Adj x w)
        let M_Q := Q.filter (fun w => x ≠ w ∧ ¬ G.Adj x w)
        have hQ_sub : Q ⊆ insert x (M_Q ∪ N_Q) := by
          intro w hw
          by_cases hxw : x = w
          · subst hxw; exact Finset.mem_insert_self x _
          · apply Finset.mem_insert_of_mem
            by_cases hadj : G.Adj x w
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hadj⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hxw, hadj⟩)
        have hQ_card_le : Q.card ≤ (D + 1) + N_Q.card := by
          calc
            Q.card ≤ (insert x (M_Q ∪ N_Q)).card := Finset.card_le_card hQ_sub
            _ ≤ 1 + (M_Q ∪ N_Q).card := by
              have := Finset.card_insert_le x (M_Q ∪ N_Q); omega
            _ ≤ 1 + (M_Q.card + N_Q.card) := Nat.add_le_add_left (Finset.card_union_le _ _) 1
            _ ≤ (D + 1) + N_Q.card := by dsimp only [M_Q]; omega
        have hx_not_NQ : x ∉ N_Q := fun h => G.ne_of_adj (Finset.mem_filter.mp h).2 rfl
        have hNQ_lt : N_Q.card < n := by
          rw [← hQn]
          exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => hx_not_NQ (h hxQ)⟩
        have hih_NQ := ih N_Q.card hNQ_lt N_Q rfl ((Finset.filter_subset _ _).trans hQP)
        obtain ⟨C, hC_NQ, hC_cl, hC_eq⟩ := exists_isClique_card_eq_subCliqueNum G N_Q
        have hx_not_C : x ∉ C := fun h => hx_not_NQ (hC_NQ h)
        have hins_Q : insert x C ⊆ Q :=
          Finset.insert_subset hxQ (hC_NQ.trans (Finset.filter_subset _ _))
        have hins_cl : G.IsClique ((insert x C : Finset V) : Set V) := by
          intro y₁ hy₁ y₂ hy₂ hne12
          rw [Finset.mem_coe] at hy₁ hy₂
          rcases Finset.mem_insert.mp hy₁ with rfl | hy₁C <;>
            rcases Finset.mem_insert.mp hy₂ with rfl | hy₂C
          · exact (hne12 rfl).elim
          · exact (Finset.mem_filter.mp (hC_NQ hy₂C)).2
          · exact ((Finset.mem_filter.mp (hC_NQ hy₁C)).2).symm
          · exact hC_cl hy₁C hy₂C hne12
        have hcl_step : subCliqueNum G N_Q + 1 ≤ subCliqueNum G Q := by
          have := card_le_subCliqueNum_of_subset hins_Q hins_cl
          rw [Finset.card_insert_of_notMem hx_not_C, hC_eq] at this
          omega
        calc
          Q.card ≤ (D + 1) + N_Q.card := hQ_card_le
          _ ≤ (D + 1) + (D + 1) * subCliqueNum G N_Q := Nat.add_le_add_left hih_NQ (D + 1)
          _ = (D + 1) * (subCliqueNum G N_Q + 1) := by ring
          _ ≤ (D + 1) * subCliqueNum G Q := Nat.mul_le_mul_left (D + 1) hcl_step
      · rw [Finset.not_nonempty_iff_eq_empty.mp hQ_ne, Finset.card_empty]
        exact Nat.zero_le _
  exact hrec P.card P rfl Subset.rfl

/-- **Exact Peeling Partition into a `D`-Co-Degenerate Prefix and a `(D + 1)`-Non-Degree Core**:
Every finite subset `W : Finset V` contains a core `S ⊆ W` such that every vertex `u ∈ S` has at
least `D + 1` non-neighbors inside `S` and `W \ S` is `D`-co-degenerate. -/
theorem exists_partition_coDegenerate_and_minNondeg_core
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (W : Finset V) :
    ∃ S ⊆ W,
      (∀ u ∈ S, D + 1 ≤ (S.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) ∧
      IsCoDegenerate G D (W \ S) := by
  have hmain : ∀ (n : ℕ) (U : Finset V), U.card = n →
      ∃ S ⊆ U,
        (∀ u ∈ S, D + 1 ≤ (S.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) ∧
        IsCoDegenerate G D (U \ S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hUn
      by_cases hex : ∃ x ∈ U, (U.filter (fun w => x ≠ w ∧ ¬ G.Adj x w)).card ≤ D
      · obtain ⟨x, hxU, hxD⟩ := hex
        have hlt : (U.erase x).card < n := by
          rw [← hUn]
          exact Finset.card_erase_lt_of_mem hxU
        obtain ⟨S, hSU', hS_core, hS_deg⟩ := ih (U.erase x).card hlt (U.erase x) rfl
        have hSU : S ⊆ U := hSU'.trans (Finset.erase_subset x U)
        refine ⟨S, hSU, hS_core, ?_⟩
        intro Q hQ_sub hQ_ne
        by_cases hxQ : x ∈ Q
        · refine ⟨x, hxQ, ?_⟩
          have hsub : Q.filter (fun w => x ≠ w ∧ ¬ G.Adj x w) ⊆
              U.filter (fun w => x ≠ w ∧ ¬ G.Adj x w) :=
            Finset.filter_subset_filter _ (hQ_sub.trans Finset.sdiff_subset)
          exact (Finset.card_le_card hsub).trans hxD
        · have hQ_sub' : Q ⊆ U.erase x \ S := by
            intro y hy
            have hy_diff := Finset.mem_sdiff.mp (hQ_sub hy)
            exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨fun h => hxQ (h ▸ hy), hy_diff.1⟩, hy_diff.2⟩
          exact hS_deg Q hQ_sub' hQ_ne
      · refine ⟨U, Subset.rfl, fun u hu => ?_, ?_⟩
        · push Not at hex
          have := hex u hu
          omega
        · rw [Finset.sdiff_self]
          intro Q hQ hQ_ne
          exact (Finset.not_nonempty_empty (Finset.subset_empty.mp hQ ▸ hQ_ne)).elim
  exact hmain W.card W rfl

/-- **Co-Degeneracy Clique vs. Minimum-Non-Degree `(D + 1)`-Core Dichotomy**:
For every finite graph `G`, subset `W : Finset V`, and threshold `D : ℕ`, **either**:
1. `W.card ≤ 2 * (D + 1) * subCliqueNum G W`, **or**
2. there exists `S ⊆ W` with `W.card < 2 * S.card` such that every `u ∈ S` satisfies
   `D + 1 ≤ (S.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card`. -/
theorem degeneracy_clique_or_minNondeg_core
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (W : Finset V) :
    W.card ≤ 2 * (D + 1) * subCliqueNum G W ∨
    (∃ S ⊆ W, W.card < 2 * S.card ∧
      ∀ u ∈ S, D + 1 ≤ (S.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) := by
  obtain ⟨S, hSW, hS_core, hWS_deg⟩ := exists_partition_coDegenerate_and_minNondeg_core G D W
  by_cases hhalf : W.card < 2 * S.card
  · exact Or.inr ⟨S, hSW, hhalf, hS_core⟩
  · left
    have hsplit : (W \ S).card + S.card = W.card := Finset.card_sdiff_add_card_eq_card hSW
    have hWS_ge : W.card ≤ 2 * (W \ S).card := by omega
    have hcl_WS := card_le_succ_mul_subCliqueNum_of_isCoDegenerate G hWS_deg
    have hcl_mono : subCliqueNum G (W \ S) ≤ subCliqueNum G W :=
      subCliqueNum_mono Finset.sdiff_subset
    calc
      W.card ≤ 2 * (W \ S).card := hWS_ge
      _ ≤ 2 * ((D + 1) * subCliqueNum G (W \ S)) := Nat.mul_le_mul_left 2 hcl_WS
      _ ≤ 2 * ((D + 1) * subCliqueNum G W) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (D + 1) hcl_mono)
      _ = 2 * (D + 1) * subCliqueNum G W := by ring

/-! ## Part 2: Turán Ordered-Edge Supersaturation & Four-Fold Induced-`2K_2` Cross-Non-Edge Forcing -/

/-- **Turán Ordered-Edge Supersaturation Lower Bound**:
For every finite graph `G`, subset `X : Finset V`, and `a : ℕ` with `subIndepNum G X ≤ a`,
`X.card ^ 2 ≤ a * (∑ u ∈ X, (X.filter (fun v => G.Adj u v)).card) + a * X.card`. -/
theorem turan_ordered_edges_ge_of_subIndepNum_le
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (a : ℕ) {X : Finset V}, subIndepNum G X ≤ a →
      X.card ^ 2 ≤ a * (∑ u ∈ X, (X.filter (fun v => G.Adj u v)).card) + a * X.card := by
  intro a
  induction a with
  | zero =>
    intro X h0
    by_cases hne : X.Nonempty
    · have := one_le_subIndepNum (G := G) hne
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  | succ a ih =>
    intro X hX_ind
    by_cases hX_ne : X.Nonempty
    · rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · -- `a + 1 = 1`: `subIndepNum G X ≤ 1` forces `X` to be a clique!
        have hall_adj : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.Adj u v := by
          intro u hu v hv huv
          by_contra hnot
          have hind2 : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
            intro x hx y hy hxy
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact (hxy rfl).elim
            · exact hnot
            · exact fun h => hnot h.symm
            · exact (hxy rfl).elim
          have hsub2 : ({u, v} : Finset V) ⊆ X :=
            Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
          have hle := card_le_subIndepNum_of_subset hsub2 hind2
          rw [Finset.card_pair huv] at hle
          omega
        have hdeg_eq : ∀ u ∈ X, (X.filter (fun v => G.Adj u v)).card = X.card - 1 := by
          intro u hu
          have hfilt : X.filter (fun v => G.Adj u v) = X.erase u := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hvX, hadj⟩
              exact ⟨(G.ne_of_adj hadj).symm, hvX⟩
            · rintro ⟨hvu, hvX⟩
              exact ⟨hvX, hall_adj u hu v hvX hvu.symm⟩
          rw [hfilt, Finset.card_erase_of_mem hu]
        have hsum_eq : (∑ u ∈ X, (X.filter (fun v => G.Adj u v)).card) =
            X.card * (X.card - 1) := by
          rw [Finset.sum_congr rfl hdeg_eq, Finset.sum_const, smul_eq_mul]
        rw [hsum_eq]
        have hc_pos : 1 ≤ X.card := hX_ne.card_pos
        zify [hc_pos]
        ring_nf
        exact le_rfl
      · -- `a ≥ 1`: peel minimum-degree vertex `x₀ ∈ X` together with `N_X(x₀)`!
        obtain ⟨x₀, hx₀X, hx₀_min⟩ :=
          X.exists_min_image (fun u => (X.filter (fun v => G.Adj u v)).card) hX_ne
        let N₀ := X.filter (fun v => G.Adj x₀ v)
        let d₀ := N₀.card
        have hx₀_not_N₀ : x₀ ∉ N₀ := fun h => G.ne_of_adj (Finset.mem_filter.mp h).2 rfl
        let S_del : Finset V := insert x₀ N₀
        have hS_del_sub : S_del ⊆ X :=
          Finset.insert_subset hx₀X (Finset.filter_subset _ _)
        have hS_del_card : S_del.card = d₀ + 1 := Finset.card_insert_of_notMem hx₀_not_N₀
        let X' : Finset V := X \ S_del
        have hX_card_split : X.card = X'.card + d₀ + 1 := by
          have := Finset.card_sdiff_add_card_eq_card hS_del_sub
          dsimp only [X'] at *
          omega
        -- Every independent set in `X'` extends with `x₀` to an independent set in `X`
        have hX'_ind_le : subIndepNum G X' ≤ a := by
          obtain ⟨J, hJX', hJ_ind, hJ_eq⟩ := exists_isIndepSet_card_eq_subIndepNum G X'
          have hx₀_not_J : x₀ ∉ J := by
            intro h
            exact (Finset.mem_sdiff.mp (hJX' h)).2 (Finset.mem_insert_self x₀ N₀)
          have hins_X : insert x₀ J ⊆ X :=
            Finset.insert_subset hx₀X (hJX'.trans Finset.sdiff_subset)
          have hins_ind : G.IsIndepSet ((insert x₀ J : Finset V) : Set V) := by
            intro y₁ hy₁ y₂ hy₂ hne12
            rw [Finset.mem_coe] at hy₁ hy₂
            rcases Finset.mem_insert.mp hy₁ with rfl | hy₁J <;>
              rcases Finset.mem_insert.mp hy₂ with rfl | hy₂J
            · exact (hne12 rfl).elim
            · intro hadj
              have hy₂X' := Finset.mem_sdiff.mp (hJX' hy₂J)
              exact hy₂X'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy₂X'.1, hadj⟩))
            · intro hadj
              have hy₁X' := Finset.mem_sdiff.mp (hJX' hy₁J)
              exact hy₁X'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy₁X'.1, hadj.symm⟩))
            · exact hJ_ind hy₁J hy₂J hne12
          have hle := card_le_subIndepNum_of_subset hins_X hins_ind
          rw [Finset.card_insert_of_notMem hx₀_not_J, hJ_eq] at hle
          omega
        have hih := ih hX'_ind_le
        -- Decompose `E_ord(X)` across `S_del` and `X' = X \ S_del`
        let e_in := ∑ u ∈ S_del, (S_del.filter (fun v => G.Adj u v)).card
        let e_cross := ∑ u ∈ S_del, (X'.filter (fun v => G.Adj u v)).card
        have hfilt_split : ∀ u : V,
            (X.filter (fun v => G.Adj u v)).card =
              (S_del.filter (fun v => G.Adj u v)).card +
                (X'.filter (fun v => G.Adj u v)).card := by
          intro u
          have hdisj : Disjoint (S_del.filter (fun v => G.Adj u v))
              (X'.filter (fun v => G.Adj u v)) :=
            Finset.disjoint_filter_filter disjoint_sdiff_self_right
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1
          ext v
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, X']
          constructor
          · rintro ⟨hvX, hadj⟩
            by_cases hvS : v ∈ S_del
            · exact Or.inl ⟨hvS, hadj⟩
            · exact Or.inr ⟨⟨hvX, hvS⟩, hadj⟩
          · rintro (⟨hvS, hadj⟩ | ⟨⟨hvX, _⟩, hadj⟩)
            · exact ⟨hS_del_sub hvS, hadj⟩
            · exact ⟨hvX, hadj⟩
        have hcross_symm : (∑ u ∈ X', (S_del.filter (fun v => G.Adj u v)).card) = e_cross := by
          dsimp only [e_cross]
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
          simp [G.adj_comm]
        have hE_split : (∑ u ∈ X, (X.filter (fun v => G.Adj u v)).card) =
            e_in + 2 * e_cross + ∑ u ∈ X', (X'.filter (fun v => G.Adj u v)).card := by
          rw [← Finset.sum_sdiff hS_del_sub]
          have h1 : (∑ u ∈ S_del, (X.filter (fun v => G.Adj u v)).card) = e_in + e_cross := by
            simp_rw [hfilt_split, Finset.sum_add_distrib]; rfl
          have h2 : (∑ u ∈ X', (X.filter (fun v => G.Adj u v)).card) =
              e_cross + ∑ u ∈ X', (X'.filter (fun v => G.Adj u v)).card := by
            simp_rw [hfilt_split, Finset.sum_add_distrib, hcross_symm]
          change (∑ u ∈ X', (X.filter (fun v => G.Adj u v)).card) +
              (∑ u ∈ S_del, (X.filter (fun v => G.Adj u v)).card) = _
          rw [h1, h2]
          ring
        have hein_plus_ecross : (d₀ + 1) * d₀ ≤ e_in + e_cross := by
          have : e_in + e_cross = ∑ u ∈ S_del, (X.filter (fun v => G.Adj u v)).card := by
            simp_rw [hfilt_split, Finset.sum_add_distrib]; rfl
          rw [this]
          calc
            (d₀ + 1) * d₀ = ∑ _u ∈ S_del, d₀ := by
              rw [Finset.sum_const, smul_eq_mul, hS_del_card]
            _ ≤ ∑ u ∈ S_del, (X.filter (fun v => G.Adj u v)).card :=
              Finset.sum_le_sum (fun u hu => hx₀_min u (hS_del_sub hu))
        have hein_le : e_in ≤ (d₀ + 1) * d₀ := by
          calc
            e_in ≤ ∑ u ∈ S_del, (S_del.erase u).card := by
              refine Finset.sum_le_sum (fun u _ => Finset.card_le_card (fun v hv => ?_))
              obtain ⟨hvS, hadj⟩ := Finset.mem_filter.mp hv
              exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, hvS⟩
            _ = ∑ u ∈ S_del, d₀ := by
              refine Finset.sum_congr rfl (fun u hu => ?_)
              rw [Finset.card_erase_of_mem hu, hS_del_card]
              rfl
            _ = (d₀ + 1) * d₀ := by rw [Finset.sum_const, smul_eq_mul, hS_del_card]
        have hE_step : (∑ u ∈ X', (X'.filter (fun v => G.Adj u v)).card) + (d₀ + 1) * d₀ ≤
            ∑ u ∈ X, (X.filter (fun v => G.Adj u v)).card := by
          rw [hE_split]
          omega
        -- Finish via the exact square identity `(a * d₀ + a - n')^2 ≥ 0`!
        set E_X := ∑ u ∈ X, (X.filter (fun v => G.Adj u v)).card
        set E_X' := ∑ u ∈ X', (X'.filter (fun v => G.Adj u v)).card
        set n' := X'.card
        rw [hX_card_split]
        zify at hih hE_step ha_pos ⊢
        have hsq : (0 : ℤ) ≤ ((a : ℤ) * (d₀ : ℤ) + (a : ℤ) - (n' : ℤ)) ^ 2 := sq_nonneg _
        have hmul_ih : (0 : ℤ) ≤
            ((a : ℤ) + 1) * ((a : ℤ) * (E_X' : ℤ) + (a : ℤ) * (n' : ℤ) - (n' : ℤ) ^ 2) :=
          mul_nonneg (by linarith) (by linarith)
        have hmul_step : (0 : ℤ) ≤
            ((a : ℤ) * ((a : ℤ) + 1)) *
              ((E_X : ℤ) - (E_X' : ℤ) - ((d₀ : ℤ) + 1) * (d₀ : ℤ)) :=
          mul_nonneg (by positivity) (by linarith)
        have hid :
            (a : ℤ) * (((a : ℤ) + 1) * (E_X : ℤ) + ((a : ℤ) + 1) * ((n' : ℤ) + (d₀ : ℤ) + 1) -
              ((n' : ℤ) + (d₀ : ℤ) + 1) ^ 2) =
            ((a : ℤ) + 1) * ((a : ℤ) * (E_X' : ℤ) + (a : ℤ) * (n' : ℤ) - (n' : ℤ) ^ 2) +
            ((a : ℤ) * ((a : ℤ) + 1)) *
              ((E_X : ℤ) - (E_X' : ℤ) - ((d₀ : ℤ) + 1) * (d₀ : ℤ)) +
            ((a : ℤ) * (d₀ : ℤ) + (a : ℤ) - (n' : ℤ)) ^ 2 := by ring
        have hprod_nonneg : (0 : ℤ) ≤
            (a : ℤ) * (((a : ℤ) + 1) * (E_X : ℤ) + ((a : ℤ) + 1) * ((n' : ℤ) + (d₀ : ℤ) + 1) -
              ((n' : ℤ) + (d₀ : ℤ) + 1) ^ 2) := by linarith
        have hinner := nonneg_of_mul_nonneg_right hprod_nonneg ha_pos
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hX_ne]
      simp

/-- **Supersaturated Wagon Induced-`2K_2` Cross-Private Non-Edge Theorem**:
Let `G` be a finite graph and `S : Finset V` be nonempty with `subIndepNum G S ≤ a` (`1 ≤ a`),
minimum non-degree `D ≤ (S.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card` for all `u ∈ S`,
`2 * a ≤ D`, and `4 * a ^ 2 * S.card ≤ D ^ 2`.
Then **there exists a non-edge `u ≁ v` inside `S`** (`u ∈ S`, `v ∈ S`, `u ≠ v`, `¬ G.Adj u v`)
whose private neighborhoods
`A = S.filter (fun x => x ≠ u ∧ x ≠ v ∧ ¬ G.Adj u x ∧ G.Adj v x)` and
`B = S.filter (fun y => y ≠ u ∧ y ≠ v ∧ G.Adj u y ∧ ¬ G.Adj v y)`
contain so many cross-private non-edges that
`D ^ 3 ≤ 8 * a ^ 3 * S.card * (∑ x ∈ A, (B.filter (fun y => ¬ G.Adj x y)).card)`.
In particular, global zero-co-degree persistence (`B = B₀` across all non-edges) is impossible. -/
theorem exists_nonedge_crossNonedges_ge_of_minNondeg_core
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS_ne : S.Nonempty)
    {a D : ℕ} (ha_pos : 1 ≤ a) (hS_ind : subIndepNum G S ≤ a)
    (hmin_nondeg : ∀ u ∈ S, D ≤ (S.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)
    (h2a_le_D : 2 * a ≤ D)
    (h4a2N_le_D2 : 4 * a ^ 2 * S.card ≤ D ^ 2) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v ∧
      let A := S.filter (fun x => x ≠ u ∧ x ≠ v ∧ ¬ G.Adj u x ∧ G.Adj v x)
      let B := S.filter (fun y => y ≠ u ∧ y ≠ v ∧ G.Adj u y ∧ ¬ G.Adj v y)
      D ^ 3 ≤ 8 * a ^ 3 * S.card * (∑ x ∈ A, (B.filter (fun y => ¬ G.Adj x y)).card) := by
  let N := S.card
  have hN_pos : 1 ≤ N := hS_ne.card_pos
  have hD_pos : 1 ≤ D := by omega
  let M : V → Finset V := fun x => S.filter (fun w => x ≠ w ∧ ¬ G.Adj x w)
  let nonEdgesOrd : Finset (V × V) :=
    (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)
  let edgesOrd : Finset (V × V) :=
    (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  let crossNon : V × V → ℕ := fun p =>
    let A := S.filter (fun x => x ≠ p.1 ∧ x ≠ p.2 ∧ ¬ G.Adj p.1 x ∧ G.Adj p.2 x)
    let B := S.filter (fun y => y ≠ p.1 ∧ y ≠ p.2 ∧ G.Adj p.1 y ∧ ¬ G.Adj p.2 y)
    ∑ x ∈ A, (B.filter (fun y => ¬ G.Adj x y)).card
  let commNon : V × V → Finset V := fun p =>
    S.filter (fun w => p.1 ≠ w ∧ ¬ G.Adj p.1 w ∧ p.2 ≠ w ∧ ¬ G.Adj p.2 w)
  -- Total ordered non-edges `E_M = nonEdgesOrd.card = ∑ x ∈ S, (M x).card ≥ N * D ≥ 1`
  have hEM_eq : nonEdgesOrd.card = ∑ x ∈ S, (M x).card := by
    simp only [nonEdgesOrd, M, Finset.card_filter, Finset.sum_product]
  have hEM_ge_ND : N * D ≤ nonEdgesOrd.card := by
    rw [hEM_eq]
    calc
      N * D = ∑ _x ∈ S, D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ S, (M x).card := Finset.sum_le_sum (fun x hx => hmin_nondeg x hx)
  have hnonEdges_ne : nonEdgesOrd.Nonempty :=
    Finset.card_pos.mp (by nlinarith)
  -- Step 1: Count cherries `P = ∑ p ∈ edgesOrd, (commNon p).card = ∑ x ∈ S, E_ord(M x)`
  have ite_sum : ∀ (P_cond : Prop) [Decidable P_cond] (f : V → ℕ),
      (if P_cond then ∑ z ∈ S, f z else 0) = ∑ z ∈ S, (if P_cond then f z else 0) := by
    intro P_cond _ f
    by_cases h : P_cond <;> simp [h]
  let P : ℕ := ∑ p ∈ edgesOrd, (commNon p).card
  have hP_fubini : P = ∑ x ∈ S, ∑ u ∈ M x, ((M x).filter (fun b => G.Adj u b)).card := by
    dsimp only [P, edgesOrd, commNon, M]
    simp only [Finset.card_filter, Finset.sum_filter, Finset.sum_product, ite_sum, ← ite_and]
    refine (Finset.sum_congr rfl (fun u _ => Finset.sum_comm)).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun u _ =>
      Finset.sum_congr rfl (fun b _ => if_congr ?_ rfl rfl)))
    simp only [G.adj_comm, ne_comm]
    tauto
  -- Turán on each `M x` (`subIndepNum G (M x) ≤ a`): `2 * a * E_ord(M x) ≥ (M x).card ^ 2`
  have hP_ge_sq : (∑ x ∈ S, (M x).card ^ 2) ≤ 2 * a * P := by
    rw [hP_fubini, Finset.mul_sum]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have hMx_ind : subIndepNum G (M x) ≤ a :=
      (subIndepNum_mono (Finset.filter_subset _ _)).trans hS_ind
    have hturan := turan_ordered_edges_ge_of_subIndepNum_le G a hMx_ind
    have hdx_ge_D : D ≤ (M x).card := hmin_nondeg x hx
    have h2a_le_dx : 2 * a ≤ (M x).card := h2a_le_D.trans hdx_ge_D
    set Ex := ∑ u ∈ M x, ((M x).filter (fun b => G.Adj u b)).card
    -- `dx ^ 2 ≤ a * Ex + a * dx` and `2 * a * dx ≤ dx ^ 2` implies `dx ^ 2 ≤ 2 * a * Ex`!
    have hmul : 2 * a * (M x).card ≤ (M x).card ^ 2 := by nlinarith
    nlinarith
  have h2aP_ge_DEM : D * nonEdgesOrd.card ≤ 2 * a * P := by
    refine le_trans ?_ hP_ge_sq
    rw [hEM_eq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have hdx := hmin_nondeg x hx
    nlinarith
  have h2aP_ge_ND2 : N * D ^ 2 ≤ 2 * a * P := by
    have : N * D ^ 2 ≤ D * nonEdgesOrd.card := by nlinarith
    exact this.trans h2aP_ge_DEM
  -- Step 2: Four-fold Fubini identity `Q = ∑ p ∈ nonEdgesOrd, crossNon p = ∑ p ∈ edgesOrd, E_ord(commNon p)`
  let Q : ℕ := ∑ p ∈ nonEdgesOrd, crossNon p
  have hQ_fubini : Q = ∑ p ∈ edgesOrd,
      ∑ v ∈ commNon p, ((commNon p).filter (fun x => G.Adj v x)).card := by
    dsimp only [Q, nonEdgesOrd, crossNon, edgesOrd, commNon]
    simp only [Finset.card_filter, Finset.sum_filter, Finset.sum_product, ite_sum, ← ite_and]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    refine (Finset.sum_congr rfl (fun v _ => Finset.sum_comm)).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun v _ =>
      Finset.sum_congr rfl (fun x _ => if_congr ?_ rfl rfl)))
    have hvy_sym : G.Adj v y ↔ G.Adj y v := G.adj_comm v y
    have hxy_sym : G.Adj x y ↔ G.Adj y x := G.adj_comm x y
    constructor
    · intro h
      have huy : G.Adj u y := by tauto
      have hux : ¬ G.Adj u x := by tauto
      have hyx_ne : y ≠ x := fun heq => hux (heq ▸ huy)
      tauto
    · intro h
      have huy : G.Adj u y := by tauto
      have hvx : G.Adj v x := by tauto
      have hyu_ne : y ≠ u := (G.ne_of_adj huy).symm
      have hxv_ne : x ≠ v := (G.ne_of_adj hvx).symm
      tauto
  -- Step 3: Cauchy–Schwarz on `edgesOrd` + Turán on `commNon p`
  have hedges_le_N2 : edgesOrd.card ≤ N ^ 2 := by
    calc
      edgesOrd.card ≤ (S ×ˢ S).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = N ^ 2 := by rw [Finset.card_product]; ring
  have hCS : P ^ 2 ≤ N ^ 2 * ∑ p ∈ edgesOrd, (commNon p).card ^ 2 := by
    have hCS_r := sq_sum_le_card_mul_sum_sq edgesOrd (fun p => ((commNon p).card : ℝ))
    have hCS_nat : P ^ 2 ≤ edgesOrd.card * ∑ p ∈ edgesOrd, (commNon p).card ^ 2 := by
      dsimp only [P]
      exact_mod_cast hCS_r
    exact hCS_nat.trans (Nat.mul_le_mul_right _ hedges_le_N2)
  have hsum_sq_le : (∑ p ∈ edgesOrd, (commNon p).card ^ 2) ≤ a * Q + a * P := by
    rw [hQ_fubini]
    dsimp only [P]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun p _ => ?_)
    have hcomm_ind : subIndepNum G (commNon p) ≤ a :=
      (subIndepNum_mono (Finset.filter_subset _ _)).trans hS_ind
    exact turan_ordered_edges_ge_of_subIndepNum_le G a hcomm_ind
  have hP2_le : P ^ 2 ≤ a * N ^ 2 * Q + a * N ^ 2 * P := by
    calc
      P ^ 2 ≤ N ^ 2 * (a * Q + a * P) := hCS.trans (Nat.mul_le_mul_left _ hsum_sq_le)
      _ = a * N ^ 2 * Q + a * N ^ 2 * P := by ring
  -- Since `4 * a ^ 2 * N ≤ D ^ 2`, `4 * a ^ 2 * N ^ 2 ≤ N * D ^ 2 ≤ 2 * a * P`, so `2 * a * N ^ 2 ≤ P`!
  have h2aN2_le_P : 2 * a * N ^ 2 ≤ P := by
    have h1 : 2 * a * (2 * a * N ^ 2) ≤ 2 * a * P := by
      calc
        2 * a * (2 * a * N ^ 2) = (4 * a ^ 2 * N) * N := by ring
        _ ≤ D ^ 2 * N := Nat.mul_le_mul_right N h4a2N_le_D2
        _ = N * D ^ 2 := by ring
        _ ≤ 2 * a * P := h2aP_ge_ND2
    exact le_of_mul_le_mul_left h1 (by omega : 0 < 2 * a)
  have hP2_le_2Q : P ^ 2 ≤ 2 * a * N ^ 2 * Q := by nlinarith
  have hD3_EM : D ^ 3 * nonEdgesOrd.card ≤ 8 * a ^ 3 * N * Q := by
    have hmul4 : N * (D ^ 3 * nonEdgesOrd.card) ≤ N * (8 * a ^ 3 * N * Q) := by
      calc
        N * (D ^ 3 * nonEdgesOrd.card) = (D * nonEdgesOrd.card) * (N * D ^ 2) := by ring
        _ ≤ (2 * a * P) * (2 * a * P) :=
          Nat.mul_le_mul h2aP_ge_DEM h2aP_ge_ND2
        _ = 4 * a ^ 2 * P ^ 2 := by ring
        _ ≤ 4 * a ^ 2 * (2 * a * N ^ 2 * Q) := Nat.mul_le_mul_left _ hP2_le_2Q
        _ = N * (8 * a ^ 3 * N * Q) := by ring
    exact le_of_mul_le_mul_left hmul4 hN_pos
  -- Extract the maximum-`crossNon` ordered non-edge `(u, v) ∈ nonEdgesOrd`!
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := nonEdgesOrd.exists_max_image crossNon hnonEdges_ne
  have hQ_le_max : Q ≤ nonEdgesOrd.card * crossNon p₀ := by
    calc
      Q ≤ ∑ _p ∈ nonEdgesOrd, crossNon p₀ := Finset.sum_le_sum (fun p hp => hp₀_max p hp)
      _ = nonEdgesOrd.card * crossNon p₀ := by rw [Finset.sum_const, smul_eq_mul]
  have hfinal_mul : nonEdgesOrd.card * D ^ 3 ≤ nonEdgesOrd.card * (8 * a ^ 3 * N * crossNon p₀) := by
    calc
      nonEdgesOrd.card * D ^ 3 = D ^ 3 * nonEdgesOrd.card := by ring
      _ ≤ 8 * a ^ 3 * N * Q := hD3_EM
      _ ≤ 8 * a ^ 3 * N * (nonEdgesOrd.card * crossNon p₀) :=
        Nat.mul_le_mul_left _ hQ_le_max
      _ = nonEdgesOrd.card * (8 * a ^ 3 * N * crossNon p₀) := by ring
  have hfinal : D ^ 3 ≤ 8 * a ^ 3 * N * crossNon p₀ :=
    le_of_mul_le_mul_left hfinal_mul hnonEdges_ne.card_pos
  have hp₀_prod := (Finset.mem_filter.mp hp₀_mem).1
  have hp₀_cond := (Finset.mem_filter.mp hp₀_mem).2
  obtain ⟨huS, hvS⟩ := Finset.mem_product.mp hp₀_prod
  exact ⟨p₀.1, huS, p₀.2, hvS, hp₀_cond.1, hp₀_cond.2, hfinal⟩


/-! ## Part 3: Dyadic Non-Degree Regularization & Grand Supersaturated Sperner/Chain-Drop Dichotomy -/

/-- **Dyadic Bipartite Degree Regularization Lemma**:
Let `A : Finset V`, `M_max : ℕ`, and `deg : V → ℕ` satisfy `∀ x ∈ A, deg x ≤ M_max` and
`1 ≤ ∑ x ∈ A, deg x`. Then there exist `A_star ⊆ A` (`A_star.Nonempty`) and `Δ : ℕ` (`1 ≤ Δ`,
`Δ ≤ 2 * M_max`) such that:
1. Every `x ∈ A_star` satisfies `deg x ≤ Δ` and `Δ ≤ 2 * deg x`,
2. `∑ x ∈ A, deg x ≤ 2 * A.card * Δ`,
3. `∑ x ∈ A, deg x ≤ 2 * (Nat.log 2 M_max + 1) * A_star.card * Δ`. -/
theorem exists_dyadic_regularized_probe_zone
    {V : Type*} [DecidableEq V]
    (A : Finset V) (M_max : ℕ) (deg : V → ℕ)
    (hdeg_le : ∀ x ∈ A, deg x ≤ M_max)
    (hsum_pos : 1 ≤ ∑ x ∈ A, deg x) :
    ∃ (A_star : Finset V) (Δ : ℕ),
      A_star ⊆ A ∧
      A_star.Nonempty ∧
      1 ≤ Δ ∧
      Δ ≤ 2 * M_max ∧
      (∀ x ∈ A_star, deg x ≤ Δ ∧ Δ ≤ 2 * deg x) ∧
      (∑ x ∈ A, deg x) ≤ 2 * A.card * Δ ∧
      (∑ x ∈ A, deg x) ≤ 2 * (Nat.log 2 M_max + 1) * A_star.card * Δ := by
  let E₀ := ∑ x ∈ A, deg x
  have hA_ne : A.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.sum_empty] at hsum_pos
    omega
  have hA_pos : 1 ≤ A.card := hA_ne.card_pos
  -- Step 1: Trim vertices with `2 * A.card * deg x < E₀`
  let A_heavy := A.filter (fun x => E₀ ≤ 2 * A.card * deg x)
  have htrim : E₀ ≤ 2 * ∑ x ∈ A_heavy, deg x := by
    have hpart := Finset.sum_filter_add_sum_filter_not A
      (fun x => E₀ ≤ 2 * A.card * deg x) (fun x => 2 * A.card * deg x)
    have htot : (∑ x ∈ A, 2 * A.card * deg x) = 2 * A.card * E₀ := by
      rw [← Finset.mul_sum]
    have hlight : (∑ x ∈ A.filter (fun x => ¬ E₀ ≤ 2 * A.card * deg x), 2 * A.card * deg x) ≤
        A.card * E₀ := by
      calc
        (∑ x ∈ A.filter (fun x => ¬ E₀ ≤ 2 * A.card * deg x), 2 * A.card * deg x)
            ≤ ∑ _x ∈ A.filter (fun x => ¬ E₀ ≤ 2 * A.card * deg x), E₀ := by
              refine Finset.sum_le_sum (fun x hx => ?_)
              have := (Finset.mem_filter.mp hx).2
              omega
        _ = (A.filter (fun x => ¬ E₀ ≤ 2 * A.card * deg x)).card * E₀ := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ A.card * E₀ := Nat.mul_le_mul_right E₀ (Finset.card_le_card (Finset.filter_subset _ _))
    have hheavy_mul : (∑ x ∈ A_heavy, 2 * A.card * deg x) =
        A.card * (2 * ∑ x ∈ A_heavy, deg x) := by
      rw [← Finset.mul_sum]; ring
    have h1 : A.card * E₀ ≤ A.card * (2 * ∑ x ∈ A_heavy, deg x) := by
      dsimp only [A_heavy] at hheavy_mul ⊢
      nlinarith
    exact le_of_mul_le_mul_left h1 hA_pos
  -- Step 2: Dyadic bucketing of `A_heavy` by `Nat.log 2 (deg x) ∈ range (Nat.log 2 M_max + 1)`
  let L := Nat.log 2 M_max + 1
  let bucket : ℕ → Finset V := fun t => A_heavy.filter (fun x => Nat.log 2 (deg x) = t)
  have hdeg_pos_heavy : ∀ x ∈ A_heavy, 1 ≤ deg x := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    by_contra h0
    have hd0 : deg x = 0 := by omega
    rw [hd0, mul_zero] at h
    omega
  have hlog_lt_L : ∀ x ∈ A_heavy, Nat.log 2 (deg x) ∈ Finset.range L := by
    intro x hx
    rw [Finset.mem_range]
    have hle : Nat.log 2 (deg x) ≤ Nat.log 2 M_max :=
      Nat.log_mono_right (hdeg_le x (Finset.mem_filter.mp hx).1)
    dsimp only [L]
    omega
  have hbucket_sum : (∑ x ∈ A_heavy, deg x) =
      ∑ t ∈ Finset.range L, ∑ x ∈ bucket t, deg x := by
    have hpt : ∀ x ∈ A_heavy, deg x =
        ∑ t ∈ Finset.range L, if Nat.log 2 (deg x) = t then deg x else 0 := by
      intro x hx
      rw [Finset.sum_ite_eq (Finset.range L) (Nat.log 2 (deg x)) (fun _ => deg x)]
      simp [hlog_lt_L x hx]
    calc
      (∑ x ∈ A_heavy, deg x)
          = ∑ x ∈ A_heavy, ∑ t ∈ Finset.range L,
              if Nat.log 2 (deg x) = t then deg x else 0 :=
        Finset.sum_congr rfl hpt
      _ = ∑ t ∈ Finset.range L, ∑ x ∈ A_heavy,
            if Nat.log 2 (deg x) = t then deg x else 0 := Finset.sum_comm
      _ = ∑ t ∈ Finset.range L, ∑ x ∈ bucket t, deg x := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        dsimp only [bucket]
        rw [← Finset.sum_filter]
  have hrange_ne : (Finset.range L).Nonempty := ⟨0, Finset.mem_range.mpr (by dsimp only [L]; omega)⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    (Finset.range L).exists_max_image (fun t => ∑ x ∈ bucket t, deg x) hrange_ne
  let A_star := bucket t₀
  let Δ := 2 ^ (t₀ + 1)
  have hheavy_le_L : (∑ x ∈ A_heavy, deg x) ≤ L * ∑ x ∈ A_star, deg x := by
    rw [hbucket_sum]
    calc
      (∑ t ∈ Finset.range L, ∑ x ∈ bucket t, deg x)
          ≤ ∑ _t ∈ Finset.range L, ∑ x ∈ A_star, deg x :=
        Finset.sum_le_sum (fun t ht => ht₀_max t ht)
      _ = L * ∑ x ∈ A_star, deg x := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hA_star_sum_pos : 1 ≤ ∑ x ∈ A_star, deg x := by
    by_contra h0
    have hs0 : (∑ x ∈ A_star, deg x) = 0 := by omega
    rw [hs0, mul_zero] at hheavy_le_L
    omega
  have hA_star_ne : A_star.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.sum_empty] at hA_star_sum_pos
    omega
  have hbounds_star : ∀ x ∈ A_star, deg x ≤ Δ ∧ Δ ≤ 2 * deg x := by
    intro x hx
    obtain ⟨hx_heavy, hlog_eq⟩ := Finset.mem_filter.mp hx
    have hpos_x : deg x ≠ 0 := by have := hdeg_pos_heavy x hx_heavy; omega
    have hlow : 2 ^ t₀ ≤ deg x := by
      rw [← hlog_eq]
      exact Nat.pow_log_le_self 2 hpos_x
    have hhigh : deg x < 2 ^ (t₀ + 1) := by
      rw [← hlog_eq]
      exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (deg x)
    dsimp only [Δ]
    rw [pow_succ]
    omega
  obtain ⟨x₀, hx₀_star⟩ := hA_star_ne
  have hx₀_heavy : x₀ ∈ A_heavy := (Finset.mem_filter.mp hx₀_star).1
  have hΔ_le_2M : Δ ≤ 2 * M_max := by
    have h1 := (hbounds_star x₀ hx₀_star).2
    have h2 := hdeg_le x₀ (Finset.mem_filter.mp hx₀_heavy).1
    omega
  have hE₀_le_2AΔ : E₀ ≤ 2 * A.card * Δ := by
    have h1 := (Finset.mem_filter.mp hx₀_heavy).2
    have h2 := (hbounds_star x₀ hx₀_star).1
    exact h1.trans (Nat.mul_le_mul_left (2 * A.card) h2)
  have hstar_sum_le : (∑ x ∈ A_star, deg x) ≤ A_star.card * Δ := by
    calc
      (∑ x ∈ A_star, deg x) ≤ ∑ _x ∈ A_star, Δ :=
        Finset.sum_le_sum (fun x hx => (hbounds_star x hx).1)
      _ = A_star.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
  have hE₀_le_dyadic : E₀ ≤ 2 * L * A_star.card * Δ := by
    calc
      E₀ ≤ 2 * ∑ x ∈ A_heavy, deg x := htrim
      _ ≤ 2 * (L * ∑ x ∈ A_star, deg x) := Nat.mul_le_mul_left 2 hheavy_le_L
      _ ≤ 2 * (L * (A_star.card * Δ)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left L hstar_sum_le)
      _ = 2 * L * A_star.card * Δ := by ring
  exact ⟨A_star, Δ,
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
    ⟨x₀, hx₀_star⟩,
    Nat.one_le_pow _ 2 (by norm_num),
    hΔ_le_2M,
    hbounds_star,
    hE₀_le_2AΔ,
    hE₀_le_dyadic⟩

/-- **Grand Supersaturated Co-Degeneracy / Sperner-Blockade / Multiplicative-Drop Dichotomy for Single-Forbidden `C_6`**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, and let `W : Finset V` be nonempty with
`subIndepNum G W ≤ a` (`1 ≤ a`). For any core non-degree threshold `D` satisfying `2 * a ≤ D` and
`4 * a ^ 2 * W.card ≤ D ^ 2`, any co-degree cutoff `2 ≤ d₀`, and any target block count `1 ≤ r`,
**at least one** of the following four outcomes holds unconditionally on `W` (eliminating global
zero-co-degree `B₀` persistence):
1. **Co-Degeneracy Polynomial Clique**: `W.card ≤ 2 * (D + 1) * subCliqueNum G W`,
2. **Regularized Private-Zone `(1 / 2)`-Multiplicative Independence Drop**:
   there exists `A_star ⊆ W` (`A_star.Nonempty`) with
   `D ^ 3 ≤ 32 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * A_star.card` and
   `2 * subIndepNum G A_star ≤ subIndepNum G W`,
3. **Bounded-Independence Base Regime**: `subIndepNum G W < 16 * (d₀ - 1) ^ 2 * r`,
4. **Coalesced `r`-Block Complete Blockade or Deep Chain-Drop in `B \ B₀`**:
   there exists `Δ ≥ 1` with `D ^ 3 ≤ 16 * a ^ 3 * W.card ^ 2 * Δ` such that **either**:
   * **(4a)** there exist `1 ≤ d < d₀` and `X : Fin r → Finset V` inside `W` with
     `IsCompleteBlockade G X` and `∀ s, Δ ≤ (X s).card ∧ subIndepNum G (X s) + d ≤ subIndepNum G W`,
   * **(4b)** there exists `Z ⊆ W` with `Δ ≤ 4 * Z.card` and
     `subIndepNum G Z + d₀ ≤ subIndepNum G W`. -/
theorem global_supersaturated_dichotomy_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} (hW_ne : W.Nonempty)
    {a D d₀ r : ℕ} (ha_pos : 1 ≤ a) (hW_ind : subIndepNum G W ≤ a)
    (h2a_le_D : 2 * a ≤ D) (h4a2W_le_D2 : 4 * a ^ 2 * W.card ≤ D ^ 2)
    (hd₀_ge2 : 2 ≤ d₀) (hr_pos : 1 ≤ r) :
    W.card ≤ 2 * (D + 1) * subCliqueNum G W ∨
    (∃ A_star ⊆ W, A_star.Nonempty ∧
      D ^ 3 ≤ 32 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * A_star.card ∧
      2 * subIndepNum G A_star ≤ subIndepNum G W) ∨
    subIndepNum G W < 16 * (d₀ - 1) ^ 2 * r ∨
    (∃ Δ : ℕ, 1 ≤ Δ ∧ D ^ 3 ≤ 16 * a ^ 3 * W.card ^ 2 * Δ ∧
      ((∃ (d : ℕ) (X : Fin r → Finset V),
          1 ≤ d ∧ d < d₀ ∧
          (∀ s : Fin r, X s ⊆ W ∧ Δ ≤ (X s).card ∧ subIndepNum G (X s) + d ≤ subIndepNum G W) ∧
          IsCompleteBlockade G X) ∨
       (∃ Z ⊆ W, Δ ≤ 4 * Z.card ∧ subIndepNum G Z + d₀ ≤ subIndepNum G W))) := by
  rcases degeneracy_clique_or_minNondeg_core G D W with hcl_deg | ⟨S, hSW, hW_lt_2S, hS_core⟩
  · exact Or.inl hcl_deg
  · have hW_pos : 1 ≤ W.card := hW_ne.card_pos
    have hS_pos : 1 ≤ S.card := by omega
    have hS_ne : S.Nonempty := Finset.card_pos.mp hS_pos
    have hS_le_W : S.card ≤ W.card := Finset.card_le_card hSW
    have hS_ind : subIndepNum G S ≤ a := (subIndepNum_mono hSW).trans hW_ind
    have hS_minD : ∀ u ∈ S, D ≤ (S.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card :=
      fun u hu => (Nat.le_succ D).trans (hS_core u hu)
    have h4a2S_le_D2 : 4 * a ^ 2 * S.card ≤ D ^ 2 :=
      (Nat.mul_le_mul_left (4 * a ^ 2) hS_le_W).trans h4a2W_le_D2
    obtain ⟨u, _, v, _, _, hnot_uv, hD3_cross⟩ :=
      exists_nonedge_crossNonedges_ge_of_minNondeg_core
        G hS_ne ha_pos hS_ind hS_minD h2a_le_D h4a2S_le_D2
    dsimp only at hD3_cross
    let A := S.filter (fun x => x ≠ u ∧ x ≠ v ∧ ¬ G.Adj u x ∧ G.Adj v x)
    let B := S.filter (fun y => y ≠ u ∧ y ≠ v ∧ G.Adj u y ∧ ¬ G.Adj v y)
    let degB : V → ℕ := fun x => (B.filter (fun y => ¬ G.Adj x y)).card
    have hD_pos : 1 ≤ D := by omega
    have hcross_pos : 1 ≤ ∑ x ∈ A, degB x := by
      by_contra h0
      have hs0 : (∑ x ∈ A, degB x) = 0 := by omega
      change D ^ 3 ≤ 8 * a ^ 3 * S.card * (∑ x ∈ A, degB x) at hD3_cross
      rw [hs0, mul_zero] at hD3_cross
      have : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD_pos
      omega
    have hdeg_le_B : ∀ x ∈ A, degB x ≤ B.card :=
      fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
    obtain ⟨A_star, Δ, hA_star_A, hA_star_ne, hΔ_pos, hΔ_le_2B, hA_star_bounds,
      hcross_le_2AΔ, hcross_le_dyadic⟩ :=
      exists_dyadic_regularized_probe_zone A B.card degB hdeg_le_B hcross_pos
    have hA_le_W : A.card ≤ W.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hS_le_W
    have hB_le_W : B.card ≤ W.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hS_le_W
    have hA_star_W : A_star ⊆ W := (hA_star_A.trans (Finset.filter_subset _ _)).trans hSW
    have hD3_le_Δ : D ^ 3 ≤ 16 * a ^ 3 * W.card ^ 2 * Δ := by
      calc
        D ^ 3 ≤ 8 * a ^ 3 * S.card * (∑ x ∈ A, degB x) := hD3_cross
        _ ≤ 8 * a ^ 3 * W.card * (2 * A.card * Δ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (8 * a ^ 3) hS_le_W) hcross_le_2AΔ
        _ ≤ 8 * a ^ 3 * W.card * (2 * W.card * Δ) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 2 hA_le_W))
        _ = 16 * a ^ 3 * W.card ^ 2 * Δ := by ring
    by_cases hhalf_drop : 2 * subIndepNum G A_star ≤ subIndepNum G W
    · right; left
      refine ⟨A_star, hA_star_W, hA_star_ne, ?_, hhalf_drop⟩
      have hlog_mono : Nat.log 2 B.card + 1 ≤ Nat.log 2 W.card + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right hB_le_W) 1
      have hΔ_le_2W : Δ ≤ 2 * W.card := hΔ_le_2B.trans (Nat.mul_le_mul_left 2 hB_le_W)
      calc
        D ^ 3 ≤ 8 * a ^ 3 * S.card * (∑ x ∈ A, degB x) := hD3_cross
        _ ≤ 8 * a ^ 3 * W.card * (2 * (Nat.log 2 B.card + 1) * A_star.card * Δ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (8 * a ^ 3) hS_le_W) hcross_le_dyadic
        _ ≤ 8 * a ^ 3 * W.card * (2 * (Nat.log 2 W.card + 1) * A_star.card * (2 * W.card)) := by
          refine Nat.mul_le_mul_left _ ?_
          exact Nat.mul_le_mul
            (Nat.mul_le_mul_right A_star.card (Nat.mul_le_mul_left 2 hlog_mono)) hΔ_le_2W
        _ = 32 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * A_star.card := by ring
    · by_cases hsmall_ind : subIndepNum G W < 16 * (d₀ - 1) ^ 2 * r
      · exact Or.inr (Or.inr (Or.inl hsmall_ind))
      · right; right; right
        refine ⟨Δ, hΔ_pos, hD3_le_Δ, ?_⟩
        let k := subIndepNum G A_star
        have hW_ge_16 : 16 * (d₀ - 1) ^ 2 * r ≤ subIndepNum G W := not_lt.mp hsmall_ind
        have hk_ge_8 : 8 * (d₀ - 1) ^ 2 * r ≤ k := by dsimp only [k]; nlinarith
        have hd₀_le_k : d₀ ≤ k := by
          have hd1_pos : 1 ≤ d₀ - 1 := by omega
          have hd1_sq : d₀ - 1 ≤ (d₀ - 1) ^ 2 := by nlinarith
          have hr_mul : (d₀ - 1) ^ 2 ≤ (d₀ - 1) ^ 2 * r := Nat.le_mul_of_pos_right _ hr_pos
          have hd0_eq : d₀ = (d₀ - 1) + 1 := by omega
          nlinarith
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
              B.filter (fun y => ¬ G.Adj (I i) y) := by
            ext y; simp [G.adj_comm]
          rw [hsym]
          exact (hA_star_bounds (I i) (hI_star i)).1
        let S₁ := ∑ i : Fin k, (B.filter (fun y => ¬ G.Adj y (I i))).card
        have hkΔ_le_2S₁ : k * Δ ≤ 2 * S₁ := by
          calc
            k * Δ = ∑ _i : Fin k, Δ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ ∑ i : Fin k, 2 * (B.filter (fun y => ¬ G.Adj y (I i))).card := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hsym : B.filter (fun y => ¬ G.Adj y (I i)) =
                  B.filter (fun y => ¬ G.Adj (I i) y) := by
                ext y; simp [G.adj_comm]
              rw [hsym]
              exact (hA_star_bounds (I i) (hI_star i)).2
            _ = 2 * S₁ := by rw [← Finset.mul_sum]
        have hS₁_large : 4 * (d₀ - 1) ^ 2 * r * Δ ≤ S₁ := by
          have : 8 * (d₀ - 1) ^ 2 * r * Δ ≤ k * Δ := Nat.mul_le_mul_right Δ hk_ge_8
          dsimp only [S₁] at hkΔ_le_2S₁ ⊢
          nlinarith
        rcases uniformLayer_completeBlockade_or_deep_chainDrop_of_inducedFree_cycleGraph_six
          hfree (U := S) hnot_uv hd₀_ge2 hd₀_le_k hΔ_pos I hI_inj hI_A hI_ind hI_upper hS₁_large
          with ⟨d, X, hd1, hdd₀, hX_props, hX_comp⟩ | ⟨hBge_card, hBge_drop⟩
        · left
          refine ⟨d, X, hd1, hdd₀, fun s => ?_, hX_comp⟩
          have hXs_W : X s ⊆ W := ((hX_props s).1.trans (Finset.filter_subset _ _)).trans hSW
          have hXs_drop : subIndepNum G (X s) + d ≤ subIndepNum G W :=
            (hX_props s).2.2.trans (subIndepNum_mono hSW)
          exact ⟨hXs_W, (hX_props s).2.1, hXs_drop⟩
        · right
          let B_ge := B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)
          have hBge_W : B_ge ⊆ W :=
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hSW
          have hk_pos : 1 ≤ k := lt_of_lt_of_le (by positivity) hd₀_le_k
          have hΔ_le_4Bge : Δ ≤ 4 * B_ge.card := by
            have h1 : k * Δ ≤ k * (4 * B_ge.card) := by
              calc
                k * Δ ≤ 2 * S₁ := hkΔ_le_2S₁
                _ ≤ 2 * (2 * k * B_ge.card) := Nat.mul_le_mul_left 2 hBge_card
                _ = k * (4 * B_ge.card) := by ring
            exact le_of_mul_le_mul_left h1 hk_pos
          exact ⟨B_ge, hBge_W, hΔ_le_4Bge, hBge_drop.trans (subIndepNum_mono hSW)⟩

/-- **Parameter-Free Supersaturated Co-Degeneracy / `√α`-Mirsky Clique / `(1/2)`- or `√α`-Drop Theorem**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, and let `W : Finset V` be nonempty with
`2 ≤ subIndepNum G W` and `subIndepNum G W ≤ a` (`2 ≤ a`). For every `D` with `2 * a ≤ D` and
`4 * a ^ 2 * W.card ≤ D ^ 2`, **at least one** of the following holds unconditionally on `W`
(with zero auxiliary `d₀, r` parameters and zero small-probe fallback):
1. **Co-Degeneracy Clique**: `W.card ≤ 2 * (D + 1) * subCliqueNum G W`,
2. **Private-Zone `(1 / 2)`-Multiplicative `α`-Drop**:
   `∃ A_star ⊆ W, A_star.Nonempty ∧ D ^ 3 ≤ 32 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * A_star.card ∧ 2 * subIndepNum G A_star ≤ subIndepNum G W`,
3. **Mirsky `√α`-Clique Lower Bound**: `subIndepNum G W ≤ 32 * (subCliqueNum G W) ^ 2`, **or**
4. **Dense `√α`-Chain-Drop in `B \ B₀`**:
   `∃ Z ⊆ W, D ^ 3 ≤ 64 * a ^ 3 * W.card ^ 2 * Z.card ∧ subIndepNum G Z + Nat.sqrt (subIndepNum G W / 2) ≤ subIndepNum G W`. -/
theorem supersaturated_sqrtClique_or_sqrtChainDrop_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} (hW_ne : W.Nonempty)
    {a D : ℕ} (hW_ge2 : 2 ≤ subIndepNum G W) (hW_ind : subIndepNum G W ≤ a)
    (h2a_le_D : 2 * a ≤ D) (h4a2W_le_D2 : 4 * a ^ 2 * W.card ≤ D ^ 2) :
    W.card ≤ 2 * (D + 1) * subCliqueNum G W ∨
    (∃ A_star ⊆ W, A_star.Nonempty ∧
      D ^ 3 ≤ 32 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * A_star.card ∧
      2 * subIndepNum G A_star ≤ subIndepNum G W) ∨
    subIndepNum G W ≤ 32 * (subCliqueNum G W) ^ 2 ∨
    (∃ Z ⊆ W,
      D ^ 3 ≤ 64 * a ^ 3 * W.card ^ 2 * Z.card ∧
      subIndepNum G Z + Nat.sqrt (subIndepNum G W / 2) ≤ subIndepNum G W) := by
  have ha_pos : 1 ≤ a := by omega
  rcases degeneracy_clique_or_minNondeg_core G D W with hcl_deg | ⟨S, hSW, hW_lt_2S, hS_core⟩
  · exact Or.inl hcl_deg
  · have hS_ne : S.Nonempty := Finset.card_pos.mp (by have := hW_ne.card_pos; omega)
    have hS_le_W : S.card ≤ W.card := Finset.card_le_card hSW
    have hS_ind : subIndepNum G S ≤ a := (subIndepNum_mono hSW).trans hW_ind
    have hS_minD : ∀ u ∈ S, D ≤ (S.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card :=
      fun u hu => (Nat.le_succ D).trans (hS_core u hu)
    have h4a2S_le_D2 : 4 * a ^ 2 * S.card ≤ D ^ 2 :=
      (Nat.mul_le_mul_left (4 * a ^ 2) hS_le_W).trans h4a2W_le_D2
    obtain ⟨u, _, v, _, _, hnot_uv, hD3_cross⟩ :=
      exists_nonedge_crossNonedges_ge_of_minNondeg_core
        G hS_ne ha_pos hS_ind hS_minD h2a_le_D h4a2S_le_D2
    dsimp only at hD3_cross
    let A := S.filter (fun x => x ≠ u ∧ x ≠ v ∧ ¬ G.Adj u x ∧ G.Adj v x)
    let B := S.filter (fun y => y ≠ u ∧ y ≠ v ∧ G.Adj u y ∧ ¬ G.Adj v y)
    let degB : V → ℕ := fun x => (B.filter (fun y => ¬ G.Adj x y)).card
    have hD_pos : 1 ≤ D := by omega
    have hcross_pos : 1 ≤ ∑ x ∈ A, degB x := by
      by_contra h0
      have hs0 : (∑ x ∈ A, degB x) = 0 := by omega
      change D ^ 3 ≤ 8 * a ^ 3 * S.card * (∑ x ∈ A, degB x) at hD3_cross
      rw [hs0, mul_zero] at hD3_cross
      have : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD_pos
      omega
    obtain ⟨A_star, Δ, hA_star_A, hA_star_ne, hΔ_pos, hΔ_le_2B, hA_star_bounds,
      hcross_le_2AΔ, hcross_le_dyadic⟩ :=
      exists_dyadic_regularized_probe_zone A B.card degB
        (fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)) hcross_pos
    have hA_le_W : A.card ≤ W.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hS_le_W
    have hB_le_W : B.card ≤ W.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hS_le_W
    have hA_star_W : A_star ⊆ W := (hA_star_A.trans (Finset.filter_subset _ _)).trans hSW
    by_cases hhalf_drop : 2 * subIndepNum G A_star ≤ subIndepNum G W
    · right; left
      refine ⟨A_star, hA_star_W, hA_star_ne, ?_, hhalf_drop⟩
      have hlog_mono : Nat.log 2 B.card + 1 ≤ Nat.log 2 W.card + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right hB_le_W) 1
      have hΔ_le_2W : Δ ≤ 2 * W.card := hΔ_le_2B.trans (Nat.mul_le_mul_left 2 hB_le_W)
      calc
        D ^ 3 ≤ 8 * a ^ 3 * S.card * (∑ x ∈ A, degB x) := hD3_cross
        _ ≤ 8 * a ^ 3 * W.card * (2 * (Nat.log 2 B.card + 1) * A_star.card * Δ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (8 * a ^ 3) hS_le_W) hcross_le_dyadic
        _ ≤ 8 * a ^ 3 * W.card * (2 * (Nat.log 2 W.card + 1) * A_star.card * (2 * W.card)) := by
          refine Nat.mul_le_mul_left _ ?_
          exact Nat.mul_le_mul
            (Nat.mul_le_mul_right A_star.card (Nat.mul_le_mul_left 2 hlog_mono)) hΔ_le_2W
        _ = 32 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * A_star.card := by ring
    · let k := subIndepNum G A_star
      have hk_gt : subIndepNum G W < 2 * k := not_le.mp hhalf_drop
      have hk_ge2 : 2 ≤ k := by omega
      let d₀ := Nat.sqrt k + 1
      have hd₀_ge2 : 2 ≤ d₀ := by
        have : 1 ≤ Nat.sqrt k := Nat.sqrt_pos.mpr (by omega)
        dsimp only [d₀]; omega
      have hd₀_le_k : d₀ ≤ k := by
        have hsq : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
        have hlt_k : Nat.sqrt k < k := by
          by_contra hge
          have h1 : k ≤ Nat.sqrt k := not_lt.mp hge
          have : k * k ≤ k * 1 := by
            calc
              k * k ≤ Nat.sqrt k * Nat.sqrt k := Nat.mul_le_mul h1 h1
              _ ≤ k := hsq
              _ = k * 1 := by ring
          have hk_le1 : k ≤ 1 := le_of_mul_le_mul_left this (by omega)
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
        calc
          k * Δ = ∑ _i : Fin k, Δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ i : Fin k, 2 * (B.filter (fun y => ¬ G.Adj y (I i))).card := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have hsym : B.filter (fun y => ¬ G.Adj y (I i)) =
                B.filter (fun y => ¬ G.Adj (I i) y) := by ext y; simp [G.adj_comm]
            rw [hsym]
            exact (hA_star_bounds (I i) (hI_star i)).2
          _ = 2 * S₁ := by rw [← Finset.mul_sum]
      rcases mirsky_clique_or_deep_chainDrop_of_inducedFree_cycleGraph_six
        hfree (U := S) hnot_uv (by omega : 1 ≤ d₀) hd₀_le_k I hI_inj hI_A hI_ind hI_upper
        with hmirsky | ⟨hBge_card, hBge_drop⟩
      · right; right; left
        have hcl_SW : subCliqueNum G S ≤ subCliqueNum G W := subCliqueNum_mono hSW
        have hd₀_sub : d₀ - 1 = Nat.sqrt k := by dsimp only [d₀]; omega
        have hkΔ_le : Δ * k ≤ Δ * (4 * Nat.sqrt k * subCliqueNum G W) := by
          calc
            Δ * k = k * Δ := by ring
            _ ≤ 2 * S₁ := hkΔ_le_2S₁
            _ ≤ 2 * (2 * (d₀ - 1) * Δ * subCliqueNum G S) := Nat.mul_le_mul_left 2 hmirsky
            _ ≤ 2 * (2 * (d₀ - 1) * Δ * subCliqueNum G W) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hcl_SW)
            _ = Δ * (4 * (d₀ - 1) * subCliqueNum G W) := by ring
            _ = Δ * (4 * Nat.sqrt k * subCliqueNum G W) := by rw [hd₀_sub]
        have hk_le_4 : k ≤ 4 * Nat.sqrt k * subCliqueNum G W :=
          le_of_mul_le_mul_left hkΔ_le hΔ_pos
        have hsq_k : k ^ 2 ≤ 16 * k * (subCliqueNum G W) ^ 2 := by
          calc
            k ^ 2 ≤ (4 * Nat.sqrt k * subCliqueNum G W) ^ 2 := Nat.pow_le_pow_left hk_le_4 2
            _ = 16 * (Nat.sqrt k * Nat.sqrt k) * (subCliqueNum G W) ^ 2 := by ring
            _ ≤ 16 * k * (subCliqueNum G W) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Nat.sqrt_le k))
        have hk_le_16 : k ≤ 16 * (subCliqueNum G W) ^ 2 := by
          have : k * k ≤ k * (16 * (subCliqueNum G W) ^ 2) := by
            calc
              k * k = k ^ 2 := by ring
              _ ≤ 16 * k * (subCliqueNum G W) ^ 2 := hsq_k
              _ = k * (16 * (subCliqueNum G W) ^ 2) := by ring
          exact le_of_mul_le_mul_left this (by omega)
        omega
      · right; right; right
        let B_ge := B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)
        have hBge_W : B_ge ⊆ W :=
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hSW
        have hΔ_le_4Bge : Δ ≤ 4 * B_ge.card := by
          have h1 : k * Δ ≤ k * (4 * B_ge.card) := by
            calc
              k * Δ ≤ 2 * S₁ := hkΔ_le_2S₁
              _ ≤ 2 * (2 * k * B_ge.card) := Nat.mul_le_mul_left 2 hBge_card
              _ = k * (4 * B_ge.card) := by ring
          exact le_of_mul_le_mul_left h1 (by omega)
        have hD3_le_Z : D ^ 3 ≤ 64 * a ^ 3 * W.card ^ 2 * B_ge.card := by
          calc
            D ^ 3 ≤ 8 * a ^ 3 * S.card * (∑ x ∈ A, degB x) := hD3_cross
            _ ≤ 8 * a ^ 3 * W.card * (2 * A.card * Δ) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left (8 * a ^ 3) hS_le_W) hcross_le_2AΔ
            _ ≤ 8 * a ^ 3 * W.card * (2 * W.card * (4 * B_ge.card)) := by
              refine Nat.mul_le_mul_left _ ?_
              exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA_le_W) hΔ_le_4Bge
            _ = 64 * a ^ 3 * W.card ^ 2 * B_ge.card := by ring
        have hsqrt_le : Nat.sqrt (subIndepNum G W / 2) ≤ d₀ := by
          have hdiv_le : subIndepNum G W / 2 ≤ k := by omega
          exact (Nat.sqrt_le_sqrt hdiv_le).trans (Nat.le_succ _)
        have hdrop_W : subIndepNum G B_ge + Nat.sqrt (subIndepNum G W / 2) ≤ subIndepNum G W :=
          (Nat.add_le_add_left hsqrt_le _).trans (hBge_drop.trans (subIndepNum_mono hSW))
        exact ⟨B_ge, hBge_W, hD3_le_Z, hdrop_W⟩

end TruthMines.ErdosHajnal
