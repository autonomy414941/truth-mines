/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6MultiBlockAggregation

/-!
# Transversal Quotient Inheritance, Macroscopic Multi-Block Cluster Coalescence, and Four-Block `C_4` Complete-Pair Transfer for Single-Forbidden `C_6`

This module analyzes the dense conflict regime isolated in `C6MultiBlockAggregation.lean`
(`32 * r ^ 3 * E_cross > T ^ 2 * (k ^ 2 + 1)` across `T` pairwise-disjoint `k`-independent sets
`J₁, …, J_T`) via quotient inheritance, macroscopic block-cluster coalescence, and four-block
`C_4` complete-pair transfer:

1. **Direct Greedy Half-Covering Independent Packing & Combinatorial Transversal Quotients**
   (`greedy_halfCovering_indepDrop_or_disjoint_indepPacking`, `transversalQuotient`,
   `transversalQuotientEmbedding`, `inducedFree_transversalQuotient`,
   `exists_sparse_and_dense_transversalQuotient`, `subCliqueNum_ge_of_sparse_transversalQuotient`):
   * Extracts either a `≥ 1 / 2`-covering remainder `U'' ⊆ W` with `subIndepNum G U'' ≤ k - 1` or
     `T ≥ 1` pairwise-disjoint `k`-independent sets covering `> 1 / 2` of `W` directly (without
     slice-packing loss).
   * Proves that *every* transversal quotient `transversalQuotient G τ` on `Fin T` embeds as an
     induced subgraph of `G[W]`, inheriting `InducedFree (cycleGraph 6)`, `indepNum ≤ α(G[W])`,
     and `cliqueNum ≤ ω(G[W])`, while deterministic coordinate-by-coordinate expectation telescoping
     simultaneously extracts a **sparse transversal** (`k ^ 2 * E_non(Q_sp) ≤ E_cross`, forcing an
     exact `T`-clique whenever `E_cross < k ^ 2`) and a **dense transversal**
     (`E_cross ≤ k ^ 2 * E_non(Q_dn)`).
2. **Macroscopic Sub-Block Cluster Coalescence & Supersaturated Transversal Lifting**
   (`macroscopic_completeBlockade_of_subBlock_family`,
   `scaleFree_rpow_of_macroscopic_completeBlockade`,
   `dense_transversal_supersaturated_macroscopic_dichotomy_of_inducedFree_cycleGraph_six`):
   * Coalesces `r` disjoint index clusters `B_cl : Fin r → Finset (Fin T)` of `m_cl` blocks each
     with sub-blocks `A' t ⊆ J t` (`|A' t| ≥ k₀ ≥ 1`) into macroscopic complete blockades
     `D' s = (B_cl s).biUnion A'` of size `≥ m_cl * k₀`, and lifts the supersaturated Sperner
     antichain / drop dichotomy from `Q_dn` back to macroscopic clusters bundling `~ q^2 T / log T`
     blocks `J_t` in `G[W]`.
3. **Near-Maximum Chain-Graph Complete-Pair Forcing & Four-Block `C_4` Complete-Pair Transfer**
   (`exists_completePair_of_no_twoK2_nonedges_indepSets`,
   `completePair_or_twoVertex_nondegCover_of_nearMax_indepSets_of_inducedFree_cycleGraph_six`,
   `fourBlock_c4_completePair_transfer_of_inducedFree_cycleGraph_six`,
   `fourBlock_c4_completePair_or_posEdgeDeg_of_nearMax_indepSets_of_inducedFree_cycleGraph_six`):
   * Proves without any non-edge sparsity assumption that any two disjoint independent sets
     `A₁, A₂ ⊆ W` with `|A₁| + |A₂| ≥ subIndepNum G W + 2 * s - 1` and no induced `2K_2` of
     non-edges contain an `s × s` complete pair in `G`.
   * Proves that across *any* four pairwise-disjoint independent sets `A₀, A₁, A₂, A₃` with
     diagonal complete pairs `IsCompletePair G A₀ A₂` and `IsCompletePair G A₁ A₃`, every induced
     `2K_2` of non-edges `(u₀, v₃), (u'₀, v'₃) ∈ A₀ × A₃` forces their common non-neighborhoods
     `X₁ ⊆ A₁` and `Y₂ ⊆ A₂` to satisfy **`IsCompletePair G X₁ Y₂`**.
4. **Macroscopic Quotient Closure Reduction & Non-Vacuity Satisfiability Witnesses**
   (`hasErdosHajnalProperty_cycleGraph_six_of_macroscopic_quotient_closure`,
   `fourBlock_c4_transfer_satisfiability_witness`,
   `shiftGraph_macroscopic_coalescence_satisfiability_witness`).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Direct Greedy Independent Packing & Transversal Quotient Inheritance -/

/-- **Direct Greedy Half-Covering Independent-Drop or `> 1 / 2`-Covering Disjoint `k`-Independent
Packing**:
For any graph `G`, any finite vertex set `W` with `1 ≤ W.card`, and any `1 ≤ k`, greedy extraction
of pairwise-disjoint `k`-independent sets inside `W` yields **either**:
1. A subset `U'' ⊆ W` covering at least half of `W` (`W.card ≤ 2 * U''.card`) whose induced
   independence number drops to `subIndepNum G U'' ≤ k - 1`, **or**
2. A family `J : Fin T → Finset V` (`1 ≤ T`) of pairwise-disjoint `k`-independent sets inside `W`
   covering strictly more than half of `W` (`W.card < 2 * (Finset.univ.biUnion J).card`). -/
theorem greedy_halfCovering_indepDrop_or_disjoint_indepPacking
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} {k : ℕ} (hW_pos : 1 ≤ W.card) (hk : 1 ≤ k) :
    (∃ U'' ⊆ W, W.card ≤ 2 * U''.card ∧ subIndepNum G U'' ≤ k - 1) ∨
    (∃ (T : ℕ) (J : Fin T → Finset V),
      1 ≤ T ∧
      ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J ∧
      W.card < 2 * (Finset.univ.biUnion J).card ∧
      ∀ t : Fin T, J t ⊆ W ∧ G.IsIndepSet ((J t) : Set V) ∧ (J t).card = k) := by
  have hrec : ∀ (n : ℕ) (R : Finset V), R.card = n → R ⊆ W →
      (∃ U'' ⊆ R, W.card ≤ 2 * U''.card ∧ subIndepNum G U'' ≤ k - 1) ∨
      (∃ (L : List (Finset V)),
        L.Pairwise Disjoint ∧
        (∀ S ∈ L, S ⊆ R ∧ G.IsIndepSet (S : Set V) ∧ S.card = k) ∧
        ∃ U_rem ⊆ R,
          2 * U_rem.card < W.card ∧
          R.card = (L.foldr (· ∪ ·) ∅).card + U_rem.card) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro R hRn hRW
      by_cases hhalf : W.card ≤ 2 * R.card
      · by_cases hind : subIndepNum G R ≤ k - 1
        · exact Or.inl ⟨R, Finset.Subset.refl R, hhalf, hind⟩
        · have hk_le : k ≤ subIndepNum G R := by omega
          obtain ⟨I_max, hI_max_sub, hI_max_ind, hI_max_card⟩ :=
            exists_isIndepSet_card_eq_subIndepNum G R
          rw [← hI_max_card] at hk_le
          obtain ⟨I, hI_sub_max, hI_card⟩ := Finset.exists_subset_card_eq hk_le
          have hIR : I ⊆ R := hI_sub_max.trans hI_max_sub
          have hI_ind : G.IsIndepSet (I : Set V) :=
            hI_max_ind.mono (by intro x hx; exact hI_sub_max hx)
          let R' := R \ I
          have hsplit : R'.card + I.card = R.card := Finset.card_sdiff_add_card_eq_card hIR
          have hR'_lt : R'.card < n := by omega
          rcases ih R'.card hR'_lt R' rfl (Finset.sdiff_subset.trans hRW) with
            ⟨U'', hU''R', hW2, hU''_ind⟩ |
            ⟨L, hL_disj, hL_props, U_rem, hUrem_R', hUrem_small, hR'_eq⟩
          · exact Or.inl ⟨U'', hU''R'.trans Finset.sdiff_subset, hW2, hU''_ind⟩
          · right
            have hdisj_I_R' : Disjoint I R' := disjoint_sdiff_self_right
            have hdisj_I_L : ∀ S ∈ L, Disjoint I S :=
              fun S hS => hdisj_I_R'.mono_right (hL_props S hS).1
            have hfold_sub_R' : L.foldr (· ∪ ·) ∅ ⊆ R' := by
              clear hR'_eq hL_disj hdisj_I_L
              induction L with
              | nil => exact Finset.empty_subset R'
              | cons S L' ihL =>
                simp only [List.foldr_cons]
                exact Finset.union_subset (hL_props S List.mem_cons_self).1
                  (ihL (fun T hT => hL_props T (List.mem_cons_of_mem S hT)))
            have hdisj_fold : Disjoint I (L.foldr (· ∪ ·) ∅) :=
              hdisj_I_R'.mono_right hfold_sub_R'
            refine ⟨I :: L, List.pairwise_cons.mpr ⟨hdisj_I_L, hL_disj⟩, ?_,
              U_rem, hUrem_R'.trans Finset.sdiff_subset, hUrem_small, ?_⟩
            · intro S hS
              rcases List.mem_cons.mp hS with rfl | hSL
              · exact ⟨hIR, hI_ind, hI_card⟩
              · obtain ⟨hSR', hSind, hSc⟩ := hL_props S hSL
                exact ⟨hSR'.trans Finset.sdiff_subset, hSind, hSc⟩
            · simp only [List.foldr_cons]
              rw [Finset.card_union_of_disjoint hdisj_fold]
              omega
      · exact Or.inr ⟨[], List.Pairwise.nil, by simp,
          R, Finset.Subset.refl R, by omega, by simp⟩
  rcases hrec W.card W rfl (Finset.Subset.refl W) with
    ⟨U'', hU''W, hW2, hU''_ind⟩ |
    ⟨L, hL_disj, hL_props, U_rem, _, hUrem_small, hW_eq⟩
  · exact Or.inl ⟨U'', hU''W, hW2, hU''_ind⟩
  · right
    let T := L.length
    let J : Fin T → Finset V := fun t => L.get t
    have hfold_eq : L.foldr (· ∪ ·) ∅ = Finset.univ.biUnion J := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hmem_list : ∃ S ∈ L, x ∈ S := by
          clear hW_eq hL_disj hL_props
          induction L with
          | nil => simp at hx
          | cons S L' ihL =>
            simp only [List.foldr_cons, Finset.mem_union] at hx
            rcases hx with hxS | hxL'
            · exact ⟨S, List.mem_cons_self, hxS⟩
            · obtain ⟨S', hS', hxS'⟩ := ihL hxL'
              exact ⟨S', List.mem_cons_of_mem S hS', hxS'⟩
        obtain ⟨S, hSL, hxS⟩ := hmem_list
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hSL
        exact ⟨idx, by dsimp only [J]; rwa [hidx]⟩
      · rintro ⟨t, hxt⟩
        have hJt_mem : J t ∈ L := List.get_mem L t
        have hmem_fold : ∀ (S₀ : Finset V), S₀ ∈ L → x ∈ S₀ → x ∈ L.foldr (· ∪ ·) ∅ := by
          clear hW_eq hL_disj hL_props T J t hxt hJt_mem
          intro S₀ hmem hx₀
          induction L with
          | nil => cases hmem
          | cons S L' ihL =>
            simp only [List.foldr_cons, Finset.mem_union]
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact Or.inl hx₀
            · exact Or.inr (ihL hmem')
        exact hmem_fold (J t) hJt_mem hxt
    rw [hfold_eq] at hW_eq
    have h2bi : W.card < 2 * (Finset.univ.biUnion J).card := by omega
    have hT_pos : 1 ≤ T := by
      by_contra hT0
      have h0 : T = 0 := by omega
      have hempty : (Finset.univ : Finset (Fin T)).biUnion J = ∅ := by
        ext x
        simp only [Finset.mem_biUnion, Finset.notMem_empty, iff_false]
        rintro ⟨t, _, _⟩
        exact Nat.not_lt_zero t.1 (h0 ▸ t.2)
      rw [hempty, Finset.card_empty] at h2bi
      omega
    have hdisj_J : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J := by
      intro t₁ _ t₂ _ hne
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact List.pairwise_iff_get.mp hL_disj t₁ t₂ hlt
      · exact (hne rfl).elim
      · exact (List.pairwise_iff_get.mp hL_disj t₂ t₁ hgt).symm
    refine ⟨T, J, hT_pos, hdisj_J, h2bi, fun t => ?_⟩
    exact hL_props (J t) (List.get_mem L t)

/-- Induced quotient graph on `Fin T` determined by a vertex transversal `τ : Fin T → V`. -/
def transversalQuotient {V : Type*} {T : ℕ} (G : SimpleGraph V) (τ : Fin T → V) :
    SimpleGraph (Fin T) where
  Adj t₁ t₂ := t₁ ≠ t₂ ∧ G.Adj (τ t₁) (τ t₂)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Explicit `DecidableRel` instance for `transversalQuotient G τ`. -/
instance instDecidableRelTransversalQuotient {V : Type*} {T : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ : Fin T → V) :
    DecidableRel (transversalQuotient G τ).Adj :=
  fun t₁ t₂ => by
    change Decidable (t₁ ≠ t₂ ∧ G.Adj (τ t₁) (τ t₂))
    infer_instance

/-- When `τ : Fin T → V` selects one representative `τ t ∈ J t` from pairwise-disjoint blocks `J`,
`transversalQuotient G τ` embeds into `G` as an induced subgraph. -/
def transversalQuotientEmbedding {V : Type*} {T : ℕ}
    (G : SimpleGraph V) {J : Fin T → Finset V}
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    {τ : Fin T → V} (hτ : ∀ t : Fin T, τ t ∈ J t) :
    transversalQuotient G τ ↪g G where
  toFun := τ
  inj' := by
    intro t₁ t₂ h_eq
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj (Finset.mem_univ t₁) (Finset.mem_univ t₂) hne)
      (hτ t₁) (h_eq ▸ hτ t₂)
  map_rel_iff' := by
    intro t₁ t₂
    change G.Adj (τ t₁) (τ t₂) ↔ t₁ ≠ t₂ ∧ G.Adj (τ t₁) (τ t₂)
    constructor
    · intro h
      exact ⟨fun h_eq => G.ne_of_adj h (congrArg τ h_eq), h⟩
    · exact And.right

/-- **Transversal Quotient `InducedFree` Inheritance**:
For every forbidden graph `F` (in particular `cycleGraph 6`) and every transversal `τ` of
pairwise-disjoint blocks `J`, `InducedFree F G` implies `InducedFree F (transversalQuotient G τ)`. -/
theorem inducedFree_transversalQuotient
    {U V : Type*} {T : ℕ} {F : SimpleGraph U} {G : SimpleGraph V}
    (hfree : InducedFree F G) {J : Fin T → Finset V}
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    {τ : Fin T → V} (hτ : ∀ t : Fin T, τ t ∈ J t) :
    InducedFree F (transversalQuotient G τ) :=
  ⟨fun emb => hfree.1 ((transversalQuotientEmbedding G hdisj hτ).comp emb)⟩

/-- **Transversal Quotient Independence- and Clique-Number Inheritance**:
For every subset `S : Finset (Fin T)` and every transversal `τ` of pairwise-disjoint blocks
`J t ⊆ W`, `subIndepNum (transversalQuotient G τ) S ≤ subIndepNum G W` and
`subCliqueNum (transversalQuotient G τ) S ≤ subCliqueNum G W`. -/
theorem subIndepNum_and_subCliqueNum_transversalQuotient_le
    {V : Type*} [DecidableEq V] {T : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} {J : Fin T → Finset V}
    (hJW : ∀ t : Fin T, J t ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    {τ : Fin T → V} (hτ : ∀ t : Fin T, τ t ∈ J t)
    (S : Finset (Fin T)) :
    subIndepNum (transversalQuotient G τ) S ≤ subIndepNum G W ∧
    subCliqueNum (transversalQuotient G τ) S ≤ subCliqueNum G W := by
  let emb := transversalQuotientEmbedding G hdisj hτ
  constructor
  · obtain ⟨I, hIS, hI_ind, hI_card⟩ :=
      exists_isIndepSet_card_eq_subIndepNum (transversalQuotient G τ) S
    have himg_sub : I.image τ ⊆ W := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      exact hJW t (hτ t)
    have himg_ind : G.IsIndepSet ((I.image τ) : Set V) := by
      intro x hx y hy hxy hadj
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hy
      have hne : t₁ ≠ t₂ := fun h => hxy (congrArg τ h)
      exact hI_ind ht₁ ht₂ hne ⟨hne, hadj⟩
    rw [← hI_card, ← Finset.card_image_of_injective I emb.injective]
    exact card_le_subIndepNum_of_subset himg_sub himg_ind
  · obtain ⟨C, hCS, hC_cl, hC_card⟩ :=
      exists_isClique_card_eq_subCliqueNum (transversalQuotient G τ) S
    have himg_sub : C.image τ ⊆ W := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      exact hJW t (hτ t)
    have himg_cl : G.IsClique ((C.image τ) : Set V) := by
      intro x hx y hy hxy
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hy
      have hne : t₁ ≠ t₂ := fun h => hxy (congrArg τ h)
      exact (hC_cl ht₁ ht₂ hne).2
    rw [← hC_card, ← Finset.card_image_of_injective C emb.injective]
    exact card_le_subCliqueNum_of_subset himg_sub himg_cl

/-- **Simultaneous Sparse & Dense Transversal Quotient Theorem (Combinatorial First Moment)**:
Let `J : Fin T → Finset V` be a family of `k`-element vertex sets (`1 ≤ k`), and let
`E_cross = ∑ p ∈ offDiag, bipNonedges G (J p.1) (J p.2)`.
By coordinate-by-coordinate expectation telescoping across `Fin T`, there simultaneously exist:
1. A **sparse transversal** `τ_sp : Fin T → V` (`∀ t, τ_sp t ∈ J t`) satisfying
   `k ^ 2 * E_non(transversalQuotient G τ_sp) ≤ E_cross`, **and**
2. A **dense transversal** `τ_dn : Fin T → V` (`∀ t, τ_dn t ∈ J t`) satisfying
   `E_cross ≤ k ^ 2 * E_non(transversalQuotient G τ_dn)`. -/
theorem exists_sparse_and_dense_transversalQuotient
    {V : Type*} [DecidableEq V] {T k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Fin T → Finset V) (hcard : ∀ t : Fin T, (J t).card = k) :
    let E_cross := ∑ p ∈ (Finset.univ : Finset (Fin T)).offDiag, bipNonedges G (J p.1) (J p.2)
    (∃ τ_sp : Fin T → V,
      (∀ t : Fin T, τ_sp t ∈ J t) ∧
      k ^ 2 * (∑ u ∈ (Finset.univ : Finset (Fin T)),
        ((Finset.univ : Finset (Fin T)).filter
          (fun v => u ≠ v ∧ ¬ (transversalQuotient G τ_sp).Adj u v)).card) ≤ E_cross) ∧
    (∃ τ_dn : Fin T → V,
      (∀ t : Fin T, τ_dn t ∈ J t) ∧
      E_cross ≤ k ^ 2 * (∑ u ∈ (Finset.univ : Finset (Fin T)),
        ((Finset.univ : Finset (Fin T)).filter
          (fun v => u ≠ v ∧ ¬ (transversalQuotient G τ_dn).Adj u v)).card)) := by
  intro E_cross
  have hJ_ne : ∀ t : Fin T, (J t).Nonempty :=
    fun t => Finset.card_pos.mp (by rw [hcard t]; omega)
  let τ₀ : Fin T → V := fun t => (hJ_ne t).choose
  have hτ₀ : ∀ t : Fin T, τ₀ t ∈ J t := fun t => (hJ_ne t).choose_spec
  let term : ℕ → (Fin T → V) → Fin T → Fin T → ℕ := fun i τ t₁ t₂ =>
    if t₁.1 < i then
      if t₂.1 < i then
        if ¬ G.Adj (τ t₁) (τ t₂) then k ^ 2 else 0
      else
        k * ((J t₂).filter (fun y => ¬ G.Adj (τ t₁) y)).card
    else
      if t₂.1 < i then
        k * ((J t₁).filter (fun x => ¬ G.Adj x (τ t₂))).card
      else
        bipNonedges G (J t₁) (J t₂)
  let Φ : ℕ → (Fin T → V) → ℕ := fun i τ =>
    ∑ p ∈ (Finset.univ : Finset (Fin T)).offDiag, term i τ p.1 p.2
  have hΦ_zero : ∀ τ : Fin T → V, Φ 0 τ = E_cross := by
    intro τ
    dsimp only [Φ, E_cross]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    dsimp only [term]
    simp
  have hΦ_T : ∀ τ : Fin T → V,
      Φ T τ = k ^ 2 * (∑ u ∈ (Finset.univ : Finset (Fin T)),
        ((Finset.univ : Finset (Fin T)).filter
          (fun v => u ≠ v ∧ ¬ (transversalQuotient G τ).Adj u v)).card) := by
    intro τ
    have hoff_prod :
        (Finset.univ : Finset (Fin T)).offDiag =
        ((Finset.univ : Finset (Fin T)) ×ˢ (Finset.univ : Finset (Fin T))).filter
          (fun p => p.1 ≠ p.2) := by
      ext p; simp [Finset.mem_offDiag]
    dsimp only [Φ]
    have hcongr : ∑ p ∈ (Finset.univ : Finset (Fin T)).offDiag, term T τ p.1 p.2 =
        ∑ p ∈ (Finset.univ : Finset (Fin T)).offDiag,
          (if ¬ G.Adj (τ p.1) (τ p.2) then k ^ 2 else 0) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      dsimp only [term]
      simp [p.1.isLt, p.2.isLt]
    rw [hcongr, hoff_prod, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases huv : u = v
    · subst huv; simp
    · simp [transversalQuotient, huv]
  -- Exact telescoping step: `∑ x ∈ J ⟨i, hi⟩, Φ (i + 1) (Function.update τ ⟨i, hi⟩ x) = k * Φ i τ`
  have hstep_sum : ∀ (i : ℕ) (hi : i < T) (τ : Fin T → V),
      ∑ x ∈ J ⟨i, hi⟩, Φ (i + 1) (Function.update τ ⟨i, hi⟩ x) = k * Φ i τ := by
    intro i hi τ
    let t_i : Fin T := ⟨i, hi⟩
    dsimp only [Φ]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hne_p : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    by_cases h1 : p.1 = t_i
    · have h2 : p.2 ≠ t_i := fun h => hne_p (h1.trans h.symm)
      have h2_val : p.2.1 ≠ i := fun h => h2 (Fin.ext h)
      rw [h1]
      by_cases h2_lt : p.2.1 < i
      · have h2_lt1 : p.2.1 < i + 1 := by omega
        have h1_lt1 : t_i.1 < i + 1 := by dsimp only [t_i]; omega
        have h1_not_lt : ¬ t_i.1 < i := by dsimp only [t_i]; omega
        have lhs_eq :
            ∑ x ∈ J t_i, term (i + 1) (Function.update τ t_i x) t_i p.2 =
            ∑ x ∈ J t_i, (if ¬ G.Adj x (τ p.2) then k ^ 2 else 0) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          dsimp only [term]
          simp [h1_lt1, h2_lt1, Function.update_of_ne h2]
        rw [lhs_eq]
        have hsum_ite :
            ∑ x ∈ J t_i, (if ¬ G.Adj x (τ p.2) then k ^ 2 else 0) =
            k ^ 2 * ((J t_i).filter (fun x => ¬ G.Adj x (τ p.2))).card := by
          rw [Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          split_ifs <;> simp
        rw [hsum_ite]
        dsimp only [term]
        simp [h1_not_lt, h2_lt]
        ring
      · have h2_not_lt1 : ¬ p.2.1 < i + 1 := by omega
        have h1_lt1 : t_i.1 < i + 1 := by dsimp only [t_i]; omega
        have h1_not_lt : ¬ t_i.1 < i := by dsimp only [t_i]; omega
        have lhs_eq :
            ∑ x ∈ J t_i, term (i + 1) (Function.update τ t_i x) t_i p.2 =
            ∑ x ∈ J t_i, k * ((J p.2).filter (fun y => ¬ G.Adj x y)).card := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          dsimp only [term]
          simp [h1_lt1, h2_not_lt1]
        rw [lhs_eq, ← Finset.mul_sum]
        dsimp only [term]
        simp [h1_not_lt, h2_lt, bipNonedges]
    · by_cases h2 : p.2 = t_i
      · have h1_val : p.1.1 ≠ i := fun h => h1 (Fin.ext h)
        rw [h2]
        by_cases h1_lt : p.1.1 < i
        · have h1_lt1 : p.1.1 < i + 1 := by omega
          have h2_lt1 : t_i.1 < i + 1 := by dsimp only [t_i]; omega
          have h2_not_lt : ¬ t_i.1 < i := by dsimp only [t_i]; omega
          have lhs_eq :
              ∑ x ∈ J t_i, term (i + 1) (Function.update τ t_i x) p.1 t_i =
              ∑ x ∈ J t_i, (if ¬ G.Adj (τ p.1) x then k ^ 2 else 0) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            dsimp only [term]
            simp [h1_lt1, h2_lt1, Function.update_of_ne h1]
          rw [lhs_eq]
          have hsum_ite :
              ∑ x ∈ J t_i, (if ¬ G.Adj (τ p.1) x then k ^ 2 else 0) =
              k ^ 2 * ((J t_i).filter (fun x => ¬ G.Adj (τ p.1) x)).card := by
            rw [Finset.card_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            split_ifs <;> simp
          rw [hsum_ite]
          dsimp only [term]
          simp [h1_lt, h2_not_lt]
          ring
        · have h1_not_lt1 : ¬ p.1.1 < i + 1 := by omega
          have h2_lt1 : t_i.1 < i + 1 := by dsimp only [t_i]; omega
          have h2_not_lt : ¬ t_i.1 < i := by dsimp only [t_i]; omega
          have lhs_eq :
              ∑ x ∈ J t_i, term (i + 1) (Function.update τ t_i x) p.1 t_i =
              ∑ x ∈ J t_i, k * ((J p.1).filter (fun y => ¬ G.Adj y x)).card := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            dsimp only [term]
            simp [h1_not_lt1, h2_lt1]
          rw [lhs_eq, ← Finset.mul_sum]
          have hcomm_sum :
              ∑ x ∈ J t_i, ((J p.1).filter (fun y => ¬ G.Adj y x)).card =
              bipNonedges G (J p.1) (J t_i) := by
            rw [← bipNonedges_comm]
            dsimp only [bipNonedges]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            congr 1; ext y; simp [G.adj_comm]
          rw [hcomm_sum]
          dsimp only [term]
          simp [h1_lt, h2_not_lt]
      · -- Neither `p.1` nor `p.2` equals `t_i`
        have h1_val : p.1.1 ≠ i := fun h => h1 (Fin.ext h)
        have h2_val : p.2.1 ≠ i := fun h => h2 (Fin.ext h)
        have h1_iff : p.1.1 < i + 1 ↔ p.1.1 < i := by omega
        have h2_iff : p.2.1 < i + 1 ↔ p.2.1 < i := by omega
        have hconst : ∀ x ∈ J t_i,
            term (i + 1) (Function.update τ t_i x) p.1 p.2 = term i τ p.1 p.2 := by
          intro x _
          dsimp only [term]
          simp [h1_iff, h2_iff, Function.update_of_ne h1, Function.update_of_ne h2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard t_i, smul_eq_mul]
  -- Inductive extraction of sparse transversal (`Φ i τ_sp ≤ E_cross`) and dense transversal (`E_cross ≤ Φ i τ_dn`)
  have hwalk : ∀ i ≤ T,
      (∃ τ_sp : Fin T → V, (∀ t : Fin T, τ_sp t ∈ J t) ∧ Φ i τ_sp ≤ E_cross) ∧
      (∃ τ_dn : Fin T → V, (∀ t : Fin T, τ_dn t ∈ J t) ∧ E_cross ≤ Φ i τ_dn) := by
    intro i hiT
    induction i with
    | zero =>
      exact ⟨⟨τ₀, hτ₀, (hΦ_zero τ₀).le⟩, ⟨τ₀, hτ₀, (hΦ_zero τ₀).symm.le⟩⟩
    | succ i ih =>
      have hi_lt : i < T := by omega
      obtain ⟨⟨τ_sp, hτ_sp, hsp_le⟩, ⟨τ_dn, hτ_dn, hdn_ge⟩⟩ := ih (by omega)
      let t_i : Fin T := ⟨i, hi_lt⟩
      constructor
      · obtain ⟨x_min, hxmin_in, hxmin_le⟩ :=
          (J t_i).exists_min_image (fun x => Φ (i + 1) (Function.update τ_sp t_i x)) (hJ_ne t_i)
        let τ'_sp := Function.update τ_sp t_i x_min
        have hτ'_sp : ∀ t : Fin T, τ'_sp t ∈ J t := by
          intro t
          by_cases ht : t = t_i
          · subst ht; simpa [τ'_sp] using hxmin_in
          · simpa [τ'_sp, Function.update_of_ne ht] using hτ_sp t
        have hmul_le : k * Φ (i + 1) τ'_sp ≤ k * Φ i τ_sp := by
          calc
            k * Φ (i + 1) τ'_sp
                = ∑ _x ∈ J t_i, Φ (i + 1) τ'_sp := by
                  rw [Finset.sum_const, hcard t_i, smul_eq_mul]
            _ ≤ ∑ x ∈ J t_i, Φ (i + 1) (Function.update τ_sp t_i x) :=
                  Finset.sum_le_sum (fun x hx => hxmin_le x hx)
            _ = k * Φ i τ_sp := hstep_sum i hi_lt τ_sp
        have hle_next : Φ (i + 1) τ'_sp ≤ Φ i τ_sp :=
          Nat.le_of_mul_le_mul_left hmul_le (by omega)
        exact ⟨τ'_sp, hτ'_sp, hle_next.trans hsp_le⟩
      · obtain ⟨x_max, hxmax_in, hxmax_ge⟩ :=
          (J t_i).exists_max_image (fun x => Φ (i + 1) (Function.update τ_dn t_i x)) (hJ_ne t_i)
        let τ'_dn := Function.update τ_dn t_i x_max
        have hτ'_dn : ∀ t : Fin T, τ'_dn t ∈ J t := by
          intro t
          by_cases ht : t = t_i
          · subst ht; simpa [τ'_dn] using hxmax_in
          · simpa [τ'_dn, Function.update_of_ne ht] using hτ_dn t
        have hmul_ge : k * Φ i τ_dn ≤ k * Φ (i + 1) τ'_dn := by
          calc
            k * Φ i τ_dn
                = ∑ x ∈ J t_i, Φ (i + 1) (Function.update τ_dn t_i x) :=
                  (hstep_sum i hi_lt τ_dn).symm
            _ ≤ ∑ _x ∈ J t_i, Φ (i + 1) τ'_dn :=
                  Finset.sum_le_sum (fun x hx => hxmax_ge x hx)
            _ = k * Φ (i + 1) τ'_dn := by
                  rw [Finset.sum_const, hcard t_i, smul_eq_mul]
        have hge_next : Φ i τ_dn ≤ Φ (i + 1) τ'_dn :=
          Nat.le_of_mul_le_mul_left hmul_ge (by omega)
        exact ⟨τ'_dn, hτ'_dn, hdn_ge.trans hge_next⟩
  obtain ⟨⟨τ_sp, hτ_sp, hsp⟩, ⟨τ_dn, hτ_dn, hdn⟩⟩ := hwalk T (le_refl T)
  rw [hΦ_T τ_sp] at hsp
  rw [hΦ_T τ_dn] at hdn
  exact ⟨⟨τ_sp, hτ_sp, hsp⟩, ⟨τ_dn, hτ_dn, hdn⟩⟩

/-- **Sparse-Transversal Turán Clique Bound & Sub-`k²` Exact `T`-Clique Corollary**:
For any `T` pairwise-disjoint `k`-element subsets `J : Fin T → Finset V` (`1 ≤ k`) in `W`,
applying Turán's theorem to the complement of the sparse transversal quotient yields
`T ^ 2 * k ^ 2 ≤ subCliqueNum G W * (E_cross + T * k ^ 2)`, and whenever `E_cross < k ^ 2`
(as in shift-type graphs with `T ^ 2 < k ^ 2`), `T ≤ subCliqueNum G W` holds with **zero loss**. -/
theorem subCliqueNum_ge_of_sparse_transversalQuotient
    {V : Type*} [DecidableEq V] {T k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} (J : Fin T → Finset V)
    (hJW : ∀ t : Fin T, J t ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hcard : ∀ t : Fin T, (J t).card = k) :
    let E_cross := ∑ p ∈ (Finset.univ : Finset (Fin T)).offDiag, bipNonedges G (J p.1) (J p.2)
    T ^ 2 * k ^ 2 ≤ subCliqueNum G W * (E_cross + T * k ^ 2) ∧
    (E_cross < k ^ 2 → T ≤ subCliqueNum G W) := by
  intro E_cross
  obtain ⟨⟨τ_sp, hτ_sp, hsp_le⟩, _⟩ :=
    exists_sparse_and_dense_transversalQuotient hk G J hcard
  let Q := transversalQuotient G τ_sp
  have hcl_Q_le : subCliqueNum Q Finset.univ ≤ subCliqueNum G W :=
    (subIndepNum_and_subCliqueNum_transversalQuotient_le G hJW hdisj hτ_sp Finset.univ).2
  -- Complement graph `Q_comp` of `Q` on `Fin T`
  let adjQc : Fin T → Fin T → Prop := fun u v => u ≠ v ∧ ¬ Q.Adj u v
  let Q_comp : SimpleGraph (Fin T) :=
    { Adj := adjQc
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hadj => h.2 hadj.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let instDecQc : DecidableRel Q_comp.Adj := fun u v => by
    change Decidable (adjQc u v); dsimp only [adjQc]; infer_instance
  -- Every independent set of `Q_comp` is a clique of `Q`
  have hindQc_le_clQ : @subIndepNum (Fin T) Q_comp Finset.univ ≤ subCliqueNum Q Finset.univ := by
    obtain ⟨I, hI_sub, hI_ind, hI_card⟩ :=
      @exists_isIndepSet_card_eq_subIndepNum (Fin T) Q_comp Finset.univ
    have hI_cl : Q.IsClique (I : Set (Fin T)) := by
      intro u hu v hv huv
      by_contra hnot
      exact hI_ind hu hv huv ⟨huv, hnot⟩
    rw [← hI_card]
    exact card_le_subCliqueNum_of_subset hI_sub hI_cl
  have hturan := @turan_ordered_edges_ge_of_subIndepNum_le (Fin T) _ Q_comp instDecQc
    (subCliqueNum G W) Finset.univ (hindQc_le_clQ.trans hcl_Q_le)
  have hcard_univ : (Finset.univ : Finset (Fin T)).card = T := by simp
  rw [hcard_univ] at hturan
  set E_Q := ∑ u ∈ (Finset.univ : Finset (Fin T)),
    ((Finset.univ : Finset (Fin T)).filter (fun v => u ≠ v ∧ ¬ Q.Adj u v)).card
  change T ^ 2 ≤ subCliqueNum G W * E_Q + subCliqueNum G W * T at hturan
  constructor
  · calc
      T ^ 2 * k ^ 2
          ≤ (subCliqueNum G W * E_Q + subCliqueNum G W * T) * k ^ 2 :=
            Nat.mul_le_mul_right (k ^ 2) hturan
      _ = subCliqueNum G W * (k ^ 2 * E_Q) + subCliqueNum G W * (T * k ^ 2) := by ring
      _ ≤ subCliqueNum G W * E_cross + subCliqueNum G W * (T * k ^ 2) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hsp_le) _
      _ = subCliqueNum G W * (E_cross + T * k ^ 2) := by ring
  · intro hlt
    have hEQ_zero : E_Q = 0 := by
      by_contra hne
      have hpos : 1 ≤ E_Q := by omega
      have : k ^ 2 ≤ k ^ 2 * E_Q := by nlinarith
      omega
    have hcl_univ : Q.IsClique ((Finset.univ : Finset (Fin T)) : Set (Fin T)) := by
      intro u _ v _ huv
      by_contra hnot
      let f_non : Fin T → ℕ := fun x =>
        ((Finset.univ : Finset (Fin T)).filter (fun w => x ≠ w ∧ ¬ Q.Adj x w)).card
      have hmem : v ∈ (Finset.univ : Finset (Fin T)).filter (fun w => u ≠ w ∧ ¬ Q.Adj u w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv, hnot⟩
      have h1 : 1 ≤ f_non u := Finset.card_pos.mpr ⟨v, hmem⟩
      have h2 : f_non u ≤ E_Q :=
        Finset.single_le_sum (f := f_non) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      omega
    have hT_le_Q : T ≤ subCliqueNum Q Finset.univ := by
      simpa using card_le_subCliqueNum_of_subset (Finset.Subset.refl Finset.univ) hcl_univ
    exact hT_le_Q.trans hcl_Q_le

/-! ## Part 2: Macroscopic Sub-Block Cluster Coalescence & Supersaturated Transversal Lifting -/

/-- **Macroscopic Multi-Block Cluster Coalescence Theorem**:
Let `J : Fin T → Finset V` be pairwise-disjoint blocks in `W`, let `B_cl : Fin r → Finset (Fin T)`
be pairwise-disjoint nonempty clusters of block indices (`∀ s, m_cl ≤ (B_cl s).card`), and let
`A' : Fin T → Finset V` be sub-blocks (`∀ s, ∀ t ∈ B_cl s, A' t ⊆ J t ∧ k₀ ≤ (A' t).card`, `1 ≤ k₀`)
that are pairwise complete across distinct clusters (`∀ s₁ ≠ s₂, ∀ t₁ ∈ B_cl s₁, ∀ t₂ ∈ B_cl s₂,
IsCompletePair G (A' t₁) (A' t₂)`).
Then the coalesced macroscopic blocks `D' s = (B_cl s).biUnion A'` satisfy:
1. `D' s ⊆ W`, `(D' s).Nonempty`, and `m_cl * k₀ ≤ (D' s).card`,
2. `IsCompleteBlockade G D'`. -/
theorem macroscopic_completeBlockade_of_subBlock_family
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {W : Finset V} {T r m_cl k₀ : ℕ}
    (hm_cl : 1 ≤ m_cl) (hk₀ : 1 ≤ k₀)
    (J : Fin T → Finset V) (hJW : ∀ t : Fin T, J t ⊆ W)
    (hdisj_J : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (B_cl : Fin r → Finset (Fin T))
    (hdisj_B : ∀ s₁ s₂ : Fin r, s₁ ≠ s₂ → Disjoint (B_cl s₁) (B_cl s₂))
    (hcard_B : ∀ s : Fin r, m_cl ≤ (B_cl s).card)
    (A' : Fin T → Finset V)
    (hA'_sub : ∀ (s : Fin r), ∀ t ∈ B_cl s, A' t ⊆ J t ∧ k₀ ≤ (A' t).card)
    (hcomp_cross : ∀ (s₁ s₂ : Fin r), s₁ ≠ s₂ →
      ∀ t₁ ∈ B_cl s₁, ∀ t₂ ∈ B_cl s₂, IsCompletePair G (A' t₁) (A' t₂)) :
    let D' : Fin r → Finset V := fun s => (B_cl s).biUnion A'
    (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty ∧ m_cl * k₀ ≤ (D' s).card) ∧
    IsCompleteBlockade G D' := by
  intro D'
  have hD'_props : ∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty ∧ m_cl * k₀ ≤ (D' s).card := by
    intro s
    have hsubW : D' s ⊆ W :=
      Finset.biUnion_subset.mpr (fun t ht => (hA'_sub s t ht).1.trans (hJW t))
    have hdisj_on : ((B_cl s) : Set (Fin T)).PairwiseDisjoint A' := by
      intro t₁ ht₁ t₂ ht₂ hne
      exact (hdisj_J (Finset.mem_univ t₁) (Finset.mem_univ t₂) hne).mono
        (hA'_sub s t₁ ht₁).1 (hA'_sub s t₂ ht₂).1
    have hcard_ge : m_cl * k₀ ≤ (D' s).card := by
      dsimp only [D']
      rw [Finset.card_biUnion hdisj_on]
      calc
        m_cl * k₀ ≤ (B_cl s).card * k₀ := Nat.mul_le_mul_right k₀ (hcard_B s)
        _ = ∑ _t ∈ B_cl s, k₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ t ∈ B_cl s, (A' t).card :=
          Finset.sum_le_sum (fun t ht => (hA'_sub s t ht).2)
    have hne : (D' s).Nonempty := Finset.card_pos.mp (by nlinarith)
    exact ⟨hsubW, hne, hcard_ge⟩
  refine ⟨hD'_props, ?_⟩
  intro s₁ s₂ hs₁₂
  have hdisj_D : Disjoint (D' s₁) (D' s₂) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨t₁, ht₁, hxt₁⟩ := Finset.mem_biUnion.mp hx₁
    obtain ⟨t₂, ht₂, hxt₂⟩ := Finset.mem_biUnion.mp hx₂
    have ht_ne : t₁ ≠ t₂ := fun h =>
      Finset.disjoint_left.mp (hdisj_B s₁ s₂ hs₁₂) ht₁ (h ▸ ht₂)
    exact Finset.disjoint_left.mp
      ((hdisj_J (Finset.mem_univ t₁) (Finset.mem_univ t₂) ht_ne).mono
        (hA'_sub s₁ t₁ ht₁).1 (hA'_sub s₂ t₂ ht₂).1) hxt₁ hxt₂
  refine ⟨hdisj_D, ?_⟩
  intro x hx y hy
  obtain ⟨t₁, ht₁, hxt₁⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨t₂, ht₂, hyt₂⟩ := Finset.mem_biUnion.mp hy
  exact (hcomp_cross s₁ s₂ hs₁₂ t₁ ht₁ t₂ ht₂).2 x hxt₁ y hyt₂

/-- **Scale-Free `c`-Power Potential Closure from Macroscopic Cluster Coalescence**:
Whenever `macroscopic_completeBlockade_of_subBlock_family` constructs `r ≥ 2` coalesced blocks
`D' s` of size `m_cl * k₀ ≤ (D' s).card` satisfying `(W.card : ℝ) ^ c ≤ (r : ℝ) * ((m_cl * k₀ : ℕ) : ℝ) ^ c`
(`0 < c`), the coalesced family directly meets the scale-free threshold
`(W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c`.
In particular, even at `k₀ = 1` (single-representative transversal lifting), bundling `m_cl ~ q² T`
blocks across `r ≥ (2 k / q²)^(c / (1 - c))` clusters achieves full scale-free potential recovery. -/
theorem scaleFree_rpow_of_macroscopic_completeBlockade
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {W : Finset V} {r m_cl k₀ : ℕ} (hr : 2 ≤ r)
    {c : ℝ} (hc_pos : 0 < c)
    (D' : Fin r → Finset V)
    (hD'_props : ∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty ∧ m_cl * k₀ ≤ (D' s).card)
    (hD'_comp : IsCompleteBlockade G D')
    (hscale : (W.card : ℝ) ^ c ≤ (r : ℝ) * ((m_cl * k₀ : ℕ) : ℝ) ^ c) :
    2 ≤ r ∧
    (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
    IsCompleteBlockade G D' ∧
    (W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c := by
  refine ⟨hr, fun s => ⟨(hD'_props s).1, (hD'_props s).2.1⟩, hD'_comp, ?_⟩
  calc
    (W.card : ℝ) ^ c
        ≤ (r : ℝ) * ((m_cl * k₀ : ℕ) : ℝ) ^ c := hscale
    _ = ∑ _s : Fin r, ((m_cl * k₀ : ℕ) : ℝ) ^ c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c := by
        refine Finset.sum_le_sum (fun s _ => ?_)
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (hD'_props s).2.2) hc_pos.le

/-- **Dense-Transversal Supersaturated Macroscopic Blockade / Drop Dichotomy**:
Applies `anchored_supersaturated_dichotomy_of_inducedFree_cycleGraph_six` directly to the dense
transversal quotient `Q_dn = transversalQuotient G τ_dn` (`E_cross ≤ k ^ 2 * E_non(Q_dn)`) of
pairwise-disjoint `k`-element subsets `J : Fin T → Finset V` in an `InducedFree (cycleGraph 6)`
graph `G`: for any non-degree parameter `D`, chain-drop step `2 ≤ d₀`, and block count `1 ≤ r`
with `1 ≤ a`, `subIndepNum G W ≤ a`, `2 * a ≤ D`, and `4 * a ^ 2 * T ≤ D ^ 2`, **at least one** of
the following holds:
1. **Polynomial Clique**: `T ≤ 2 * (D + 1) * subCliqueNum G W`,
2. **Bounded Independence**: `subIndepNum Q_dn univ < 16 * (d₀ - 1) ^ 2 * r`,
3. **Macroscopic Coalesced `r`-Block Complete Blockade in `G[W]`**: there exist `1 ≤ Δ` with
   `D ^ 3 ≤ 16 * a ^ 3 * T ^ 2 * Δ` (`Δ ~ q³ T / a³` distinct blocks `J_t` per cluster!) and an
   `r`-block complete blockade `D' : Fin r → Finset V` in `G` with `D' s ⊆ W` and `Δ ≤ (D' s).card`,
4. **Anchored Quotient Drop Slice**: there exists `Z_Q ⊆ Finset.univ` (`1 ≤ Z_Q.card`,
   `D ^ 3 ≤ 64 * a ^ 3 * (Nat.log 2 T + 1) * T ^ 2 * Z_Q.card`) on which
   `2 * subIndepNum Q_dn Z_Q ≤ subIndepNum Q_dn univ ∨ subIndepNum Q_dn Z_Q + d₀ ≤ subIndepNum Q_dn univ`. -/
theorem dense_transversal_supersaturated_macroscopic_dichotomy_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} {T k a D d₀ r : ℕ}
    (hT_pos : 1 ≤ T) (hk : 1 ≤ k)
    (ha_pos : 1 ≤ a) (hW_ind : subIndepNum G W ≤ a)
    (h2a_le_D : 2 * a ≤ D) (h4a2T_le_D2 : 4 * a ^ 2 * T ≤ D ^ 2)
    (hd₀_ge2 : 2 ≤ d₀) (hr_pos : 1 ≤ r)
    (J : Fin T → Finset V)
    (hJW : ∀ t : Fin T, J t ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hcard : ∀ t : Fin T, (J t).card = k) :
    let E_cross := ∑ p ∈ (Finset.univ : Finset (Fin T)).offDiag, bipNonedges G (J p.1) (J p.2)
    ∃ τ_dn : Fin T → V,
      (∀ t : Fin T, τ_dn t ∈ J t) ∧
      E_cross ≤ k ^ 2 * (∑ u ∈ (Finset.univ : Finset (Fin T)),
        ((Finset.univ : Finset (Fin T)).filter
          (fun v => u ≠ v ∧ ¬ (transversalQuotient G τ_dn).Adj u v)).card) ∧
      (T ≤ 2 * (D + 1) * subCliqueNum G W ∨
       subIndepNum (transversalQuotient G τ_dn) Finset.univ < 16 * (d₀ - 1) ^ 2 * r ∨
       (∃ (Δ : ℕ) (D' : Fin r → Finset V),
         1 ≤ Δ ∧ D ^ 3 ≤ 16 * a ^ 3 * T ^ 2 * Δ ∧
         (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty ∧ Δ ≤ (D' s).card) ∧
         IsCompleteBlockade G D') ∨
       (∃ Z_Q : Finset (Fin T),
         Z_Q.Nonempty ∧
         D ^ 3 ≤ 64 * a ^ 3 * (Nat.log 2 T + 1) * T ^ 2 * Z_Q.card ∧
         (2 * subIndepNum (transversalQuotient G τ_dn) Z_Q ≤
            subIndepNum (transversalQuotient G τ_dn) Finset.univ ∨
          subIndepNum (transversalQuotient G τ_dn) Z_Q + d₀ ≤
            subIndepNum (transversalQuotient G τ_dn) Finset.univ))) := by
  intro E_cross
  obtain ⟨_, ⟨τ_dn, hτ_dn, hdn_ge⟩⟩ :=
    exists_sparse_and_dense_transversalQuotient hk G J hcard
  let Q := transversalQuotient G τ_dn
  have hfreeQ : InducedFree (cycleGraph 6) Q :=
    inducedFree_transversalQuotient hfree hdisj hτ_dn
  obtain ⟨hindQ_le, hclQ_le⟩ :=
    subIndepNum_and_subCliqueNum_transversalQuotient_le G hJW hdisj hτ_dn Finset.univ
  have hQ_ne : (Finset.univ : Finset (Fin T)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hT_pos⟩⟩
  have hQ_card : (Finset.univ : Finset (Fin T)).card = T := by simp
  have h4a2Q : 4 * a ^ 2 * (Finset.univ : Finset (Fin T)).card ≤ D ^ 2 := by
    simpa [hQ_card] using h4a2T_le_D2
  refine ⟨τ_dn, hτ_dn, hdn_ge, ?_⟩
  rcases anchored_supersaturated_dichotomy_of_inducedFree_cycleGraph_six
      hfreeQ hQ_ne ha_pos (hindQ_le.trans hW_ind) h2a_le_D h4a2Q hd₀_ge2 hr_pos with
    hcl | hsmall | ⟨Δ, d, X, hΔ_pos, hD3_Δ, _, _, hX_props, hX_comp⟩ |
    ⟨p₀, q₀, Z_Q, _, _, _, _, _, hZQ_ne, _, hD3_Z, hZQ_drop⟩
  · rw [hQ_card] at hcl
    exact Or.inl (hcl.trans (Nat.mul_le_mul_left (2 * (D + 1)) hclQ_le))
  · exact Or.inr (Or.inl hsmall)
  · rw [hQ_card] at hD3_Δ
    right; right; left
    let A' : Fin T → Finset V := fun t => {τ_dn t}
    have hdisj_X : ∀ s₁ s₂ : Fin r, s₁ ≠ s₂ → Disjoint (X s₁) (X s₂) :=
      fun s₁ s₂ hs => (hX_comp s₁ s₂ hs).1
    have hA'_sub : ∀ (s : Fin r), ∀ t ∈ X s, A' t ⊆ J t ∧ 1 ≤ (A' t).card := by
      intro s t _
      exact ⟨Finset.singleton_subset_iff.mpr (hτ_dn t), by simp [A']⟩
    have hcomp_cross : ∀ (s₁ s₂ : Fin r), s₁ ≠ s₂ →
        ∀ t₁ ∈ X s₁, ∀ t₂ ∈ X s₂, IsCompletePair G (A' t₁) (A' t₂) := by
      intro s₁ s₂ hs t₁ ht₁ t₂ ht₂
      have hQ_adj : Q.Adj t₁ t₂ := (hX_comp s₁ s₂ hs).2 t₁ ht₁ t₂ ht₂
      refine ⟨Finset.disjoint_singleton.mpr (fun h_eq =>
        hQ_adj.1 ((transversalQuotientEmbedding G hdisj hτ_dn).injective h_eq)), ?_⟩
      intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact hQ_adj.2
    obtain ⟨hD'_props, hD'_comp⟩ :=
      macroscopic_completeBlockade_of_subBlock_family G hΔ_pos (le_refl 1) J hJW hdisj X
        hdisj_X (fun s => (hX_props s).2.1) A' hA'_sub hcomp_cross
    exact ⟨Δ, fun s => (X s).biUnion A', hΔ_pos, hD3_Δ,
      fun s => ⟨(hD'_props s).1, (hD'_props s).2.1, by simpa using (hD'_props s).2.2⟩,
      hD'_comp⟩
  · rw [hQ_card] at hD3_Z
    exact Or.inr (Or.inr (Or.inr ⟨Z_Q, hZQ_ne, hD3_Z, hZQ_drop⟩))

/-! ## Part 3: Near-Maximum Chain-Graph Forcing & Four-Block `C_4` Complete-Pair Transfer -/

/-- **Sort-Free Chain-Graph `s × s` Complete-Pair Lemma for Near-Maximum Independent Sets**:
Let `G` be *any* graph, let `A₁, A₂ ⊆ W` be disjoint independent sets in `G` with **no induced
`2K_2` of non-edges** between `A₁` and `A₂`, and suppose
`subIndepNum G W + 2 * s ≤ A₁.card + A₂.card + 1` (`1 ≤ s`).
Then without any non-edge sparsity assumption, there exist `A'₁ ⊆ A₁` and `A'₂ ⊆ A₂` with
`s ≤ A'₁.card`, `s ≤ A'₂.card`, and `IsCompletePair G A'₁ A'₂`. -/
theorem exists_completePair_of_no_twoK2_nonedges_indepSets
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W A₁ A₂ : Finset V} {s : ℕ} (hs : 1 ≤ s)
    (hA₁W : A₁ ⊆ W) (hA₂W : A₂ ⊆ W)
    (hdisj : Disjoint A₁ A₂)
    (hA₁_ind : G.IsIndepSet (A₁ : Set V)) (hA₂_ind : G.IsIndepSet (A₂ : Set V))
    (hno_2k2 : ¬ ∃ u₁ ∈ A₁, ∃ u₂ ∈ A₁, ∃ v₁ ∈ A₂, ∃ v₂ ∈ A₂,
      ¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂ ∧ G.Adj u₁ v₂ ∧ G.Adj u₂ v₁)
    (hsum : subIndepNum G W + 2 * s ≤ A₁.card + A₂.card + 1) :
    ∃ A'₁ ⊆ A₁, ∃ A'₂ ⊆ A₂,
      s ≤ A'₁.card ∧ s ≤ A'₂.card ∧ IsCompletePair G A'₁ A'₂ := by
  have hA₂_le_α : A₂.card ≤ subIndepNum G W := card_le_subIndepNum_of_subset hA₂W hA₂_ind
  have hA₁_le_α : A₁.card ≤ subIndepNum G W := card_le_subIndepNum_of_subset hA₁W hA₁_ind
  have hs_le_A₁ : s ≤ A₁.card := by omega
  have hs_le_A₂ : s ≤ A₂.card := by omega
  let nonNbr₂ : V → Finset V := fun x => A₂.filter (fun y => ¬ G.Adj x y)
  have hnested : ∀ {x₁ x₂ : V}, x₁ ∈ A₁ → x₂ ∈ A₁ →
      nonNbr₂ x₁ ⊆ nonNbr₂ x₂ ∨ nonNbr₂ x₂ ⊆ nonNbr₂ x₁ := by
    intro x₁ x₂ hx₁ hx₂
    by_contra hnot
    push Not at hnot
    obtain ⟨hn12, hn21⟩ := hnot
    rw [Finset.not_subset] at hn12 hn21
    obtain ⟨v₁, hv₁_in, hv₁_out⟩ := hn12
    obtain ⟨v₂, hv₂_in, hv₂_out⟩ := hn21
    obtain ⟨hv₁A₂, hnot11⟩ := Finset.mem_filter.mp hv₁_in
    obtain ⟨hv₂A₂, hnot22⟩ := Finset.mem_filter.mp hv₂_in
    have hadj21 : G.Adj x₂ v₁ := by
      by_contra h; exact hv₁_out (Finset.mem_filter.mpr ⟨hv₁A₂, h⟩)
    have hadj12 : G.Adj x₁ v₂ := by
      by_contra h; exact hv₂_out (Finset.mem_filter.mpr ⟨hv₂A₂, h⟩)
    exact hno_2k2 ⟨x₁, hx₁, x₂, hx₂, v₁, hv₁A₂, v₂, hv₂A₂, hnot11, hnot22, hadj12, hadj21⟩
  let A'₁ := A₁.filter (fun x => (nonNbr₂ x).card ≤ A₂.card - s)
  let A''₁ := A₁.filter (fun x => ¬ ((nonNbr₂ x).card ≤ A₂.card - s))
  have hpart : A'₁.card + A''₁.card = A₁.card := Finset.card_filter_add_card_filter_not _
  by_cases hA'₁_ge : s ≤ A'₁.card
  · have hA'₁_ne : A'₁.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x_max, hxmax_in, hxmax_max⟩ :=
      A'₁.exists_max_image (fun x => (nonNbr₂ x).card) hA'₁_ne
    obtain ⟨hxmax_A₁, hxmax_bound⟩ := Finset.mem_filter.mp hxmax_in
    have hDel₂_sub : nonNbr₂ x_max ⊆ A₂ := Finset.filter_subset _ A₂
    have hsplit₂ : (A₂ \ nonNbr₂ x_max).card + (nonNbr₂ x_max).card = A₂.card :=
      Finset.card_sdiff_add_card_eq_card hDel₂_sub
    refine ⟨A'₁, Finset.filter_subset _ A₁, A₂ \ nonNbr₂ x_max, Finset.sdiff_subset,
      hA'₁_ge, by omega,
      ⟨hdisj.mono (Finset.filter_subset _ A₁) Finset.sdiff_subset, ?_⟩⟩
    intro x hx y hy
    have hxA₁ : x ∈ A₁ := (Finset.mem_filter.mp hx).1
    obtain ⟨hyA₂, hy_notDel⟩ := Finset.mem_sdiff.mp hy
    by_contra hnot_xy
    have hsub_max : nonNbr₂ x ⊆ nonNbr₂ x_max := by
      rcases hnested hxA₁ hxmax_A₁ with h12 | h21
      · exact h12
      · rw [Finset.eq_of_subset_of_card_le h21 (hxmax_max x hx)]
    exact hy_notDel (hsub_max (Finset.mem_filter.mpr ⟨hyA₂, hnot_xy⟩))
  · -- Otherwise `A'₁.card ≤ s - 1`, so `A''₁` and its minimum non-neighborhood form an
    -- independent set in `W` of size `> subIndepNum G W`!
    have hA''₁_card : A₁.card - s + 1 ≤ A''₁.card := by omega
    have hA''₁_ne : A''₁.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x_min, hxmin_in, hxmin_min⟩ :=
      A''₁.exists_min_image (fun x => (nonNbr₂ x).card) hA''₁_ne
    obtain ⟨hxmin_A₁, hxmin_gt⟩ := Finset.mem_filter.mp hxmin_in
    let N_min := nonNbr₂ x_min
    have hNmin_card : A₂.card - s + 1 ≤ N_min.card := by
      dsimp only [N_min]; omega
    have hNmin_sub_all : ∀ x ∈ A''₁, N_min ⊆ nonNbr₂ x := by
      intro x hx
      dsimp only [N_min]
      have hxA₁ : x ∈ A₁ := (Finset.mem_filter.mp hx).1
      rcases hnested hxmin_A₁ hxA₁ with h12 | h21
      · exact h12
      · rw [Finset.eq_of_subset_of_card_le h21 (hxmin_min x hx)]
    let I_big := A''₁ ∪ N_min
    have hI_sub_W : I_big ⊆ W :=
      Finset.union_subset ((Finset.filter_subset _ A₁).trans hA₁W)
        ((Finset.filter_subset _ A₂).trans hA₂W)
    have hdisj_I : Disjoint A''₁ N_min :=
      hdisj.mono (Finset.filter_subset _ A₁) (Finset.filter_subset _ A₂)
    have hI_ind : G.IsIndepSet (I_big : Set V) := by
      intro u hu v hv huv hadj
      rcases Finset.mem_union.mp hu with hu1 | hu2 <;>
        rcases Finset.mem_union.mp hv with hv1 | hv2
      · exact hA₁_ind ((Finset.filter_subset _ A₁) hu1) ((Finset.filter_subset _ A₁) hv1) huv hadj
      · have hv_in : v ∈ nonNbr₂ u := hNmin_sub_all u hu1 hv2
        exact (Finset.mem_filter.mp hv_in).2 hadj
      · have hu_in : u ∈ nonNbr₂ v := hNmin_sub_all v hv1 hu2
        exact (Finset.mem_filter.mp hu_in).2 hadj.symm
      · exact hA₂_ind ((Finset.filter_subset _ A₂) hu2) ((Finset.filter_subset _ A₂) hv2) huv hadj
    have hI_le : I_big.card ≤ subIndepNum G W :=
      card_le_subIndepNum_of_subset hI_sub_W hI_ind
    have hI_card_eq : I_big.card = A''₁.card + N_min.card :=
      Finset.card_union_of_disjoint hdisj_I
    omega

/-- **Complete-Pair or Two-Vertex Non-Degree Cover Dichotomy for Near-Maximum Independent Sets in
`InducedFree (cycleGraph 6)` Graphs**:
If `G` satisfies `InducedFree (cycleGraph 6) G` and `A₁, A₂ ⊆ W` are disjoint independent sets with
`subIndepNum G W + 2 * s ≤ A₁.card + A₂.card + 1` (`1 ≤ s`), then **either**:
1. `(A₁, A₂)` contains an `s × s` complete pair `A'₁ × A'₂` in `G`, **or**
2. There exists an induced `2K_2` of non-edges `(u₁, v₁), (u₂, v₂) ∈ A₁ × A₂` such that either
   `{v₁, v₂}` covers strictly more than `A₁.card - s` vertices of `A₁` with non-edges or `{u₁, u₂}`
   covers strictly more than `A₂.card - s` vertices of `A₂` with non-edges. -/
theorem completePair_or_twoVertex_nondegCover_of_nearMax_indepSets_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W A₁ A₂ : Finset V} {s : ℕ} (hs : 1 ≤ s)
    (hA₁W : A₁ ⊆ W) (hA₂W : A₂ ⊆ W)
    (hdisj : Disjoint A₁ A₂)
    (hA₁_ind : G.IsIndepSet (A₁ : Set V)) (hA₂_ind : G.IsIndepSet (A₂ : Set V))
    (hsum : subIndepNum G W + 2 * s ≤ A₁.card + A₂.card + 1) :
    (∃ A'₁ ⊆ A₁, ∃ A'₂ ⊆ A₂,
      s ≤ A'₁.card ∧ s ≤ A'₂.card ∧ IsCompletePair G A'₁ A'₂) ∨
    (∃ u₁ ∈ A₁, ∃ u₂ ∈ A₁, ∃ v₁ ∈ A₂, ∃ v₂ ∈ A₂,
      ¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂ ∧ G.Adj u₁ v₂ ∧ G.Adj u₂ v₁ ∧
      (A₁.card < (A₁.filter (fun x => ¬ G.Adj x v₁ ∨ ¬ G.Adj x v₂)).card + s ∨
       A₂.card < (A₂.filter (fun y => ¬ G.Adj u₁ y ∨ ¬ G.Adj u₂ y)).card + s)) := by
  by_cases h2k2 : ∃ u₁ ∈ A₁, ∃ u₂ ∈ A₁, ∃ v₁ ∈ A₂, ∃ v₂ ∈ A₂,
      ¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂ ∧ G.Adj u₁ v₂ ∧ G.Adj u₂ v₁
  · obtain ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hnot11, hnot22, hadj12, hadj21⟩ := h2k2
    let Del₁ := A₁.filter (fun x => ¬ G.Adj x v₁ ∨ ¬ G.Adj x v₂)
    let Del₂ := A₂.filter (fun y => ¬ G.Adj u₁ y ∨ ¬ G.Adj u₂ y)
    have hcomp : IsCompletePair G (A₁ \ Del₁) (A₂ \ Del₂) := by
      refine ⟨hdisj.mono Finset.sdiff_subset Finset.sdiff_subset, ?_⟩
      intro x hx y hy
      by_contra hnot_xy
      obtain ⟨hxA₁, hx_not⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hyA₂, hy_not⟩ := Finset.mem_sdiff.mp hy
      have hxv₁ : G.Adj x v₁ := by
        by_contra h; exact hx_not (Finset.mem_filter.mpr ⟨hxA₁, Or.inl h⟩)
      have hxv₂ : G.Adj x v₂ := by
        by_contra h; exact hx_not (Finset.mem_filter.mpr ⟨hxA₁, Or.inr h⟩)
      have hu₁y : G.Adj u₁ y := by
        by_contra h; exact hy_not (Finset.mem_filter.mpr ⟨hyA₂, Or.inl h⟩)
      have hu₂y : G.Adj u₂ y := by
        by_contra h; exact hy_not (Finset.mem_filter.mpr ⟨hyA₂, Or.inr h⟩)
      let a_fn : Fin 3 → V
        | ⟨0, _⟩ => u₁
        | ⟨1, _⟩ => u₂
        | ⟨2, _⟩ => x
      let b_fn : Fin 3 → V
        | ⟨0, _⟩ => v₁
        | ⟨1, _⟩ => v₂
        | ⟨2, _⟩ => y
      have ha_mem : ∀ i : Fin 3, a_fn i ∈ (A₁ : Set V) := by
        intro i; fin_cases i <;> simp [a_fn, hu₁, hu₂, hxA₁]
      have hb_mem : ∀ j : Fin 3, b_fn j ∈ (A₂ : Set V) := by
        intro j; fin_cases j <;> simp [b_fn, hv₁, hv₂, hyA₂]
      have hcrown : ∀ i j : Fin 3, G.Adj (a_fn i) (b_fn j) ↔ i ≠ j := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [a_fn, b_fn, hnot11, hnot22, hadj12, hadj21, hu₁y, hu₂y, hxv₁, hxv₂, hnot_xy]
      exact no_three_crown_of_inducedFree_cycleGraph_six
        hfree hA₁_ind hA₂_ind a_fn b_fn ha_mem hb_mem hcrown
    have hsp₁ : (A₁ \ Del₁).card + Del₁.card = A₁.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A₁)
    have hsp₂ : (A₂ \ Del₂).card + Del₂.card = A₂.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A₂)
    by_cases hboth : s ≤ (A₁ \ Del₁).card ∧ s ≤ (A₂ \ Del₂).card
    · exact Or.inl ⟨A₁ \ Del₁, Finset.sdiff_subset, A₂ \ Del₂, Finset.sdiff_subset,
        hboth.1, hboth.2, hcomp⟩
    · right
      refine ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hnot11, hnot22, hadj12, hadj21, ?_⟩
      change A₁.card < Del₁.card + s ∨ A₂.card < Del₂.card + s
      omega
  · exact Or.inl (exists_completePair_of_no_twoK2_nonedges_indepSets
      G hs hA₁W hA₂W hdisj hA₁_ind hA₂_ind h2k2 hsum)

/-- **Four-Block `C_4` Complete-Pair Transfer Theorem for Single-Forbidden `C_6` Graphs**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, and let `A₀, A₁, A₂, A₃` be four pairwise-disjoint
independent sets in `G` whose two diagonals are complete pairs in `G` (`IsCompletePair G A₀ A₂` and
`IsCompletePair G A₁ A₃`).
Then for **every** induced `2K_2` of non-edges `(u₀, v₃), (u'₀, v'₃) ∈ A₀ × A₃`
(`¬ G.Adj u₀ v₃ ∧ ¬ G.Adj u'₀ v'₃ ∧ G.Adj u₀ v'₃ ∧ G.Adj u'₀ v₃`), their common non-neighborhoods
`X₁ = A₁.filter (fun x => ¬ G.Adj x u₀ ∧ ¬ G.Adj x u'₀)` and
`Y₂ = A₂.filter (fun y => ¬ G.Adj y v₃ ∧ ¬ G.Adj y v'₃)`
satisfy **`IsCompletePair G X₁ Y₂`** (with zero global `α(G)` hypothesis!). -/
theorem fourBlock_c4_completePair_transfer_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {A₀ A₁ A₂ A₃ : Finset V}
    (hdisj₁₂ : Disjoint A₁ A₂)
    (hA₀_ind : G.IsIndepSet (A₀ : Set V))
    (hA₃_ind : G.IsIndepSet (A₃ : Set V))
    (hcomp₀₂ : IsCompletePair G A₀ A₂)
    (hcomp₁₃ : IsCompletePair G A₁ A₃)
    {u₀ u'₀ v₃ v'₃ : V}
    (hu₀ : u₀ ∈ A₀) (hu'₀ : u'₀ ∈ A₀)
    (hv₃ : v₃ ∈ A₃) (hv'₃ : v'₃ ∈ A₃)
    (hnot₀₃ : ¬ G.Adj u₀ v₃) (hnot'₀₃ : ¬ G.Adj u'₀ v'₃)
    (hadj₀'₃ : G.Adj u₀ v'₃) (hadj'₀₃ : G.Adj u'₀ v₃) :
    IsCompletePair G
      (A₁.filter (fun x => ¬ G.Adj x u₀ ∧ ¬ G.Adj x u'₀))
      (A₂.filter (fun y => ¬ G.Adj y v₃ ∧ ¬ G.Adj y v'₃)) := by
  let X₁ := A₁.filter (fun x => ¬ G.Adj x u₀ ∧ ¬ G.Adj x u'₀)
  let Y₂ := A₂.filter (fun y => ¬ G.Adj y v₃ ∧ ¬ G.Adj y v'₃)
  refine ⟨hdisj₁₂.mono (Finset.filter_subset _ A₁) (Finset.filter_subset _ A₂), ?_⟩
  intro x₁ hx₁ y₂ hy₂
  by_contra hnot_xy
  obtain ⟨hx₁A₁, hnot_xu₀, hnot_xu'₀⟩ := Finset.mem_filter.mp hx₁
  obtain ⟨hy₂A₂, hnot_yv₃, hnot_yv'₃⟩ := Finset.mem_filter.mp hy₂
  -- Six cycle edges in `G`: `u₀ ∼ v'₃ ∼ x₁ ∼ v₃ ∼ u'₀ ∼ y₂ ∼ u₀`
  have hadj_v'₃_x₁ : G.Adj v'₃ x₁ := (hcomp₁₃.2 x₁ hx₁A₁ v'₃ hv'₃).symm
  have hadj_x₁_v₃ : G.Adj x₁ v₃ := hcomp₁₃.2 x₁ hx₁A₁ v₃ hv₃
  have hadj_u'₀_y₂ : G.Adj u'₀ y₂ := hcomp₀₂.2 u'₀ hu'₀ y₂ hy₂A₂
  have hadj_y₂_u₀ : G.Adj y₂ u₀ := (hcomp₀₂.2 u₀ hu₀ y₂ hy₂A₂).symm
  -- Distinctness of `u₀ ≠ u'₀` and `v₃ ≠ v'₃` follows from `hadj₀'₃` vs `hnot'₀₃` / `hnot₀₃`
  have hu_ne : u₀ ≠ u'₀ := fun h => hnot'₀₃ (h ▸ hadj₀'₃)
  have hv_ne : v₃ ≠ v'₃ := fun h => hnot₀₃ (h.symm ▸ hadj₀'₃)
  have hnot_u₀_u'₀ : ¬ G.Adj u₀ u'₀ := hA₀_ind hu₀ hu'₀ hu_ne
  have hnot_v₃_v'₃ : ¬ G.Adj v₃ v'₃ := hA₃_ind hv₃ hv'₃ hv_ne
  -- Map `Fin 6` onto the induced 6-cycle `[u₀, v'₃, x₁, v₃, u'₀, y₂]`!
  let c_fn : Fin 6 → V
    | ⟨0, _⟩ => u₀
    | ⟨1, _⟩ => v'₃
    | ⟨2, _⟩ => x₁
    | ⟨3, _⟩ => v₃
    | ⟨4, _⟩ => u'₀
    | ⟨5, _⟩ => y₂
  -- Check pairwise adjacency `G.Adj (c_fn i) (c_fn j) ↔ (cycleGraph 6).Adj i j`
  have hmap_adj : ∀ i j : Fin 6, G.Adj (c_fn i) (c_fn j) ↔ (cycleGraph 6).Adj i j := by
    have hnot_v'₃_v₃ : ¬ G.Adj v'₃ v₃ := fun h => hnot_v₃_v'₃ h.symm
    have hnot_u'₀_u₀ : ¬ G.Adj u'₀ u₀ := fun h => hnot_u₀_u'₀ h.symm
    have hnot_u₀_x : ¬ G.Adj u₀ x₁ := fun h => hnot_xu₀ h.symm
    have hnot_u'₀_x : ¬ G.Adj u'₀ x₁ := fun h => hnot_xu'₀ h.symm
    have hnot_v₃_y : ¬ G.Adj v₃ y₂ := fun h => hnot_yv₃ h.symm
    have hnot_v'₃_y : ¬ G.Adj v'₃ y₂ := fun h => hnot_yv'₃ h.symm
    have hnot_v₃_u₀ : ¬ G.Adj v₃ u₀ := fun h => hnot₀₃ h.symm
    have hnot_v'₃_u'₀ : ¬ G.Adj v'₃ u'₀ := fun h => hnot'₀₃ h.symm
    have hnot_yx : ¬ G.Adj y₂ x₁ := fun h => hnot_xy h.symm
    have hadj_v'₃_u₀ : G.Adj v'₃ u₀ := hadj₀'₃.symm
    have hadj_x₁_v'₃ : G.Adj x₁ v'₃ := hadj_v'₃_x₁.symm
    have hadj_v₃_x₁ : G.Adj v₃ x₁ := hadj_x₁_v₃.symm
    have hadj_v₃_u'₀ : G.Adj v₃ u'₀ := hadj'₀₃.symm
    have hadj_y₂_u'₀ : G.Adj y₂ u'₀ := hadj_u'₀_y₂.symm
    have hadj_u₀_y₂ : G.Adj u₀ y₂ := hadj_y₂_u₀.symm
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [c_fn, cycleGraph,
        hadj₀'₃, hadj_v'₃_u₀, hadj_v'₃_x₁, hadj_x₁_v'₃, hadj_x₁_v₃, hadj_v₃_x₁,
        hadj'₀₃, hadj_v₃_u'₀, hadj_u'₀_y₂, hadj_y₂_u'₀, hadj_y₂_u₀, hadj_u₀_y₂,
        hnot_u₀_u'₀, hnot_u'₀_u₀, hnot_v₃_v'₃, hnot_v'₃_v₃,
        hnot_xu₀, hnot_u₀_x, hnot_xu'₀, hnot_u'₀_x,
        hnot_yv₃, hnot_v₃_y, hnot_yv'₃, hnot_v'₃_y,
        hnot₀₃, hnot_v₃_u₀, hnot'₀₃, hnot_v'₃_u'₀, hnot_xy, hnot_yx]
  -- Injectivity of `c_fn` follows automatically because in `cycleGraph 6` no two distinct
  -- vertices have the same adjacency profile!
  have hinj : Function.Injective c_fn := by
    intro i j hij
    by_contra hne
    -- Pick a neighbor `w` of `i` in `cycleGraph 6` that is NOT adjacent to `j`!
    have hdiff : ∃ w : Fin 6, (cycleGraph 6).Adj i w ∧ ¬ (cycleGraph 6).Adj j w := by
      revert hne
      fin_cases i <;> fin_cases j <;> decide
    obtain ⟨w, hiw, hjw⟩ := hdiff
    have hGiw : G.Adj (c_fn i) (c_fn w) := (hmap_adj i w).mpr hiw
    rw [hij] at hGiw
    exact hjw ((hmap_adj j w).mp hGiw)
  exact hfree.1 ⟨⟨c_fn, hinj⟩, fun {i j} => hmap_adj i j⟩

/-- **Four-Block `C_4` Complete-Pair or High `G`-Degree Corollary for Near-Maximum Independent Sets**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, and let `A₀, A₁, A₂, A₃ ⊆ W` be disjoint
independent sets with `IsCompletePair G A₀ A₂`, `IsCompletePair G A₁ A₃`, and
`subIndepNum G W + 2 * s ≤ A₀.card + A₃.card + 1` (`1 ≤ s`).
Then **at least one** of the following holds:
1. `(A₀, A₃)` contains an `s × s` complete pair in `G`,
2. `(A₁, A₂)` contains an `s × s` complete pair in `G`,
3. There exist `u₀, u'₀ ∈ A₀` whose combined `G`-neighborhood in `A₁` satisfies
   `A₁.card < (A₁.filter (fun x => G.Adj x u₀ ∨ G.Adj x u'₀)).card + s`, **or**
4. There exist `v₃, v'₃ ∈ A₃` whose combined `G`-neighborhood in `A₂` satisfies
   `A₂.card < (A₂.filter (fun y => G.Adj y v₃ ∨ G.Adj y v'₃)).card + s`. -/
theorem fourBlock_c4_completePair_or_posEdgeDeg_of_nearMax_indepSets_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W A₀ A₁ A₂ A₃ : Finset V} {s : ℕ} (hs : 1 ≤ s)
    (hA₀W : A₀ ⊆ W) (hA₃W : A₃ ⊆ W)
    (hdisj₀₃ : Disjoint A₀ A₃) (hdisj₁₂ : Disjoint A₁ A₂)
    (hA₀_ind : G.IsIndepSet (A₀ : Set V)) (hA₃_ind : G.IsIndepSet (A₃ : Set V))
    (hcomp₀₂ : IsCompletePair G A₀ A₂) (hcomp₁₃ : IsCompletePair G A₁ A₃)
    (hsum₀₃ : subIndepNum G W + 2 * s ≤ A₀.card + A₃.card + 1) :
    (∃ A'₀ ⊆ A₀, ∃ A'₃ ⊆ A₃, s ≤ A'₀.card ∧ s ≤ A'₃.card ∧ IsCompletePair G A'₀ A'₃) ∨
    (∃ A'₁ ⊆ A₁, ∃ A'₂ ⊆ A₂, s ≤ A'₁.card ∧ s ≤ A'₂.card ∧ IsCompletePair G A'₁ A'₂) ∨
    (∃ u₀ ∈ A₀, ∃ u'₀ ∈ A₀,
      A₁.card < (A₁.filter (fun x => G.Adj x u₀ ∨ G.Adj x u'₀)).card + s) ∨
    (∃ v₃ ∈ A₃, ∃ v'₃ ∈ A₃,
      A₂.card < (A₂.filter (fun y => G.Adj y v₃ ∨ G.Adj y v'₃)).card + s) := by
  by_cases h2k2 : ∃ u₀ ∈ A₀, ∃ u'₀ ∈ A₀, ∃ v₃ ∈ A₃, ∃ v'₃ ∈ A₃,
      ¬ G.Adj u₀ v₃ ∧ ¬ G.Adj u'₀ v'₃ ∧ G.Adj u₀ v'₃ ∧ G.Adj u'₀ v₃
  · obtain ⟨u₀, hu₀, u'₀, hu'₀, v₃, hv₃, v'₃, hv'₃, hnot₀₃, hnot'₀₃, hadj₀'₃, hadj'₀₃⟩ := h2k2
    let X₁ := A₁.filter (fun x => ¬ G.Adj x u₀ ∧ ¬ G.Adj x u'₀)
    let Y₂ := A₂.filter (fun y => ¬ G.Adj y v₃ ∧ ¬ G.Adj y v'₃)
    have hcomp_XY : IsCompletePair G X₁ Y₂ :=
      fourBlock_c4_completePair_transfer_of_inducedFree_cycleGraph_six
        hfree hdisj₁₂ hA₀_ind hA₃_ind hcomp₀₂ hcomp₁₃
        hu₀ hu'₀ hv₃ hv'₃ hnot₀₃ hnot'₀₃ hadj₀'₃ hadj'₀₃
    by_cases hXY : s ≤ X₁.card ∧ s ≤ Y₂.card
    · exact Or.inr (Or.inl ⟨X₁, Finset.filter_subset _ A₁, Y₂, Finset.filter_subset _ A₂,
        hXY.1, hXY.2, hcomp_XY⟩)
    · have hpart₁ : X₁.card + (A₁.filter (fun x => G.Adj x u₀ ∨ G.Adj x u'₀)).card = A₁.card := by
        have hcomp_eq :
            A₁.filter (fun x => ¬ (¬ G.Adj x u₀ ∧ ¬ G.Adj x u'₀)) =
            A₁.filter (fun x => G.Adj x u₀ ∨ G.Adj x u'₀) := by
          congr 1; ext x; tauto
        rw [← hcomp_eq]
        exact Finset.card_filter_add_card_filter_not _
      have hpart₂ : Y₂.card + (A₂.filter (fun y => G.Adj y v₃ ∨ G.Adj y v'₃)).card = A₂.card := by
        have hcomp_eq :
            A₂.filter (fun y => ¬ (¬ G.Adj y v₃ ∧ ¬ G.Adj y v'₃)) =
            A₂.filter (fun y => G.Adj y v₃ ∨ G.Adj y v'₃) := by
          congr 1; ext y; tauto
        rw [← hcomp_eq]
        exact Finset.card_filter_add_card_filter_not _
      by_cases hX₁_lt : X₁.card < s
      · exact Or.inr (Or.inr (Or.inl ⟨u₀, hu₀, u'₀, hu'₀, by omega⟩))
      · have hY₂_lt : Y₂.card < s := by omega
        exact Or.inr (Or.inr (Or.inr ⟨v₃, hv₃, v'₃, hv'₃, by omega⟩))
  · exact Or.inl (exists_completePair_of_no_twoK2_nonedges_indepSets
      G hs hA₀W hA₃W hdisj₀₃ hA₀_ind hA₃_ind h2k2 hsum₀₃)

/-! ## Part 4: Unconditional Closure Reduction & Non-Vacuity Satisfiability Witnesses -/

/-- **Unconditional Closure of `HasErdosHajnalProperty (cycleGraph 6)` from Macroscopic Quotient
Cluster Coalescence**:
Eliminates the anchored-slice prerequisite of
`hasErdosHajnalProperty_cycleGraph_six_of_dense_rebuilt_blockGraph_closure` by combining
`greedy_halfCovering_indepDrop_or_disjoint_indepPacking` directly with
`macroscopic_completeBlockade_of_subBlock_family` and `scaleFree_rpow_of_macroscopic_completeBlockade`:
if on every active node `W` of the `(1 / K)`-pure-pair-free `P_4 ∧ 2K_2 ∧ C_4` core `H`, every
`> 1 / 2`-covering disjoint `k`-independent packing `J : Fin T → Finset (Fin m)`
(`k = ⌊ρ₁ * subIndepNum H W⌋ + 1`) admits either `(W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ)` or
`r ≥ 2` pairwise-disjoint block-index clusters `B_cl : Fin r → Finset (Fin T)` (`m_cl ≤ |B_cl s|`)
with cross-cluster complete sub-blocks `A' t ⊆ J t` (`k₀ ≤ |A' t|`) satisfying
`(W.card : ℝ) ^ c ≤ r * (m_cl * k₀) ^ c`, then **`HasErdosHajnalProperty (cycleGraph 6)` holds
unconditionally for all finite graphs**. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_macroscopic_quotient_closure
    {K M₁ : ℕ} (hK : 2 ≤ K) (hM₁ : 3 ≤ M₁)
    {c ρ₁ : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3)
    (hρ₁_pos : 0 < ρ₁) (hρ₁_lt1 : ρ₁ < 1)
    (hmacro :
      let E : ℝ := (c * Real.log 2) / (- Real.log ρ₁)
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
          (M₁ : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E < (W.card : ℝ) ^ c →
          let k := Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) + 1
          ∀ (T : ℕ) (J : Fin T → Finset (Fin m)),
            1 ≤ T →
            ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J →
            W.card < 2 * (Finset.univ.biUnion J).card →
            (∀ t : Fin T, J t ⊆ W ∧ H.IsIndepSet ((J t) : Set (Fin m)) ∧ (J t).card = k) →
            (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
            ∃ (r m_cl k₀ : ℕ) (B_cl : Fin r → Finset (Fin T)) (A' : Fin T → Finset (Fin m)),
              2 ≤ r ∧ 1 ≤ m_cl ∧ 1 ≤ k₀ ∧
              (∀ s₁ s₂ : Fin r, s₁ ≠ s₂ → Disjoint (B_cl s₁) (B_cl s₂)) ∧
              (∀ s : Fin r, m_cl ≤ (B_cl s).card) ∧
              (∀ s : Fin r, ∀ t ∈ B_cl s, A' t ⊆ J t ∧ k₀ ≤ (A' t).card) ∧
              (∀ s₁ s₂ : Fin r, s₁ ≠ s₂ →
                ∀ t₁ ∈ B_cl s₁, ∀ t₂ ∈ B_cl s₂, IsCompletePair H (A' t₁) (A' t₂)) ∧
              (W.card : ℝ) ^ c ≤ (r : ℝ) * ((m_cl * k₀ : ℕ) : ℝ) ^ c) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  let E : ℝ := (c * Real.log 2) / (- Real.log ρ₁)
  have hlogρ₁_neg : Real.log ρ₁ < 0 := Real.log_neg hρ₁_pos hρ₁_lt1
  have hE_pos : 0 < E :=
    div_pos (mul_pos hc_pos (Real.log_pos (by norm_num))) (neg_pos.mpr hlogρ₁_neg)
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
  have hpot := subCliqueNum_rpow_of_scaleFree_completeBlockade_or_indepDrop_of_activePotential
    H hM₁ hc_pos hc_le hE_pos (U₀ := (Finset.univ : Finset (Fin m)))
    (fun W _ hW_M₁ hW_α3 hact => by
      let k : ℕ := Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) + 1
      have hW_pos : 1 ≤ W.card := by omega
      have hk_pos : 1 ≤ k := by dsimp only [k]; omega
      rcases greedy_halfCovering_indepDrop_or_disjoint_indepPacking H hW_pos hk_pos with
        ⟨U'', hU''W, hW_2U'', hU''_ind⟩ |
        ⟨T, J, hT_pos, hdisj_J, hW_lt_2J, hJ_props⟩
      · right; right
        have hU''_ne : U''.Nonempty := Finset.card_pos.mp (by omega)
        have hα_pos_r : (0 : ℝ) < (subIndepNum H W : ℝ) := by
          exact_mod_cast (by omega : 0 < subIndepNum H W)
        have hU''_drop_r : (subIndepNum H U'' : ℝ) ≤ ρ₁ * (subIndepNum H W : ℝ) := by
          have hk1 : k - 1 = Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) := by dsimp only [k]; omega
          rw [hk1] at hU''_ind
          have h1 : (subIndepNum H U'' : ℝ) ≤
              ((Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) : ℕ) : ℝ) := by
            exact_mod_cast hU''_ind
          exact h1.trans (Nat.floor_le (by positivity))
        have hU''_lt_W : U''.card < W.card := by
          have hstrict_α : (subIndepNum H U'' : ℝ) < (subIndepNum H W : ℝ) :=
            lt_of_le_of_lt hU''_drop_r (mul_lt_of_lt_one_left hα_pos_r hρ₁_lt1)
          have hne_UW : U'' ≠ W := fun h_eq => by rw [h_eq] at hstrict_α; exact lt_irrefl _ hstrict_α
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hU''W, hne_UW⟩)
        exact ⟨U'', hU''W, hU''_ne, hU''_lt_W,
          scaleFree_potential_step_of_halfCovering_mulIndepDrop H hc_pos hρ₁_pos hρ₁_lt1
            hW_2U'' hU''_drop_r⟩
      · rcases hmacro m hm_ge1 H hfreeH hindH hnopureH hp4H h2k2H hc4H W hW_M₁ hW_α3 hact
            T J hT_pos hdisj_J hW_lt_2J hJ_props with
          hcl | ⟨r, m_cl, k₀, B_cl, A', hr2, hm_cl, hk₀, hdisj_B, hcard_B, hA'_sub, hcomp_cr, hsc⟩
        · exact Or.inl hcl
        · right; left
          obtain ⟨hD'_props, hD'_comp⟩ :=
            macroscopic_completeBlockade_of_subBlock_family H hm_cl hk₀ J
              (fun t => (hJ_props t).1) hdisj_J B_cl hdisj_B hcard_B A' hA'_sub hcomp_cr
          obtain ⟨_, hD'_sub, _, hD'_sum⟩ :=
            scaleFree_rpow_of_macroscopic_completeBlockade H hr2 hc_pos
              (fun s => (B_cl s).biUnion A') hD'_props hD'_comp hsc
          exact ⟨r, fun s => (B_cl s).biUnion A', hr2, hD'_sub, hD'_comp, hD'_sum⟩)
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

private def c4WitnessNonedge (a b : ℕ) : Prop :=
  (a = 0 ∧ b = 12) ∨ (a = 1 ∧ b = 13) ∨
  (a ≤ 1 ∧ (b = 6 ∨ b = 7)) ∨
  ((a = 10 ∨ a = 11) ∧ (b = 12 ∨ b = 13)) ∨
  (a = 4 ∧ b = 8) ∨ (a = 5 ∧ b = 9)

private def c4WitnessAdj (u v : Fin 16) : Prop :=
  u.1 / 4 ≠ v.1 / 4 ∧ ¬ c4WitnessNonedge u.1 v.1 ∧ ¬ c4WitnessNonedge v.1 u.1

private def c4WitnessGraph : SimpleGraph (Fin 16) where
  Adj := c4WitnessAdj
  symm := ⟨by intro u v h; unfold c4WitnessAdj at h ⊢; exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

private theorem c4Witness_tri_same_half (x y z : Fin 16)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnxy : ¬ c4WitnessAdj x y) (hnxz : ¬ c4WitnessAdj x z) (hnyz : ¬ c4WitnessAdj y z) :
    (x.1 < 8 ∧ y.1 < 8 ∧ z.1 < 8) ∨ (8 ≤ x.1 ∧ 8 ≤ y.1 ∧ 8 ≤ z.1) := by
  have hxy_v : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
  have hxz_v : x.1 ≠ z.1 := fun h => hxz (Fin.ext h)
  have hyz_v : y.1 ≠ z.1 := fun h => hyz (Fin.ext h)
  unfold c4WitnessAdj c4WitnessNonedge at hnxy hnxz hnyz
  omega

private theorem c4Witness_tri_lt8_avoid (x y z : Fin 16)
    (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1)
    (hx8 : x.1 < 8) (hy8 : y.1 < 8) (hz8 : z.1 < 8)
    (hnxy : ¬ c4WitnessAdj x y) (hnxz : ¬ c4WitnessAdj x z) (hnyz : ¬ c4WitnessAdj y z) :
    ¬ ((x.1 ≤ 1 ∨ x.1 = 4 ∨ x.1 = 5) ∧
       (y.1 ≤ 1 ∨ y.1 = 4 ∨ y.1 = 5) ∧
       (z.1 ≤ 1 ∨ z.1 = 4 ∨ z.1 = 5)) := by
  unfold c4WitnessAdj c4WitnessNonedge at hnxy hnxz hnyz
  omega

private theorem c4Witness_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) c4WitnessGraph := by
  have hcross_supp : ∀ (u v : Fin 16), ¬ c4WitnessAdj u v →
      (u.1 < 8 → 8 ≤ v.1 → (u.1 ≤ 1 ∨ u.1 = 4 ∨ u.1 = 5)) ∧
      (8 ≤ u.1 → v.1 < 8 → (v.1 ≤ 1 ∨ v.1 = 4 ∨ v.1 = 5)) := by
    intro u v hnuv; unfold c4WitnessAdj c4WitnessNonedge at hnuv; omega
  have halt_lt8 : ∀ (u v : Fin 16), u.1 < 8 → v.1 < 8 → c4WitnessAdj u v →
      (u.1 < 4 ↔ 4 ≤ v.1) := by
    intro u v _ _ h; have := h.1; omega
  have halt_ge8 : ∀ (u v : Fin 16), 8 ≤ u.1 → 8 ≤ v.1 → c4WitnessAdj u v →
      (u.1 < 12 ↔ 12 ≤ v.1) := by
    intro u v _ _ h; have := h.1; omega
  have hnon_lt8 : ∀ (u v : Fin 16), u.1 < 4 → 4 ≤ v.1 → v.1 < 8 → ¬ c4WitnessAdj u v →
      u.1 ≤ 1 ∧ 6 ≤ v.1 := by
    intro u v _ _ _ hnuv; unfold c4WitnessAdj c4WitnessNonedge at hnuv; omega
  have hnon_ge8 : ∀ (u v : Fin 16), 8 ≤ u.1 → u.1 < 12 → 12 ≤ v.1 → ¬ c4WitnessAdj u v →
      10 ≤ u.1 ∧ v.1 ≤ 13 := by
    intro u v _ _ _ hnuv; unfold c4WitnessAdj c4WitnessNonedge at hnuv; omega
  refine ⟨fun emb => ?_⟩
  have hne : ∀ (i j : Fin 6), i ≠ j → (emb i).1 ≠ (emb j).1 :=
    fun i j h heq => h (emb.injective (Fin.ext heq))
  have hnadj : ∀ (i j : Fin 6), ¬ (cycleGraph 6).Adj i j → ¬ c4WitnessAdj (emb i) (emb j) :=
    fun i j h hG => h (emb.map_adj_iff.mp hG)
  have hnadj_symm : ∀ {u v : Fin 16}, ¬ c4WitnessAdj u v → ¬ c4WitnessAdj v u :=
    fun h hvu => h ⟨hvu.1.symm, hvu.2.2, hvu.2.1⟩
  have hadj_c : ∀ (i j : Fin 6), (cycleGraph 6).Adj i j → c4WitnessAdj (emb i) (emb j) :=
    fun i j h => emb.map_adj_iff.mpr h
  have hn02 := hnadj 0 2 (by simp [cycleGraph])
  have hn04 := hnadj 0 4 (by simp [cycleGraph])
  have hn24 := hnadj 2 4 (by simp [cycleGraph])
  have hn13 := hnadj 1 3 (by simp [cycleGraph])
  have hn15 := hnadj 1 5 (by simp [cycleGraph])
  have hn35 := hnadj 3 5 (by simp [cycleGraph])
  have hn03 := hnadj 0 3 (by simp [cycleGraph])
  have hn14 := hnadj 1 4 (by simp [cycleGraph])
  have hn25 := hnadj 2 5 (by simp [cycleGraph])
  have hT1 := c4Witness_tri_same_half (emb 0) (emb 2) (emb 4)
    (fun h => hne 0 2 (by decide) (congrArg Fin.val h))
    (fun h => hne 0 4 (by decide) (congrArg Fin.val h))
    (fun h => hne 2 4 (by decide) (congrArg Fin.val h)) hn02 hn04 hn24
  have hT2 := c4Witness_tri_same_half (emb 1) (emb 3) (emb 5)
    (fun h => hne 1 3 (by decide) (congrArg Fin.val h))
    (fun h => hne 1 5 (by decide) (congrArg Fin.val h))
    (fun h => hne 3 5 (by decide) (congrArg Fin.val h)) hn13 hn15 hn35
  rcases hT1 with ⟨h0_8, h2_8, h4_8⟩ | ⟨h0_8, h2_8, h4_8⟩ <;>
    rcases hT2 with ⟨h1_8, h3_8, h5_8⟩ | ⟨h1_8, h3_8, h5_8⟩
  · have ha01 := halt_lt8 (emb 0) (emb 1) h0_8 h1_8 (hadj_c 0 1 (by simp [cycleGraph]))
    have ha12 := halt_lt8 (emb 1) (emb 2) h1_8 h2_8 (hadj_c 1 2 (by simp [cycleGraph]))
    have ha23 := halt_lt8 (emb 2) (emb 3) h2_8 h3_8 (hadj_c 2 3 (by simp [cycleGraph]))
    have ha34 := halt_lt8 (emb 3) (emb 4) h3_8 h4_8 (hadj_c 3 4 (by simp [cycleGraph]))
    have ha45 := halt_lt8 (emb 4) (emb 5) h4_8 h5_8 (hadj_c 4 5 (by simp [cycleGraph]))
    have h02 := hne 0 2 (by decide); have h04 := hne 0 4 (by decide); have h24 := hne 2 4 (by decide)
    have h13 := hne 1 3 (by decide); have h15 := hne 1 5 (by decide); have h35 := hne 3 5 (by decide)
    by_cases h0_4 : (emb 0).1 < 4
    · have := hnon_lt8 (emb 0) (emb 3) h0_4 (by omega) h3_8 hn03
      have := hnon_lt8 (emb 2) (emb 5) (by omega) (by omega) h5_8 hn25
      have := hnon_lt8 (emb 4) (emb 1) (by omega) (by omega) h1_8 (hnadj_symm hn14)
      omega
    · have := hnon_lt8 (emb 3) (emb 0) (by omega) (by omega) h0_8 (hnadj_symm hn03)
      have := hnon_lt8 (emb 1) (emb 4) (by omega) (by omega) h4_8 hn14
      have := hnon_lt8 (emb 5) (emb 2) (by omega) (by omega) h2_8 (hnadj_symm hn25)
      omega
  · exact c4Witness_tri_lt8_avoid (emb 0) (emb 2) (emb 4)
      (hne 0 2 (by decide)) (hne 0 4 (by decide)) (hne 2 4 (by decide))
      h0_8 h2_8 h4_8 hn02 hn04 hn24
      ⟨(hcross_supp (emb 0) (emb 3) hn03).1 h0_8 h3_8,
       (hcross_supp (emb 2) (emb 5) hn25).1 h2_8 h5_8,
       (hcross_supp (emb 1) (emb 4) hn14).2 h1_8 h4_8⟩
  · exact c4Witness_tri_lt8_avoid (emb 1) (emb 3) (emb 5)
      (hne 1 3 (by decide)) (hne 1 5 (by decide)) (hne 3 5 (by decide))
      h1_8 h3_8 h5_8 hn13 hn15 hn35
      ⟨(hcross_supp (emb 1) (emb 4) hn14).1 h1_8 h4_8,
       (hcross_supp (emb 0) (emb 3) hn03).2 h0_8 h3_8,
       (hcross_supp (emb 2) (emb 5) hn25).2 h2_8 h5_8⟩
  · have ha01 := halt_ge8 (emb 0) (emb 1) h0_8 h1_8 (hadj_c 0 1 (by simp [cycleGraph]))
    have ha12 := halt_ge8 (emb 1) (emb 2) h1_8 h2_8 (hadj_c 1 2 (by simp [cycleGraph]))
    have ha23 := halt_ge8 (emb 2) (emb 3) h2_8 h3_8 (hadj_c 2 3 (by simp [cycleGraph]))
    have ha34 := halt_ge8 (emb 3) (emb 4) h3_8 h4_8 (hadj_c 3 4 (by simp [cycleGraph]))
    have ha45 := halt_ge8 (emb 4) (emb 5) h4_8 h5_8 (hadj_c 4 5 (by simp [cycleGraph]))
    have h02 := hne 0 2 (by decide); have h04 := hne 0 4 (by decide); have h24 := hne 2 4 (by decide)
    have h13 := hne 1 3 (by decide); have h15 := hne 1 5 (by decide); have h35 := hne 3 5 (by decide)
    by_cases h0_12 : (emb 0).1 < 12
    · have := hnon_ge8 (emb 0) (emb 3) h0_8 h0_12 (by omega) hn03
      have := hnon_ge8 (emb 2) (emb 5) h2_8 (by omega) (by omega) hn25
      have := hnon_ge8 (emb 4) (emb 1) h4_8 (by omega) (by omega) (hnadj_symm hn14)
      omega
    · have := hnon_ge8 (emb 3) (emb 0) h3_8 (by omega) (by omega) (hnadj_symm hn03)
      have := hnon_ge8 (emb 1) (emb 4) h1_8 (by omega) (by omega) hn14
      have := hnon_ge8 (emb 5) (emb 2) h5_8 (by omega) (by omega) (hnadj_symm hn25)
      omega

/-- **Non-Vacuity Satisfiability Witness for `fourBlock_c4_completePair_transfer` on `Fin 16`**:
Constructs an explicit 16-vertex graph `G` satisfying `InducedFree (cycleGraph 6) G` partitioned
into four pairwise-disjoint 4-independent sets `A₀, A₁, A₂, A₃` (`[0,4), [4,8), [8,12), [12,16)`),
with diagonal complete pairs `IsCompletePair G A₀ A₂` and `IsCompletePair G A₁ A₃`, cross-non-edges
on all four cycle pairs including an induced `2K_2` of non-edges `(0, 12), (1, 13)` on `A₀ × A₃`,
and non-vacuously transfers them to a `2 × 2` complete pair `X₁ × Y₂` (`{6, 7} × {10, 11}`)
between `A₁` and `A₂`. -/
theorem fourBlock_c4_transfer_satisfiability_witness :
    ∃ (G : SimpleGraph (Fin 16)) (_ : DecidableRel G.Adj)
      (A₀ A₁ A₂ A₃ : Finset (Fin 16)),
      InducedFree (cycleGraph 6) G ∧
      Disjoint A₁ A₂ ∧
      G.IsIndepSet (A₀ : Set (Fin 16)) ∧ G.IsIndepSet (A₁ : Set (Fin 16)) ∧
      G.IsIndepSet (A₂ : Set (Fin 16)) ∧ G.IsIndepSet (A₃ : Set (Fin 16)) ∧
      A₀.card = 4 ∧ A₁.card = 4 ∧ A₂.card = 4 ∧ A₃.card = 4 ∧
      IsCompletePair G A₀ A₂ ∧ IsCompletePair G A₁ A₃ ∧
      (∃ u₁ ∈ A₁, ∃ y₂ ∈ A₂, ¬ G.Adj u₁ y₂) ∧
      ∃ u₀ ∈ A₀, ∃ u'₀ ∈ A₀, ∃ v₃ ∈ A₃, ∃ v'₃ ∈ A₃,
        ¬ G.Adj u₀ v₃ ∧ ¬ G.Adj u'₀ v'₃ ∧ G.Adj u₀ v'₃ ∧ G.Adj u'₀ v₃ ∧
        2 ≤ (A₁.filter (fun x => ¬ G.Adj x u₀ ∧ ¬ G.Adj x u'₀)).card ∧
        2 ≤ (A₂.filter (fun y => ¬ G.Adj y v₃ ∧ ¬ G.Adj y v'₃)).card ∧
        IsCompletePair G
          (A₁.filter (fun x => ¬ G.Adj x u₀ ∧ ¬ G.Adj x u'₀))
          (A₂.filter (fun y => ¬ G.Adj y v₃ ∧ ¬ G.Adj y v'₃)) := by
  let G := c4WitnessGraph
  let instDec : DecidableRel G.Adj := fun u v => by
    change Decidable (c4WitnessAdj u v); unfold c4WitnessAdj c4WitnessNonedge; infer_instance
  have hfree : InducedFree (cycleGraph 6) G := c4Witness_inducedFree_cycleGraph_six
  let A₀ : Finset (Fin 16) := Finset.univ.filter (fun u : Fin 16 => u.1 / 4 = 0)
  let A₁ : Finset (Fin 16) := Finset.univ.filter (fun u : Fin 16 => u.1 / 4 = 1)
  let A₂ : Finset (Fin 16) := Finset.univ.filter (fun u : Fin 16 => u.1 / 4 = 2)
  let A₃ : Finset (Fin 16) := Finset.univ.filter (fun u : Fin 16 => u.1 / 4 = 3)
  have hdisj₁₂ : Disjoint A₁ A₂ := by decide
  have hA₀_ind : G.IsIndepSet (A₀ : Set (Fin 16)) := by
    intro u hu v hv _ hG
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    exact hG.1 (hu'.trans hv'.symm)
  have hA₁_ind : G.IsIndepSet (A₁ : Set (Fin 16)) := by
    intro u hu v hv _ hG
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    exact hG.1 (hu'.trans hv'.symm)
  have hA₂_ind : G.IsIndepSet (A₂ : Set (Fin 16)) := by
    intro u hu v hv _ hG
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    exact hG.1 (hu'.trans hv'.symm)
  have hA₃_ind : G.IsIndepSet (A₃ : Set (Fin 16)) := by
    intro u hu v hv _ hG
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    exact hG.1 (hu'.trans hv'.symm)
  have hcomp₀₂ : IsCompletePair G A₀ A₂ := by
    refine ⟨by decide, fun x hx y hy => ?_⟩
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    dsimp only [G, c4WitnessGraph]; unfold c4WitnessAdj c4WitnessNonedge; omega
  have hcomp₁₃ : IsCompletePair G A₁ A₃ := by
    refine ⟨by decide, fun x hx y hy => ?_⟩
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    dsimp only [G, c4WitnessGraph]; unfold c4WitnessAdj c4WitnessNonedge; omega
  have hnot_0_12 : ¬ G.Adj 0 12 := by
    dsimp only [G, c4WitnessGraph]; unfold c4WitnessAdj c4WitnessNonedge; omega
  have hnot_1_13 : ¬ G.Adj 1 13 := by
    dsimp only [G, c4WitnessGraph]; unfold c4WitnessAdj c4WitnessNonedge; omega
  have hadj_0_13 : G.Adj 0 13 := by
    dsimp only [G, c4WitnessGraph]; unfold c4WitnessAdj c4WitnessNonedge; omega
  have hadj_1_12 : G.Adj 1 12 := by
    dsimp only [G, c4WitnessGraph]; unfold c4WitnessAdj c4WitnessNonedge; omega
  have hcomp_XY := @fourBlock_c4_completePair_transfer_of_inducedFree_cycleGraph_six
    (Fin 16) _ G instDec hfree A₀ A₁ A₂ A₃ hdisj₁₂ hA₀_ind hA₃_ind hcomp₀₂ hcomp₁₃
    0 1 12 13 (by decide) (by decide) (by decide) (by decide)
    hnot_0_12 hnot_1_13 hadj_0_13 hadj_1_12
  have hX₁_card :
      2 ≤ (A₁.filter (fun x => ¬ @SimpleGraph.Adj _ G x 0 ∧ ¬ @SimpleGraph.Adj _ G x 1)).card := by
    decide
  have hY₂_card :
      2 ≤ (A₂.filter (fun y => ¬ @SimpleGraph.Adj _ G y 12 ∧ ¬ @SimpleGraph.Adj _ G y 13)).card := by
    decide
  refine ⟨G, instDec, A₀, A₁, A₂, A₃, hfree, hdisj₁₂, hA₀_ind, hA₁_ind, hA₂_ind, hA₃_ind,
    by decide, by decide, by decide, by decide, hcomp₀₂, hcomp₁₃,
    ⟨4, by decide, 8, by decide, by
      dsimp only [G, c4WitnessGraph]; unfold c4WitnessAdj c4WitnessNonedge; omega⟩,
    0, by decide, 1, by decide, 12, by decide, 13, by decide,
    hnot_0_12, hnot_1_13, hadj_0_13, hadj_1_12, hX₁_card, hY₂_card, hcomp_XY⟩

/-- **Non-Vacuity Satisfiability Witness for Shift-Graph Transversal Clique & Macroscopic Cluster
Coalescence on `Fin 12`**:
Constructs the 12-vertex shift graph `G` (`T = 4` pairwise-disjoint 3-independent blocks `J₀, J₁, J₂, J₃`
where *every* block pair `(J_{t₁}, J_{t₂})` with `t₁ < t₂` has the cross-non-edge
`(3 * t₁ + 0, 3 * t₂ + 1)`, so naive zero-non-edge block pairs do not exist), proves
`InducedFree (cycleGraph 6) G`, extracts an exact 4-clique via
`subCliqueNum_ge_of_sparse_transversalQuotient` (`E_cross = 12`, and sub-block coalescence across
`B_cl 0 = {0, 1}`, `B_cl 1 = {2, 3}` with `A' t = {3 * t + 1, 3 * t + 2}` for `t ∈ B_cl 0` and
`A' t = {3 * t + 0, 3 * t + 2}` for `t ∈ B_cl 1` yields a `4 × 4` macroscopic complete blockade). -/
theorem shiftGraph_macroscopic_coalescence_satisfiability_witness :
    ∃ (G : SimpleGraph (Fin 12)) (_ : DecidableRel G.Adj)
      (J : Fin 4 → Finset (Fin 12)),
      InducedFree (cycleGraph 6) G ∧
      ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint J ∧
      (∀ t : Fin 4, G.IsIndepSet ((J t) : Set (Fin 12)) ∧ (J t).card = 3) ∧
      (∀ t₁ t₂ : Fin 4, t₁ ≠ t₂ → 1 ≤ @bipNonedges (Fin 12) G _ (J t₁) (J t₂)) ∧
      4 ≤ subCliqueNum G Finset.univ ∧
      ∃ D' : Fin 2 → Finset (Fin 12),
        (∀ s : Fin 2, 4 ≤ (D' s).card) ∧ IsCompleteBlockade G D' := by
  let shiftNonedge : ℕ → ℕ → Prop := fun a b =>
    a / 3 < b / 3 ∧ a % 3 = 0 ∧ b % 3 = 1
  let adj : Fin 12 → Fin 12 → Prop := fun u v =>
    u.1 / 3 ≠ v.1 / 3 ∧ ¬ shiftNonedge u.1 v.1 ∧ ¬ shiftNonedge v.1 u.1
  let G : SimpleGraph (Fin 12) :=
    { Adj := adj
      symm := ⟨by intro u v h; dsimp only [adj] at h ⊢; exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨by intro u h; exact h.1 rfl⟩ }
  let instDec : DecidableRel G.Adj := fun u v => by
    change Decidable (adj u v); dsimp only [adj, shiftNonedge]; infer_instance
  let J : Fin 4 → Finset (Fin 12) := fun t =>
    Finset.univ.filter (fun u : Fin 12 => u.1 / 3 = t.1)
  -- Every non-edge triangle `{x, y, z}` in `G` must lie inside a single block `x / 3 = y / 3 = z / 3`!
  have htri_block : ∀ (x y z : Fin 12),
      x ≠ y → x ≠ z → y ≠ z → ¬ adj x y → ¬ adj x z → ¬ adj y z →
      x.1 / 3 = y.1 / 3 ∧ y.1 / 3 = z.1 / 3 := by
    intro x y z hxy hxz hyz hnxy hnxz hnyz
    have hxy_v : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
    have hxz_v : x.1 ≠ z.1 := fun h => hxz (Fin.ext h)
    have hyz_v : y.1 ≠ z.1 := fun h => hyz (Fin.ext h)
    dsimp only [adj, shiftNonedge] at hnxy hnxz hnyz
    omega
  have hfree : InducedFree (cycleGraph 6) G := by
    refine ⟨fun emb => ?_⟩
    have hne : ∀ (i j : Fin 6), i ≠ j → emb i ≠ emb j :=
      fun i j h => fun heq => h (emb.injective heq)
    have hnadj : ∀ (i j : Fin 6), ¬ (cycleGraph 6).Adj i j → ¬ adj (emb i) (emb j) :=
      fun i j h hG => h (emb.map_adj_iff.mp hG)
    have ha01 : adj (emb 0) (emb 1) := emb.map_adj_iff.mpr (by simp [cycleGraph])
    have hT1 := htri_block (emb 0) (emb 2) (emb 4)
      (hne 0 2 (by decide)) (hne 0 4 (by decide)) (hne 2 4 (by decide))
      (hnadj 0 2 (by simp [cycleGraph]))
      (hnadj 0 4 (by simp [cycleGraph]))
      (hnadj 2 4 (by simp [cycleGraph]))
    have hT2 := htri_block (emb 1) (emb 3) (emb 5)
      (hne 1 3 (by decide)) (hne 1 5 (by decide)) (hne 3 5 (by decide))
      (hnadj 1 3 (by simp [cycleGraph]))
      (hnadj 1 5 (by simp [cycleGraph]))
      (hnadj 3 5 (by simp [cycleGraph]))
    have hn03 := hnadj 0 3 (by simp [cycleGraph])
    have hn14 := hnadj 1 4 (by simp [cycleGraph])
    have hn25 := hnadj 2 5 (by simp [cycleGraph])
    have h02 : (emb 0).1 ≠ (emb 2).1 := fun h => hne 0 2 (by decide) (Fin.ext h)
    have h04 : (emb 0).1 ≠ (emb 4).1 := fun h => hne 0 4 (by decide) (Fin.ext h)
    have h24 : (emb 2).1 ≠ (emb 4).1 := fun h => hne 2 4 (by decide) (Fin.ext h)
    have h13 : (emb 1).1 ≠ (emb 3).1 := fun h => hne 1 3 (by decide) (Fin.ext h)
    have h15 : (emb 1).1 ≠ (emb 5).1 := fun h => hne 1 5 (by decide) (Fin.ext h)
    have h35 : (emb 3).1 ≠ (emb 5).1 := fun h => hne 3 5 (by decide) (Fin.ext h)
    dsimp only [adj, shiftNonedge] at ha01 hn03 hn14 hn25
    omega
  have hdisj_J : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint J := by
    intro t₁ _ t₂ _ hne
    change Disjoint (J t₁) (J t₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have h1 := (Finset.mem_filter.mp hu₁).2
    have h2 := (Finset.mem_filter.mp hu₂).2
    exact hne (Fin.ext (h1.symm.trans h2))
  have hJ_props : ∀ t : Fin 4, G.IsIndepSet ((J t) : Set (Fin 12)) ∧ (J t).card = 3 := by
    intro t
    refine ⟨?_, ?_⟩
    · intro u hu v hv _ hG
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      exact hG.1 (hu'.trans hv'.symm)
    · fin_cases t <;> decide
  have hall_nonedge : ∀ t₁ t₂ : Fin 4, t₁ ≠ t₂ →
      1 ≤ @bipNonedges (Fin 12) G instDec (J t₁) (J t₂) := by
    intro t₁ t₂ hne
    revert hne
    fin_cases t₁ <;> fin_cases t₂ <;> decide
  -- Coordinate `rem = 2` (`{2, 5, 8, 11}`) is a 4-clique in `G`!
  let C₄ : Finset (Fin 12) := Finset.univ.filter (fun u : Fin 12 => u.1 % 3 = 2)
  have hC₄_cl : G.IsClique (C₄ : Set (Fin 12)) := by
    intro u hu v hv huv
    have hu' : u.1 % 3 = 2 := (Finset.mem_filter.mp hu).2
    have hv' : v.1 % 3 = 2 := (Finset.mem_filter.mp hv).2
    have huv_v : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    dsimp only [G, adj, shiftNonedge]
    omega
  have h4_le_cl : 4 ≤ subCliqueNum G Finset.univ := by
    have hc : C₄.card = 4 := by decide
    rw [← hc]
    exact card_le_subCliqueNum_of_subset (Finset.subset_univ C₄) hC₄_cl
  -- Coalesce macroscopic clusters `B_cl 0 = {0, 1}` and `B_cl 1 = {2, 3}` via
  -- `macroscopic_completeBlockade_of_subBlock_family`!
  let B_cl : Fin 2 → Finset (Fin 4) := fun s =>
    Finset.univ.filter (fun t : Fin 4 => t.1 / 2 = s.1)
  let A' : Fin 4 → Finset (Fin 12) := fun t =>
    if t.1 < 2 then
      (J t).filter (fun u => u.1 % 3 ≠ 0)
    else
      (J t).filter (fun u => u.1 % 3 ≠ 1)
  have hdisj_B : ∀ s₁ s₂ : Fin 2, s₁ ≠ s₂ → Disjoint (B_cl s₁) (B_cl s₂) := by
    intro s₁ s₂ hs
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have h1 := (Finset.mem_filter.mp ht₁).2
    have h2 := (Finset.mem_filter.mp ht₂).2
    exact hs (Fin.ext (h1.symm.trans h2))
  have hcard_B : ∀ s : Fin 2, 2 ≤ (B_cl s).card := by
    intro s; fin_cases s <;> decide
  have hA'_sub : ∀ (s : Fin 2), ∀ t ∈ B_cl s, A' t ⊆ J t ∧ 2 ≤ (A' t).card := by
    intro s t _
    constructor
    · dsimp only [A']; split_ifs <;> exact Finset.filter_subset _ (J t)
    · fin_cases t <;> decide
  have hcomp_cross : ∀ (s₁ s₂ : Fin 2), s₁ ≠ s₂ →
      ∀ t₁ ∈ B_cl s₁, ∀ t₂ ∈ B_cl s₂, IsCompletePair G (A' t₁) (A' t₂) := by
    intro s₁ s₂ hs t₁ ht₁ t₂ ht₂
    have ht_ne : t₁ ≠ t₂ := fun h =>
      Finset.disjoint_left.mp (hdisj_B s₁ s₂ hs) ht₁ (h ▸ ht₂)
    refine ⟨(hdisj_J (Finset.mem_univ t₁) (Finset.mem_univ t₂) ht_ne).mono
      (hA'_sub s₁ t₁ ht₁).1 (hA'_sub s₂ t₂ ht₂).1, ?_⟩
    intro x hx y hy
    have hs_v : s₁.1 ≠ s₂.1 := fun h => hs (Fin.ext h)
    have ht₁_s : t₁.1 / 2 = s₁.1 := (Finset.mem_filter.mp ht₁).2
    have ht₂_s : t₂.1 / 2 = s₂.1 := (Finset.mem_filter.mp ht₂).2
    dsimp only [A', J] at hx hy
    by_cases hlt₁ : t₁.1 < 2 <;> by_cases hlt₂ : t₂.1 < 2
    · omega
    · simp only [hlt₁, hlt₂, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      dsimp only [G, adj, shiftNonedge]; omega
    · simp only [hlt₁, hlt₂, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      dsimp only [G, adj, shiftNonedge]; omega
    · omega
  obtain ⟨hD'_props, hD'_comp⟩ :=
    macroscopic_completeBlockade_of_subBlock_family G (W := Finset.univ)
      (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) J (fun t => Finset.subset_univ _) hdisj_J
      B_cl hdisj_B hcard_B A' hA'_sub hcomp_cross
  exact ⟨G, instDec, J, hfree, hdisj_J, hJ_props, hall_nonedge, h4_le_cl,
    fun s => (B_cl s).biUnion A', fun s => (hD'_props s).2.2, hD'_comp⟩

end TruthMines.ErdosHajnal

