/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6MacroscopicQuotient

/-!
# Positive-Density Bipartite VC Complete-Pair Extraction, Iterated Cross-`C_4` Forcing, and Twisted Matching-Complement Quotient-Drop Closure for Single-Forbidden `C_6`

This module attacks the quotient-drop branch of the dense transversal quotient `Q_dn` isolated in
`C6MacroscopicQuotient.lean` (`α(Q_dn[Z_Q])` drops on `Z_Q ⊆ Fin T` while cross-block holonomy
twisting tries to obstruct full-block independence drop and transversal cliques):

1. **Positive-`G`-Density Linear Complete-Pair Extraction &Arbitrary-Fraction Sparse-Non-Edge
   Complete Pairs** (`bipEdges`, `bipEdges_comm`, `bipEdges_add_bipNonedges`,
   `exists_highFraction_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six`,
   `exists_linear_completePair_of_posEdgeDensity_indepSets_of_inducedFree_cycleGraph_six`):
   * Generalizes `exists_quarter_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six`
     to arbitrary non-edge sparsity `m ^ 2 * bipNonedges G J₁ J₂ ≤ J₁.card * J₂.card` (`4 ≤ m`),
     extracting `((m - 3) / m) × ((m - 3) / m)` linear complete pairs (yielding `> 5 / 8 × 5 / 8`
     at `m = 8`).
   * Combines Sauer–Shelah–Haussler VC-dimension `≤ 2` net packing (`BipartitePurePairs.lean`) with
     positive-degree center neighborhood selection (`B₁ = B ∩ N_G(p)`) and crown-residual pruning
     to prove that **every** pair of disjoint nonempty independent sets `(A, B)` in an
     `InducedFree (cycleGraph 6)` graph `G` with `ε * |A| * |B| ≤ bipEdges G A B` (`0 < ε ≤ 1`)
     contains an **exact linear complete pair** `IsCompletePair G A' B'` of size
     `≥ (ε ^ 5 / 44000000000) * |A|` by `≥ (ε / 8) * |B|` (with zero global `α(G)` hypothesis).
2. **Iterated Disjoint-`2K_2` Cross-`C_4` Positive-Density & Linear Complete-Pair Forcing**
   (`fourBlock_c4_completePair_or_bipEdges_ge_of_inducedFree_cycleGraph_six`,
   `fourBlock_sparseDiag_cycle_linear_completePair_of_inducedFree_cycleGraph_six`):
   * Eliminates the single-star loophole of `fourBlock_c4_completePair_or_posEdgeDeg` by peeling
     `t` vertex-disjoint induced `2K_2`'s of non-edges across near-maximum diagonal complete pairs,
     accumulating `t * d` `G`-edges into `(A₀, A₁)` or `(A₃, A₂)`.
   * Proves that across *any* four pairwise-disjoint `k`-independent sets `J₀, J₁, J₂, J₃ ⊆ W`
     (`15 * subIndepNum G W < 16 * k`) whose two diagonals satisfy `64 * bipNonedges ≤ k ^ 2`,
     **at least one** of the four cycle pairs contains an exact `(c_c4 * k) × (c_c4 * k)` linear
     complete pair in `G` (`c_c4 = 1 / (2 * 10 ^ 24)`).
3. **Private `G`-Neighborhood Clique-Untwisting & Complete Resolution of Twisted Matching-Complement
   Block Systems** (`privateBlockNeighbors`, `subIndepNum_privateBlockNeighbors_add_card_le`,
   `isClique_insert_privateBlockNeighbors_of_card_eq_subIndepNum`,
   `untwisting_indepDrop_and_cliqueBound_of_degreeOne_zone`,
   `inducedFree_cycleGraph_four_of_matchingComplement_of_inducedFree_cycleGraph_six`,
   `clique_or_indepDrop_of_matchingComplement_blockSystem_of_inducedFree_cycleGraph_six`,
   `inducedFree_cycleGraph_six_of_triangleFree_c4Free_matchingComplement`):
   * Proves that private `G`-neighbors `P_W(J₀, v₀)` of any vertex `v₀ ∈ J₀` satisfy
     `subIndepNum G (P_W(J₀, v₀)) + |J₀| ≤ subIndepNum G W + 1` (forming an exact clique when
     `|J₀| = subIndepNum G W`).
   * Proves an exact structural characterization of twisted partial-matching-complement systems
     `\overline{F₀ \circledast_π K_k}` (`4 ≤ k`, `subIndepNum G W + 2 ≤ 2 * k`): `F₀` is necessarily
     `InducedFree (cycleGraph 4)` (conversely, *every* triangle-free `C_4`-free `F₀` yields an
     `InducedFree (cycleGraph 6)` graph `G` under arbitrary holonomy `π`!), and Wagon's `C_4`-free
     theorem combined with private-neighborhood untwisting forces `2 * T ≤ 4 * subCliqueNum G W ^ 3`
     at `k = subIndepNum G W`.
4. **Two-Level Conflict System (`H_hard ⊆ H_mod`), Active-Node Pure-Pair Potential Closure, &
   Non-Vacuity Satisfiability Witness** (`modConflictGraph`, `hardConflictGraph`,
   `no_hardCycle_modNonDiag_of_inducedFree_cycleGraph_six`,
   `activeNode_purePair_closes_scaleFree_potential`,
   `hasErdosHajnalProperty_cycleGraph_six_of_twoLevel_conflict_closure`,
   `twistedMatching_c5_satisfiability_witness`).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Positive-`G`-Density Linear Complete-Pair Extraction Between Independent Sets -/

/-- Number of ordered `G`-edges from `A` to `B`. -/
def bipEdges {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (B.filter (fun y => G.Adj x y)).card

/-- Symmetry of `bipEdges G A B = bipEdges G B A`. -/
theorem bipEdges_comm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    bipEdges G A B = bipEdges G B A := by
  dsimp only [bipEdges]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
  simp [G.adj_comm]

/-- Exact edge/non-edge partition `bipEdges G A B + bipNonedges G A B = A.card * B.card`. -/
theorem bipEdges_add_bipNonedges {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    bipEdges G A B + bipNonedges G A B = A.card * B.card := by
  dsimp only [bipEdges, bipNonedges]
  rw [← Finset.sum_add_distrib]
  have hpt : ∀ x ∈ A,
      (B.filter (fun y => G.Adj x y)).card + (B.filter (fun y => ¬ G.Adj x y)).card = B.card :=
    fun x _ => Finset.card_filter_add_card_filter_not (fun y => G.Adj x y)
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]

/-- **Arbitrary-Fraction `((m - 3) / m) × ((m - 3) / m)` Exact Linear Complete-Pair Theorem on
`1 / m²`-Sparse Non-Edge Independent Pairs**:
Generalizes `exists_quarter_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six`
(`m = 4`) to any integer `4 ≤ m`: if `G` satisfies `InducedFree (cycleGraph 6) G` and `J₁, J₂` are
disjoint nonempty independent sets with `m ^ 2 * bipNonedges G J₁ J₂ ≤ J₁.card * J₂.card`, then
there exist nonempty `A' ⊆ J₁` and `B' ⊆ J₂` with `(m - 3) * J₁.card < m * A'.card`,
`(m - 3) * J₂.card < m * B'.card`, and `IsCompletePair G A' B'`.
In particular, at `m = 8` (`64 * bipNonedges G J₁ J₂ ≤ J₁.card * J₂.card`), `5 * J₁.card < 8 * A'.card`
and `5 * J₂.card < 8 * B'.card` (`> 5 / 8` on each side). -/
theorem exists_highFraction_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {J₁ J₂ : Finset V} {m : ℕ} (hm : 4 ≤ m)
    (hdisj : Disjoint J₁ J₂)
    (hJ₁_ind : G.IsIndepSet (J₁ : Set V)) (hJ₂_ind : G.IsIndepSet (J₂ : Set V))
    (hJ₁_ne : J₁.Nonempty) (hJ₂_ne : J₂.Nonempty)
    (hsparse : m ^ 2 * bipNonedges G J₁ J₂ ≤ J₁.card * J₂.card) :
    ∃ A' ⊆ J₁, ∃ B' ⊆ J₂,
      A'.Nonempty ∧ B'.Nonempty ∧
      (m - 3) * J₁.card < m * A'.card ∧
      (m - 3) * J₂.card < m * B'.card ∧
      IsCompletePair G A' B' := by
  have hn₁ : 1 ≤ J₁.card := hJ₁_ne.card_pos
  have hn₂ : 1 ≤ J₂.card := hJ₂_ne.card_pos
  let J'₁ := J₁.filter (fun x => m * (J₂.filter (fun y => ¬ G.Adj x y)).card ≤ J₂.card)
  let bad₁ := J₁.filter (fun x => ¬ (m * (J₂.filter (fun y => ¬ G.Adj x y)).card ≤ J₂.card))
  have hpart₁ : J'₁.card + bad₁.card = J₁.card :=
    Finset.card_filter_add_card_filter_not _
  have hbad₁_mul : m * bad₁.card * (J₂.card + 1) ≤ J₁.card * J₂.card := by
    have hsum_bad : bad₁.card * (J₂.card + 1) ≤ m * bipNonedges G J₁ J₂ := by
      calc
        bad₁.card * (J₂.card + 1)
            = ∑ _x ∈ bad₁, (J₂.card + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ bad₁, m * (J₂.filter (fun y => ¬ G.Adj x y)).card := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have := (Finset.mem_filter.mp hx).2
          omega
        _ ≤ ∑ x ∈ J₁, m * (J₂.filter (fun y => ¬ G.Adj x y)).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ J₁)
        _ = m * bipNonedges G J₁ J₂ := by rw [← Finset.mul_sum]; rfl
    calc
      m * bad₁.card * (J₂.card + 1) = m * (bad₁.card * (J₂.card + 1)) := by ring
      _ ≤ m * (m * bipNonedges G J₁ J₂) := Nat.mul_le_mul_left m hsum_bad
      _ = m ^ 2 * bipNonedges G J₁ J₂ := by ring
      _ ≤ J₁.card * J₂.card := hsparse
  have hmbad₁_lt : m * bad₁.card < J₁.card := by nlinarith
  have hm1_n₁_lt : (m - 1) * J₁.card < m * J'₁.card := by
    have h1 : m * J'₁.card + m * bad₁.card = m * J₁.card := by
      rw [← Nat.mul_add, hpart₁]
    have h2 : (m - 1) * J₁.card + J₁.card = m * J₁.card := by
      have hm_pos : 1 ≤ m := by omega
      calc
        (m - 1) * J₁.card + J₁.card = ((m - 1) + 1) * J₁.card := by ring
        _ = m * J₁.card := by rw [Nat.sub_add_cancel hm_pos]
    omega
  have hJ'₁_ne : J'₁.Nonempty := Finset.card_pos.mp (by
    by_contra h0
    have hc0 : J'₁.card = 0 := by omega
    rw [hc0, mul_zero] at hm1_n₁_lt
    omega)
  let J'₂ := J₂.filter (fun y => m * (J₁.filter (fun x => ¬ G.Adj y x)).card ≤ J₁.card)
  let bad₂ := J₂.filter (fun y => ¬ (m * (J₁.filter (fun x => ¬ G.Adj y x)).card ≤ J₁.card))
  have hpart₂ : J'₂.card + bad₂.card = J₂.card :=
    Finset.card_filter_add_card_filter_not _
  have hbad₂_mul : m * bad₂.card * (J₁.card + 1) ≤ J₁.card * J₂.card := by
    have hcomm := bipNonedges_comm G J₁ J₂
    have hsum_bad : bad₂.card * (J₁.card + 1) ≤ m * bipNonedges G J₂ J₁ := by
      calc
        bad₂.card * (J₁.card + 1)
            = ∑ _y ∈ bad₂, (J₁.card + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ bad₂, m * (J₁.filter (fun x => ¬ G.Adj y x)).card := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          have := (Finset.mem_filter.mp hy).2
          omega
        _ ≤ ∑ y ∈ J₂, m * (J₁.filter (fun x => ¬ G.Adj y x)).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ J₂)
        _ = m * bipNonedges G J₂ J₁ := by rw [← Finset.mul_sum]; rfl
    calc
      m * bad₂.card * (J₁.card + 1) = m * (bad₂.card * (J₁.card + 1)) := by ring
      _ ≤ m * (m * bipNonedges G J₂ J₁) := Nat.mul_le_mul_left m hsum_bad
      _ = m ^ 2 * bipNonedges G J₁ J₂ := by rw [← hcomm]; ring
      _ ≤ J₁.card * J₂.card := hsparse
  have hmbad₂_lt : m * bad₂.card < J₂.card := by nlinarith
  have hm1_n₂_lt : (m - 1) * J₂.card < m * J'₂.card := by
    have h1 : m * J'₂.card + m * bad₂.card = m * J₂.card := by
      rw [← Nat.mul_add, hpart₂]
    have h2 : (m - 1) * J₂.card + J₂.card = m * J₂.card := by
      have hm_pos : 1 ≤ m := by omega
      calc
        (m - 1) * J₂.card + J₂.card = ((m - 1) + 1) * J₂.card := by ring
        _ = m * J₂.card := by rw [Nat.sub_add_cancel hm_pos]
    omega
  have hJ'₁_sub : J'₁ ⊆ J₁ := Finset.filter_subset _ J₁
  have hJ'₂_sub : J'₂ ⊆ J₂ := Finset.filter_subset _ J₂
  obtain ⟨Del₁, hDel₁_sub, Del₂, hDel₂_sub, hDel₁_card, hDel₂_card, hcomp⟩ :=
    exists_bounded_deletions_completePair_of_indepSets_of_inducedFree_cycleGraph_six
      (m := m) (k₁ := J₁.card) (k₂ := J₂.card)
      hfree hdisj hJ₁_ind hJ₂_ind hJ'₁_sub hJ'₂_sub
      hJ'₁_ne (fun x hx => (Finset.mem_filter.mp hx).2) (fun y hy => (Finset.mem_filter.mp hy).2)
  have hsplit₁ : (J'₁ \ Del₁).card + Del₁.card = J'₁.card :=
    Finset.card_sdiff_add_card_eq_card hDel₁_sub
  have hsplit₂ : (J'₂ \ Del₂).card + Del₂.card = J'₂.card :=
    Finset.card_sdiff_add_card_eq_card hDel₂_sub
  have hA'_gt : (m - 3) * J₁.card < m * (J'₁ \ Del₁).card := by
    have hmul₁ : m * (J'₁ \ Del₁).card + m * Del₁.card = m * J'₁.card := by
      rw [← Nat.mul_add, hsplit₁]
    have hsub3 : (m - 3) * J₁.card + 2 * J₁.card = (m - 1) * J₁.card := by
      have h31 : (m - 3) + 2 = m - 1 := by omega
      calc
        (m - 3) * J₁.card + 2 * J₁.card = ((m - 3) + 2) * J₁.card := by ring
        _ = (m - 1) * J₁.card := by rw [h31]
    omega
  have hB'_gt : (m - 3) * J₂.card < m * (J'₂ \ Del₂).card := by
    have hmul₂ : m * (J'₂ \ Del₂).card + m * Del₂.card = m * J'₂.card := by
      rw [← Nat.mul_add, hsplit₂]
    have hsub3 : (m - 3) * J₂.card + 2 * J₂.card = (m - 1) * J₂.card := by
      have h31 : (m - 3) + 2 = m - 1 := by omega
      calc
        (m - 3) * J₂.card + 2 * J₂.card = ((m - 3) + 2) * J₂.card := by ring
        _ = (m - 1) * J₂.card := by rw [h31]
    omega
  have hA'_ne : (J'₁ \ Del₁).Nonempty := Finset.card_pos.mp (by
    by_contra h0
    have hc0 : (J'₁ \ Del₁).card = 0 := by omega
    rw [hc0, mul_zero] at hA'_gt; omega)
  have hB'_ne : (J'₂ \ Del₂).Nonempty := Finset.card_pos.mp (by
    by_contra h0
    have hc0 : (J'₂ \ Del₂).card = 0 := by omega
    rw [hc0, mul_zero] at hB'_gt; omega)
  exact ⟨J'₁ \ Del₁, Finset.sdiff_subset.trans hJ'₁_sub,
    J'₂ \ Del₂, Finset.sdiff_subset.trans hJ'₂_sub,
    hA'_ne, hB'_ne, hA'_gt, hB'_gt, hcomp⟩

/-- **Positive-`G`-Density Exact Linear Complete-Pair Theorem for Single-Forbidden `C_6`**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, and let `A, B` be disjoint nonempty independent
sets in `G`. Whenever `0 < ε ≤ 1` and `ε * (A.card * B.card : ℝ) ≤ (bipEdges G A B : ℝ)`,
there exist nonempty subsets `A' ⊆ A` and `B' ⊆ B` forming an **exact complete pair**
`IsCompletePair G A' B'` of linear sizes
`(ε ^ 5 / 44000000000) * (A.card : ℝ) ≤ (A'.card : ℝ)` and
`(ε / 8) * (B.card : ℝ) ≤ (B'.card : ℝ)` (with zero global `α(G)` hypothesis). -/
theorem exists_linear_completePair_of_posEdgeDensity_indepSets_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {A B : Finset V}
    (hdisj : Disjoint A B)
    (hA_ind : G.IsIndepSet (A : Set V)) (hB_ind : G.IsIndepSet (B : Set V))
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hdens : ε * ((A.card : ℝ) * (B.card : ℝ)) ≤ (bipEdges G A B : ℝ)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      A'.Nonempty ∧ B'.Nonempty ∧
      (ε ^ 5 / 44000000000) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      (ε / 8) * (B.card : ℝ) ≤ (B'.card : ℝ) ∧
      IsCompletePair G A' B' := by
  classical
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  let degB : V → ℕ := fun x => (B.filter (fun y => G.Adj x y)).card
  let A_good : Finset V := A.filter (fun x => (ε / 2) * (B.card : ℝ) ≤ (degB x : ℝ))
  let A_bad : Finset V := A.filter (fun x => ¬ ((ε / 2) * (B.card : ℝ) ≤ (degB x : ℝ)))
  have hAgood_sub : A_good ⊆ A := Finset.filter_subset _ A
  have hsum_split : (∑ x ∈ A_good, degB x) + (∑ x ∈ A_bad, degB x) = bipEdges G A B :=
    Finset.sum_filter_add_sum_filter_not A (fun x => (ε / 2) * (B.card : ℝ) ≤ (degB x : ℝ)) degB
  have hgood_upper : ((∑ x ∈ A_good, degB x : ℕ) : ℝ) ≤ (A_good.card : ℝ) * (B.card : ℝ) := by
    push_cast
    calc
      (∑ x ∈ A_good, (degB x : ℝ))
          ≤ ∑ _x ∈ A_good, (B.card : ℝ) := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ B)
      _ = (A_good.card : ℝ) * (B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbad_upper :
      ((∑ x ∈ A_bad, degB x : ℕ) : ℝ) ≤ (A.card : ℝ) * ((ε / 2) * (B.card : ℝ)) := by
    push_cast
    calc
      (∑ x ∈ A_bad, (degB x : ℝ))
          ≤ ∑ _x ∈ A_bad, ((ε / 2) * (B.card : ℝ)) :=
            Finset.sum_le_sum (fun x hx => (not_le.mp (Finset.mem_filter.mp hx).2).le)
      _ = (A_bad.card : ℝ) * ((ε / 2) * (B.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * ((ε / 2) * (B.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ A)
  have hAgood_card : (ε / 2) * (A.card : ℝ) ≤ (A_good.card : ℝ) := by
    have htot : ε * ((A.card : ℝ) * (B.card : ℝ)) ≤
        (A_good.card : ℝ) * (B.card : ℝ) + (A.card : ℝ) * ((ε / 2) * (B.card : ℝ)) := by
      have hcast : (bipEdges G A B : ℝ) =
          ((∑ x ∈ A_good, degB x : ℕ) : ℝ) + ((∑ x ∈ A_bad, degB x : ℕ) : ℝ) := by
        exact_mod_cast hsum_split.symm
      linarith
    have hmulB : (B.card : ℝ) * ((ε / 2) * (A.card : ℝ)) ≤ (B.card : ℝ) * (A_good.card : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left hmulB hB_pos
  have hAgood_ne : A_good.Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < (A_good.card : ℝ) := lt_of_lt_of_le (by positivity) hAgood_card
    exact_mod_cast this
  let δ : ℝ := ε / 32
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  obtain ⟨P, hPAg, hP_ne, hP_sep, hP_cov⟩ :=
    exists_maximal_separated_subset G hAgood_ne hB_ne hδ0
  have hAgood_ind : G.IsIndepSet (A_good : Set V) :=
    hA_ind.mono (Finset.coe_subset.mpr hAgood_sub)
  have hvc_Ag : ∀ X ⊆ B, 3 ≤ X.card → ¬ IsShatteredBy G (A_good : Set V) X :=
    fun X hXB hX3 => not_isShatteredBy_of_inducedFree_cycleGraph_six
      hfree hAgood_ind hB_ind (Finset.coe_subset.mpr hXB) hX3
  have hP_card : (P.card : ℝ) ≤ 5200 / (δ ^ 4) :=
    card_packing_le_of_not_isShatteredBy_three G hPAg hB_ne hδ0 hδ1 hvc_Ag hP_sep
  have hP_card_ε : (P.card : ℝ) ≤ 5452595200 / (ε ^ 4) := by
    have heq : (5200 : ℝ) / (δ ^ 4) = 5452595200 / (ε ^ 4) := by dsimp only [δ]; ring
    rwa [heq] at hP_card
  rcases hP_ne with ⟨p₀, hp₀P⟩
  have hP_ne : P.Nonempty := ⟨p₀, hp₀P⟩
  let φ : V → V := fun a =>
    if ha : a ∈ A_good then Classical.choose (hP_cov a ha) else p₀
  have hφ_eq : ∀ {a : V} (ha : a ∈ A_good), φ a = Classical.choose (hP_cov a ha) :=
    fun ha => dite_eq_left_of_eq_true (eq_true ha)
  have hφ_mem : ∀ a ∈ A_good, φ a ∈ P := by
    intro a ha; rw [hφ_eq ha]; exact (Classical.choose_spec (hP_cov a ha)).1
  have hφ_dist : ∀ a ∈ A_good,
      ((B.filter (fun b => ¬ (G.Adj a b ↔ G.Adj (φ a) b))).card : ℝ) < δ * (B.card : ℝ) := by
    intro a ha; simpa only [hφ_eq ha] using (Classical.choose_spec (hP_cov a ha)).2
  have hsum_fib : ∑ p ∈ P, (A_good.filter (fun a => φ a = p)).card = A_good.card := by
    have hbi : P.biUnion (fun p => A_good.filter (fun a => φ a = p)) = A_good := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, ha, _⟩ => ha, fun ha => ⟨φ a, hφ_mem a ha, ha, rfl⟩⟩
    have hdisj_fib : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ →
        Disjoint (A_good.filter (fun a => φ a = p₁)) (A_good.filter (fun a => φ a = p₂)) := by
      intro p₁ _ p₂ _ hne
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
    calc
      ∑ p ∈ P, (A_good.filter (fun a => φ a = p)).card
          = (P.biUnion (fun p => A_good.filter (fun a => φ a = p))).card :=
            (Finset.card_biUnion hdisj_fib).symm
      _ = A_good.card := by rw [hbi]
  have hex_p : ∃ p ∈ P, (A_good.card : ℝ) / (P.card : ℝ) ≤
      ((A_good.filter (fun a => φ a = p)).card : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hlt := Finset.sum_lt_sum_of_nonempty hP_ne hnot
    rw [Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hP_ne.card_pos.ne')] at hlt
    have hsum_r : ∑ p ∈ P, ((A_good.filter (fun a => φ a = p)).card : ℝ) = (A_good.card : ℝ) := by
      exact_mod_cast hsum_fib
    linarith
  obtain ⟨p, hpP, hp_card⟩ := hex_p
  let A₁ : Finset V := A_good.filter (fun a => φ a = p)
  have hA₁_sub : A₁ ⊆ A := (Finset.filter_subset _ A_good).trans hAgood_sub
  have hA₁_card : (ε ^ 5 / 11000000000) * (A.card : ℝ) ≤ (A₁.card : ℝ) := by
    have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP_ne.card_pos
    have hinv : ε ^ 4 / 5500000000 ≤ 1 / (P.card : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hP_pos]
      have hmul := (le_div_iff₀ (by positivity : 0 < ε ^ 4)).mp hP_card_ε
      linarith
    calc
      (ε ^ 5 / 11000000000) * (A.card : ℝ)
          = (ε ^ 4 / 5500000000) * ((ε / 2) * (A.card : ℝ)) := by ring
      _ ≤ (1 / (P.card : ℝ)) * (A_good.card : ℝ) :=
          mul_le_mul hinv hAgood_card (by positivity) (by positivity)
      _ = (A_good.card : ℝ) / (P.card : ℝ) := one_div_mul_eq_div _ _
      _ ≤ (A₁.card : ℝ) := hp_card
  have hA₁_ne : A₁.Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < (A₁.card : ℝ) := lt_of_lt_of_le (by positivity) hA₁_card
    exact_mod_cast this
  -- Select the positive `G`-neighborhood `B₁ = B ∩ N_G(p)` directly (since `p ∈ A_good`)!
  let B₁ : Finset V := B.filter (fun y => G.Adj p y)
  have hB₁_sub : B₁ ⊆ B := Finset.filter_subset _ B
  have hB₁_card : (ε / 2) * (B.card : ℝ) ≤ (B₁.card : ℝ) :=
    (Finset.mem_filter.mp (hPAg hpP)).2
  have hB₁_ne : B₁.Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < (B₁.card : ℝ) := lt_of_lt_of_le (by positivity) hB₁_card
    exact_mod_cast this
  have hA₁B₁_sparse : 16 * bipNonedges G A₁ B₁ ≤ A₁.card * B₁.card := by
    have hpt : ∀ a ∈ A₁, 16 * (B₁.filter (fun y => ¬ G.Adj a y)).card ≤ B₁.card := by
      intro a ha
      obtain ⟨haAg, hφa⟩ := Finset.mem_filter.mp ha
      have hsub : B₁.filter (fun y => ¬ G.Adj a y) ⊆
          B.filter (fun b => ¬ (G.Adj a b ↔ G.Adj (φ a) b)) := by
        intro y hy
        obtain ⟨hyB₁, hna⟩ := Finset.mem_filter.mp hy
        obtain ⟨hyB, hpy⟩ := Finset.mem_filter.mp hyB₁
        refine Finset.mem_filter.mpr ⟨hyB, ?_⟩
        rw [hφa]; tauto
      have hle_r : ((B₁.filter (fun y => ¬ G.Adj a y)).card : ℝ) ≤
          ((B.filter (fun b => ¬ (G.Adj a b ↔ G.Adj (φ a) b))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hlt_r : 16 * ((B₁.filter (fun y => ¬ G.Adj a y)).card : ℝ) < (B₁.card : ℝ) := by
        have h1 := lt_of_le_of_lt hle_r (hφ_dist a haAg)
        dsimp only [δ] at h1
        linarith
      exact_mod_cast hlt_r.le
    dsimp only [bipNonedges]
    rw [Finset.mul_sum]
    calc
      (∑ a ∈ A₁, 16 * (B₁.filter (fun y => ¬ G.Adj a y)).card)
          ≤ ∑ _a ∈ A₁, B₁.card := Finset.sum_le_sum hpt
      _ = A₁.card * B₁.card := by rw [Finset.sum_const, smul_eq_mul]
  obtain ⟨A', hA'_A₁, B', hB'_B₁, hA'_ne, hB'_ne, h4A', h4B', hcomp⟩ :=
    exists_quarter_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six
      hfree (hdisj.mono hA₁_sub hB₁_sub)
      (hA_ind.mono (Finset.coe_subset.mpr hA₁_sub))
      (hB_ind.mono (Finset.coe_subset.mpr hB₁_sub))
      hA₁_ne hB₁_ne hA₁B₁_sparse
  have h4A'_r : (A₁.card : ℝ) ≤ 4 * (A'.card : ℝ) := by exact_mod_cast h4A'.le
  have h4B'_r : (B₁.card : ℝ) ≤ 4 * (B'.card : ℝ) := by exact_mod_cast h4B'.le
  refine ⟨A', hA'_A₁.trans hA₁_sub, B', hB'_B₁.trans hB₁_sub, hA'_ne, hB'_ne,
    by linarith, by linarith, hcomp⟩

/-! ## Part 2: Iterated Disjoint-`2K_2` Cross-`C_4` Positive-Density & Linear Complete-Pair Forcing -/

/-- **Iterated `t`-Step Four-Block `C_4` Complete-Pair or Cumulative `G`-Edge Lower Bound**:
Eliminates the single-star loophole in
`fourBlock_c4_completePair_or_posEdgeDeg_of_nearMax_indepSets_of_inducedFree_cycleGraph_six`:
across any four independent sets `A₀, A₁, A₂, A₃ ⊆ W` with `Disjoint A₀ A₃`, `Disjoint A₁ A₂`,
`IsCompletePair G A₀ A₂`, `IsCompletePair G A₁ A₃`, and parameters `1 ≤ s`, `d, t : ℕ` satisfying
`d + s ≤ A₁.card + 1`, `d + s ≤ A₂.card + 1`, and
`subIndepNum G W + 2 * s + 2 * t ≤ A₀.card + A₃.card + 3`,
**either**:
1. `(A₀, A₃)` contains an `s × s` complete pair in `G`,
2. `(A₁, A₂)` contains an `s × s` complete pair in `G`, **or**
3. `t * d ≤ bipEdges G A₀ A₁ + bipEdges G A₃ A₂`. -/
theorem fourBlock_c4_completePair_or_bipEdges_ge_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W A₀ A₁ A₂ A₃ : Finset V} {s d t : ℕ} (hs : 1 ≤ s)
    (hA₀W : A₀ ⊆ W) (hA₃W : A₃ ⊆ W)
    (hdisj₀₃ : Disjoint A₀ A₃) (hdisj₁₂ : Disjoint A₁ A₂)
    (hA₀_ind : G.IsIndepSet (A₀ : Set V)) (hA₃_ind : G.IsIndepSet (A₃ : Set V))
    (hcomp₀₂ : IsCompletePair G A₀ A₂) (hcomp₁₃ : IsCompletePair G A₁ A₃)
    (hd₁ : d + s ≤ A₁.card + 1) (hd₂ : d + s ≤ A₂.card + 1)
    (hsum : subIndepNum G W + 2 * s + 2 * t ≤ A₀.card + A₃.card + 3) :
    (∃ A'₀ ⊆ A₀, ∃ A'₃ ⊆ A₃, s ≤ A'₀.card ∧ s ≤ A'₃.card ∧ IsCompletePair G A'₀ A'₃) ∨
    (∃ A'₁ ⊆ A₁, ∃ A'₂ ⊆ A₂, s ≤ A'₁.card ∧ s ≤ A'₂.card ∧ IsCompletePair G A'₁ A'₂) ∨
    t * d ≤ bipEdges G A₀ A₁ + bipEdges G A₃ A₂ := by
  induction t generalizing A₀ A₃ with
  | zero =>
    exact Or.inr (Or.inr (by simp))
  | succ t ih =>
    have hsum1 : subIndepNum G W + 2 * s ≤ A₀.card + A₃.card + 1 := by omega
    rcases fourBlock_c4_completePair_or_posEdgeDeg_of_nearMax_indepSets_of_inducedFree_cycleGraph_six
        hfree hs hA₀W hA₃W hdisj₀₃ hdisj₁₂ hA₀_ind hA₃_ind hcomp₀₂ hcomp₁₃ hsum1 with
      hc03 | hc12 | ⟨u₀, hu₀, u'₀, hu'₀, hdeg₀₁⟩ | ⟨v₃, hv₃, v'₃, hv'₃, hdeg₃₂⟩
    · exact Or.inl hc03
    · exact Or.inr (Or.inl hc12)
    · let S₀ : Finset V := {u₀, u'₀}
      have hS₀_sub : S₀ ⊆ A₀ := Finset.insert_subset hu₀ (Finset.singleton_subset_iff.mpr hu'₀)
      have hS₀_card : S₀.card ≤ 2 := Finset.card_le_two
      let R₀ : Finset V := A₀ \ S₀
      have hR₀_sub : R₀ ⊆ A₀ := Finset.sdiff_subset
      have hR₀_split : R₀.card + S₀.card = A₀.card := Finset.card_sdiff_add_card_eq_card hS₀_sub
      have hcomp_R₀₂ : IsCompletePair G R₀ A₂ :=
        ⟨hcomp₀₂.1.mono_left hR₀_sub, fun x hx y hy => hcomp₀₂.2 x (hR₀_sub hx) y hy⟩
      have hsum_R₀ : subIndepNum G W + 2 * s + 2 * t ≤ R₀.card + A₃.card + 3 := by omega
      rcases ih (hR₀_sub.trans hA₀W) hA₃W (hdisj₀₃.mono_left hR₀_sub)
          (hA₀_ind.mono (Finset.coe_subset.mpr hR₀_sub)) hA₃_ind hcomp_R₀₂ hcomp₁₃ hsum_R₀ with
        ⟨A'₀, hA'₀, A'₃, hA'₃, hs0, hs3, hcp⟩ | hc12 | hrec_edges
      · exact Or.inl ⟨A'₀, hA'₀.trans hR₀_sub, A'₃, hA'₃, hs0, hs3, hcp⟩
      · exact Or.inr (Or.inl hc12)
      · right; right
        have hdisj_RS : Disjoint R₀ S₀ := Finset.sdiff_disjoint
        have hRS_eq : R₀ ∪ S₀ = A₀ := Finset.sdiff_union_of_subset hS₀_sub
        have hbip_split : bipEdges G A₀ A₁ = bipEdges G R₀ A₁ + bipEdges G S₀ A₁ := by
          dsimp only [bipEdges]
          rw [← hRS_eq, Finset.sum_union hdisj_RS]
        have hS₀_edges : d ≤ bipEdges G S₀ A₁ := by
          have hd_le_filt : d ≤ (A₁.filter (fun x => G.Adj x u₀ ∨ G.Adj x u'₀)).card := by omega
          rw [bipEdges_comm G S₀ A₁]
          dsimp only [bipEdges]
          calc
            d ≤ (A₁.filter (fun x => G.Adj x u₀ ∨ G.Adj x u'₀)).card := hd_le_filt
            _ = ∑ _x ∈ A₁.filter (fun x => G.Adj x u₀ ∨ G.Adj x u'₀), 1 := by simp
            _ ≤ ∑ x ∈ A₁.filter (fun x => G.Adj x u₀ ∨ G.Adj x u'₀),
                  (S₀.filter (fun z => G.Adj x z)).card := by
                refine Finset.sum_le_sum (fun x hx => Finset.card_pos.mpr ?_)
                rcases (Finset.mem_filter.mp hx).2 with h1 | h2
                · exact ⟨u₀, Finset.mem_filter.mpr ⟨by simp [S₀], h1⟩⟩
                · exact ⟨u'₀, Finset.mem_filter.mpr ⟨by simp [S₀], h2⟩⟩
            _ ≤ ∑ x ∈ A₁, (S₀.filter (fun z => G.Adj x z)).card :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ A₁)
        calc
          (t + 1) * d = t * d + d := by ring
          _ ≤ (bipEdges G R₀ A₁ + bipEdges G A₃ A₂) + bipEdges G S₀ A₁ :=
              Nat.add_le_add hrec_edges hS₀_edges
          _ = bipEdges G A₀ A₁ + bipEdges G A₃ A₂ := by rw [hbip_split]; ring
    · let S₃ : Finset V := {v₃, v'₃}
      have hS₃_sub : S₃ ⊆ A₃ := Finset.insert_subset hv₃ (Finset.singleton_subset_iff.mpr hv'₃)
      have hS₃_card : S₃.card ≤ 2 := Finset.card_le_two
      let R₃ : Finset V := A₃ \ S₃
      have hR₃_sub : R₃ ⊆ A₃ := Finset.sdiff_subset
      have hR₃_split : R₃.card + S₃.card = A₃.card := Finset.card_sdiff_add_card_eq_card hS₃_sub
      have hcomp_₁R₃ : IsCompletePair G A₁ R₃ :=
        ⟨hcomp₁₃.1.mono_right hR₃_sub, fun x hx y hy => hcomp₁₃.2 x hx y (hR₃_sub hy)⟩
      have hsum_R₃ : subIndepNum G W + 2 * s + 2 * t ≤ A₀.card + R₃.card + 3 := by omega
      rcases ih hA₀W (hR₃_sub.trans hA₃W) (hdisj₀₃.mono_right hR₃_sub)
          hA₀_ind (hA₃_ind.mono (Finset.coe_subset.mpr hR₃_sub)) hcomp₀₂ hcomp_₁R₃ hsum_R₃ with
        ⟨A'₀, hA'₀, A'₃, hA'₃, hs0, hs3, hcp⟩ | hc12 | hrec_edges
      · exact Or.inl ⟨A'₀, hA'₀, A'₃, hA'₃.trans hR₃_sub, hs0, hs3, hcp⟩
      · exact Or.inr (Or.inl hc12)
      · right; right
        have hdisj_RS : Disjoint R₃ S₃ := Finset.sdiff_disjoint
        have hRS_eq : R₃ ∪ S₃ = A₃ := Finset.sdiff_union_of_subset hS₃_sub
        have hbip_split : bipEdges G A₃ A₂ = bipEdges G R₃ A₂ + bipEdges G S₃ A₂ := by
          dsimp only [bipEdges]
          rw [← hRS_eq, Finset.sum_union hdisj_RS]
        have hS₃_edges : d ≤ bipEdges G S₃ A₂ := by
          have hd_le_filt : d ≤ (A₂.filter (fun y => G.Adj y v₃ ∨ G.Adj y v'₃)).card := by omega
          rw [bipEdges_comm G S₃ A₂]
          dsimp only [bipEdges]
          calc
            d ≤ (A₂.filter (fun y => G.Adj y v₃ ∨ G.Adj y v'₃)).card := hd_le_filt
            _ = ∑ _y ∈ A₂.filter (fun y => G.Adj y v₃ ∨ G.Adj y v'₃), 1 := by simp
            _ ≤ ∑ y ∈ A₂.filter (fun y => G.Adj y v₃ ∨ G.Adj y v'₃),
                  (S₃.filter (fun z => G.Adj y z)).card := by
                refine Finset.sum_le_sum (fun y hy => Finset.card_pos.mpr ?_)
                rcases (Finset.mem_filter.mp hy).2 with h1 | h2
                · exact ⟨v₃, Finset.mem_filter.mpr ⟨by simp [S₃], h1⟩⟩
                · exact ⟨v'₃, Finset.mem_filter.mpr ⟨by simp [S₃], h2⟩⟩
            _ ≤ ∑ y ∈ A₂, (S₃.filter (fun z => G.Adj y z)).card :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ A₂)
        calc
          (t + 1) * d = t * d + d := by ring
          _ ≤ (bipEdges G A₀ A₁ + bipEdges G R₃ A₂) + bipEdges G S₃ A₂ :=
              Nat.add_le_add hrec_edges hS₃_edges
          _ = bipEdges G A₀ A₁ + bipEdges G A₃ A₂ := by rw [hbip_split]; ring

/-- Monotonicity of `bipEdges G A B` under subset inclusion on both sides. -/
theorem bipEdges_mono {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {A₁ A₂ B₁ B₂ : Finset V} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    bipEdges G A₁ B₁ ≤ bipEdges G A₂ B₂ := by
  dsimp only [bipEdges]
  calc
    (∑ x ∈ A₁, (B₁.filter (fun y => G.Adj x y)).card)
        ≤ ∑ x ∈ A₁, (B₂.filter (fun y => G.Adj x y)).card :=
          Finset.sum_le_sum (fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ hB))
    _ ≤ ∑ x ∈ A₂, (B₂.filter (fun y => G.Adj x y)).card :=
          Finset.sum_le_sum_of_subset hA

/-- **Four-Block Sparse-Diagonal Cycle Linear Complete-Pair Forcing Theorem**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, and let `J₀, J₁, J₂, J₃ ⊆ W` be four pairwise-disjoint
`k`-independent sets (`1 ≤ k`, `15 * subIndepNum G W < 16 * k`) whose two diagonals satisfy
`64 * bipNonedges G J₀ J₂ ≤ k ^ 2` and `64 * bipNonedges G J₁ J₃ ≤ k ^ 2`.
Then **at least one** of the four cycle pairs `(J₀, J₁)`, `(J₁, J₂)`, `(J₂, J₃)`, `(J₃, J₀)`
contains nonempty subsets `X'`, `Y'` forming an **exact linear complete pair**
`IsCompletePair G X' Y'` of size `(k : ℝ) / (2 * 10 ^ 24) ≤ (X'.card : ℝ)` and
`(k : ℝ) / (2 * 10 ^ 24) ≤ (Y'.card : ℝ)`. -/
theorem fourBlock_sparseDiag_cycle_linear_completePair_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W J₀ J₁ J₂ J₃ : Finset V} {k : ℕ} (hk : 1 ≤ k)
    (hJ₀W : J₀ ⊆ W) (hJ₃W : J₃ ⊆ W)
    (hdisj₀₁ : Disjoint J₀ J₁) (hdisj₀₂ : Disjoint J₀ J₂) (hdisj₀₃ : Disjoint J₀ J₃)
    (hdisj₁₂ : Disjoint J₁ J₂) (hdisj₁₃ : Disjoint J₁ J₃) (hdisj₂₃ : Disjoint J₂ J₃)
    (hJ₀_ind : G.IsIndepSet (J₀ : Set V)) (hJ₁_ind : G.IsIndepSet (J₁ : Set V))
    (hJ₂_ind : G.IsIndepSet (J₂ : Set V)) (hJ₃_ind : G.IsIndepSet (J₃ : Set V))
    (hJ₀_card : J₀.card = k) (hJ₁_card : J₁.card = k)
    (hJ₂_card : J₂.card = k) (hJ₃_card : J₃.card = k)
    (hnear_max : 15 * subIndepNum G W < 16 * k)
    (hdiag₀₂ : 64 * bipNonedges G J₀ J₂ ≤ k ^ 2)
    (hdiag₁₃ : 64 * bipNonedges G J₁ J₃ ≤ k ^ 2) :
    let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
    (∃ X' ⊆ J₀, ∃ Y' ⊆ J₁, c_c4 * (k : ℝ) ≤ (X'.card : ℝ) ∧ c_c4 * (k : ℝ) ≤ (Y'.card : ℝ) ∧
      IsCompletePair G X' Y') ∨
    (∃ X' ⊆ J₁, ∃ Y' ⊆ J₂, c_c4 * (k : ℝ) ≤ (X'.card : ℝ) ∧ c_c4 * (k : ℝ) ≤ (Y'.card : ℝ) ∧
      IsCompletePair G X' Y') ∨
    (∃ X' ⊆ J₂, ∃ Y' ⊆ J₃, c_c4 * (k : ℝ) ≤ (X'.card : ℝ) ∧ c_c4 * (k : ℝ) ≤ (Y'.card : ℝ) ∧
      IsCompletePair G X' Y') ∨
    (∃ X' ⊆ J₀, ∃ Y' ⊆ J₃, c_c4 * (k : ℝ) ≤ (X'.card : ℝ) ∧ c_c4 * (k : ℝ) ≤ (Y'.card : ℝ) ∧
      IsCompletePair G X' Y') := by
  intro c_c4
  have hJ₀_ne : J₀.Nonempty := Finset.card_pos.mp (by omega)
  have hJ₁_ne : J₁.Nonempty := Finset.card_pos.mp (by omega)
  have hJ₂_ne : J₂.Nonempty := Finset.card_pos.mp (by omega)
  have hJ₃_ne : J₃.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A₀, hA₀_sub, A₂, hA₂_sub, hA₀_ne, hA₂_ne, hA₀_gt, hA₂_gt, hcomp₀₂⟩ :=
    exists_highFraction_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six
      (m := 8) hfree (by norm_num) hdisj₀₂ hJ₀_ind hJ₂_ind hJ₀_ne hJ₂_ne
      (by simpa [hJ₀_card, hJ₂_card, sq] using hdiag₀₂)
  obtain ⟨A₁, hA₁_sub, A₃, hA₃_sub, hA₁_ne, hA₃_ne, hA₁_gt, hA₃_gt, hcomp₁₃⟩ :=
    exists_highFraction_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six
      (m := 8) hfree (by norm_num) hdisj₁₃ hJ₁_ind hJ₃_ind hJ₁_ne hJ₃_ne
      (by simpa [hJ₁_card, hJ₃_card, sq] using hdiag₁₃)
  rw [hJ₀_card] at hA₀_gt
  rw [hJ₂_card] at hA₂_gt
  rw [hJ₁_card] at hA₁_gt
  rw [hJ₃_card] at hA₃_gt
  by_cases hk_small : (k : ℝ) ≤ 2 * (10 : ℝ) ^ (24 : ℕ)
  · have hck_le1 : c_c4 * (k : ℝ) ≤ 1 := by
      dsimp only [c_c4]
      linarith
    have hsum1 : subIndepNum G W + 2 * 1 ≤ A₀.card + A₃.card + 1 := by omega
    rcases fourBlock_c4_completePair_or_posEdgeDeg_of_nearMax_indepSets_of_inducedFree_cycleGraph_six
        hfree (le_refl 1) (hA₀_sub.trans hJ₀W) (hA₃_sub.trans hJ₃W)
        (hdisj₀₃.mono hA₀_sub hA₃_sub) (hdisj₁₂.mono hA₁_sub hA₂_sub)
        (hJ₀_ind.mono (Finset.coe_subset.mpr hA₀_sub))
        (hJ₃_ind.mono (Finset.coe_subset.mpr hA₃_sub))
        hcomp₀₂ hcomp₁₃ hsum1 with
      ⟨X', hX', Y', hY', hX1, hY1, hcp⟩ |
      ⟨X', hX', Y', hY', hX1, hY1, hcp⟩ |
      ⟨u₀, hu₀, u'₀, hu'₀, hdeg₀₁⟩ |
      ⟨v₃, hv₃, v'₃, hv'₃, hdeg₃₂⟩
    · right; right; right
      exact ⟨X', hX'.trans hA₀_sub, Y', hY'.trans hA₃_sub,
        hck_le1.trans (by exact_mod_cast hX1), hck_le1.trans (by exact_mod_cast hY1), hcp⟩
    · right; left
      exact ⟨X', hX'.trans hA₁_sub, Y', hY'.trans hA₂_sub,
        hck_le1.trans (by exact_mod_cast hX1), hck_le1.trans (by exact_mod_cast hY1), hcp⟩
    · left
      have hA₁_pos : 1 ≤ A₁.card := hA₁_ne.card_pos
      have hfilt_ne : (A₁.filter (fun x => G.Adj x u₀ ∨ G.Adj x u'₀)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨x₁, hx₁⟩ := hfilt_ne
      obtain ⟨hx₁A₁, hxu⟩ := Finset.mem_filter.mp hx₁
      rcases hxu with h1 | h2
      · refine ⟨{u₀}, Finset.singleton_subset_iff.mpr (hA₀_sub hu₀),
          {x₁}, Finset.singleton_subset_iff.mpr (hA₁_sub hx₁A₁),
          by simpa using hck_le1, by simpa using hck_le1,
          ⟨hdisj₀₁.mono (Finset.singleton_subset_iff.mpr (hA₀_sub hu₀))
            (Finset.singleton_subset_iff.mpr (hA₁_sub hx₁A₁)), ?_⟩⟩
        intro a ha b hb
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact h1.symm
      · refine ⟨{u'₀}, Finset.singleton_subset_iff.mpr (hA₀_sub hu'₀),
          {x₁}, Finset.singleton_subset_iff.mpr (hA₁_sub hx₁A₁),
          by simpa using hck_le1, by simpa using hck_le1,
          ⟨hdisj₀₁.mono (Finset.singleton_subset_iff.mpr (hA₀_sub hu'₀))
            (Finset.singleton_subset_iff.mpr (hA₁_sub hx₁A₁)), ?_⟩⟩
        intro a ha b hb
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact h2.symm
    · right; right; left
      have hA₂_pos : 1 ≤ A₂.card := hA₂_ne.card_pos
      have hfilt_ne : (A₂.filter (fun y => G.Adj y v₃ ∨ G.Adj y v'₃)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨y₂, hy₂⟩ := hfilt_ne
      obtain ⟨hy₂A₂, hyv⟩ := Finset.mem_filter.mp hy₂
      rcases hyv with h1 | h2
      · refine ⟨{y₂}, Finset.singleton_subset_iff.mpr (hA₂_sub hy₂A₂),
          {v₃}, Finset.singleton_subset_iff.mpr (hA₃_sub hv₃),
          by simpa using hck_le1, by simpa using hck_le1,
          ⟨hdisj₂₃.mono (Finset.singleton_subset_iff.mpr (hA₂_sub hy₂A₂))
            (Finset.singleton_subset_iff.mpr (hA₃_sub hv₃)), ?_⟩⟩
        intro a ha b hb
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact h1
      · refine ⟨{y₂}, Finset.singleton_subset_iff.mpr (hA₂_sub hy₂A₂),
          {v'₃}, Finset.singleton_subset_iff.mpr (hA₃_sub hv'₃),
          by simpa using hck_le1, by simpa using hck_le1,
          ⟨hdisj₂₃.mono (Finset.singleton_subset_iff.mpr (hA₂_sub hy₂A₂))
            (Finset.singleton_subset_iff.mpr (hA₃_sub hv'₃)), ?_⟩⟩
        intro a ha b hb
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact h2
  · have hk_ge512 : 512 ≤ k := by
      have hlt : (512 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) (not_le.mp hk_small).le
      exact (Nat.cast_lt.mp hlt).le
    let s : ℕ := k / 32 + 1
    let t : ℕ := k / 32 + 1
    let d : ℕ := k / 2
    have hs_pos : 1 ≤ s := by dsimp only [s]; omega
    have hck_le_s : c_c4 * (k : ℝ) ≤ (s : ℝ) := by
      have h32 : k ≤ 32 * s := by dsimp only [s]; omega
      have h32_r : (k : ℝ) / 32 ≤ (s : ℝ) := by
        have hr : (k : ℝ) ≤ 32 * (s : ℝ) := by exact_mod_cast h32
        linarith
      have hc_le : c_c4 ≤ 1 / 32 := by dsimp only [c_c4]; norm_num
      calc
        c_c4 * (k : ℝ) ≤ (1 / 32 : ℝ) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg k)
        _ = (k : ℝ) / 32 := by ring
        _ ≤ (s : ℝ) := h32_r
    have hd₁ : d + s ≤ A₁.card + 1 := by dsimp only [d, s]; omega
    have hd₂ : d + s ≤ A₂.card + 1 := by dsimp only [d, s]; omega
    have hsum_t : subIndepNum G W + 2 * s + 2 * t ≤ A₀.card + A₃.card + 3 := by
      dsimp only [s, t]; omega
    rcases fourBlock_c4_completePair_or_bipEdges_ge_of_inducedFree_cycleGraph_six
        hfree hs_pos (hA₀_sub.trans hJ₀W) (hA₃_sub.trans hJ₃W)
        (hdisj₀₃.mono hA₀_sub hA₃_sub) (hdisj₁₂.mono hA₁_sub hA₂_sub)
        (hJ₀_ind.mono (Finset.coe_subset.mpr hA₀_sub))
        (hJ₃_ind.mono (Finset.coe_subset.mpr hA₃_sub))
        hcomp₀₂ hcomp₁₃ hd₁ hd₂ hsum_t with
      ⟨X', hX', Y', hY', hXs, hYs, hcp⟩ |
      ⟨X', hX', Y', hY', hXs, hYs, hcp⟩ |
      hsum_edges
    · right; right; right
      exact ⟨X', hX'.trans hA₀_sub, Y', hY'.trans hA₃_sub,
        hck_le_s.trans (by exact_mod_cast hXs), hck_le_s.trans (by exact_mod_cast hYs), hcp⟩
    · right; left
      exact ⟨X', hX'.trans hA₁_sub, Y', hY'.trans hA₂_sub,
        hck_le_s.trans (by exact_mod_cast hXs), hck_le_s.trans (by exact_mod_cast hYs), hcp⟩
    · have hmono_sum :
          t * d ≤ bipEdges G J₀ J₁ + bipEdges G J₂ J₃ := by
        rw [bipEdges_comm G J₂ J₃]
        exact hsum_edges.trans (Nat.add_le_add (bipEdges_mono G hA₀_sub hA₁_sub)
          (bipEdges_mono G hA₃_sub hA₂_sub))
      have hk2_le : k ^ 2 ≤ 128 * (t * d) := by
        have h1 : k ≤ 32 * t := by dsimp only [t]; omega
        have h2 : k ≤ 4 * d := by dsimp only [d]; omega
        calc
          k ^ 2 = k * k := sq k
          _ ≤ (32 * t) * (4 * d) := Nat.mul_le_mul h1 h2
          _ = 128 * (t * d) := by ring
      have hc_le_eps : c_c4 ≤ ((1 / 256 : ℝ) ^ 5) / 44000000000 := by
        dsimp only [c_c4]; norm_num
      have hc_le_eps2 : c_c4 ≤ (1 / 256 : ℝ) / 8 := by
        dsimp only [c_c4]; norm_num
      by_cases he01 : k ^ 2 ≤ 256 * bipEdges G J₀ J₁
      · left
        have hdens01 : (1 / 256 : ℝ) * ((J₀.card : ℝ) * (J₁.card : ℝ)) ≤
            (bipEdges G J₀ J₁ : ℝ) := by
          rw [hJ₀_card, hJ₁_card]
          have hr : (k : ℝ) ^ 2 ≤ 256 * (bipEdges G J₀ J₁ : ℝ) := by exact_mod_cast he01
          linarith [show (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 by ring]
        obtain ⟨X', hX', Y', hY', _, _, hX_ge, hY_ge, hcp⟩ :=
          exists_linear_completePair_of_posEdgeDensity_indepSets_of_inducedFree_cycleGraph_six
            hfree hdisj₀₁ hJ₀_ind hJ₁_ind hJ₀_ne hJ₁_ne (by norm_num) (by norm_num) hdens01
        rw [hJ₀_card] at hX_ge
        rw [hJ₁_card] at hY_ge
        exact ⟨X', hX', Y', hY',
          (mul_le_mul_of_nonneg_right hc_le_eps (Nat.cast_nonneg k)).trans hX_ge,
          (mul_le_mul_of_nonneg_right hc_le_eps2 (Nat.cast_nonneg k)).trans hY_ge, hcp⟩
      · right; right; left
        have he23 : k ^ 2 ≤ 256 * bipEdges G J₂ J₃ := by omega
        have hdens23 : (1 / 256 : ℝ) * ((J₂.card : ℝ) * (J₃.card : ℝ)) ≤
            (bipEdges G J₂ J₃ : ℝ) := by
          rw [hJ₂_card, hJ₃_card]
          have hr : (k : ℝ) ^ 2 ≤ 256 * (bipEdges G J₂ J₃ : ℝ) := by exact_mod_cast he23
          linarith [show (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 by ring]
        obtain ⟨X', hX', Y', hY', _, _, hX_ge, hY_ge, hcp⟩ :=
          exists_linear_completePair_of_posEdgeDensity_indepSets_of_inducedFree_cycleGraph_six
            hfree hdisj₂₃ hJ₂_ind hJ₃_ind hJ₂_ne hJ₃_ne (by norm_num) (by norm_num) hdens23
        rw [hJ₂_card] at hX_ge
        rw [hJ₃_card] at hY_ge
        exact ⟨X', hX', Y', hY',
          (mul_le_mul_of_nonneg_right hc_le_eps (Nat.cast_nonneg k)).trans hX_ge,
          (mul_le_mul_of_nonneg_right hc_le_eps2 (Nat.cast_nonneg k)).trans hY_ge, hcp⟩

/-! ## Part 3: Private `G`-Neighborhood Clique-Untwisting & Twisted Matching-Complement Closure -/

/-- The private `G`-neighborhood of `v₀ ∈ J₀` inside `Y` (`y ∈ Y` whose unique `G`-neighbor in
`J₀` is `v₀`). -/
def privateBlockNeighbors {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y J₀ : Finset V) (v₀ : V) : Finset V :=
  Y.filter (fun y => G.Adj y v₀ ∧ ∀ x ∈ J₀.erase v₀, ¬ G.Adj y x)

/-- **Private `G`-Neighborhood Independence-Drop Lemma**:
For *any* graph `G`, independent set `J₀ ⊆ W`, vertex `v₀ ∈ J₀`, and disjoint subset `Y ⊆ W`
(`Disjoint Y J₀`), if `P = privateBlockNeighbors G Y J₀ v₀` is nonempty, then
`subIndepNum G P + J₀.card ≤ subIndepNum G W + 1` (because any independent set `I ⊆ P` coalesces
with `J₀.erase v₀` into an independent set of size `I.card + J₀.card - 1` in `W`). -/
theorem subIndepNum_privateBlockNeighbors_add_card_le
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W Y J₀ : Finset V} {v₀ : V}
    (hYW : Y ⊆ W) (hJ₀W : J₀ ⊆ W) (hdisj : Disjoint Y J₀)
    (hJ₀_ind : G.IsIndepSet (J₀ : Set V)) (hv₀ : v₀ ∈ J₀)
    (hne : (privateBlockNeighbors G Y J₀ v₀).Nonempty) :
    subIndepNum G (privateBlockNeighbors G Y J₀ v₀) + J₀.card ≤ subIndepNum G W + 1 := by
  let P := privateBlockNeighbors G Y J₀ v₀
  obtain ⟨I, hIP, hI_ind, hI_card⟩ := exists_isIndepSet_card_eq_subIndepNum G P
  have hPW : P ⊆ W := (Finset.filter_subset _ Y).trans hYW
  let J' := J₀.erase v₀
  have hdisj_IJ' : Disjoint I J' :=
    hdisj.mono (hIP.trans (Finset.filter_subset _ Y)) (Finset.erase_subset v₀ J₀)
  have hIJ'_sub : I ∪ J' ⊆ W :=
    Finset.union_subset (hIP.trans hPW) ((Finset.erase_subset v₀ J₀).trans hJ₀W)
  have hIJ'_ind : G.IsIndepSet ((I ∪ J' : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    rcases Finset.mem_union.mp ha with haI | haJ' <;>
      rcases Finset.mem_union.mp hb with hbI | hbJ'
    · exact hI_ind haI hbI hab hadj
    · exact (Finset.mem_filter.mp (hIP haI)).2.2 b hbJ' hadj
    · exact (Finset.mem_filter.mp (hIP hbI)).2.2 a haJ' hadj.symm
    · exact hJ₀_ind (Finset.erase_subset v₀ J₀ haJ') (Finset.erase_subset v₀ J₀ hbJ') hab hadj
  have hle_W : (I ∪ J').card ≤ subIndepNum G W :=
    card_le_subIndepNum_of_subset hIJ'_sub hIJ'_ind
  have hcard_union : (I ∪ J').card = I.card + J'.card := Finset.card_union_of_disjoint hdisj_IJ'
  have hcard_J' : J'.card + 1 = J₀.card := Finset.card_erase_add_one hv₀
  have hI_pos : 1 ≤ I.card := by
    rw [hI_card]
    exact one_le_subIndepNum hne
  dsimp only [P] at hI_card
  omega

/-- **Exact Clique Theorem on Private `G`-Neighborhoods of Maximum Independent Sets**:
Whenever `J₀ ⊆ W` is a **maximum** independent set of `W` (`J₀.card = subIndepNum G W`),
`insert v₀ (privateBlockNeighbors G Y J₀ v₀)` is an **exact clique in `G[W]`** for every `v₀ ∈ J₀`
(so `(privateBlockNeighbors G Y J₀ v₀).card + 1 ≤ subCliqueNum G W`). -/
theorem isClique_insert_privateBlockNeighbors_of_card_eq_subIndepNum
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W Y J₀ : Finset V} {v₀ : V}
    (hYW : Y ⊆ W) (hJ₀W : J₀ ⊆ W) (hdisj : Disjoint Y J₀)
    (hJ₀_ind : G.IsIndepSet (J₀ : Set V)) (hmax : J₀.card = subIndepNum G W) (hv₀ : v₀ ∈ J₀) :
    let P := privateBlockNeighbors G Y J₀ v₀
    G.IsClique ((insert v₀ P : Finset V) : Set V) ∧
    P.card + 1 ≤ subCliqueNum G W := by
  intro P
  have hv₀_not_P : v₀ ∉ P := fun h =>
    Finset.disjoint_left.mp hdisj ((Finset.filter_subset _ Y) h) hv₀
  have hcl : G.IsClique ((insert v₀ P : Finset V) : Set V) := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    rcases Finset.mem_insert.mp ha with rfl | haP <;>
      rcases Finset.mem_insert.mp hb with rfl | hbP
    · exact (hab rfl).elim
    · exact ((Finset.mem_filter.mp hbP).2.1).symm
    · exact (Finset.mem_filter.mp haP).2.1
    · by_contra hnot_ab
      -- `{a, b} ⊆ P` non-adjacent would force `subIndepNum G P ≥ 2`!
      have h2_ind : G.IsIndepSet (({a, b} : Finset V) : Set V) := by
        intro x hx y hy hxy hG
        rw [Finset.mem_coe] at hx hy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hxy rfl
        · rw [Finset.mem_singleton.mp hy'] at hG; exact hnot_ab hG
        · rw [Finset.mem_singleton.mp hx'] at hG; exact hnot_ab hG.symm
        · exact hxy ((Finset.mem_singleton.mp hx').trans (Finset.mem_singleton.mp hy').symm)
      have h2_sub : ({a, b} : Finset V) ⊆ P :=
        Finset.insert_subset haP (Finset.singleton_subset_iff.mpr hbP)
      have h2_card : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
      have h2_le : 2 ≤ subIndepNum G P := by
        rw [← h2_card]; exact card_le_subIndepNum_of_subset h2_sub h2_ind
      have hdrop := subIndepNum_privateBlockNeighbors_add_card_le
        G hYW hJ₀W hdisj hJ₀_ind hv₀ ⟨a, haP⟩
      dsimp only [P] at h2_le
      omega
  have hins_W : insert v₀ P ⊆ W :=
    Finset.insert_subset (hJ₀W hv₀) ((Finset.filter_subset _ Y).trans hYW)
  have hcard_cl : P.card + 1 ≤ subCliqueNum G W := by
    have h1 := card_le_subCliqueNum_of_subset hins_W hcl
    rwa [Finset.card_insert_of_notMem hv₀_not_P] at h1
  exact ⟨hcl, hcard_cl⟩

/-- **Private-Neighborhood Untwisting Independence-Drop & Clique Bound on Degree-`≤ 1` Zones**:
Let `J₀ ⊆ W` be a `k`-independent set (`1 ≤ k`) in `G`, and let `Y ⊆ W` (`Disjoint Y J₀`,
`Y.Nonempty`) be any vertex zone in which every `y ∈ Y` has at most `1` `G`-neighbor in `J₀`
(`∀ y ∈ Y, (J₀.filter (fun x => G.Adj y x)).card ≤ 1`, as on every clique or star of a twisted
partial-matching-complement gadget).
Then:
1. There exists a nonempty untwisted subzone `Z ⊆ Y` satisfying `Y.card ≤ (k + 1) * Z.card` and
   `subIndepNum G Z + k ≤ subIndepNum G W + 1`,
2. `Y.card ≤ (k + 1) * (subCliqueNum G W + 1) ^ (subIndepNum G W + 1 - k)`, **and**
3. Whenever `k = subIndepNum G W`, `Y.card + k ≤ k * subCliqueNum G W`. -/
theorem untwisting_indepDrop_and_cliqueBound_of_degreeOne_zone
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W Y J₀ : Finset V} {k : ℕ} (hk : 1 ≤ k)
    (hYW : Y ⊆ W) (hJ₀W : J₀ ⊆ W) (hdisj : Disjoint Y J₀) (hY_ne : Y.Nonempty)
    (hJ₀_ind : G.IsIndepSet (J₀ : Set V)) (hJ₀_card : J₀.card = k)
    (hdeg1 : ∀ y ∈ Y, (J₀.filter (fun x => G.Adj y x)).card ≤ 1) :
    (∃ Z ⊆ Y, Z.Nonempty ∧ Y.card ≤ (k + 1) * Z.card ∧
      subIndepNum G Z + k ≤ subIndepNum G W + 1) ∧
    Y.card ≤ (k + 1) * (subCliqueNum G W + 1) ^ (subIndepNum G W + 1 - k) ∧
    (k = subIndepNum G W → Y.card + k ≤ k * subCliqueNum G W) := by
  let Y₀ : Finset V := Y.filter (fun y => ∀ x ∈ J₀, ¬ G.Adj y x)
  have hY₀_sub : Y₀ ⊆ Y := Finset.filter_subset _ Y
  -- Exact partition `Y = Y₀ ∪ J₀.biUnion (privateBlockNeighbors G Y J₀)`
  have hdisj_P : (J₀ : Set V).PairwiseDisjoint (privateBlockNeighbors G Y J₀) := by
    intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (privateBlockNeighbors G Y J₀ v₁) (privateBlockNeighbors G Y J₀ v₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have hnot12 := (Finset.mem_filter.mp hy₁).2.2 v₂ (Finset.mem_erase.mpr ⟨hne.symm, hv₂⟩)
    exact hnot12 (Finset.mem_filter.mp hy₂).2.1
  have hdisj_Y₀_bi : Disjoint Y₀ (J₀.biUnion (privateBlockNeighbors G Y J₀)) := by
    rw [Finset.disjoint_left]
    intro y hy₀ hy_bi
    obtain ⟨v₀, hv₀, hyv₀⟩ := Finset.mem_biUnion.mp hy_bi
    exact (Finset.mem_filter.mp hy₀).2 v₀ hv₀ (Finset.mem_filter.mp hyv₀).2.1
  have hpart_eq : Y₀ ∪ J₀.biUnion (privateBlockNeighbors G Y J₀) = Y := by
    ext y
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (hy₀ | ⟨v₀, _, hyv₀⟩)
      · exact (Finset.mem_filter.mp hy₀).1
      · exact (Finset.mem_filter.mp hyv₀).1
    · intro hyY
      have hle1 := hdeg1 y hyY
      by_cases h0 : (J₀.filter (fun x => G.Adj y x)).card = 0
      · left
        rw [Finset.card_eq_zero] at h0
        refine Finset.mem_filter.mpr ⟨hyY, fun x hx hadj => ?_⟩
        have hmem : x ∈ J₀.filter (fun z => G.Adj y z) := Finset.mem_filter.mpr ⟨hx, hadj⟩
        rw [h0] at hmem
        exact Finset.notMem_empty x hmem
      · right
        have h1 : (J₀.filter (fun x => G.Adj y x)).card = 1 := by omega
        obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp h1
        have hv₀_in : v₀ ∈ J₀.filter (fun x => G.Adj y x) := by rw [hv₀_eq]; simp
        obtain ⟨hv₀J, hadj_v₀⟩ := Finset.mem_filter.mp hv₀_in
        refine ⟨v₀, hv₀J, Finset.mem_filter.mpr ⟨hyY, hadj_v₀, fun x hx hadj_x => ?_⟩⟩
        obtain ⟨hx_ne, hxJ⟩ := Finset.mem_erase.mp hx
        have hx_in : x ∈ J₀.filter (fun z => G.Adj y z) := Finset.mem_filter.mpr ⟨hxJ, hadj_x⟩
        rw [hv₀_eq] at hx_in
        exact hx_ne (Finset.mem_singleton.mp hx_in)
  have hcard_part :
      Y.card = Y₀.card + ∑ v₀ ∈ J₀, (privateBlockNeighbors G Y J₀ v₀).card := by
    calc
      Y.card = (Y₀ ∪ J₀.biUnion (privateBlockNeighbors G Y J₀)).card := by rw [hpart_eq]
      _ = Y₀.card + ∑ v₀ ∈ J₀, (privateBlockNeighbors G Y J₀ v₀).card := by
        rw [Finset.card_union_of_disjoint hdisj_Y₀_bi, Finset.card_biUnion hdisj_P]
  -- Independence drop on `Y₀` when nonempty
  have hY₀_drop : Y₀.Nonempty → subIndepNum G Y₀ + k ≤ subIndepNum G W := by
    intro _
    obtain ⟨I, hIY₀, hI_ind, hI_card⟩ := exists_isIndepSet_card_eq_subIndepNum G Y₀
    have hdisj_IJ₀ : Disjoint I J₀ := hdisj.mono (hIY₀.trans hY₀_sub) Subset.rfl
    have hIJ₀_sub : I ∪ J₀ ⊆ W :=
      Finset.union_subset ((hIY₀.trans hY₀_sub).trans hYW) hJ₀W
    have hIJ₀_ind : G.IsIndepSet ((I ∪ J₀ : Finset V) : Set V) := by
      intro a ha b hb hab hadj
      rcases Finset.mem_union.mp ha with haI | haJ <;>
        rcases Finset.mem_union.mp hb with hbI | hbJ
      · exact hI_ind haI hbI hab hadj
      · exact (Finset.mem_filter.mp (hIY₀ haI)).2 b hbJ hadj
      · exact (Finset.mem_filter.mp (hIY₀ hbI)).2 a haJ hadj.symm
      · exact hJ₀_ind haJ hbJ hab hadj
    have hle := card_le_subIndepNum_of_subset hIJ₀_sub hIJ₀_ind
    rw [Finset.card_union_of_disjoint hdisj_IJ₀, hI_card, hJ₀_card] at hle
    exact hle
  -- (1) Pigeonhole over `{Y₀} ∪ {privateBlockNeighbors G Y J₀ v₀ | v₀ ∈ J₀}`
  have h1 : ∃ Z ⊆ Y, Z.Nonempty ∧ Y.card ≤ (k + 1) * Z.card ∧
      subIndepNum G Z + k ≤ subIndepNum G W + 1 := by
    have hY_pos : 1 ≤ Y.card := hY_ne.card_pos
    by_cases hY₀_big : Y.card ≤ (k + 1) * Y₀.card
    · have hY₀_ne : Y₀.Nonempty := Finset.card_pos.mp (by
        by_contra h0; have hc0 : Y₀.card = 0 := by omega
        rw [hc0, mul_zero] at hY₀_big; omega)
      exact ⟨Y₀, hY₀_sub, hY₀_ne, hY₀_big, (hY₀_drop hY₀_ne).trans (Nat.le_succ _)⟩
    · have hex_v₀ : ∃ v₀ ∈ J₀, Y.card ≤ (k + 1) * (privateBlockNeighbors G Y J₀ v₀).card := by
        by_contra hnot
        push Not at hnot
        have hsum_lt :
            ∑ v₀ ∈ J₀, ((k + 1) * (privateBlockNeighbors G Y J₀ v₀).card + 1) ≤
            ∑ _v₀ ∈ J₀, Y.card :=
          Finset.sum_le_sum (fun v₀ hv₀ => hnot v₀ hv₀)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
          hJ₀_card] at hsum_lt
        simp only [smul_eq_mul, mul_one] at hsum_lt
        nlinarith
      obtain ⟨v₀, hv₀J, hv₀_big⟩ := hex_v₀
      have hP_ne : (privateBlockNeighbors G Y J₀ v₀).Nonempty := Finset.card_pos.mp (by
        by_contra h0
        have hc0 : (privateBlockNeighbors G Y J₀ v₀).card = 0 := by omega
        rw [hc0, mul_zero] at hv₀_big; omega)
      have hP_drop := subIndepNum_privateBlockNeighbors_add_card_le
        G hYW hJ₀W hdisj hJ₀_ind hv₀J hP_ne
      rw [hJ₀_card] at hP_drop
      exact ⟨privateBlockNeighbors G Y J₀ v₀, Finset.filter_subset _ Y, hP_ne, hv₀_big, hP_drop⟩
  -- (2) Ramsey clique bound on `Z ⊆ Y ⊆ W`
  rcases h1 with ⟨Z, hZY, hZ_ne, hY_le_Z, hZ_drop⟩
  have hZ_cl : subCliqueNum G Z ≤ subCliqueNum G W := subCliqueNum_mono (hZY.trans hYW)
  have hZ_ind_le : subIndepNum G Z ≤ subIndepNum G W + 1 - k := by omega
  have hZ_ramsey : Z.card ≤ (subCliqueNum G W + 1) ^ (subIndepNum G W + 1 - k) :=
    card_le_pow_subCliqueNum_add_one_of_subIndepNum_le G
      (subCliqueNum G W) (subIndepNum G W + 1 - k) hZ_cl hZ_ind_le
  have h2 : Y.card ≤ (k + 1) * (subCliqueNum G W + 1) ^ (subIndepNum G W + 1 - k) :=
    hY_le_Z.trans (Nat.mul_le_mul_left (k + 1) hZ_ramsey)
  -- (3) Exact linear clique bound when `k = subIndepNum G W`
  refine ⟨⟨Z, hZY, hZ_ne, hY_le_Z, hZ_drop⟩, h2, fun hk_max => ?_⟩
  have hY₀_empty : Y₀.card = 0 := by
    by_contra hne0
    have hY₀_ne : Y₀.Nonempty := Finset.card_pos.mp (by omega)
    have hdrop0 := hY₀_drop hY₀_ne
    have hpos0 : 1 ≤ subIndepNum G Y₀ := one_le_subIndepNum hY₀_ne
    omega
  have hsum_cl :
      (∑ v₀ ∈ J₀, ((privateBlockNeighbors G Y J₀ v₀).card + 1)) ≤
      ∑ _v₀ ∈ J₀, subCliqueNum G W := by
    refine Finset.sum_le_sum (fun v₀ hv₀ => ?_)
    exact (isClique_insert_privateBlockNeighbors_of_card_eq_subIndepNum
      G hYW hJ₀W hdisj hJ₀_ind (hJ₀_card.trans hk_max) hv₀).2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hJ₀_card,
    smul_eq_mul, smul_eq_mul, mul_one] at hsum_cl
  omega

/-- Quotient conflict graph of non-complete pairs across a block family `J : Fin T → Finset V`. -/
def matchingConflictGraph {V : Type*} (G : SimpleGraph V) {T : ℕ} (J : Fin T → Finset V) :
    SimpleGraph (Fin T) where
  Adj u v := u ≠ v ∧ ¬ IsCompletePair G (J u) (J v)
  symm := ⟨fun _ _ ⟨hne, hnot⟩ =>
    ⟨hne.symm, fun hcp => hnot ⟨hcp.1.symm, fun x hx y hy => (hcp.2 y hy x hx).symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Induced-`C_4`-Freeness of Twisted Partial-Matching-Complement Conflict Graphs**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, and let `J : Fin T → Finset V` be pairwise-disjoint
`k`-independent sets in `W` (`4 ≤ k`, `subIndepNum G W + 2 ≤ 2 * k`) such that every non-complete
block pair `(J u, J v)` (`u ≠ v`) is a partial matching of `G`-edges (per-vertex `G`-degree `≤ 1`
on both sides).
Then `matchingConflictGraph G J` is unconditionally **`InducedFree (cycleGraph 4)`**! -/
theorem inducedFree_cycleGraph_four_of_matchingComplement_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} {T k : ℕ} (hk : 4 ≤ k)
    (hnear : subIndepNum G W + 2 ≤ 2 * k)
    (J : Fin T → Finset V)
    (hJW : ∀ t : Fin T, J t ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hcard : ∀ t : Fin T, (J t).card = k)
    (hmatch : ∀ u v : Fin T, u ≠ v → ¬ IsCompletePair G (J u) (J v) →
      (∀ x ∈ J u, ((J v).filter (fun y => G.Adj x y)).card ≤ 1) ∧
      (∀ y ∈ J v, ((J u).filter (fun x => G.Adj y x)).card ≤ 1)) :
    InducedFree (cycleGraph 4) (matchingConflictGraph G J) := by
  let F₀ := matchingConflictGraph G J
  refine ⟨fun emb => ?_⟩
  let u₀ := emb 0; let u₁ := emb 1; let u₂ := emb 2; let u₃ := emb 3
  have hne : ∀ (i j : Fin 4), i ≠ j → emb i ≠ emb j :=
    fun i j h heq => h (emb.injective heq)
  -- Diagonals `(0, 2)` and `(1, 3)` are non-edges of `cycleGraph 4`, hence complete pairs in `G`!
  have hnot_F02 : ¬ F₀.Adj u₀ u₂ := fun h =>
    (by decide : ¬ (cycleGraph 4).Adj 0 2) (emb.map_adj_iff.mp h)
  have hnot_F13 : ¬ F₀.Adj u₁ u₃ := fun h =>
    (by decide : ¬ (cycleGraph 4).Adj 1 3) (emb.map_adj_iff.mp h)
  have hcomp₀₂ : IsCompletePair G (J u₀) (J u₂) := by
    by_contra hnc; exact hnot_F02 ⟨hne 0 2 (by decide), hnc⟩
  have hcomp₁₃ : IsCompletePair G (J u₁) (J u₃) := by
    by_contra hnc; exact hnot_F13 ⟨hne 1 3 (by decide), hnc⟩
  -- Cycle edges `(0, 1), (1, 2), (2, 3), (0, 3)` are edges of `F₀`, hence partial matchings in `G`!
  have hF01 : F₀.Adj u₀ u₁ := emb.map_adj_iff.mpr (by decide)
  have hF12 : F₀.Adj u₁ u₂ := emb.map_adj_iff.mpr (by decide)
  have hF23 : F₀.Adj u₂ u₃ := emb.map_adj_iff.mpr (by decide)
  have hF03 : F₀.Adj u₀ u₃ := emb.map_adj_iff.mpr (by decide)
  have hm01 := hmatch u₀ u₁ hF01.1 hF01.2
  have hm12 := hmatch u₁ u₂ hF12.1 hF12.2
  have hm23 := hmatch u₂ u₃ hF23.1 hF23.2
  have hm03 := hmatch u₀ u₃ hF03.1 hF03.2
  -- Show `(J u₀, J u₃)` has at least 2 `G`-edges (since `subIndepNum G W + 2 ≤ 2 * k`)
  have h2_edges : 2 ≤ bipEdges G (J u₀) (J u₃) := by
    by_contra hlt2
    let A₀_iso := (J u₀).filter (fun x => ((J u₃).filter (fun y => G.Adj x y)).card = 0)
    let A₀_hit := (J u₀).filter (fun x => ¬ (((J u₃).filter (fun y => G.Adj x y)).card = 0))
    have hpart : A₀_iso.card + A₀_hit.card = k := by
      rw [← hcard u₀]; exact Finset.card_filter_add_card_filter_not _
    have hhit_le : A₀_hit.card ≤ bipEdges G (J u₀) (J u₃) := by
      dsimp only [bipEdges]
      calc
        A₀_hit.card = ∑ _x ∈ A₀_hit, 1 := by simp
        _ ≤ ∑ x ∈ A₀_hit, ((J u₃).filter (fun y => G.Adj x y)).card := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            have := (Finset.mem_filter.mp hx).2; omega
        _ ≤ ∑ x ∈ J u₀, ((J u₃).filter (fun y => G.Adj x y)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ (J u₀))
    have hiso_ge : k - 1 ≤ A₀_iso.card := by omega
    have hdisj_03 : Disjoint A₀_iso (J u₃) :=
      (hdisj (Finset.mem_univ u₀) (Finset.mem_univ u₃) hF03.1).mono
        (Finset.filter_subset _ (J u₀)) Subset.rfl
    have hsub_W : A₀_iso ∪ J u₃ ⊆ W :=
      Finset.union_subset ((Finset.filter_subset _ (J u₀)).trans (hJW u₀)) (hJW u₃)
    have hind_03 : G.IsIndepSet ((A₀_iso ∪ J u₃ : Finset V) : Set V) := by
      intro a ha b hb hab hadj
      rcases Finset.mem_union.mp ha with ha0 | ha3 <;>
        rcases Finset.mem_union.mp hb with hb0 | hb3
      · exact hind u₀ (Finset.filter_subset _ (J u₀) ha0) (Finset.filter_subset _ (J u₀) hb0) hab hadj
      · have h0 := Finset.card_eq_zero.mp (Finset.mem_filter.mp ha0).2
        have hmem : b ∈ (J u₃).filter (fun y => G.Adj a y) := Finset.mem_filter.mpr ⟨hb3, hadj⟩
        rw [h0] at hmem; exact Finset.notMem_empty b hmem
      · have h0 := Finset.card_eq_zero.mp (Finset.mem_filter.mp hb0).2
        have hmem : a ∈ (J u₃).filter (fun y => G.Adj b y) := Finset.mem_filter.mpr ⟨ha3, hadj.symm⟩
        rw [h0] at hmem; exact Finset.notMem_empty a hmem
      · exact hind u₃ ha3 hb3 hab hadj
    have hle_α := card_le_subIndepNum_of_subset hsub_W hind_03
    rw [Finset.card_union_of_disjoint hdisj_03, hcard u₃] at hle_α
    omega
  -- Since each `x ∈ J u₀` contributes `≤ 1` to `bipEdges G (J u₀) (J u₃)`, at least two distinct
  -- vertices `x₀ ≠ x'₀ ∈ J u₀` have `G`-neighbors `y'₃, y₃ ∈ J u₃`!
  let A₀_hit := (J u₀).filter (fun x => 1 ≤ ((J u₃).filter (fun y => G.Adj x y)).card)
  have hhit_ge2 : 2 ≤ A₀_hit.card := by
    have hle_hit : bipEdges G (J u₀) (J u₃) ≤ A₀_hit.card := by
      dsimp only [bipEdges]
      rw [← Finset.sum_filter_add_sum_filter_not (J u₀)
        (fun x => 1 ≤ ((J u₃).filter (fun y => G.Adj x y)).card)]
      have hzero : (∑ x ∈ (J u₀).filter
          (fun x => ¬ (1 ≤ ((J u₃).filter (fun y => G.Adj x y)).card)),
          ((J u₃).filter (fun y => G.Adj x y)).card) = 0 := by
        refine Finset.sum_eq_zero (fun x hx => ?_)
        have := (Finset.mem_filter.mp hx).2; omega
      rw [hzero, add_zero]
      calc
        (∑ x ∈ A₀_hit, ((J u₃).filter (fun y => G.Adj x y)).card)
            ≤ ∑ _x ∈ A₀_hit, 1 :=
              Finset.sum_le_sum (fun x hx => hm03.1 x (Finset.mem_filter.mp hx).1)
        _ = A₀_hit.card := by simp
    omega
  obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := Finset.exists_subset_card_eq hhit_ge2
  obtain ⟨x₀, x'₀, hx_ne, hS₂_eq⟩ := Finset.card_eq_two.mp hS₂_card
  have hx₀_hit : x₀ ∈ A₀_hit := hS₂_sub (by rw [hS₂_eq]; simp)
  have hx'₀_hit : x'₀ ∈ A₀_hit := hS₂_sub (by rw [hS₂_eq]; simp)
  have hx₀J : x₀ ∈ J u₀ := (Finset.mem_filter.mp hx₀_hit).1
  have hx'₀J : x'₀ ∈ J u₀ := (Finset.mem_filter.mp hx'₀_hit).1
  obtain ⟨y'₃, hy'₃_in⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hx₀_hit).2
  obtain ⟨y₃, hy₃_in⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hx'₀_hit).2
  obtain ⟨hy'₃J, hadj_x₀_y'₃⟩ := Finset.mem_filter.mp hy'₃_in
  obtain ⟨hy₃J, hadj_x'₀_y₃⟩ := Finset.mem_filter.mp hy₃_in
  -- Because max `G`-degree is `≤ 1` on both sides of `(J u₀, J u₃)`, `(x₀, y₃), (x'₀, y'₃)` is an
  -- induced `2K_2` of non-edges!
  have hy_ne : y₃ ≠ y'₃ := by
    intro heq
    subst heq
    have hsub : ({x₀, x'₀} : Finset V) ⊆ (J u₀).filter (fun x => G.Adj y₃ x) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨hx₀J, hadj_x₀_y'₃.symm⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_filter.mpr ⟨hx'₀J, hadj_x'₀_y₃.symm⟩
    have h2 := (Finset.card_pair hx_ne).symm ▸ Finset.card_le_card hsub
    have h1 := hm03.2 y₃ hy'₃J
    omega
  have hnot_x₀_y₃ : ¬ G.Adj x₀ y₃ := by
    intro hadj
    have hsub : ({y₃, y'₃} : Finset V) ⊆ (J u₃).filter (fun y => G.Adj x₀ y) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨hy₃J, hadj⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_filter.mpr ⟨hy'₃J, hadj_x₀_y'₃⟩
    have h2 := (Finset.card_pair hy_ne).symm ▸ Finset.card_le_card hsub
    have h1 := hm03.1 x₀ hx₀J
    omega
  have hnot_x'₀_y'₃ : ¬ G.Adj x'₀ y'₃ := by
    intro hadj
    have hsub : ({y₃, y'₃} : Finset V) ⊆ (J u₃).filter (fun y => G.Adj x'₀ y) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨hy₃J, hadj_x'₀_y₃⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_filter.mpr ⟨hy'₃J, hadj⟩
    have h2 := (Finset.card_pair hy_ne).symm ▸ Finset.card_le_card hsub
    have h1 := hm03.1 x'₀ hx'₀J
    omega
  -- Transfer to `X₁ × Y₂ ⊆ J u₁ × J u₂` via `fourBlock_c4_completePair_transfer`!
  have hdisj₁₂ : Disjoint (J u₁) (J u₂) :=
    hdisj (Finset.mem_univ u₁) (Finset.mem_univ u₂) hF12.1
  have hcomp_XY := fourBlock_c4_completePair_transfer_of_inducedFree_cycleGraph_six
    hfree hdisj₁₂ (hind u₀) (hind u₃) hcomp₀₂ hcomp₁₃
    hx₀J hx'₀J hy₃J hy'₃J hnot_x₀_y₃ hnot_x'₀_y'₃ hadj_x₀_y'₃ hadj_x'₀_y₃
  let X₁ := (J u₁).filter (fun x => ¬ G.Adj x x₀ ∧ ¬ G.Adj x x'₀)
  let Y₂ := (J u₂).filter (fun y => ¬ G.Adj y y₃ ∧ ¬ G.Adj y y'₃)
  have hX₁_ge2 : 2 ≤ X₁.card := by
    let Del₁ := (J u₁).filter (fun x => ¬ (¬ G.Adj x x₀ ∧ ¬ G.Adj x x'₀))
    have hpart₁ : X₁.card + Del₁.card = k := by
      rw [← hcard u₁]; exact Finset.card_filter_add_card_filter_not _
    have hDel₁_sub :
        Del₁ ⊆ ((J u₁).filter (fun x => G.Adj x₀ x)) ∪ ((J u₁).filter (fun x => G.Adj x'₀ x)) := by
      intro x hx
      obtain ⟨hx1, hnot_both⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : G.Adj x x₀
      · exact Or.inl ⟨hx1, h1.symm⟩
      · have h2 : G.Adj x x'₀ := by tauto
        exact Or.inr ⟨hx1, h2.symm⟩
    have hDel₁_le2 : Del₁.card ≤ 2 := by
      calc
        Del₁.card ≤ ((J u₁).filter (fun x => G.Adj x₀ x)).card +
            ((J u₁).filter (fun x => G.Adj x'₀ x)).card :=
          (Finset.card_le_card hDel₁_sub).trans (Finset.card_union_le _ _)
        _ ≤ 1 + 1 := Nat.add_le_add (hm01.1 x₀ hx₀J) (hm01.1 x'₀ hx'₀J)
        _ = 2 := rfl
    omega
  have hY₂_ge2 : 2 ≤ Y₂.card := by
    let Del₂ := (J u₂).filter (fun y => ¬ (¬ G.Adj y y₃ ∧ ¬ G.Adj y y'₃))
    have hpart₂ : Y₂.card + Del₂.card = k := by
      rw [← hcard u₂]; exact Finset.card_filter_add_card_filter_not _
    have hDel₂_sub :
        Del₂ ⊆ ((J u₂).filter (fun y => G.Adj y₃ y)) ∪ ((J u₂).filter (fun y => G.Adj y'₃ y)) := by
      intro y hy
      obtain ⟨hy2, hnot_both⟩ := Finset.mem_filter.mp hy
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : G.Adj y y₃
      · exact Or.inl ⟨hy2, h1.symm⟩
      · have h2 : G.Adj y y'₃ := by tauto
        exact Or.inr ⟨hy2, h2.symm⟩
    have hDel₂_le2 : Del₂.card ≤ 2 := by
      calc
        Del₂.card ≤ ((J u₂).filter (fun y => G.Adj y₃ y)).card +
            ((J u₂).filter (fun y => G.Adj y'₃ y)).card :=
          (Finset.card_le_card hDel₂_sub).trans (Finset.card_union_le _ _)
        _ ≤ 1 + 1 := Nat.add_le_add (hm23.2 y₃ hy₃J) (hm23.2 y'₃ hy'₃J)
        _ = 2 := rfl
    omega
  obtain ⟨a₁, ha₁X⟩ := Finset.card_pos.mp (by omega : 0 < X₁.card)
  have hY₂_sub : Y₂ ⊆ (J u₂).filter (fun y => G.Adj a₁ y) := by
    intro y hyY
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyY).1, hcomp_XY.2 a₁ ha₁X y hyY⟩
  have h2_le_deg := hY₂_ge2.trans (Finset.card_le_card hY₂_sub)
  have h1_ge_deg := hm12.1 a₁ (Finset.mem_filter.mp ha₁X).1
  omega

/-- **Complete Structural Resolution of Twisted Matching-Complement Block Systems**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, and let `J : Fin T → Finset V` (`1 ≤ T`, `4 ≤ k`,
`subIndepNum G W + 2 ≤ 2 * k`) be pairwise-disjoint `k`-independent sets in `W` where every
non-complete block pair is a partial matching of `G`-edges.
Let `F₀ = matchingConflictGraph G J`. Then:
1. `InducedFree (cycleGraph 4) F₀`,
2. `2 * T ≤ subCliqueNum G W * (subCliqueNum G W + 1) * subCliqueNum F₀ Finset.univ`,
3. `2 * T ≤ subCliqueNum G W * (subCliqueNum G W + 1) *
     (2 * (subCliqueNum G W + 1) ^ (subIndepNum G W + 1 - k) + 1)`, **and**
4. Whenever `k = subIndepNum G W`, **`2 * T ≤ subCliqueNum G W * (subCliqueNum G W + 1) ^ 2`**
   (unconditional cubic clique bound regardless of holonomy twisting!). -/
theorem clique_or_indepDrop_of_matchingComplement_blockSystem_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} {T k : ℕ} (hT : 1 ≤ T) (hk : 4 ≤ k)
    (hnear : subIndepNum G W + 2 ≤ 2 * k)
    (J : Fin T → Finset V)
    (hJW : ∀ t : Fin T, J t ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hcard : ∀ t : Fin T, (J t).card = k)
    (hmatch : ∀ u v : Fin T, u ≠ v → ¬ IsCompletePair G (J u) (J v) →
      (∀ x ∈ J u, ((J v).filter (fun y => G.Adj x y)).card ≤ 1) ∧
      (∀ y ∈ J v, ((J u).filter (fun x => G.Adj y x)).card ≤ 1)) :
    let F₀ := matchingConflictGraph G J
    InducedFree (cycleGraph 4) F₀ ∧
    2 * T ≤ subCliqueNum G W * (subCliqueNum G W + 1) *
      @subCliqueNum (Fin T) F₀ Finset.univ ∧
    2 * T ≤ subCliqueNum G W * (subCliqueNum G W + 1) *
      (2 * (subCliqueNum G W + 1) ^ (subIndepNum G W + 1 - k) + 1) ∧
    (k = subIndepNum G W → 2 * T ≤ subCliqueNum G W * (subCliqueNum G W + 1) ^ 2) := by
  classical
  intro F₀
  have hfree4 : InducedFree (cycleGraph 4) F₀ :=
    inducedFree_cycleGraph_four_of_matchingComplement_of_inducedFree_cycleGraph_six
      hfree hk hnear J hJW hdisj hind hcard hmatch
  have hfree4_univ : InducedFree (cycleGraph 4) (induceFinGraph F₀ (Finset.univ : Finset (Fin T))) :=
    (inducedFree_induceFinGraph_univ_iff (cycleGraph 4) F₀).mpr hfree4
  have hwagon := @two_mul_card_le_subIndepNum_mul_succ_mul_subCliqueNum_of_inducedFree_cycleGraph_four
    (Fin T) _ F₀ _ (Finset.univ : Finset (Fin T)) hfree4_univ
  rw [Finset.card_univ, Fintype.card_fin] at hwagon
  -- Any independent set `I_F` of `F₀` lifts to a clique of size `|I_F|` in `G[W]`!
  have hαF_le_ωG : @subIndepNum (Fin T) F₀ Finset.univ ≤ subCliqueNum G W := by
    obtain ⟨I_F, _, hIF_ind, hIF_card⟩ :=
      @exists_isIndepSet_card_eq_subIndepNum (Fin T) F₀ Finset.univ
    have hJ_ne : ∀ t : Fin T, (J t).Nonempty :=
      fun t => Finset.card_pos.mp (by rw [hcard t]; omega)
    let τ : Fin T → V := fun t => Classical.choose (hJ_ne t)
    have hτ_mem : ∀ t : Fin T, τ t ∈ J t := fun t => Classical.choose_spec (hJ_ne t)
    have hτ_inj : Function.Injective τ := by
      intro t₁ t₂ heq
      by_contra hne_t
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_univ t₁) (Finset.mem_univ t₂) hne_t) (hτ_mem t₁) (heq ▸ hτ_mem t₂)
    let C_G : Finset V := I_F.image τ
    have hCG_sub : C_G ⊆ W := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      exact hJW t (hτ_mem t)
    have hCG_cl : G.IsClique (C_G : Set V) := by
      intro x hx y hy hxy
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hy
      have ht_ne : t₁ ≠ t₂ := fun h => hxy (congrArg τ h)
      have hnot_F : ¬ F₀.Adj t₁ t₂ := hIF_ind ht₁ ht₂ ht_ne
      have hcp : IsCompletePair G (J t₁) (J t₂) := by
        by_contra hnc; exact hnot_F ⟨ht_ne, hnc⟩
      exact hcp.2 (τ t₁) (hτ_mem t₁) (τ t₂) (hτ_mem t₂)
    have hCG_card : C_G.card = I_F.card := Finset.card_image_of_injective I_F hτ_inj
    rw [← hIF_card, ← hCG_card]
    exact card_le_subCliqueNum_of_subset hCG_sub hCG_cl
  have h2T_base : 2 * T ≤ subCliqueNum G W * (subCliqueNum G W + 1) *
      @subCliqueNum (Fin T) F₀ Finset.univ := by
    refine hwagon.trans ?_
    refine Nat.mul_le_mul_right _ ?_
    exact Nat.mul_le_mul hαF_le_ωG (Nat.add_le_add_right hαF_le_ωG 1)
  -- Untwist a maximum clique `S_F` of `F₀`!
  obtain ⟨S_F, _, hSF_cl, hSF_card⟩ :=
    @exists_isClique_card_eq_subCliqueNum (Fin T) F₀ Finset.univ
  have hωF_pos : 1 ≤ @subCliqueNum (Fin T) F₀ Finset.univ :=
    @one_le_subCliqueNum (Fin T) F₀ _ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩)
  by_cases hωF_ge2 : 2 ≤ @subCliqueNum (Fin T) F₀ Finset.univ
  · have hSF_ne : S_F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u₀, hu₀S⟩ := hSF_ne
    let S' := S_F.erase u₀
    have hS'_card : S'.card + 1 = @subCliqueNum (Fin T) F₀ Finset.univ := by
      dsimp only [S']; rw [Finset.card_erase_add_one hu₀S, hSF_card]
    let Y : Finset V := S'.biUnion J
    have hYW : Y ⊆ W := Finset.biUnion_subset.mpr (fun t _ => hJW t)
    have hdisj_YJ₀ : Disjoint Y (J u₀) := by
      rw [Finset.disjoint_left]
      intro y hyY hy0
      obtain ⟨t, htS', hyt⟩ := Finset.mem_biUnion.mp hyY
      have ht_ne : t ≠ u₀ := (Finset.mem_erase.mp htS').1
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_univ t) (Finset.mem_univ u₀) ht_ne) hyt hy0
    have hdisj_S' : (S' : Set (Fin T)).PairwiseDisjoint J :=
      fun a _ b _ hab => hdisj (Finset.mem_univ a) (Finset.mem_univ b) hab
    have hY_card : Y.card = S'.card * k := by
      dsimp only [Y]
      rw [Finset.card_biUnion hdisj_S']
      calc
        (∑ t ∈ S', (J t).card) = ∑ _t ∈ S', k := Finset.sum_congr rfl (fun t _ => hcard t)
        _ = S'.card * k := by rw [Finset.sum_const, smul_eq_mul]
    have hY_ne : Y.Nonempty := Finset.card_pos.mp (by
      have : 1 ≤ S'.card := by omega
      nlinarith)
    have hdeg1 : ∀ y ∈ Y, ((J u₀).filter (fun x => G.Adj y x)).card ≤ 1 := by
      intro y hyY
      obtain ⟨t, htS', hyt⟩ := Finset.mem_biUnion.mp hyY
      obtain ⟨ht_ne, htS⟩ := Finset.mem_erase.mp htS'
      have hFt : F₀.Adj u₀ t := hSF_cl hu₀S htS ht_ne.symm
      exact (hmatch u₀ t hFt.1 hFt.2).2 y hyt
    obtain ⟨_, hY_ramsey, hY_max⟩ :=
      untwisting_indepDrop_and_cliqueBound_of_degreeOne_zone
        G (by omega : 1 ≤ k) hYW (hJW u₀) hdisj_YJ₀ hY_ne (hind u₀) (hcard u₀) hdeg1
    rw [hY_card] at hY_ramsey hY_max
    have hωF_ramsey :
        @subCliqueNum (Fin T) F₀ Finset.univ ≤
          2 * (subCliqueNum G W + 1) ^ (subIndepNum G W + 1 - k) + 1 := by
      have hk1_le : k + 1 ≤ 2 * k := by omega
      have hmul_k : S'.card * k ≤ 2 * k * (subCliqueNum G W + 1) ^ (subIndepNum G W + 1 - k) := by
        calc
          S'.card * k ≤ (k + 1) * (subCliqueNum G W + 1) ^ (subIndepNum G W + 1 - k) := hY_ramsey
          _ ≤ (2 * k) * (subCliqueNum G W + 1) ^ (subIndepNum G W + 1 - k) :=
              Nat.mul_le_mul_right _ hk1_le
      have hS'_le : S'.card ≤ 2 * (subCliqueNum G W + 1) ^ (subIndepNum G W + 1 - k) := by
        have hrew : 2 * k * (subCliqueNum G W + 1) ^ (subIndepNum G W + 1 - k) =
            (2 * (subCliqueNum G W + 1) ^ (subIndepNum G W + 1 - k)) * k := by ring
        rw [hrew] at hmul_k
        exact Nat.le_of_mul_le_mul_right hmul_k (by omega : 0 < k)
      omega
    refine ⟨hfree4, h2T_base,
      h2T_base.trans (Nat.mul_le_mul_left _ hωF_ramsey), fun hk_max => ?_⟩
    have hωF_max : @subCliqueNum (Fin T) F₀ Finset.univ ≤ subCliqueNum G W + 1 := by
      have hlin := hY_max hk_max
      have hrew : (S'.card + 1) * k ≤ subCliqueNum G W * k := by linarith
      have := Nat.le_of_mul_le_mul_right hrew (by omega : 0 < k)
      omega
    calc
      2 * T ≤ subCliqueNum G W * (subCliqueNum G W + 1) *
          @subCliqueNum (Fin T) F₀ Finset.univ := h2T_base
      _ ≤ subCliqueNum G W * (subCliqueNum G W + 1) * (subCliqueNum G W + 1) :=
          Nat.mul_le_mul_left _ hωF_max
      _ = subCliqueNum G W * (subCliqueNum G W + 1) ^ 2 := by ring
  · have hωF_eq1 : @subCliqueNum (Fin T) F₀ Finset.univ = 1 := by omega
    refine ⟨hfree4, h2T_base, ?_, fun _ => ?_⟩
    · refine h2T_base.trans (Nat.mul_le_mul_left _ ?_)
      rw [hωF_eq1]; omega
    · refine h2T_base.trans ?_
      rw [hωF_eq1]
      have h1 : 1 ≤ subCliqueNum G W + 1 := by omega
      calc
        subCliqueNum G W * (subCliqueNum G W + 1) * 1
            ≤ subCliqueNum G W * (subCliqueNum G W + 1) * (subCliqueNum G W + 1) :=
              Nat.mul_le_mul_left _ h1
        _ = subCliqueNum G W * (subCliqueNum G W + 1) ^ 2 := by ring

/-- **Converse Girth-`≥ 5` Twisted Matching-Complement `C_6`-Freeness Theorem**:
Whenever `F₀ : SimpleGraph (Fin T)` is **triangle-free** (`∀ u v w, ¬ (F₀.Adj u v ∧ F₀.Adj v w ∧ F₀.Adj u w)`)
and **`InducedFree (cycleGraph 4) F₀`** (i.e., `F₀` has girth `≥ 5`), **every** partial-matching-complement
graph `G` over `F₀` (equipped with a block projection `blk : V → Fin T` where same-block vertices are
non-adjacent in `G`, distinct non-`F₀`-adjacent blocks are complete in `G`, and `F₀`-adjacent blocks
have per-vertex `G`-degree `≤ 1`) is unconditionally **`InducedFree (cycleGraph 6)`** — regardless of
holonomy twisting! -/
theorem inducedFree_cycleGraph_six_of_triangleFree_c4Free_matchingComplement
    {V : Type*} {T : ℕ} (F₀ : SimpleGraph (Fin T)) (G : SimpleGraph V) (blk : V → Fin T)
    (htriFree : ∀ u v w : Fin T, ¬ (F₀.Adj u v ∧ F₀.Adj v w ∧ F₀.Adj u w))
    (hc4Free : InducedFree (cycleGraph 4) F₀)
    (hblk_ind : ∀ x y : V, blk x = blk y → ¬ G.Adj x y)
    (hblk_comp : ∀ x y : V, blk x ≠ blk y → ¬ F₀.Adj (blk x) (blk y) → G.Adj x y)
    (hblk_match : ∀ x y₁ y₂ : V, F₀.Adj (blk x) (blk y₁) → blk y₁ = blk y₂ →
      G.Adj x y₁ → G.Adj x y₂ → y₁ = y₂) :
    InducedFree (cycleGraph 6) G := by
  refine ⟨fun emb => ?_⟩
  let b : Fin 6 → Fin T := fun i => blk (emb i)
  have hemb_ne : ∀ (i j : Fin 6), i ≠ j → emb i ≠ emb j :=
    fun i j h heq => h (emb.injective heq)
  have hG_adj : ∀ (i j : Fin 6), (cycleGraph 6).Adj i j → G.Adj (emb i) (emb j) :=
    fun i j h => emb.map_adj_iff.mpr h
  have hG_nadj : ∀ (i j : Fin 6), ¬ (cycleGraph 6).Adj i j → ¬ G.Adj (emb i) (emb j) :=
    fun i j h hG => h (emb.map_adj_iff.mp hG)
  -- Non-adjacent vertices in `G` lie either in the same block or in `F₀`-adjacent blocks!
  have hnadj_blk : ∀ (i j : Fin 6), ¬ (cycleGraph 6).Adj i j →
      b i = b j ∨ F₀.Adj (b i) (b j) := by
    intro i j hn
    by_cases hbeq : b i = b j
    · exact Or.inl hbeq
    · right
      by_contra hnotF
      exact hG_nadj i j hn (hblk_comp (emb i) (emb j) hbeq hnotF)
  -- Key symmetry lemma: if `b i₀ = b i₂` (two vertices at `C_6`-distance 2 share a block),
  -- we force an induced `C_4` in `F₀`!
  have hkill_dist2 : ∀ (i₀ i₁ i₂ i₃ i₄ i₅ : Fin 6),
      i₀ ≠ i₂ → i₃ ≠ i₅ →
      (cycleGraph 6).Adj i₀ i₁ → (cycleGraph 6).Adj i₁ i₂ →
      (cycleGraph 6).Adj i₃ i₄ → (cycleGraph 6).Adj i₄ i₅ → (cycleGraph 6).Adj i₅ i₀ →
      ¬ (cycleGraph 6).Adj i₀ i₃ → ¬ (cycleGraph 6).Adj i₀ i₄ →
      ¬ (cycleGraph 6).Adj i₁ i₃ → ¬ (cycleGraph 6).Adj i₁ i₄ → ¬ (cycleGraph 6).Adj i₁ i₅ →
      ¬ (cycleGraph 6).Adj i₂ i₅ → ¬ (cycleGraph 6).Adj i₃ i₅ →
      b i₀ = b i₂ → False := by
    intro i₀ i₁ i₂ i₃ i₄ i₅ h02_ne h35_ne ha01 ha12 ha34 ha45 ha50
      hn03 hn04 hn13 hn14 hn15 hn25 hn35 hb02
    let u₀ := b i₀
    -- `emb i₁` is adjacent in `G` to BOTH `emb i₀` and `emb i₂` in block `u₀`!
    have hb1_ne_u₀ : b i₁ ≠ u₀ :=
      fun h => hblk_ind (emb i₀) (emb i₁) h.symm (hG_adj i₀ i₁ ha01)
    have hnot_F_1_u₀ : ¬ F₀.Adj (b i₁) u₀ := by
      intro hF
      have heq_02 := hblk_match (emb i₁) (emb i₀) (emb i₂) hF hb02
        (hG_adj i₀ i₁ ha01).symm (hG_adj i₁ i₂ ha12)
      exact hemb_ne i₀ i₂ h02_ne heq_02
    have hnot_F_u₀_1 : ¬ F₀.Adj u₀ (b i₁) := fun h => hnot_F_1_u₀ h.symm
    -- Hence block `u₀` and block `b i₁` are complete in `G`, forcing `b i₃ ≠ b i₁` and `b i₅ ≠ b i₁`!
    have hb3_ne_b1 : b i₃ ≠ b i₁ := fun h =>
      hG_nadj i₀ i₃ hn03 (hblk_comp (emb i₀) (emb i₃)
        (fun heq => hb1_ne_u₀ (h.symm.trans heq.symm))
        (fun hF => hnot_F_u₀_1 (h ▸ hF)))
    have hb5_ne_b1 : b i₅ ≠ b i₁ := fun h =>
      hG_nadj i₂ i₅ hn25 (hblk_comp (emb i₂) (emb i₅)
        (fun heq => hb1_ne_u₀ (h.symm.trans (hb02.trans heq).symm))
        (fun hF => hnot_F_u₀_1 (by dsimp only [u₀]; rwa [hb02, ← h])))
    have hF_1_3 : F₀.Adj (b i₁) (b i₃) :=
      (hnadj_blk i₁ i₃ hn13).resolve_left hb3_ne_b1.symm
    have hF_1_5 : F₀.Adj (b i₁) (b i₅) :=
      (hnadj_blk i₁ i₅ hn15).resolve_left hb5_ne_b1.symm
    have hb35 : b i₃ = b i₅ :=
      (hnadj_blk i₃ i₅ hn35).resolve_right
        (fun hF35 => htriFree (b i₁) (b i₃) (b i₅) ⟨hF_1_3, hF35, hF_1_5⟩)
    let v₀ := b i₃
    have hv₀_ne_b1 : v₀ ≠ b i₁ := hb3_ne_b1
    -- Now `emb i₄` is adjacent in `G` to BOTH `emb i₃` and `emb i₅` in block `v₀`!
    have hb4_ne_v₀ : b i₄ ≠ v₀ :=
      fun h => hblk_ind (emb i₃) (emb i₄) h.symm (hG_adj i₃ i₄ ha34)
    have hnot_F_4_v₀ : ¬ F₀.Adj (b i₄) v₀ := by
      intro hF
      have heq_35 := hblk_match (emb i₄) (emb i₃) (emb i₅) hF hb35
        (hG_adj i₃ i₄ ha34).symm (hG_adj i₄ i₅ ha45)
      exact hemb_ne i₃ i₅ h35_ne heq_35
    have hnot_F_v₀_4 : ¬ F₀.Adj v₀ (b i₄) := fun h => hnot_F_4_v₀ h.symm
    have hu₀_ne_v₀ : u₀ ≠ v₀ := fun h =>
      hblk_ind (emb i₅) (emb i₀) (hb35.symm.trans h.symm) (hG_adj i₅ i₀ ha50)
    have hF_u₀_v₀ : F₀.Adj u₀ v₀ := (hnadj_blk i₀ i₃ hn03).resolve_left hu₀_ne_v₀
    have hb4_ne_u₀ : b i₄ ≠ u₀ := fun h =>
      hG_nadj i₁ i₄ hn14 (hblk_comp (emb i₁) (emb i₄)
        (fun heq => hb1_ne_u₀ (heq.trans h))
        (fun hF => hnot_F_1_u₀ (h ▸ hF)))
    have hF_u₀_4 : F₀.Adj u₀ (b i₄) := (hnadj_blk i₀ i₄ hn04).resolve_left hb4_ne_u₀.symm
    have hb4_ne_b1 : b i₄ ≠ b i₁ := fun h => hnot_F_u₀_1 (h ▸ hF_u₀_4)
    have hF_1_4 : F₀.Adj (b i₁) (b i₄) := (hnadj_blk i₁ i₄ hn14).resolve_left hb4_ne_b1.symm
    -- `[u₀, v₀, b i₁, b i₄]` embeds `cycleGraph 4` as an induced subgraph of `F₀`!
    let c4_fn : Fin 4 → Fin T
      | ⟨0, _⟩ => u₀
      | ⟨1, _⟩ => v₀
      | ⟨2, _⟩ => b i₁
      | ⟨3, _⟩ => b i₄
    have hmap4 : ∀ p q : Fin 4, F₀.Adj (c4_fn p) (c4_fn q) ↔ (cycleGraph 4).Adj p q := by
      have hF_v₀_u₀ : F₀.Adj v₀ u₀ := hF_u₀_v₀.symm
      have hF_v₀_1 : F₀.Adj v₀ (b i₁) := hF_1_3.symm
      have hF_1_v₀ : F₀.Adj (b i₁) v₀ := hF_1_3
      have hF_4_1 : F₀.Adj (b i₄) (b i₁) := hF_1_4.symm
      have hF_4_u₀ : F₀.Adj (b i₄) u₀ := hF_u₀_4.symm
      intro p q
      fin_cases p <;> fin_cases q <;>
        simp [c4_fn, cycleGraph,
          hF_u₀_v₀, hF_v₀_u₀, hF_v₀_1, hF_1_v₀, hF_1_4, hF_4_1, hF_u₀_4, hF_4_u₀,
          hnot_F_u₀_1, hnot_F_1_u₀, hnot_F_v₀_4, hnot_F_4_v₀]
    have hinj4 : Function.Injective c4_fn := by
      intro p q hpq
      revert hpq
      fin_cases p <;> fin_cases q <;>
        simp [c4_fn, hu₀_ne_v₀, hu₀_ne_v₀.symm, hb1_ne_u₀, hb1_ne_u₀.symm,
          hb4_ne_u₀, hb4_ne_u₀.symm, hv₀_ne_b1, hv₀_ne_b1.symm,
          hb4_ne_v₀, hb4_ne_v₀.symm, hb4_ne_b1, hb4_ne_b1.symm]
    exact hc4Free.1 ⟨⟨c4_fn, hinj4⟩, fun {p q} => hmap4 p q⟩
  -- Since `F₀` is triangle-free, at least two of `{b 0, b 2, b 4}` coincide!
  rcases hnadj_blk 0 2 (by decide) with hb02 | hF02
  · exact hkill_dist2 0 1 2 3 4 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb02
  · rcases hnadj_blk 2 4 (by decide) with hb24 | hF24
    · exact hkill_dist2 2 3 4 5 0 1 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb24
    · rcases hnadj_blk 4 0 (by decide) with hb40 | hF40
      · exact hkill_dist2 4 5 0 1 2 3 (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb40
      · exact htriFree (b 0) (b 2) (b 4) ⟨hF02, hF24, hF40.symm⟩

/-! ## Part 4: Two-Level Quotient Conflict System, Active-Node Pure-Pair Closure, & Satisfiability Witness -/

/-- Moderate non-edge conflict graph on `Fin T`: `(u, v)` is an edge iff `k ^ 2 < 64 * bipNonedges`. -/
def modConflictGraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (k : ℕ) (J : Fin T → Finset V) : SimpleGraph (Fin T) where
  Adj u v := u ≠ v ∧ k ^ 2 < 64 * bipNonedges G (J u) (J v)
  symm := ⟨fun u v ⟨hne, hgt⟩ => ⟨hne.symm, by rwa [bipNonedges_comm G (J v) (J u)]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Hard linear-complete-pair conflict graph on `Fin T`: `(u, v)` is an edge iff `(J u, J v)`
contains **no** `(k / (2 * 10 ^ 24)) × (k / (2 * 10 ^ 24))` complete pair in `G`. -/
def hardConflictGraph {V : Type*} (G : SimpleGraph V)
    {T : ℕ} (k : ℕ) (J : Fin T → Finset V) : SimpleGraph (Fin T) where
  Adj u v := u ≠ v ∧
    ¬ ∃ X' ⊆ J u, ∃ Y' ⊆ J v,
      ((1 : ℝ) / (2 * (10 : ℝ) ^ (24 : ℕ))) * (k : ℝ) ≤ (X'.card : ℝ) ∧
      ((1 : ℝ) / (2 * (10 : ℝ) ^ (24 : ℕ))) * (k : ℝ) ≤ (Y'.card : ℝ) ∧
      IsCompletePair G X' Y'
  symm := ⟨fun _ _ ⟨hne, hnot⟩ => ⟨hne.symm, fun ⟨Y', hY', X', hX', hcY, hcX, hcp⟩ =>
    hnot ⟨X', hX', Y', hY', hcX, hcY,
      ⟨hcp.1.symm, fun x hx y hy => (hcp.2 y hy x hx).symm⟩⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Two-Level Cross-`C_4` Exclusion Theorem (`H_hard` Cycles Cannot Have `H_mod`-Non-Edge
Diagonals)**:
For any `InducedFree (cycleGraph 6)` graph `G` and any pairwise-disjoint `k`-independent packing
`J : Fin T → Finset V` in `W` (`1 ≤ k`, `15 * subIndepNum G W < 16 * k`), no four distinct block
indices `u₀, u₁, u₂, u₃ : Fin T` can form a 4-cycle in `hardConflictGraph G k J` while having both
diagonals `(u₀, u₂)` and `(u₁, u₃)` outside `modConflictGraph G k J`. -/
theorem no_hardCycle_modNonDiag_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} {T k : ℕ} (hk : 1 ≤ k)
    (hnear_max : 15 * subIndepNum G W < 16 * k)
    (J : Fin T → Finset V)
    (hJW : ∀ t : Fin T, J t ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hcard : ∀ t : Fin T, (J t).card = k)
    {u₀ u₁ u₂ u₃ : Fin T}
    (h02_ne : u₀ ≠ u₂) (h13_ne : u₁ ≠ u₃)
    (hh01 : (hardConflictGraph G k J).Adj u₀ u₁)
    (hh12 : (hardConflictGraph G k J).Adj u₁ u₂)
    (hh23 : (hardConflictGraph G k J).Adj u₂ u₃)
    (hh03 : (hardConflictGraph G k J).Adj u₀ u₃)
    (hm02 : ¬ (modConflictGraph G k J).Adj u₀ u₂)
    (hm13 : ¬ (modConflictGraph G k J).Adj u₁ u₃) :
    False := by
  have hd02 : 64 * bipNonedges G (J u₀) (J u₂) ≤ k ^ 2 :=
    not_lt.mp (fun hgt => hm02 ⟨h02_ne, hgt⟩)
  have hd13 : 64 * bipNonedges G (J u₁) (J u₃) ≤ k ^ 2 :=
    not_lt.mp (fun hgt => hm13 ⟨h13_ne, hgt⟩)
  have hdj : ∀ {a b : Fin T}, a ≠ b → Disjoint (J a) (J b) :=
    fun hab => hdisj (Finset.mem_univ _) (Finset.mem_univ _) hab
  rcases fourBlock_sparseDiag_cycle_linear_completePair_of_inducedFree_cycleGraph_six
      hfree hk (hJW u₀) (hJW u₃)
      (hdj hh01.1) (hdj h02_ne) (hdj hh03.1) (hdj hh12.1) (hdj h13_ne) (hdj hh23.1)
      (hind u₀) (hind u₁) (hind u₂) (hind u₃)
      (hcard u₀) (hcard u₁) (hcard u₂) (hcard u₃)
      hnear_max hd02 hd13 with
    hc01 | hc12 | hc23 | hc03
  · exact hh01.2 hc01
  · exact hh12.2 hc12
  · exact hh23.2 hc23
  · exact hh03.2 hc03

/-- **Active-Node Local `(1 / K₀)`-Pure-Pair Potential Closure Lemma**:
Any `(1 / K₀)`-pure pair `(A*, B*)` inside an active node `W` (`A*, B* ⊆ W`, `W.card ≤ K₀ * A*.card`,
`W.card ≤ K₀ * B*.card`, `IsPurePair G A* B*`) — whether **complete** or **anticomplete**! — closes
the scale-free potential step whenever `(K₀ : ℝ) ^ c ≤ 2` and `(K₀ : ℝ) ^ c * (1 / 2 : ℝ) ^ E ≤ 1`
(because an anticomplete pair forces `subIndepNum G A* + subIndepNum G B* ≤ subIndepNum G W`,
yielding a `(1 / K₀)`-fraction `(1 / 2)`-multiplicative independence drop!). -/
theorem activeNode_purePair_closes_scaleFree_potential
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {W A B : Finset V} {K₀ : ℕ} (hK₀ : 2 ≤ K₀) (hW_ne : W.Nonempty)
    {c E : ℝ} (hc_pos : 0 < c) (hE_pos : 0 < E)
    (hKc_le2 : (K₀ : ℝ) ^ c ≤ 2)
    (hKc_halfE : (K₀ : ℝ) ^ c * ((1 / 2 : ℝ) ^ E) ≤ 1)
    (hAW : A ⊆ W) (hBW : B ⊆ W)
    (hA_big : W.card ≤ K₀ * A.card) (hB_big : W.card ≤ K₀ * B.card)
    (hpure : IsPurePair G A B) :
    (∃ D' : Fin 2 → Finset V,
      (∀ s : Fin 2, D' s ⊆ W ∧ (D' s).Nonempty) ∧
      IsCompleteBlockade G D' ∧
      (W.card : ℝ) ^ c ≤ ∑ s : Fin 2, ((D' s).card : ℝ) ^ c) ∨
    (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
      (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
        (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) := by
  have hW_pos : 1 ≤ W.card := hW_ne.card_pos
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by
    by_contra h0; have hc0 : A.card = 0 := by omega
    rw [hc0, mul_zero] at hA_big; omega)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by
    by_contra h0; have hc0 : B.card = 0 := by omega
    rw [hc0, mul_zero] at hB_big; omega)
  have hKc_pos : 0 < (K₀ : ℝ) ^ c := Real.rpow_pos_of_pos (by positivity) c
  rcases hpure with hcomp | hanti
  · left
    let D' : Fin 2 → Finset V := fun s => if s.1 = 0 then A else B
    have hD'_props : ∀ s : Fin 2, D' s ⊆ W ∧ (D' s).Nonempty := by
      intro s; fin_cases s <;> simp [D', hAW, hBW, hA_ne, hB_ne]
    have hD'_comp : IsCompleteBlockade G D' := by
      intro s₁ s₂ hs
      fin_cases s₁ <;> fin_cases s₂
      · exact (hs rfl).elim
      · simpa [D'] using hcomp
      · simp only [D']
        exact ⟨hcomp.1.symm, fun x hx y hy => (hcomp.2 y hy x hx).symm⟩
      · exact (hs rfl).elim
    have hAc_ge : (W.card : ℝ) ^ c ≤ (K₀ : ℝ) ^ c * (A.card : ℝ) ^ c := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hA_big) hc_pos.le
    have hBc_ge : (W.card : ℝ) ^ c ≤ (K₀ : ℝ) ^ c * (B.card : ℝ) ^ c := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hB_big) hc_pos.le
    have hsum_ge : (W.card : ℝ) ^ c ≤ ∑ s : Fin 2, ((D' s).card : ℝ) ^ c := by
      have hfin2 : ∑ s : Fin 2, ((D' s).card : ℝ) ^ c = (A.card : ℝ) ^ c + (B.card : ℝ) ^ c := by
        rw [Fin.sum_univ_two]; simp [D']
      rw [hfin2]
      have h1 : 2 * (W.card : ℝ) ^ c ≤ (K₀ : ℝ) ^ c * ((A.card : ℝ) ^ c + (B.card : ℝ) ^ c) := by
        linarith
      have h2 : (K₀ : ℝ) ^ c * ((A.card : ℝ) ^ c + (B.card : ℝ) ^ c) ≤
          2 * ((A.card : ℝ) ^ c + (B.card : ℝ) ^ c) :=
        mul_le_mul_of_nonneg_right hKc_le2 (by positivity)
      linarith
    exact ⟨D', hD'_props, hD'_comp, hsum_ge⟩
  · right
    -- `A` and `B` are disjoint nonempty subsets of `W`, so both are strict subsets of `W`,
    -- and `subIndepNum G A + subIndepNum G B ≤ subIndepNum G W`!
    have hAB_le_W : A.card + B.card ≤ W.card := by
      rw [← Finset.card_union_of_disjoint hanti.1]
      exact Finset.card_le_card (Finset.union_subset hAW hBW)
    have hA_lt_W : A.card < W.card := by
      have := hB_ne.card_pos; omega
    have hB_lt_W : B.card < W.card := by
      have := hA_ne.card_pos; omega
    have hind_add : subIndepNum G A + subIndepNum G B ≤ subIndepNum G W := by
      obtain ⟨IA, hIA, hIA_ind, hIA_card⟩ := exists_isIndepSet_card_eq_subIndepNum G A
      obtain ⟨IB, hIB, hIB_ind, hIB_card⟩ := exists_isIndepSet_card_eq_subIndepNum G B
      have hdisj_I : Disjoint IA IB := hanti.1.mono hIA hIB
      have hI_sub : IA ∪ IB ⊆ W := Finset.union_subset (hIA.trans hAW) (hIB.trans hBW)
      have hI_ind : G.IsIndepSet ((IA ∪ IB : Finset V) : Set V) :=
        (isIndepSet_union_of_isAnticompletePair hIA_ind hIB_ind
          ⟨hdisj_I, fun x hx y hy => hanti.2 x (hIA hx) y (hIB hy)⟩).1
      have hle := card_le_subIndepNum_of_subset hI_sub hI_ind
      rw [Finset.card_union_of_disjoint hdisj_I, hIA_card, hIB_card] at hle
      exact hle
    have hclose_half : ∀ (Z : Finset V), Z ⊆ W → Z.Nonempty → Z.card < W.card →
        W.card ≤ K₀ * Z.card → 2 * subIndepNum G Z ≤ subIndepNum G W →
        (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
          (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
      intro Z _ _ _ hZ_big hZ_drop
      have hWc_le : (W.card : ℝ) ^ c ≤ (K₀ : ℝ) ^ c * (Z.card : ℝ) ^ c := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hZ_big) hc_pos.le
      have hZα_le : (subIndepNum G Z : ℝ) ^ E ≤
          ((1 / 2 : ℝ) ^ E) * (subIndepNum G W : ℝ) ^ E := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have hr : (subIndepNum G Z : ℝ) ≤ (1 / 2 : ℝ) * (subIndepNum G W : ℝ) := by
          have : 2 * (subIndepNum G Z : ℝ) ≤ (subIndepNum G W : ℝ) := by exact_mod_cast hZ_drop
          linarith
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hr hE_pos.le
      calc
        (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E
            ≤ ((K₀ : ℝ) ^ c * (Z.card : ℝ) ^ c) *
                (((1 / 2 : ℝ) ^ E) * (subIndepNum G W : ℝ) ^ E) :=
              mul_le_mul hWc_le hZα_le (by positivity) (by positivity)
        _ = ((K₀ : ℝ) ^ c * ((1 / 2 : ℝ) ^ E)) *
              ((Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) := by ring
        _ ≤ 1 * ((Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) :=
              mul_le_mul_of_nonneg_right hKc_halfE (by positivity)
        _ = (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := one_mul _
    by_cases hA_half : 2 * subIndepNum G A ≤ subIndepNum G W
    · exact ⟨A, hAW, hA_ne, hA_lt_W, hclose_half A hAW hA_ne hA_lt_W hA_big hA_half⟩
    · have hB_half : 2 * subIndepNum G B ≤ subIndepNum G W := by omega
      exact ⟨B, hBW, hB_ne, hB_lt_W, hclose_half B hBW hB_ne hB_lt_W hB_big hB_half⟩

/-- **Unconditional Closure of `HasErdosHajnalProperty (cycleGraph 6)` from Locally Pure-Pair-Free
Two-Level Quotient Conflict Systems**:
Upgrades `hasErdosHajnalProperty_cycleGraph_six_of_macroscopic_quotient_closure` by fixing
`ρ₁ = 15 / 16` and eliminating *all* local `(1 / K₀)`-pure pairs on every active node `W` itself
(`∀ A* B* ⊆ W, ¬ (|W| ≤ K₀ |A*| ∧ |W| ≤ K₀ |B*| ∧ IsPurePair H A* B*)`) while equipping every
`> 1 / 2`-covering `k`-independent packing (`k = ⌊(15 / 16) * subIndepNum H W⌋ + 1`) with the
cross-`C_4`-free two-level conflict pair `(hardConflictGraph H k J, modConflictGraph H k J)`. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_twoLevel_conflict_closure
    {K K₀ M₁ : ℕ} (hK : 2 ≤ K) (hK₀ : 2 ≤ K₀) (hM₁ : 3 ≤ M₁)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3)
    (hKc_le2 : (K₀ : ℝ) ^ c ≤ 2)
    (hmacro :
      let E : ℝ := max ((c * Real.log 2) / (- Real.log (15 / 16)))
                       ((c * Real.log (K₀ : ℝ)) / Real.log 2)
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
          (¬ ∃ A B : Finset (Fin m), A ⊆ W ∧ B ⊆ W ∧
            W.card ≤ K₀ * A.card ∧ W.card ≤ K₀ * B.card ∧ IsPurePair H A B) →
          let k := Nat.floor ((15 / 16 : ℝ) * (subIndepNum H W : ℝ)) + 1
          ∀ (T : ℕ) (J : Fin T → Finset (Fin m)),
            1 ≤ T →
            ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J →
            W.card < 2 * (Finset.univ.biUnion J).card →
            (∀ t : Fin T, J t ⊆ W ∧ H.IsIndepSet ((J t) : Set (Fin m)) ∧ (J t).card = k) →
            (∀ u₀ u₁ u₂ u₃ : Fin T, u₀ ≠ u₂ → u₁ ≠ u₃ →
              (hardConflictGraph H k J).Adj u₀ u₁ →
              (hardConflictGraph H k J).Adj u₁ u₂ →
              (hardConflictGraph H k J).Adj u₂ u₃ →
              (hardConflictGraph H k J).Adj u₀ u₃ →
              (modConflictGraph H k J).Adj u₀ u₂ ∨ (modConflictGraph H k J).Adj u₁ u₃) →
            (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
            (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
              (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
                (Z.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E) ∨
            ∃ (r m_cl k₀ : ℕ) (B_cl : Fin r → Finset (Fin T)) (A' : Fin T → Finset (Fin m)),
              2 ≤ r ∧ 1 ≤ m_cl ∧ 1 ≤ k₀ ∧
              (∀ s₁ s₂ : Fin r, s₁ ≠ s₂ → Disjoint (B_cl s₁) (B_cl s₂)) ∧
              (∀ s : Fin r, m_cl ≤ (B_cl s).card) ∧
              (∀ s : Fin r, ∀ t ∈ B_cl s, A' t ⊆ J t ∧ k₀ ≤ (A' t).card) ∧
              (∀ s₁ s₂ : Fin r, s₁ ≠ s₂ →
                ∀ t₁ ∈ B_cl s₁, ∀ t₂ ∈ B_cl s₂, IsCompletePair H (A' t₁) (A' t₂)) ∧
              (W.card : ℝ) ^ c ≤ (r : ℝ) * ((m_cl * k₀ : ℕ) : ℝ) ^ c) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  let ρ₁ : ℝ := 15 / 16
  have hρ₁_pos : 0 < ρ₁ := by dsimp only [ρ₁]; norm_num
  have hρ₁_lt1 : ρ₁ < 1 := by dsimp only [ρ₁]; norm_num
  have hlogρ₁_neg : Real.log ρ₁ < 0 := Real.log_neg hρ₁_pos hρ₁_lt1
  let E₁ : ℝ := (c * Real.log 2) / (- Real.log ρ₁)
  let E₂ : ℝ := (c * Real.log (K₀ : ℝ)) / Real.log 2
  let E : ℝ := max E₁ E₂
  have hE₁_pos : 0 < E₁ :=
    div_pos (mul_pos hc_pos (Real.log_pos (by norm_num))) (neg_pos.mpr hlogρ₁_neg)
  have hE_pos : 0 < E := lt_of_lt_of_le hE₁_pos (le_max_left E₁ E₂)
  let δ : ℝ := min (1 / 4) (c / (2 * E))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hc_pos (by positivity))
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let d_nat : ℕ := Nat.ceil (4 / c) + 1
  have hd_pos : (0 : ℝ) < (d_nat : ℝ) := by dsimp only [d_nat]; positivity
  have h4c_le : 4 / c ≤ (d_nat : ℝ) := by
    have h1 : 4 / c ≤ (Nat.ceil (4 / c) : ℝ) := Nat.le_ceil (4 / c)
    dsimp only [d_nat]; push_cast; linarith
  let M₀ : ℕ := M₁ ^ d_nat + 2
  -- Verify `(K₀ : ℝ) ^ c * (1 / 2 : ℝ) ^ E ≤ 1` and `(2 : ℝ) ^ c * ρ₁ ^ E ≤ 1`
  have hKc_halfE : (K₀ : ℝ) ^ c * ((1 / 2 : ℝ) ^ E) ≤ 1 := by
    have hE_ge_E₂ : E₂ ≤ E := le_max_right E₁ E₂
    have hhalf_le : (1 / 2 : ℝ) ^ E ≤ (1 / 2 : ℝ) ^ E₂ :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hE_ge_E₂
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
  have h2c_ρ₁E : (2 : ℝ) ^ c * (ρ₁ ^ E) ≤ 1 := by
    have hE_ge_E₁ : E₁ ≤ E := le_max_left E₁ E₂
    have hρ₁_le : ρ₁ ^ E ≤ ρ₁ ^ E₁ :=
      Real.rpow_le_rpow_of_exponent_ge hρ₁_pos hρ₁_lt1.le hE_ge_E₁
    have hprod_eq1 : (2 : ℝ) ^ c * (ρ₁ ^ E₁) = 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hρ₁_pos,
        ← Real.exp_add]
      have hlogρ₁_ne : Real.log ρ₁ ≠ 0 := hlogρ₁_neg.ne
      have hzero : Real.log 2 * c + Real.log ρ₁ * E₁ = 0 := by
        dsimp only [E₁]
        rw [mul_div_assoc', div_neg, mul_comm (Real.log ρ₁), mul_div_cancel_right₀ _ hlogρ₁_ne]
        ring
      rw [hzero, Real.exp_zero]
    calc
      (2 : ℝ) ^ c * (ρ₁ ^ E) ≤ (2 : ℝ) ^ c * (ρ₁ ^ E₁) :=
          mul_le_mul_of_nonneg_left hρ₁_le (by positivity)
      _ = 1 := hprod_eq1
  refine hasErdosHajnalProperty_cycleGraph_six_of_arbitraryScale_purePairFree_core
    hK hδ_pos hδ_lt (by positivity : 0 < c / 4) (M₀ := M₀) ?_
  intro m H _ hM₀_le hfreeH hindH hnopureH hp4H h2k2H hc4H
  have hm_ge1 : 1 ≤ m := by dsimp only [M₀] at hM₀_le; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  have hm_r_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
  have hpot := subCliqueNum_rpow_of_scaleFree_completeBlockade_or_indepDrop_of_activePotential
    H hM₁ hc_pos hc_le hE_pos (U₀ := (Finset.univ : Finset (Fin m)))
    (fun W _ hW_M₁ hW_α3 hact => by
      have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
      by_cases hloc_pure : ∃ A B : Finset (Fin m), A ⊆ W ∧ B ⊆ W ∧
          W.card ≤ K₀ * A.card ∧ W.card ≤ K₀ * B.card ∧ IsPurePair H A B
      · obtain ⟨A, B, hAW, hBW, hA_big, hB_big, hpure⟩ := hloc_pure
        rcases activeNode_purePair_closes_scaleFree_potential
            H hK₀ hW_ne hc_pos hE_pos hKc_le2 hKc_halfE hAW hBW hA_big hB_big hpure with
          ⟨D', hD'_props, hD'_comp, hD'_sum⟩ | hZ_drop
        · exact Or.inr (Or.inl ⟨2, D', le_refl 2, hD'_props, hD'_comp, hD'_sum⟩)
        · exact Or.inr (Or.inr hZ_drop)
      · let k : ℕ := Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) + 1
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
          have hWc_le : (W.card : ℝ) ^ c ≤ (2 : ℝ) ^ c * (U''.card : ℝ) ^ c := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hW_2U'') hc_pos.le
          have hU''α_le : (subIndepNum H U'' : ℝ) ^ E ≤ (ρ₁ ^ E) * (subIndepNum H W : ℝ) ^ E := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) hU''_drop_r hE_pos.le
          have hpot_step : (W.card : ℝ) ^ c * (subIndepNum H U'' : ℝ) ^ E ≤
              (U''.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E := by
            calc
              (W.card : ℝ) ^ c * (subIndepNum H U'' : ℝ) ^ E
                  ≤ ((2 : ℝ) ^ c * (U''.card : ℝ) ^ c) * ((ρ₁ ^ E) * (subIndepNum H W : ℝ) ^ E) :=
                    mul_le_mul hWc_le hU''α_le (by positivity) (by positivity)
              _ = ((2 : ℝ) ^ c * (ρ₁ ^ E)) * ((U''.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E) := by ring
              _ ≤ 1 * ((U''.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E) :=
                    mul_le_mul_of_nonneg_right h2c_ρ₁E (by positivity)
              _ = (U''.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E := one_mul _
          exact ⟨U'', hU''W, hU''_ne, hU''_lt_W, hpot_step⟩
        · have hnear_max : 15 * subIndepNum H W < 16 * k := by
            have hlt_r : ρ₁ * (subIndepNum H W : ℝ) < (k : ℝ) := by
              dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
            dsimp only [ρ₁] at hlt_r
            have hmul16 : 15 * (subIndepNum H W : ℝ) < 16 * (k : ℝ) := by linarith
            exact_mod_cast hmul16
          have hno_c4_cross : ∀ u₀ u₁ u₂ u₃ : Fin T, u₀ ≠ u₂ → u₁ ≠ u₃ →
              (hardConflictGraph H k J).Adj u₀ u₁ →
              (hardConflictGraph H k J).Adj u₁ u₂ →
              (hardConflictGraph H k J).Adj u₂ u₃ →
              (hardConflictGraph H k J).Adj u₀ u₃ →
              (modConflictGraph H k J).Adj u₀ u₂ ∨ (modConflictGraph H k J).Adj u₁ u₃ := by
            intro u₀ u₁ u₂ u₃ h02 h13 hh01 hh12 hh23 hh03
            by_contra hneither
            push Not at hneither
            exact no_hardCycle_modNonDiag_of_inducedFree_cycleGraph_six
              hfreeH hk_pos hnear_max J
              (fun t => (hJ_props t).1) hdisj_J (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2)
              h02 h13 hh01 hh12 hh23 hh03 hneither.1 hneither.2
          rcases hmacro m hm_ge1 H hfreeH hindH hnopureH hp4H h2k2H hc4H W hW_M₁ hW_α3 hact
              hloc_pure T J hT_pos hdisj_J hW_lt_2J hJ_props hno_c4_cross with
            hcl | hZ_drop |
            ⟨r, m_cl, k₀, B_cl, A', hr2, hm_cl, hk₀, hdisj_B, hcard_B, hA'_sub, hcomp_cr, hsc⟩
          · exact Or.inl hcl
          · exact Or.inr (Or.inr hZ_drop)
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

private def twistedC5Adj (x y : Fin 20) : Prop :=
  x.1 / 4 ≠ y.1 / 4 ∧
  (((x.1 / 4 + 1 = y.1 / 4 ∧ x.1 / 4 < 4) ∨ (y.1 / 4 + 1 = x.1 / 4 ∧ y.1 / 4 < 4)) →
    x.1 % 4 = y.1 % 4) ∧
  (x.1 / 4 = 0 → y.1 / 4 = 4 → y.1 % 4 = (x.1 % 4 + 1) % 4) ∧
  (x.1 / 4 = 4 → y.1 / 4 = 0 → x.1 % 4 = (y.1 % 4 + 1) % 4)

private def twistedC5Graph : SimpleGraph (Fin 20) where
  Adj := twistedC5Adj
  symm := ⟨fun _ _ h =>
    ⟨h.1.symm, fun hor => (h.2.1 hor.symm).symm,
      fun hy4 hx0 => h.2.2.2 hx0 hy4, fun hy0 hx4 => h.2.2.1 hx4 hy0⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem twistedC5_nadj_blocks (x y : Fin 20) (hn : ¬ twistedC5Adj x y) :
    (x.1 / 4 ≤ y.1 / 4 + 1 ∧ y.1 / 4 ≤ x.1 / 4 + 1) ∨
    (x.1 / 4 = 0 ∧ y.1 / 4 = 4) ∨ (x.1 / 4 = 4 ∧ y.1 / 4 = 0) := by
  unfold twistedC5Adj at hn
  omega

private theorem c5_five_points_in_single_edge (b : Fin 5 → ℕ)
    (hb : ∀ i : Fin 5, b i < 5)
    (hadj : ∀ i j : Fin 5, i ≠ j →
      (b i ≤ b j + 1 ∧ b j ≤ b i + 1) ∨ (b i = 0 ∧ b j = 4) ∨ (b i = 4 ∧ b j = 0)) :
    (∀ i : Fin 5, b i ≤ 1) ∨
    (∀ i : Fin 5, 1 ≤ b i ∧ b i ≤ 2) ∨
    (∀ i : Fin 5, 2 ≤ b i ∧ b i ≤ 3) ∨
    (∀ i : Fin 5, 3 ≤ b i) ∨
    (∀ i : Fin 5, b i = 0 ∨ b i = 4) := by
  -- Every pair `(i, j)` (even `i = j`) satisfies the `C_5` closed-edge relation!
  have hrel : ∀ i j : Fin 5,
      (b i ≤ b j + 1 ∧ b j ≤ b i + 1) ∨ (b i = 0 ∧ b j = 4) ∨ (b i = 4 ∧ b j = 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; left; omega
    · exact hadj i j hij
  have h0_lt := hb 0
  rcases (by omega : b 0 = 0 ∨ b 0 = 1 ∨ b 0 = 2 ∨ b 0 = 3 ∨ b 0 = 4) with
    h0 | h0 | h0 | h0 | h0
  · by_cases hex : ∃ k : Fin 5, b k = 4
    · obtain ⟨k, hk4⟩ := hex
      refine Or.inr (Or.inr (Or.inr (Or.inr (fun i => ?_))))
      have := hb i; have := hrel 0 i; have := hrel k i; omega
    · push Not at hex
      refine Or.inl (fun i => ?_)
      have := hb i; have := hex i; have := hrel 0 i; omega
  · by_cases hex : ∃ k : Fin 5, b k = 2
    · obtain ⟨k, hk2⟩ := hex
      refine Or.inr (Or.inl (fun i => ?_))
      have := hb i; have := hrel 0 i; have := hrel k i; omega
    · push Not at hex
      refine Or.inl (fun i => ?_)
      have := hb i; have := hex i; have := hrel 0 i; omega
  · by_cases hex : ∃ k : Fin 5, b k = 3
    · obtain ⟨k, hk3⟩ := hex
      refine Or.inr (Or.inr (Or.inl (fun i => ?_)))
      have := hb i; have := hrel 0 i; have := hrel k i; omega
    · push Not at hex
      refine Or.inr (Or.inl (fun i => ?_))
      have := hb i; have := hex i; have := hrel 0 i; omega
  · by_cases hex : ∃ k : Fin 5, b k = 4
    · obtain ⟨k, hk4⟩ := hex
      refine Or.inr (Or.inr (Or.inr (Or.inl (fun i => ?_))))
      have := hb i; have := hrel 0 i; have := hrel k i; omega
    · push Not at hex
      refine Or.inr (Or.inr (Or.inl (fun i => ?_)))
      have := hb i; have := hex i; have := hrel 0 i; omega
  · by_cases hex : ∃ k : Fin 5, b k = 0
    · obtain ⟨k, hk0⟩ := hex
      refine Or.inr (Or.inr (Or.inr (Or.inr (fun i => ?_))))
      have := hb i; have := hrel 0 i; have := hrel k i; omega
    · push Not at hex
      refine Or.inr (Or.inr (Or.inr (Or.inl (fun i => ?_))))
      have := hb i; have := hex i; have := hrel 0 i; omega

private def twistedC5Blk (x : Fin 20) : Fin 5 := ⟨x.1 / 4, by omega⟩

private theorem twistedC5_blk_comp (x y : Fin 20)
    (hne : twistedC5Blk x ≠ twistedC5Blk y)
    (hnotF : ¬ (cycleGraph 5).Adj (twistedC5Blk x) (twistedC5Blk y)) :
    twistedC5Adj x y := by
  have hne_v : x.1 / 4 ≠ y.1 / 4 := fun h => hne (Fin.ext h)
  have hnot_mod : ¬ ((x.1 / 4 + 1) % 5 = y.1 / 4 ∨ (y.1 / 4 + 1) % 5 = x.1 / 4) :=
    fun hor => hnotF ⟨hne, hor⟩
  unfold twistedC5Adj
  omega

private theorem twistedC5_blk_match (x y₁ y₂ : Fin 20)
    (hF : (cycleGraph 5).Adj (twistedC5Blk x) (twistedC5Blk y₁))
    (hbeq : twistedC5Blk y₁ = twistedC5Blk y₂)
    (hG1 : twistedC5Adj x y₁) (hG2 : twistedC5Adj x y₂) :
    y₁ = y₂ := by
  have hbeq_v : y₁.1 / 4 = y₂.1 / 4 := congrArg Fin.val hbeq
  have hmod : (x.1 / 4 + 1) % 5 = y₁.1 / 4 ∨ (y₁.1 / 4 + 1) % 5 = x.1 / 4 := hF.2
  unfold twistedC5Adj at hG1 hG2
  apply Fin.ext
  omega

private theorem cycleGraph_five_triFree (u v w : Fin 5) :
    ¬ ((cycleGraph 5).Adj u v ∧ (cycleGraph 5).Adj v w ∧ (cycleGraph 5).Adj u w) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩
  omega

private theorem cycleGraph_five_c4Free : InducedFree (cycleGraph 4) (cycleGraph 5) := by
  refine ⟨fun emb => ?_⟩
  have h01 : ((emb 0).1 + 1) % 5 = (emb 1).1 ∨ ((emb 1).1 + 1) % 5 = (emb 0).1 :=
    (emb.map_adj_iff.mpr (by decide)).2
  have h12 : ((emb 1).1 + 1) % 5 = (emb 2).1 ∨ ((emb 2).1 + 1) % 5 = (emb 1).1 :=
    (emb.map_adj_iff.mpr (by decide)).2
  have h23 : ((emb 2).1 + 1) % 5 = (emb 3).1 ∨ ((emb 3).1 + 1) % 5 = (emb 2).1 :=
    (emb.map_adj_iff.mpr (by decide)).2
  have h30 : ((emb 3).1 + 1) % 5 = (emb 0).1 ∨ ((emb 0).1 + 1) % 5 = (emb 3).1 :=
    (emb.map_adj_iff.mpr (by decide)).2
  have hne02 : (emb 0).1 ≠ (emb 2).1 :=
    fun h => (by decide : (0 : Fin 4) ≠ 2) (emb.injective (Fin.ext h))
  have hne13 : (emb 1).1 ≠ (emb 3).1 :=
    fun h => (by decide : (1 : Fin 4) ≠ 3) (emb.injective (Fin.ext h))
  omega

private theorem twistedC5_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) twistedC5Graph :=
  inducedFree_cycleGraph_six_of_triangleFree_c4Free_matchingComplement
    (cycleGraph 5) twistedC5Graph twistedC5Blk
    cycleGraph_five_triFree cycleGraph_five_c4Free
    (fun _ _ h hG => hG.1 (congrArg Fin.val h))
    twistedC5_blk_comp twistedC5_blk_match

private theorem twistedC5_indep_le_four :
    subIndepNum twistedC5Graph Finset.univ ≤ 4 := by
  obtain ⟨I, _, hI_ind, hI_card⟩ := exists_isIndepSet_card_eq_subIndepNum twistedC5Graph Finset.univ
  by_contra hgt4
  have hge5 : 5 ≤ I.card := by omega
  obtain ⟨I₅, hI₅_sub, hI₅_card⟩ := Finset.exists_subset_card_eq hge5
  let eI : Fin 5 ≃ {x // x ∈ I₅} :=
    ((Fintype.equivFin {x // x ∈ I₅}).trans
      (finCongr ((Fintype.card_coe I₅).trans hI₅_card))).symm
  let p : Fin 5 → Fin 20 := fun i => (eI i).1
  have hp_inj : Function.Injective p :=
    fun i j h => eI.injective (Subtype.ext h)
  have hp_nadj : ∀ i j : Fin 5, i ≠ j → ¬ twistedC5Adj (p i) (p j) :=
    fun i j h => hI_ind (hI₅_sub (eI i).2) (hI₅_sub (eI j).2) (fun heq => h (hp_inj heq))
  have hblk_edge := c5_five_points_in_single_edge (fun i => (p i).1 / 4)
    (fun i => by omega) (fun i j hij => twistedC5_nadj_blocks (p i) (p j) (hp_nadj i j hij))
  have h_pigeon : ∀ f : Fin 5 → Fin 4, ∃ i j : Fin 5, i ≠ j ∧ f i = f j := by
    intro f
    by_contra hno
    push Not at hno
    have hinj : Function.Injective f := by
      intro i j heq; by_contra hne; exact hno i j hne heq
    have hle := Fintype.card_le_of_injective f hinj
    simp at hle
  rcases hblk_edge with h01 | h12 | h23 | h34 | h04
  · obtain ⟨i, j, hij, hfeq⟩ := h_pigeon (fun r => ⟨(p r).1 % 4, by omega⟩)
    have hrem : (p i).1 % 4 = (p j).1 % 4 := congrArg Fin.val hfeq
    have hne_v : (p i).1 ≠ (p j).1 := fun h => hij (hp_inj (Fin.ext h))
    have hbi := h01 i; have hbj := h01 j
    exact hp_nadj i j hij (by unfold twistedC5Adj; omega)
  · obtain ⟨i, j, hij, hfeq⟩ := h_pigeon (fun r => ⟨(p r).1 % 4, by omega⟩)
    have hrem : (p i).1 % 4 = (p j).1 % 4 := congrArg Fin.val hfeq
    have hne_v : (p i).1 ≠ (p j).1 := fun h => hij (hp_inj (Fin.ext h))
    have hbi := h12 i; have hbj := h12 j
    exact hp_nadj i j hij (by unfold twistedC5Adj; omega)
  · obtain ⟨i, j, hij, hfeq⟩ := h_pigeon (fun r => ⟨(p r).1 % 4, by omega⟩)
    have hrem : (p i).1 % 4 = (p j).1 % 4 := congrArg Fin.val hfeq
    have hne_v : (p i).1 ≠ (p j).1 := fun h => hij (hp_inj (Fin.ext h))
    have hbi := h23 i; have hbj := h23 j
    exact hp_nadj i j hij (by unfold twistedC5Adj; omega)
  · obtain ⟨i, j, hij, hfeq⟩ := h_pigeon (fun r => ⟨(p r).1 % 4, by omega⟩)
    have hrem : (p i).1 % 4 = (p j).1 % 4 := congrArg Fin.val hfeq
    have hne_v : (p i).1 ≠ (p j).1 := fun h => hij (hp_inj (Fin.ext h))
    have hbi := h34 i; have hbj := h34 j
    exact hp_nadj i j hij (by unfold twistedC5Adj; omega)
  · obtain ⟨i, j, hij, hfeq⟩ := h_pigeon
      (fun r => ⟨if (p r).1 / 4 = 0 then ((p r).1 % 4 + 1) % 4 else (p r).1 % 4,
        by split_ifs <;> omega⟩)
    have hrem :
        (if (p i).1 / 4 = 0 then ((p i).1 % 4 + 1) % 4 else (p i).1 % 4) =
        (if (p j).1 / 4 = 0 then ((p j).1 % 4 + 1) % 4 else (p j).1 % 4) :=
      congrArg Fin.val hfeq
    have hne_v : (p i).1 ≠ (p j).1 := fun h => hij (hp_inj (Fin.ext h))
    rcases h04 i with hbi | hbi <;> rcases h04 j with hbj | hbj <;>
      simp only [hbi, hbj, ↓reduceIte, OfNat.ofNat_ne_zero] at hrem <;>
      exact hp_nadj i j hij (by unfold twistedC5Adj; omega)

private theorem twistedC5_clique_le_four :
    subCliqueNum twistedC5Graph Finset.univ ≤ 4 := by
  obtain ⟨C, _, hC_cl, hC_card⟩ := exists_isClique_card_eq_subCliqueNum twistedC5Graph Finset.univ
  by_contra hgt4
  have hge5 : 5 ≤ C.card := by omega
  have hinj_blk : ∀ x ∈ C, ∀ y ∈ C, twistedC5Blk x = twistedC5Blk y → x = y := by
    intro x hx y hy hbeq
    by_contra hne
    exact (hC_cl hx hy hne).1 (congrArg Fin.val hbeq)
  have himg_card : (C.image twistedC5Blk).card = C.card :=
    Finset.card_image_of_injOn hinj_blk
  have hle5 : (C.image twistedC5Blk).card ≤ 5 :=
    (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  have heq5 : (C.image twistedC5Blk).card = 5 := by omega
  have huniv : C.image twistedC5Blk = Finset.univ :=
    Finset.eq_univ_of_card (C.image twistedC5Blk) heq5
  have hex_u : ∀ u : Fin 5, ∃ x ∈ C, twistedC5Blk x = u :=
    fun u => Finset.mem_image.mp (huniv ▸ Finset.mem_univ u)
  choose q hqC hq_blk using hex_u
  have hq_div : ∀ u : Fin 5, (q u).1 / 4 = u.1 := fun u => congrArg Fin.val (hq_blk u)
  have hq_adj : ∀ u v : Fin 5, u ≠ v → twistedC5Adj (q u) (q v) := by
    intro u v huv
    refine hC_cl (hqC u) (hqC v) (fun heq => ?_)
    exact huv ((hq_blk u).symm.trans ((congrArg twistedC5Blk heq).trans (hq_blk v)))
  have ha01 := (hq_adj 0 1 (by decide)).2.1
  have ha12 := (hq_adj 1 2 (by decide)).2.1
  have ha23 := (hq_adj 2 3 (by decide)).2.1
  have ha34 := (hq_adj 3 4 (by decide)).2.1
  have ha04 := (hq_adj 0 4 (by decide)).2.2.1
  have d0 := hq_div 0; have d1 := hq_div 1; have d2 := hq_div 2
  have d3 := hq_div 3; have d4 := hq_div 4
  simp only [Fin.val_zero, Fin.val_one] at d0 d1
  change (q 2).1 / 4 = 2 at d2
  change (q 3).1 / 4 = 3 at d3
  change (q 4).1 / 4 = 4 at d4
  omega

/-- **Non-Vacuity Satisfiability Witness for Twisted Matching-Complement `C_6`-Freeness &
Untwisting on `Fin 20` (`\overline{C_5 \circledast_{(1,2,3,0)} K_4}`)**:
Constructs the 20-vertex twisted matching-complement graph `G` over the girth-5 cycle `C_5`
(`T = 5` pairwise-disjoint 4-independent blocks `J₀, …, J₄` with identity matchings along
`(0, 1), (1, 2), (2, 3), (3, 4)` and 4-cycle holonomy twist `j = (i + 1) % 4` on `(0, 4)`),
certifies `InducedFree (cycleGraph 6) G` directly via
`inducedFree_cycleGraph_six_of_triangleFree_c4Free_matchingComplement`, proves that holonomy
twisting strictly prevents any full 5-block transversal clique (`subCliqueNum G univ = 4 < 5`,
with `subIndepNum G univ = 4`), and verifies `InducedFree (cycleGraph 4) (matchingConflictGraph G J)`
and `2 * 5 ≤ subCliqueNum G univ * (subCliqueNum G univ + 1) ^ 2` via
`clique_or_indepDrop_of_matchingComplement_blockSystem_of_inducedFree_cycleGraph_six`. -/
theorem twistedMatching_c5_satisfiability_witness :
    ∃ (G : SimpleGraph (Fin 20)) (_ : DecidableRel G.Adj)
      (J : Fin 5 → Finset (Fin 20)),
      InducedFree (cycleGraph 6) G ∧
      ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint J ∧
      (∀ t : Fin 5, G.IsIndepSet ((J t) : Set (Fin 20)) ∧ (J t).card = 4) ∧
      subIndepNum G Finset.univ = 4 ∧
      subCliqueNum G Finset.univ = 4 ∧
      InducedFree (cycleGraph 4) (matchingConflictGraph G J) ∧
      2 * 5 ≤ subCliqueNum G Finset.univ * (subCliqueNum G Finset.univ + 1) ^ 2 := by
  let G := twistedC5Graph
  let instDec : DecidableRel G.Adj := fun x y => by
    change Decidable (twistedC5Adj x y); unfold twistedC5Adj; infer_instance
  have hfree : InducedFree (cycleGraph 6) G := twistedC5_inducedFree_cycleGraph_six
  have hind_le4 : subIndepNum G Finset.univ ≤ 4 := twistedC5_indep_le_four
  have hcl_le4 : subCliqueNum G Finset.univ ≤ 4 := twistedC5_clique_le_four
  let J : Fin 5 → Finset (Fin 20) := fun t =>
    Finset.univ.filter (fun x : Fin 20 => x.1 / 4 = t.1)
  have hdisj : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint J := by
    intro t₁ _ t₂ _ hne
    change Disjoint (J t₁) (J t₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne (Fin.ext ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))
  have hJ_props : ∀ t : Fin 5, G.IsIndepSet ((J t) : Set (Fin 20)) ∧ (J t).card = 4 := by
    intro t
    refine ⟨?_, ?_⟩
    · intro x hx y hy _ hG
      exact hG.1 ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    · fin_cases t <;> decide
  have hind_ge4 : 4 ≤ subIndepNum G Finset.univ := by
    have h0 := (hJ_props 0).2
    rw [← h0]
    exact card_le_subIndepNum_of_subset (Finset.subset_univ _) (hJ_props 0).1
  have hind_eq4 : subIndepNum G Finset.univ = 4 := by omega
  let C₄ : Finset (Fin 20) := {0, 4, 8, 12}
  have hC₄_cl : G.IsClique (C₄ : Set (Fin 20)) := by
    intro x hx y hy hxy
    have hx4 : x = 0 ∨ x = 4 ∨ x = 8 ∨ x = 12 := by simpa [C₄] using hx
    have hy4 : y = 0 ∨ y = 4 ∨ y = 8 ∨ y = 12 := by simpa [C₄] using hy
    rcases hx4 with rfl | rfl | rfl | rfl <;>
      rcases hy4 with rfl | rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | (change twistedC5Adj _ _; unfold twistedC5Adj; decide)
  have hcl_ge4 : 4 ≤ subCliqueNum G Finset.univ := by
    have hc : C₄.card = 4 := by decide
    rw [← hc]
    exact card_le_subCliqueNum_of_subset (Finset.subset_univ _) hC₄_cl
  have hcl_eq4 : subCliqueNum G Finset.univ = 4 := by omega
  have hmatch_J : ∀ u v : Fin 5, u ≠ v → ¬ IsCompletePair G (J u) (J v) →
      (∀ x ∈ J u, ((J v).filter (fun y => @SimpleGraph.Adj _ G x y)).card ≤ 1) ∧
      (∀ y ∈ J v, ((J u).filter (fun x => @SimpleGraph.Adj _ G y x)).card ≤ 1) := by
    intro u v hne hnc
    have hF_uv : (cycleGraph 5).Adj u v := by
      by_contra hnotF
      refine hnc ⟨hdisj (Finset.mem_univ u) (Finset.mem_univ v) hne, fun x hx y hy => ?_⟩
      have hxu : twistedC5Blk x = u := Fin.ext (Finset.mem_filter.mp hx).2
      have hyv : twistedC5Blk y = v := Fin.ext (Finset.mem_filter.mp hy).2
      exact twistedC5_blk_comp x y (by rw [hxu, hyv]; exact hne) (by rw [hxu, hyv]; exact hnotF)
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have hxu : twistedC5Blk x = u := Fin.ext (Finset.mem_filter.mp hx).2
      refine Finset.card_le_one.mpr (fun y₁ hy₁ y₂ hy₂ => ?_)
      obtain ⟨hy₁J, hadj1⟩ := Finset.mem_filter.mp hy₁
      obtain ⟨hy₂J, hadj2⟩ := Finset.mem_filter.mp hy₂
      have hy₁v : twistedC5Blk y₁ = v := Fin.ext (Finset.mem_filter.mp hy₁J).2
      have hy₂v : twistedC5Blk y₂ = v := Fin.ext (Finset.mem_filter.mp hy₂J).2
      exact twistedC5_blk_match x y₁ y₂ (by rw [hxu, hy₁v]; exact hF_uv)
        (hy₁v.trans hy₂v.symm) hadj1 hadj2
    · have hyv : twistedC5Blk y = v := Fin.ext (Finset.mem_filter.mp hy).2
      refine Finset.card_le_one.mpr (fun x₁ hx₁ x₂ hx₂ => ?_)
      obtain ⟨hx₁J, hadj1⟩ := Finset.mem_filter.mp hx₁
      obtain ⟨hx₂J, hadj2⟩ := Finset.mem_filter.mp hx₂
      have hx₁u : twistedC5Blk x₁ = u := Fin.ext (Finset.mem_filter.mp hx₁J).2
      have hx₂u : twistedC5Blk x₂ = u := Fin.ext (Finset.mem_filter.mp hx₂J).2
      exact twistedC5_blk_match y x₁ x₂ (by rw [hyv, hx₁u]; exact hF_uv.symm)
        (hx₁u.trans hx₂u.symm) hadj1 hadj2
  have hres := @clique_or_indepDrop_of_matchingComplement_blockSystem_of_inducedFree_cycleGraph_six
    (Fin 20) _ G instDec hfree Finset.univ 5 4 (by decide) (by decide)
    (by rw [hind_eq4]; decide) J (fun _ => Finset.subset_univ _) hdisj
    (fun t => (hJ_props t).1) (fun t => (hJ_props t).2) hmatch_J
  exact ⟨G, instDec, J, hfree, hdisj, hJ_props, hind_eq4, hcl_eq4,
    hres.1, hres.2.2.2 hind_eq4.symm⟩

end TruthMines.ErdosHajnal
