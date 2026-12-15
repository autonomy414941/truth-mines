/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6TransitionTailSpernerClosure

/-!
# `(3 a / 8 + 1)` Quotient Conflict Graph, Quadratic Non-Edge Forcing, `c_{c4}`-Free Hub Pinning, and `(7 / 8)`-Packing Dichotomy for Single-Forbidden `C_6`

This module analyzes pairwise-disjoint near-maximum `((7 * a) / 8 + 1)`-independent packings
`J' : Fin T' → Finset V` inside an `InducedFree (cycleGraph 6)` active core `W` via the parameter-free
quotient conflict graph `threeEighthsConflictGraph G a J'`:

1. **`(3 a / 8 + 1)`-Complete-Pair Conflict Graph, Quadratic Cross-Non-Edge Forcing (`> k^2 / 36`),
   and Single-Vertex `(> a / 4)` Non-Degree Dichotomy**
   (`threeEighthsConflictGraph`, `nonThreeEighthsConflict_has_completePair`,
   `threeEighthsConflict_adj_quadraticNonedges_of_inducedFree_cycleGraph_six`,
   `threeEighthsConflict_adj_quarterNondeg_and_quadraticNonedges_of_inducedFree_cycleGraph_six`):
   * Two distinct blocks `u ≠ v` are non-adjacent in `threeEighthsConflictGraph G a J'` iff they
     contain an exact `((3 * a) / 8 + 1) × ((3 * a) / 8 + 1)` complete pair.
   * For **every** `a : ℕ` (with zero `subIndepNum` bound), `InducedFree (cycleGraph 6)` at sparse
     threshold `m = 6` (`(6 - 3) / 6 = 1 / 2 > 3 / 7`) forces every conflicting pair `(u, v)` to
     carry **quadratic** cross-block non-edges:
     `((7 * a) / 8 + 1) ^ 2 < 36 * bipNonedges G (J' u) (J' v)`.
   * Under `8 ≤ a` and `subIndepNum G W ≤ a`, every conflicting pair also exhibits an induced `2K_2`
     of non-edges with complete common-neighbor residual and a **single vertex** in `J' u` or `J' v`
     having strictly more than `a / 4` cross-block non-neighbors.
2. **Universal `3 * ((7 * a) / 8 + 1) < 8 * ((3 * a) / 8 + 1)` Arithmetic & `c_{c4}`-Free Hub Pinning**
   (`three_mul_sevenEighthsSucc_lt_eight_mul_threeEighthsSucc`,
   `positiveDensity_nonThreeEighthsConflict_hub_pinning`):
   * Eliminates `c_{c4}` completely: whenever `T' ^ 2 < D_q * nonConflictPairs.card` (`1 ≤ T'`,
     `1 ≤ D_q`), two-stage double counting pins a single hub vertex `x₀ ∈ J' u₀` and leaf subsets
     `B_sub v ⊆ J' v` across `S_good ⊆ Finset.univ.erase u₀` (`3 * T' < 8 * D_q * S_good.card`)
     satisfying **`9 * (Finset.univ.biUnion J').card < 64 * D_q * (S_good.biUnion B_sub).card`**
     and `1 + subCliqueNum G (S_good.biUnion B_sub) ≤ subCliqueNum G W`.
3. **Global `(7 / 8)`-Packing Closure / Dense-Pivot / `< 1 / 48` Co-Density Obstruction & `8 · K_2`
   Sharpness Witness**
   (`ultraDense_threeEighthsConflict_nonedgeDensity_and_outHub`,
   `coSparse_sevenEighthsPacking_forces_hubPinning`,
   `sevenEighthsPacking_144_closes_or_densePivot_or_ultraDenseConflict`,
   `eightMatching16_threeEighthsConflict_witness`):
   * Proves for **all** `1 ≤ T'` and `2 ≤ a` that `8 * nonConflictPairs.card ≤ T' ^ 2` forces global
     internal+cross non-edge density `> 1 / 48` on `⋃ J'`
     (`(Finset.univ.biUnion J').card ^ 2 < 48 * E_non(Finset.univ.biUnion J')`), making ultra-dense
     conflict **impossible** on every `≤ 1 / 48` co-sparse subcore.
   * For any `((7 * a) / 8 + 1)`-packing with `W.card ≤ 144 * (Finset.univ.biUnion J').card`
     (covering both depth-`1` primal `J_new` and depth-`2` primal `J_new₂`), `D_q = 8` (`144 * 512 / 9 = 8192`)
     either **closes the active-node potential directly** under unchanged `hE_pivot`, pins a
     `> 1 / 8192` pivot neighborhood with `1 + ω(N_W(x₀)) ≤ ω(W)` and `7 * α(W) < 8 * α(N_W(x₀))`,
     or forces `> 1 / 48` non-edge density + `(> a / 4)`-non-degree out-hub pinning.
   * Certifies non-vacuity via the `InducedFree (cycleGraph 6)` matching `8 · K_2` on `Fin 16`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: `(3 a / 8 + 1)` Quotient Conflict Graph & Quadratic Non-Edge / `(> a / 4)`-Non-Degree Forcing -/

/-- Parameter-free quotient conflict graph on `Fin T'` for `((7 * a) / 8 + 1)`-independent blocks
`J' : Fin T' → Finset V`: `u ≠ v` are adjacent iff `(J' u, J' v)` contains **no**
`((3 * a) / 8 + 1) × ((3 * a) / 8 + 1)` complete pair in `G`. -/
def threeEighthsConflictGraph {V : Type*} (G : SimpleGraph V) (a : ℕ)
    {T' : ℕ} (J' : Fin T' → Finset V) : SimpleGraph (Fin T') where
  Adj u v := u ≠ v ∧
    ¬ ∃ A' ⊆ J' u, ∃ B' ⊆ J' v,
        (3 * a) / 8 + 1 ≤ A'.card ∧ (3 * a) / 8 + 1 ≤ B'.card ∧ IsCompletePair G A' B'
  symm := ⟨by
    intro u v ⟨hne, hno⟩
    refine ⟨hne.symm, fun ⟨A', hA', B', hB', hAc, hBc, hdisj, hadj⟩ => ?_⟩
    exact hno ⟨B', hB', A', hA', hBc, hAc, hdisj.symm, fun x hx y hy => (hadj y hy x hx).symm⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

section ClassicalThreeEighthsConflictSection

open Classical

/-- Every distinct non-adjacent pair `u ≠ v` in `threeEighthsConflictGraph G a J'` contains an exact
`((3 * a) / 8 + 1) × ((3 * a) / 8 + 1)` complete pair. -/
theorem nonThreeEighthsConflict_has_completePair
    {V : Type*} (G : SimpleGraph V) (a : ℕ) {T' : ℕ} (J' : Fin T' → Finset V)
    {u v : Fin T'} (hne : u ≠ v)
    (hnadj : ¬ (threeEighthsConflictGraph G a J').Adj u v) :
    ∃ A' ⊆ J' u, ∃ B' ⊆ J' v,
      (3 * a) / 8 + 1 ≤ A'.card ∧ (3 * a) / 8 + 1 ≤ B'.card ∧ IsCompletePair G A' B' := by
  by_contra hno
  exact hnadj ⟨hne, hno⟩

/-- **Quadratic Cross-Block Non-Edge Forcing on `threeEighthsConflictGraph` (`m = 6`, Zero `α` Bound)**:
For **every** `a : ℕ`, if `G` is `InducedFree (cycleGraph 6)` and `J' u, J' v` are disjoint
`((7 * a) / 8 + 1)`-independent sets with `(threeEighthsConflictGraph G a J').Adj u v`, then
`((7 * a) / 8 + 1) ^ 2 < 36 * bipNonedges G (J' u) (J' v)`. -/
theorem threeEighthsConflict_adj_quadraticNonedges_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {a T' : ℕ} {J' : Fin T' → Finset V} {u v : Fin T'}
    (hdisj : Disjoint (J' u) (J' v))
    (hu_ind : G.IsIndepSet ((J' u) : Set V))
    (hv_ind : G.IsIndepSet ((J' v) : Set V))
    (hu_card : (J' u).card = (7 * a) / 8 + 1)
    (hv_card : (J' v).card = (7 * a) / 8 + 1)
    (hadj : (threeEighthsConflictGraph G a J').Adj u v) :
    ((7 * a) / 8 + 1) ^ 2 < 36 * bipNonedges G (J' u) (J' v) := by
  by_contra hnot
  have hsp : 6 ^ 2 * bipNonedges G (J' u) (J' v) ≤ (J' u).card * (J' v).card := by
    rw [hu_card, hv_card]
    have hle : 36 * bipNonedges G (J' u) (J' v) ≤ ((7 * a) / 8 + 1) ^ 2 := Nat.le_of_not_lt hnot
    calc 6 ^ 2 * bipNonedges G (J' u) (J' v)
        = 36 * bipNonedges G (J' u) (J' v) := by ring
      _ ≤ ((7 * a) / 8 + 1) ^ 2 := hle
      _ = ((7 * a) / 8 + 1) * ((7 * a) / 8 + 1) := sq _
  have hu_ne : (J' u).Nonempty := Finset.card_pos.mp (by rw [hu_card]; omega)
  have hv_ne : (J' v).Nonempty := Finset.card_pos.mp (by rw [hv_card]; omega)
  obtain ⟨A', hA', B', hB', _, _, hA_gt, hB_gt, hcp⟩ :=
    exists_highFraction_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six
      hfree (m := 6) (by decide : 4 ≤ 6) hdisj hu_ind hv_ind hu_ne hv_ne hsp
  rw [hu_card] at hA_gt
  rw [hv_card] at hB_gt
  exact hadj.2 ⟨A', hA', B', hB', by omega, by omega, hcp⟩

/-- **Induced-`2K_2`, Single-Vertex `(> a / 4)` Non-Degree, & Quadratic Non-Edges on Conflicting Pairs**:
When `8 ≤ a`, `subIndepNum G W ≤ a`, and `J' u, J' v ⊆ W` are disjoint `((7 * a) / 8 + 1)`-independent
sets with `(threeEighthsConflictGraph G a J').Adj u v`, in addition to
`((7 * a) / 8 + 1) ^ 2 < 36 * bipNonedges G (J' u) (J' v)` there exist an induced `2K_2` of non-edges
`(u₁, v₁), (u₂, v₂) ∈ J' u × J' v` with complete common-neighbor residual and a **single vertex** in
`J' u` or `J' v` having strictly more than `a / 4` cross-block non-neighbors. -/
theorem threeEighthsConflict_adj_quarterNondeg_and_quadraticNonedges_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} {a T' : ℕ} {J' : Fin T' → Finset V} {u v : Fin T'}
    (ha_ge8 : 8 ≤ a)
    (hu_W : J' u ⊆ W) (hv_W : J' v ⊆ W) (hdisj : Disjoint (J' u) (J' v))
    (hu_ind : G.IsIndepSet ((J' u) : Set V))
    (hv_ind : G.IsIndepSet ((J' v) : Set V))
    (hW_ind : subIndepNum G W ≤ a)
    (hu_card : (J' u).card = (7 * a) / 8 + 1)
    (hv_card : (J' v).card = (7 * a) / 8 + 1)
    (hadj : (threeEighthsConflictGraph G a J').Adj u v) :
    ((7 * a) / 8 + 1) ^ 2 < 36 * bipNonedges G (J' u) (J' v) ∧
    ((∃ x₀ ∈ J' u, a / 4 < ((J' v).filter (fun y => ¬ G.Adj x₀ y)).card) ∨
     (∃ y₀ ∈ J' v, a / 4 < ((J' u).filter (fun x => ¬ G.Adj x y₀)).card)) ∧
    (∃ u₁ ∈ J' u, ∃ u₂ ∈ J' u, ∃ v₁ ∈ J' v, ∃ v₂ ∈ J' v,
      ¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂ ∧ G.Adj u₁ v₂ ∧ G.Adj u₂ v₁ ∧
      IsCompletePair G
        ((J' u).filter (fun x => G.Adj x v₁ ∧ G.Adj x v₂))
        ((J' v).filter (fun y => G.Adj u₁ y ∧ G.Adj u₂ y))) := by
  have hquad :=
    threeEighthsConflict_adj_quadraticNonedges_of_inducedFree_cycleGraph_six
      hfree hdisj hu_ind hv_ind hu_card hv_card hadj
  rcases nearMaxSevenEighths_threeEighthsCompletePair_or_twoVertexCover
      hfree ha_ge8 hu_W hv_W hdisj hu_ind hv_ind hW_ind hu_card hv_card with
    hcp | ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hn11, hn22, ha12, ha21, hcomp00, hcov, _⟩
  · exact False.elim (hadj.2 hcp)
  · have hsingle :
        (∃ x₀ ∈ J' u, a / 4 < ((J' v).filter (fun y => ¬ G.Adj x₀ y)).card) ∨
        (∃ y₀ ∈ J' v, a / 4 < ((J' u).filter (fun x => ¬ G.Adj x y₀)).card) := by
      rcases hcov with h1 | h2
      · right
        have hunion :
            (J' u).filter (fun x => ¬ G.Adj x v₁ ∨ ¬ G.Adj x v₂) ⊆
              (J' u).filter (fun x => ¬ G.Adj x v₁) ∪
              (J' u).filter (fun x => ¬ G.Adj x v₂) := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_filter] at hx ⊢
          rcases hx.2 with hL | hR
          · exact Or.inl ⟨hx.1, hL⟩
          · exact Or.inr ⟨hx.1, hR⟩
        have hle_add :
            ((J' u).filter (fun x => ¬ G.Adj x v₁ ∨ ¬ G.Adj x v₂)).card ≤
              ((J' u).filter (fun x => ¬ G.Adj x v₁)).card +
              ((J' u).filter (fun x => ¬ G.Adj x v₂)).card :=
          (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
        by_cases hc1 : a / 4 < ((J' u).filter (fun x => ¬ G.Adj x v₁)).card
        · exact ⟨v₁, hv₁, hc1⟩
        · exact ⟨v₂, hv₂, by omega⟩
      · left
        have hunion :
            (J' v).filter (fun y => ¬ G.Adj u₁ y ∨ ¬ G.Adj u₂ y) ⊆
              (J' v).filter (fun y => ¬ G.Adj u₁ y) ∪
              (J' v).filter (fun y => ¬ G.Adj u₂ y) := by
          intro y hy
          simp only [Finset.mem_union, Finset.mem_filter] at hy ⊢
          rcases hy.2 with hL | hR
          · exact Or.inl ⟨hy.1, hL⟩
          · exact Or.inr ⟨hy.1, hR⟩
        have hle_add :
            ((J' v).filter (fun y => ¬ G.Adj u₁ y ∨ ¬ G.Adj u₂ y)).card ≤
              ((J' v).filter (fun y => ¬ G.Adj u₁ y)).card +
              ((J' v).filter (fun y => ¬ G.Adj u₂ y)).card :=
          (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
        by_cases hc1 : a / 4 < ((J' v).filter (fun y => ¬ G.Adj u₁ y)).card
        · exact ⟨u₁, hu₁, hc1⟩
        · exact ⟨u₂, hu₂, by omega⟩
    exact ⟨hquad, hsingle, u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hn11, hn22, ha12, ha21, hcomp00⟩

/-! ## Part 2: Universal `3 / 8` Block-Ratio Arithmetic & `c_{c4}`-Free Hub Pinning -/

/-- Exact universal natural-number inequality (`3 * k_{78} < 8 * s_{38}` for **all** `a : ℕ`;
note `3 * k_{78} ≤ 7 * s_{38}` fails at `a ≡ 5 [MOD 8]`). -/
theorem three_mul_sevenEighthsSucc_lt_eight_mul_threeEighthsSucc (a : ℕ) :
    3 * ((7 * a) / 8 + 1) < 8 * ((3 * a) / 8 + 1) := by
  have hq : a = (a / 8) * 8 + a % 8 := (Nat.div_add_mod' a 8).symm
  have hr : a % 8 < 8 := Nat.mod_lt a (by decide)
  have h7 : (7 * a) / 8 = 7 * (a / 8) + (7 * (a % 8)) / 8 := by
    conv_lhs => rw [hq]
    have heq : 7 * ((a / 8) * 8 + a % 8) = 7 * (a % 8) + (7 * (a / 8)) * 8 := by ring
    rw [heq, Nat.add_mul_div_right _ _ (by decide : 0 < 8)]
    ring
  have h3 : (3 * a) / 8 = 3 * (a / 8) + (3 * (a % 8)) / 8 := by
    conv_lhs => rw [hq]
    have heq : 3 * ((a / 8) * 8 + a % 8) = 3 * (a % 8) + (3 * (a / 8)) * 8 := by ring
    rw [heq, Nat.add_mul_div_right _ _ (by decide : 0 < 8)]
    ring
  rw [h7, h3]
  rcases (by omega :
      a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
      a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7) with
    h | h | h | h | h | h | h | h <;> rw [h] <;> omega

/-- **`c_{c4}`-Free Positive-Density `(threeEighthsConflictGraph)ᶜ` Hub-Cluster Pinning**:
Across any `T' ≥ 1` pairwise-disjoint `((7 * a) / 8 + 1)`-blocks `J' : Fin T' → Finset V` inside `W`,
whenever `T' ^ 2 < D_q * nonConflictPairs.card` (`1 ≤ D_q`), two-stage pigeonholing pins a hub block
`u₀ : Fin T'`, a single hub vertex `x₀ ∈ J' u₀`, a neighbor index set
`S_good ⊆ Finset.univ.erase u₀`, and leaf subsets `B_sub : Fin T' → Finset V` such that:
1. `3 * T' < 8 * D_q * S_good.card`,
2. `∀ v ∈ S_good, B_sub v ⊆ J' v ∧ (3 * a) / 8 + 1 ≤ (B_sub v).card ∧ ∀ y ∈ B_sub v, G.Adj x₀ y`,
3. **`9 * (Finset.univ.biUnion J').card < 64 * D_q * (S_good.biUnion B_sub).card`**,
4. `S_good.biUnion B_sub ⊆ W.filter (fun w => G.Adj x₀ w)`, and
5. `1 + subCliqueNum G (S_good.biUnion B_sub) ≤ subCliqueNum G W` and
   `1 + subCliqueNum G (W.filter (fun w => G.Adj x₀ w)) ≤ subCliqueNum G W`. -/
theorem positiveDensity_nonThreeEighthsConflict_hub_pinning
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} {a T' D_q : ℕ} {J' : Fin T' → Finset V}
    (hT'_pos : 1 ≤ T') (hDq_pos : 1 ≤ D_q)
    (hJ'_W : ∀ t : Fin T', J' t ⊆ W)
    (hJ'_disj : ((Finset.univ : Finset (Fin T')) : Set (Fin T')).PairwiseDisjoint J')
    (hJ'_card : ∀ t : Fin T', (J' t).card = (7 * a) / 8 + 1)
    (hdense_non :
      T' ^ 2 < D_q * ((Finset.univ : Finset (Fin T')).offDiag.filter
        (fun p => ¬ (threeEighthsConflictGraph G a J').Adj p.1 p.2)).card) :
    ∃ (u₀ : Fin T') (x₀ : V) (S_good : Finset (Fin T')) (B_sub : Fin T' → Finset V),
      x₀ ∈ J' u₀ ∧
      S_good ⊆ Finset.univ.erase u₀ ∧
      3 * T' < 8 * D_q * S_good.card ∧
      (∀ v ∈ S_good,
        B_sub v ⊆ J' v ∧ (3 * a) / 8 + 1 ≤ (B_sub v).card ∧ ∀ y ∈ B_sub v, G.Adj x₀ y) ∧
      9 * (Finset.univ.biUnion J').card < 64 * D_q * (S_good.biUnion B_sub).card ∧
      S_good.biUnion B_sub ⊆ W.filter (fun w => G.Adj x₀ w) ∧
      1 + subCliqueNum G (S_good.biUnion B_sub) ≤ subCliqueNum G W ∧
      1 + subCliqueNum G (W.filter (fun w => G.Adj x₀ w)) ≤ subCliqueNum G W := by
  let H_cf := threeEighthsConflictGraph G a J'
  let N_good : Fin T' → Finset (Fin T') := fun u =>
    (Finset.univ.erase u).filter (fun v => ¬ H_cf.Adj u v)
  have hoff_eq :
      ((Finset.univ : Finset (Fin T')).offDiag.filter (fun p => ¬ H_cf.Adj p.1 p.2)).card =
        ∑ u : Fin T', (N_good u).card := by
    have hbij :
        (Finset.univ : Finset (Fin T')).offDiag.filter (fun p => ¬ H_cf.Adj p.1 p.2) =
          (Finset.univ : Finset (Fin T')).biUnion
            (fun u => (N_good u).image (fun v => (u, v))) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, and_true,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq, N_good]
      constructor
      · rintro ⟨hne, hnadj⟩
        exact ⟨u, v, ⟨hne.symm, hnadj⟩, rfl, rfl⟩
      · rintro ⟨u', v', ⟨hne, hnadj⟩, rfl, rfl⟩
        exact ⟨hne.symm, hnadj⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun u _ => ?_)
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr (fun p hp1 hp2 => ?_)
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- Step 1: Pin hub block `u₀` with `T' < D_q * (N_good u₀).card`.
  have hex_u₀ : ∃ u₀ : Fin T', T' < D_q * (N_good u₀).card := by
    by_contra hno
    push Not at hno
    have hsum_le : D_q * (∑ u : Fin T', (N_good u).card) ≤ T' ^ 2 := by
      calc D_q * (∑ u : Fin T', (N_good u).card)
          = ∑ u : Fin T', D_q * (N_good u).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _u : Fin T', T' := Finset.sum_le_sum (fun u _ => hno u)
        _ = T' ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]
    rw [← hoff_eq] at hsum_le
    dsimp only [H_cf] at hsum_le
    omega
  obtain ⟨u₀, hu₀_gt⟩ := hex_u₀
  have hNg_pos : 1 ≤ (N_good u₀).card := by
    by_contra h0
    have heq0 : (N_good u₀).card = 0 := by omega
    rw [heq0, mul_zero] at hu₀_gt
    omega
  -- Step 2: Choose `((3 * a) / 8 + 1)` complete pairs `(A_sub v, B_sub v)` for each `v ∈ N_good u₀`.
  let s_38 := (3 * a) / 8 + 1
  let k_78 := (7 * a) / 8 + 1
  have hex_pair : ∀ v : Fin T',
      ∃ A_v B_v : Finset V,
        (v ∈ N_good u₀ →
          A_v ⊆ J' u₀ ∧ B_v ⊆ J' v ∧ s_38 ≤ A_v.card ∧ s_38 ≤ B_v.card ∧
          IsCompletePair G A_v B_v) := by
    intro v
    by_cases hv : v ∈ N_good u₀
    · have hv_mem := Finset.mem_filter.mp hv
      have hne : u₀ ≠ v := (Finset.mem_erase.mp hv_mem.1).1.symm
      obtain ⟨A', hA', B', hB', hAc, hBc, hcp⟩ :=
        nonThreeEighthsConflict_has_completePair G a J' hne hv_mem.2
      exact ⟨A', B', fun _ => ⟨hA', hB', hAc, hBc, hcp⟩⟩
    · exact ⟨∅, ∅, fun h => False.elim (hv h)⟩
  choose A_sub B_sub hpair using hex_pair
  -- Step 3: Double-count `(x, v) ∈ J' u₀ × N_good u₀` with `x ∈ A_sub v` to pin `x₀ ∈ J' u₀`.
  have hdouble :
      ∑ x ∈ J' u₀, ((N_good u₀).filter (fun v => x ∈ A_sub v)).card =
        ∑ v ∈ N_good u₀, (A_sub v).card := by
    calc ∑ x ∈ J' u₀, ((N_good u₀).filter (fun v => x ∈ A_sub v)).card
        = ∑ x ∈ J' u₀, ∑ v ∈ N_good u₀, (if x ∈ A_sub v then 1 else 0) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.card_filter]
      _ = ∑ v ∈ N_good u₀, ∑ x ∈ J' u₀, (if x ∈ A_sub v then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ v ∈ N_good u₀, (A_sub v).card := by
            refine Finset.sum_congr rfl (fun v hv => ?_)
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (hpair v hv).1]
  have h3_lt_8 : 3 * k_78 < 8 * s_38 :=
    three_mul_sevenEighthsSucc_lt_eight_mul_threeEighthsSucc a
  have hex_x₀ : ∃ x₀ ∈ J' u₀,
      3 * (N_good u₀).card < 8 * ((N_good u₀).filter (fun v => x₀ ∈ A_sub v)).card := by
    by_contra hno
    push Not at hno
    have hupper :
        8 * (∑ x ∈ J' u₀, ((N_good u₀).filter (fun v => x ∈ A_sub v)).card) ≤
          3 * k_78 * (N_good u₀).card := by
      calc 8 * (∑ x ∈ J' u₀, ((N_good u₀).filter (fun v => x ∈ A_sub v)).card)
          = ∑ x ∈ J' u₀, 8 * ((N_good u₀).filter (fun v => x ∈ A_sub v)).card :=
              Finset.mul_sum _ _ _
        _ ≤ ∑ _x ∈ J' u₀, 3 * (N_good u₀).card := Finset.sum_le_sum hno
        _ = 3 * k_78 * (N_good u₀).card := by
              rw [Finset.sum_const, hJ'_card u₀, smul_eq_mul]
              ring
    have hlower :
        8 * s_38 * (N_good u₀).card ≤
          8 * (∑ v ∈ N_good u₀, (A_sub v).card) := by
      have h1 : (N_good u₀).card * s_38 ≤ ∑ v ∈ N_good u₀, (A_sub v).card := by
        calc (N_good u₀).card * s_38
            = ∑ _v ∈ N_good u₀, s_38 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ N_good u₀, (A_sub v).card :=
              Finset.sum_le_sum (fun v hv => (hpair v hv).2.2.1)
      calc 8 * s_38 * (N_good u₀).card
          = 8 * ((N_good u₀).card * s_38) := by ring
        _ ≤ 8 * (∑ v ∈ N_good u₀, (A_sub v).card) := Nat.mul_le_mul_left 8 h1
    have hstrict : 3 * k_78 * (N_good u₀).card < 8 * s_38 * (N_good u₀).card :=
      Nat.mul_lt_mul_of_pos_right h3_lt_8 hNg_pos
    rw [hdouble] at hupper
    omega
  obtain ⟨x₀, hx₀, hx₀_gt⟩ := hex_x₀
  let S_good := (N_good u₀).filter (fun v => x₀ ∈ A_sub v)
  have hS_sub : S_good ⊆ Finset.univ.erase u₀ :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have h3T'_lt : 3 * T' < 8 * D_q * S_good.card := by
    calc 3 * T'
        < 3 * (D_q * (N_good u₀).card) :=
          Nat.mul_lt_mul_of_pos_left hu₀_gt (by decide : 0 < 3)
      _ = D_q * (3 * (N_good u₀).card) := by ring
      _ < D_q * (8 * S_good.card) := Nat.mul_lt_mul_of_pos_left hx₀_gt hDq_pos
      _ = 8 * D_q * S_good.card := by ring
  have hB_props : ∀ v ∈ S_good,
      B_sub v ⊆ J' v ∧ s_38 ≤ (B_sub v).card ∧ ∀ y ∈ B_sub v, G.Adj x₀ y := by
    intro v hv
    obtain ⟨hv_Ng, hx₀_Av⟩ := Finset.mem_filter.mp hv
    obtain ⟨_, hBv, _, hBc, _, hadj⟩ := hpair v hv_Ng
    exact ⟨hBv, hBc, fun y hy => hadj x₀ hx₀_Av y hy⟩
  have hdisj_B : (S_good : Set (Fin T')).PairwiseDisjoint B_sub := by
    intro v₁ hv₁ v₂ hv₂ hne
    exact (hJ'_disj (Finset.mem_univ v₁) (Finset.mem_univ v₂) hne).mono
      (hB_props v₁ hv₁).1 (hB_props v₂ hv₂).1
  have hbi_ge : S_good.card * s_38 ≤ (S_good.biUnion B_sub).card := by
    rw [Finset.card_biUnion hdisj_B]
    calc S_good.card * s_38
        = ∑ _v ∈ S_good, s_38 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ S_good, (B_sub v).card :=
          Finset.sum_le_sum (fun v hv => (hB_props v hv).2.1)
  have hbiJ_eq : (Finset.univ.biUnion J').card = T' * k_78 := by
    rw [Finset.card_biUnion hJ'_disj]
    calc ∑ t : Fin T', (J' t).card
        = ∑ _t : Fin T', k_78 := Finset.sum_congr rfl (fun t _ => hJ'_card t)
      _ = T' * k_78 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h9_lt_64 :
      9 * (Finset.univ.biUnion J').card < 64 * D_q * (S_good.biUnion B_sub).card := by
    rw [hbiJ_eq]
    calc 9 * (T' * k_78)
        = (3 * T') * (3 * k_78) := by ring
      _ < (8 * D_q * S_good.card) * (8 * s_38) := Nat.mul_lt_mul'' h3T'_lt h3_lt_8
      _ = 64 * D_q * (S_good.card * s_38) := by ring
      _ ≤ 64 * D_q * (S_good.biUnion B_sub).card := Nat.mul_le_mul_left (64 * D_q) hbi_ge
  have hsub_NW : S_good.biUnion B_sub ⊆ W.filter (fun w => G.Adj x₀ w) := by
    refine Finset.biUnion_subset.mpr (fun v hv y hy => ?_)
    exact Finset.mem_filter.mpr ⟨hJ'_W v ((hB_props v hv).1 hy), (hB_props v hv).2.2 y hy⟩
  have hx₀_W : x₀ ∈ W := hJ'_W u₀ hx₀
  have hclq_NW : 1 + subCliqueNum G (W.filter (fun w => G.Adj x₀ w)) ≤ subCliqueNum G W := by
    let NW := W.filter (fun w => G.Adj x₀ w)
    obtain ⟨C, hC_NW, hC_clq, hC_card⟩ := exists_isClique_card_eq_subCliqueNum G NW
    have hx₀_not_C : x₀ ∉ C := fun h => G.loopless.irrefl x₀ (Finset.mem_filter.mp (hC_NW h)).2
    have hins_W : insert x₀ C ⊆ W :=
      Finset.insert_subset_iff.mpr ⟨hx₀_W, hC_NW.trans (Finset.filter_subset _ W)⟩
    have hins_clq : G.IsClique ((insert x₀ C : Finset V) : Set V) := by
      intro y₁ hy₁ y₂ hy₂ hne
      rcases Finset.mem_insert.mp hy₁ with rfl | hy₁C <;>
        rcases Finset.mem_insert.mp hy₂ with rfl | hy₂C
      · exact False.elim (hne rfl)
      · exact (Finset.mem_filter.mp (hC_NW hy₂C)).2
      · exact (Finset.mem_filter.mp (hC_NW hy₁C)).2.symm
      · exact hC_clq hy₁C hy₂C hne
    have hle := card_le_subCliqueNum_of_subset hins_W hins_clq
    rw [Finset.card_insert_of_notMem hx₀_not_C, hC_card] at hle
    dsimp only [NW] at hle
    omega
  have hclq_bi : 1 + subCliqueNum G (S_good.biUnion B_sub) ≤ subCliqueNum G W :=
    (Nat.add_le_add_left (subCliqueNum_mono hsub_NW) 1).trans hclq_NW
  exact ⟨u₀, x₀, S_good, B_sub, hx₀, hS_sub, h3T'_lt, hB_props, h9_lt_64, hsub_NW,
    hclq_bi, hclq_NW⟩

/-! ## Part 3: Ultra-Dense Conflict `> 1 / 48` Co-Density Forcing, `(7 / 8)`-Packing Closure, & `Fin 16` Witness -/

/-- **Ultra-Dense `threeEighthsConflictGraph` Forces `> 1 / 48` Global Non-Edge Density & Out-Hub Pinning**:
Suppose `G` is `InducedFree (cycleGraph 6)`, `1 ≤ T'`, `2 ≤ a`, and `J' : Fin T' → Finset V` is a
pairwise-disjoint family of `((7 * a) / 8 + 1)`-independent sets inside `W` with
`8 * nonConflictPairs.card ≤ T' ^ 2`. Then:
1. **Unconditional `> 1 / 48` Non-Edge Density on `⋃ J'` (for ALL `1 ≤ T'`, `2 ≤ a`)**:
   `(Finset.univ.biUnion J').card ^ 2 < 48 * (∑ u ∈ Finset.univ.biUnion J', ((Finset.univ.biUnion J').filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card)`
   (combining internal block non-edges for `T' ≤ 7` with `> k_{78} ^ 2 / 36` cross-block non-edges
   for `8 ≤ T'`), and
2. **`(> a / 4)`-Non-Degree Out-Hub Block Pinning (when `16 ≤ T'`, `8 ≤ a`, `subIndepNum G W ≤ a`)**:
   There exists a hub block `u_star : Fin T'` such that strictly more than `(3 / 8) * T'` other
   blocks `v ∈ Finset.univ.erase u_star` admit a single vertex `x ∈ J' u_star` having `> a / 4`
   non-neighbors in `J' v`. -/
theorem ultraDense_threeEighthsConflict_nonedgeDensity_and_outHub
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} {a T' : ℕ} {J' : Fin T' → Finset V}
    (hT'_pos : 1 ≤ T') (ha_ge2 : 2 ≤ a)
    (hJ'_W : ∀ t : Fin T', J' t ⊆ W)
    (hJ'_disj : ((Finset.univ : Finset (Fin T')) : Set (Fin T')).PairwiseDisjoint J')
    (hJ'_ind : ∀ t : Fin T', G.IsIndepSet ((J' t) : Set V))
    (hJ'_card : ∀ t : Fin T', (J' t).card = (7 * a) / 8 + 1)
    (hultra :
      8 * ((Finset.univ : Finset (Fin T')).offDiag.filter
        (fun p => ¬ (threeEighthsConflictGraph G a J').Adj p.1 p.2)).card ≤ T' ^ 2) :
    let U_J := Finset.univ.biUnion J'
    U_J.card ^ 2 < 48 * (∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card) ∧
    (16 ≤ T' → 8 ≤ a → subIndepNum G W ≤ a →
      ∃ u_star : Fin T',
        3 * T' < 8 * ((Finset.univ.erase u_star).filter
          (fun v => ∃ x ∈ J' u_star, a / 4 < ((J' v).filter (fun y => ¬ G.Adj x y)).card)).card) := by
  let U_J := Finset.univ.biUnion J'
  let k_78 := (7 * a) / 8 + 1
  have hk_ge2 : 2 ≤ k_78 := by dsimp only [k_78]; omega
  have hUJ_card : U_J.card = T' * k_78 := by
    dsimp only [U_J]
    rw [Finset.card_biUnion hJ'_disj]
    calc ∑ t : Fin T', (J' t).card
        = ∑ _t : Fin T', k_78 := Finset.sum_congr rfl (fun t _ => hJ'_card t)
      _ = T' * k_78 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨hEnon_eq, _⟩ :=
    sum_offDiag_crossNonedges_add_internal_eq G J' hJ'_W hJ'_disj hJ'_ind hJ'_card
  let H_cf := threeEighthsConflictGraph G a J'
  let off := (Finset.univ : Finset (Fin T')).offDiag
  let cfPairs := off.filter (fun p => H_cf.Adj p.1 p.2)
  let nonCfPairs := off.filter (fun p => ¬ H_cf.Adj p.1 p.2)
  have hoff_card : off.card = T' ^ 2 - T' := by
    dsimp only [off]
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, sq]
  have hpart_off : cfPairs.card + nonCfPairs.card = T' ^ 2 - T' := by
    rw [← hoff_card]
    exact Finset.card_filter_add_card_filter_not _
  -- Part 1: `U_J.card ^ 2 < 48 * E_non(U_J)` for ALL `1 ≤ T'` and `2 ≤ a`.
  have h48 : U_J.card ^ 2 <
      48 * (∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card) := by
    rw [← hEnon_eq, hUJ_card]
    by_cases hT8 : T' < 8
    · -- Small `T' ≤ 7`: internal independent-block non-edges `T' * (k_78 * (k_78 - 1))` already exceed `U_J^2 / 48`!
      have hk_rel : k_78 ≤ 2 * (k_78 - 1) := by omega
      have h1 : (T' * k_78) ^ 2 < 24 * T' * k_78 ^ 2 := by
        have hT2 : T' ^ 2 < 24 * T' := by nlinarith
        have hk2_pos : 0 < k_78 ^ 2 := by positivity
        calc (T' * k_78) ^ 2 = T' ^ 2 * k_78 ^ 2 := by ring
          _ < (24 * T') * k_78 ^ 2 := Nat.mul_lt_mul_of_pos_right hT2 hk2_pos
          _ = 24 * T' * k_78 ^ 2 := by ring
      have h2 : 24 * T' * k_78 ^ 2 ≤ 48 * (T' * (k_78 * (k_78 - 1))) := by
        calc 24 * T' * k_78 ^ 2
            = (24 * T' * k_78) * k_78 := by ring
          _ ≤ (24 * T' * k_78) * (2 * (k_78 - 1)) := Nat.mul_le_mul_left _ hk_rel
          _ = 48 * (T' * (k_78 * (k_78 - 1))) := by ring
      exact lt_of_lt_of_le h1 (h2.trans (Nat.mul_le_mul_left 48 (Nat.le_add_left _ _)))
    · -- `8 ≤ T'`: `3 * T' ^ 2 ≤ 4 * cfPairs.card`, and each conflicting pair has `k_78 ^ 2 < 36 * bipNonedges`.
      have hT_ge8 : 8 ≤ T' := Nat.le_of_not_lt hT8
      have hcf_ge : 3 * T' ^ 2 ≤ 4 * cfPairs.card := by
        have h8T : 8 * T' ≤ T' ^ 2 := by nlinarith
        have hsub : (T' ^ 2 - T') + T' = T' ^ 2 := Nat.sub_add_cancel (by nlinarith)
        have hult' : 8 * nonCfPairs.card ≤ T' ^ 2 := hultra
        omega
      have hcf_pos : 1 ≤ cfPairs.card := by nlinarith
      have hpair_lt : ∀ p ∈ cfPairs, k_78 ^ 2 < 36 * bipNonedges G (J' p.1) (J' p.2) := by
        intro p hp
        obtain ⟨hp_off, hp_adj⟩ := Finset.mem_filter.mp hp
        have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp_off).2.2
        have hdisj_p : Disjoint (J' p.1) (J' p.2) :=
          hJ'_disj (Finset.mem_univ p.1) (Finset.mem_univ p.2) hne
        exact threeEighthsConflict_adj_quadraticNonedges_of_inducedFree_cycleGraph_six
          hfree hdisj_p (hJ'_ind p.1) (hJ'_ind p.2) (hJ'_card p.1) (hJ'_card p.2) hp_adj
      have hsum_cf :
          cfPairs.card * k_78 ^ 2 < 36 * (∑ p ∈ cfPairs, bipNonedges G (J' p.1) (J' p.2)) := by
        have hne_cf : cfPairs.Nonempty := Finset.card_pos.mp hcf_pos
        calc cfPairs.card * k_78 ^ 2
            = ∑ _p ∈ cfPairs, k_78 ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ < ∑ p ∈ cfPairs, 36 * bipNonedges G (J' p.1) (J' p.2) :=
              Finset.sum_lt_sum_of_nonempty hne_cf hpair_lt
          _ = 36 * (∑ p ∈ cfPairs, bipNonedges G (J' p.1) (J' p.2)) :=
              (Finset.mul_sum _ _ _).symm
      have hsub_sum :
          ∑ p ∈ cfPairs, bipNonedges G (J' p.1) (J' p.2) ≤
            ∑ p ∈ off, bipNonedges G (J' p.1) (J' p.2) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ off)
      have h3_lt_144 :
          3 * (T' * k_78) ^ 2 <
            3 * (48 * ((∑ p ∈ off, bipNonedges G (J' p.1) (J' p.2)) + T' * (k_78 * (k_78 - 1)))) := by
        calc 3 * (T' * k_78) ^ 2
            = (3 * T' ^ 2) * k_78 ^ 2 := by ring
          _ ≤ (4 * cfPairs.card) * k_78 ^ 2 := Nat.mul_le_mul_right _ hcf_ge
          _ = 4 * (cfPairs.card * k_78 ^ 2) := by ring
          _ < 4 * (36 * (∑ p ∈ cfPairs, bipNonedges G (J' p.1) (J' p.2))) :=
              Nat.mul_lt_mul_of_pos_left hsum_cf (by decide : 0 < 4)
          _ = 144 * (∑ p ∈ cfPairs, bipNonedges G (J' p.1) (J' p.2)) := by ring
          _ ≤ 144 * ((∑ p ∈ off, bipNonedges G (J' p.1) (J' p.2)) + T' * (k_78 * (k_78 - 1))) :=
              Nat.mul_le_mul_left 144 (hsub_sum.trans (Nat.le_add_right _ _))
          _ = 3 * (48 * ((∑ p ∈ off, bipNonedges G (J' p.1) (J' p.2)) + T' * (k_78 * (k_78 - 1)))) := by
              ring
      exact Nat.lt_of_mul_lt_mul_left h3_lt_144
  refine ⟨h48, ?_⟩
  -- Part 2: When `16 ≤ T'`, `8 ≤ a`, and `subIndepNum G W ≤ a`, pin an out-hub `u_star`.
  intro hT16 ha8 hW_ind
  let outArrow : Fin T' → Fin T' → Prop := fun u v =>
    ∃ x ∈ J' u, a / 4 < ((J' v).filter (fun y => ¬ G.Adj x y)).card
  let outPairs := off.filter (fun p => outArrow p.1 p.2)
  have hcf_cov : cfPairs ⊆ outPairs ∪ outPairs.image Prod.swap := by
    intro p hp
    obtain ⟨hp_off, hp_adj⟩ := Finset.mem_filter.mp hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp_off).2.2
    have hdisj_p : Disjoint (J' p.1) (J' p.2) :=
      hJ'_disj (Finset.mem_univ p.1) (Finset.mem_univ p.2) hne
    obtain ⟨_, hdir, _⟩ :=
      threeEighthsConflict_adj_quarterNondeg_and_quadraticNonedges_of_inducedFree_cycleGraph_six
        hfree ha8 (hJ'_W p.1) (hJ'_W p.2) hdisj_p (hJ'_ind p.1) (hJ'_ind p.2) hW_ind
        (hJ'_card p.1) (hJ'_card p.2) hp_adj
    rw [Finset.mem_union]
    rcases hdir with hL | ⟨y₀, hy₀, hgt_y₀⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp_off, hL⟩)
    · right
      have hswap_off : p.swap ∈ off := by
        simp only [off, Finset.mem_offDiag, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
        exact hne.symm
      have heq_f :
          (J' p.1).filter (fun x => ¬ G.Adj x y₀) =
            (J' p.1).filter (fun x => ¬ G.Adj y₀ x) := by
        refine Finset.filter_congr (fun x _ => ?_)
        rw [G.adj_comm]
      have hswap_arr : outArrow p.swap.1 p.swap.2 :=
        ⟨y₀, hy₀, by simpa only [Prod.snd_swap, ← heq_f] using hgt_y₀⟩
      exact Finset.mem_image.mpr ⟨p.swap, Finset.mem_filter.mpr ⟨hswap_off, hswap_arr⟩,
        Prod.swap_swap p⟩
  have hcf_le_2out : cfPairs.card ≤ 2 * outPairs.card := by
    calc cfPairs.card
        ≤ (outPairs ∪ outPairs.image Prod.swap).card := Finset.card_le_card hcf_cov
      _ ≤ outPairs.card + (outPairs.image Prod.swap).card := Finset.card_union_le _ _
      _ ≤ outPairs.card + outPairs.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * outPairs.card := by ring
  have h3T2_lt_8out : 3 * T' ^ 2 < 8 * outPairs.card := by
    have h16T : 16 * T' ≤ T' ^ 2 := by nlinarith
    have hsub : (T' ^ 2 - T') + T' = T' ^ 2 := Nat.sub_add_cancel (by nlinarith)
    have hT2_pos : 0 < T' ^ 2 := by positivity
    have hult' : 8 * nonCfPairs.card ≤ T' ^ 2 := hultra
    omega
  let N_out : Fin T' → Finset (Fin T') := fun u =>
    (Finset.univ.erase u).filter (fun v => outArrow u v)
  have hout_eq : outPairs.card = ∑ u : Fin T', (N_out u).card := by
    have hbij :
        outPairs = (Finset.univ : Finset (Fin T')).biUnion
          (fun u => (N_out u).image (fun v => (u, v))) := by
      ext ⟨u, v⟩
      simp only [outPairs, off, N_out, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
        true_and, and_true, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨hne, harr⟩
        exact ⟨u, v, ⟨hne.symm, harr⟩, rfl, rfl⟩
      · rintro ⟨u', v', ⟨hne, harr⟩, rfl, rfl⟩
        exact ⟨hne.symm, harr⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun u _ => ?_)
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr (fun p hp1 hp2 => ?_)
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  by_contra hno
  push Not at hno
  have hsum_le : 8 * (∑ u : Fin T', (N_out u).card) ≤ 3 * T' ^ 2 := by
    calc 8 * (∑ u : Fin T', (N_out u).card)
        = ∑ u : Fin T', 8 * (N_out u).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _u : Fin T', 3 * T' := Finset.sum_le_sum (fun u _ => hno u)
      _ = 3 * T' ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  rw [← hout_eq] at hsum_le
  omega

/-- **Co-Sparse `≤ 1 / 48` Subcores Force Unconditional `(3 a / 8 + 1)`-Complete-Pair Hub Pinning**:
Whenever `G` is `InducedFree (cycleGraph 6)`, `1 ≤ T'`, `2 ≤ a`, and a pairwise-disjoint
`((7 * a) / 8 + 1)`-independent packing `J' : Fin T' → Finset V` inside `W` has non-edge density at
most `1 / 48` on `U_J := Finset.univ.biUnion J'`
(`48 * E_non(U_J) ≤ U_J.card ^ 2`), ultra-dense conflict is **impossible**
(`T' ^ 2 < 8 * nonConflictPairs.card`), pinning a hub vertex `x₀ ∈ J' u₀` with
`9 * U_J.card < 512 * (W.filter (fun w => G.Adj x₀ w)).card` and
`1 + subCliqueNum G (W.filter (fun w => G.Adj x₀ w)) ≤ subCliqueNum G W`. -/
theorem coSparse_sevenEighthsPacking_forces_hubPinning
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} {a T' : ℕ} {J' : Fin T' → Finset V}
    (hT'_pos : 1 ≤ T') (ha_ge2 : 2 ≤ a)
    (hJ'_W : ∀ t : Fin T', J' t ⊆ W)
    (hJ'_disj : ((Finset.univ : Finset (Fin T')) : Set (Fin T')).PairwiseDisjoint J')
    (hJ'_ind : ∀ t : Fin T', G.IsIndepSet ((J' t) : Set V))
    (hJ'_card : ∀ t : Fin T', (J' t).card = (7 * a) / 8 + 1)
    (hcoSparse :
      let U_J := Finset.univ.biUnion J'
      48 * (∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card) ≤ U_J.card ^ 2) :
    ∃ (u₀ : Fin T') (x₀ : V) (S_good : Finset (Fin T')) (B_sub : Fin T' → Finset V),
      x₀ ∈ J' u₀ ∧
      S_good ⊆ Finset.univ.erase u₀ ∧
      3 * T' < 64 * S_good.card ∧
      9 * (Finset.univ.biUnion J').card < 512 * (S_good.biUnion B_sub).card ∧
      S_good.biUnion B_sub ⊆ W.filter (fun w => G.Adj x₀ w) ∧
      1 + subCliqueNum G (S_good.biUnion B_sub) ≤ subCliqueNum G W ∧
      1 + subCliqueNum G (W.filter (fun w => G.Adj x₀ w)) ≤ subCliqueNum G W := by
  have hdense_non :
      T' ^ 2 < 8 * ((Finset.univ : Finset (Fin T')).offDiag.filter
        (fun p => ¬ (threeEighthsConflictGraph G a J').Adj p.1 p.2)).card := by
    by_contra hnot
    have hultra := Nat.le_of_not_lt hnot
    have hgt := (ultraDense_threeEighthsConflict_nonedgeDensity_and_outHub
      hfree hT'_pos ha_ge2 hJ'_W hJ'_disj hJ'_ind hJ'_card hultra).1
    omega
  obtain ⟨u₀, x₀, S_good, B_sub, hx₀, hS_sub, h3T', _, h9_64, hsub_NW, hclq_bi, hclq_NW⟩ :=
    positiveDensity_nonThreeEighthsConflict_hub_pinning G hT'_pos (D_q := 8) (by decide : 1 ≤ 8)
      hJ'_W hJ'_disj hJ'_card hdense_non
  exact ⟨u₀, x₀, S_good, B_sub, hx₀, hS_sub, by simpa using h3T', by simpa using h9_64,
    hsub_NW, hclq_bi, hclq_NW⟩

/-- **Unified `1 / 144`-Covering `((7 * a) / 8 + 1)`-Packing Closure / Dense-Pivot / Ultra-Dense
Conflict Dichotomy** (covering both depth-`1` primal `J_new` where `7 * W.card < 32 * |⋃ J_new|` and
depth-`2` primal `J_new₂` where `W.card < 28 * |⋃ J_new₂|`, since `144 * 512 / 9 = 8192`):
Under unchanged `(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`, `0 < c`, `8 ≤ a`, and
`subIndepNum G W = a`, any `((7 * a) / 8 + 1)`-independent packing `J' : Fin T' → Finset V` inside `W`
with `1 ≤ T'` and `W.card ≤ 144 * (Finset.univ.biUnion J').card` satisfies **either**:
1. **Direct Scale-Free Potential Closure**:
   `∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧ (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E`,
2. **Macroscopic `> 1 / 8192` Pivot Neighborhood with Strictly Persisting `(7 / 8)`-Independence**:
   `∃ x₀ ∈ W, W.card < 8192 * (W.filter (fun w => G.Adj x₀ w)).card ∧ 1 + subCliqueNum G (W.filter (fun w => G.Adj x₀ w)) ≤ subCliqueNum G W ∧ 7 * a < 8 * subIndepNum G (W.filter (fun w => G.Adj x₀ w))`, **or**
3. **Ultra-Dense `threeEighthsConflictGraph` (`8 * nonConflictPairs.card ≤ T' ^ 2`)**:
   `(Finset.univ.biUnion J').card ^ 2 < 48 * E_non(Finset.univ.biUnion J')` together with an out-hub
   block `u_star` (whenever `16 ≤ T'`) having `3 * T' < 8 * outDeg(u_star)` `(> a / 4)`-non-degree arrows. -/
theorem sevenEighthsPacking_144_closes_or_densePivot_or_ultraDenseConflict
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} {a T' : ℕ} {c E : ℝ} {J' : Fin T' → Finset V}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hT'_pos : 1 ≤ T') (ha_ge8 : 8 ≤ a)
    (hW_ind : subIndepNum G W = a)
    (hJ'_W : ∀ t : Fin T', J' t ⊆ W)
    (hJ'_disj : ((Finset.univ : Finset (Fin T')) : Set (Fin T')).PairwiseDisjoint J')
    (hJ'_ind : ∀ t : Fin T', G.IsIndepSet ((J' t) : Set V))
    (hJ'_card : ∀ t : Fin T', (J' t).card = (7 * a) / 8 + 1)
    (hW_144 : W.card ≤ 144 * (Finset.univ.biUnion J').card) :
    (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
      (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    (∃ x₀ ∈ W,
      W.card < 8192 * (W.filter (fun w => G.Adj x₀ w)).card ∧
      1 + subCliqueNum G (W.filter (fun w => G.Adj x₀ w)) ≤ subCliqueNum G W ∧
      7 * a < 8 * subIndepNum G (W.filter (fun w => G.Adj x₀ w))) ∨
    (8 * ((Finset.univ : Finset (Fin T')).offDiag.filter
        (fun p => ¬ (threeEighthsConflictGraph G a J').Adj p.1 p.2)).card ≤ T' ^ 2 ∧
     let U_J := Finset.univ.biUnion J'
     U_J.card ^ 2 < 48 * (∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card) ∧
     (16 ≤ T' →
       ∃ u_star : Fin T',
         3 * T' < 8 * ((Finset.univ.erase u_star).filter
           (fun v => ∃ x ∈ J' u_star, a / 4 < ((J' v).filter (fun y => ¬ G.Adj x y)).card)).card)) := by
  by_cases hdense_non :
      T' ^ 2 < 8 * ((Finset.univ : Finset (Fin T')).offDiag.filter
        (fun p => ¬ (threeEighthsConflictGraph G a J').Adj p.1 p.2)).card
  · obtain ⟨u₀, x₀, S_good, B_sub, hx₀, _, _, _, h9_512, hsub_NW, _, hclq_NW⟩ :=
      positiveDensity_nonThreeEighthsConflict_hub_pinning G hT'_pos (D_q := 8) (by decide : 1 ≤ 8)
        hJ'_W hJ'_disj hJ'_card hdense_non
    let NW := W.filter (fun w => G.Adj x₀ w)
    have hNW_ge : (S_good.biUnion B_sub).card ≤ NW.card := Finset.card_le_card hsub_NW
    have hW_lt_8192 : W.card < 8192 * NW.card := by
      have h9 : 9 * W.card < 9 * (8192 * NW.card) := by
        calc 9 * W.card
            ≤ 9 * (144 * (Finset.univ.biUnion J').card) := Nat.mul_le_mul_left 9 hW_144
          _ = 144 * (9 * (Finset.univ.biUnion J').card) := by ring
          _ < 144 * ((64 * 8) * (S_good.biUnion B_sub).card) :=
              Nat.mul_lt_mul_of_pos_left h9_512 (by decide : 0 < 144)
          _ ≤ 144 * ((64 * 8) * NW.card) :=
              Nat.mul_le_mul_left 144 (Nat.mul_le_mul_left (64 * 8) hNW_ge)
          _ = 9 * (8192 * NW.card) := by ring
      omega
    have hx₀_W : x₀ ∈ W := hJ'_W u₀ hx₀
    have hx₀_not_NW : x₀ ∉ NW := fun h => G.loopless.irrefl x₀ (Finset.mem_filter.mp h).2
    have hNW_W : NW ⊆ W := Finset.filter_subset _ W
    have hNW_lt_W : NW.card < W.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hNW_W, fun heq => hx₀_not_NW (heq ▸ hx₀_W)⟩)
    have hW_pos : 1 ≤ W.card := Finset.card_pos.mpr ⟨x₀, hx₀_W⟩
    have hNW_ne : NW.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hdrop : 8 * subIndepNum G NW ≤ 7 * a
    · left
      have hdrop_W : 8 * subIndepNum G NW ≤ 7 * subIndepNum G W := by rwa [hW_ind]
      have hpot := sevenEighthsDrop_8192_closes_scaleFree_potential G hc_pos hE_pivot
        hW_lt_8192.le hdrop_W
      rw [hW_ind] at hpot
      exact ⟨NW, hNW_W, hNW_ne, hNW_lt_W, hpot⟩
    · right; left
      exact ⟨x₀, hx₀_W, hW_lt_8192, hclq_NW, Nat.lt_of_not_le hdrop⟩
  · right; right
    have hultra := Nat.le_of_not_lt hdense_non
    obtain ⟨h48, hout⟩ := ultraDense_threeEighthsConflict_nonedgeDensity_and_outHub
      hfree hT'_pos (by omega) hJ'_W hJ'_disj hJ'_ind hJ'_card hultra
    exact ⟨hultra, h48, fun hT16 => hout hT16 ha_ge8 hW_ind.le⟩

end ClassicalThreeEighthsConflictSection

/-! ## Part 4: Concrete `Fin 16` (`8 · K_2` Matching) Witness for `threeEighthsConflictGraph` -/

private def eightMatching16Graph : SimpleGraph (Fin 16) where
  Adj x y := (x.1 < 8 ∧ y.1 = x.1 + 8) ∨ (y.1 < 8 ∧ x.1 = y.1 + 8)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableEightMatching16Adj : DecidableRel eightMatching16Graph.Adj :=
  fun x y => by
    change Decidable ((x.1 < 8 ∧ y.1 = x.1 + 8) ∨ (y.1 < 8 ∧ x.1 = y.1 + 8))
    infer_instance

/-- **Concrete `Fin 16` (`8 · K_2` Matching) Sharpness Witness**:
Two disjoint `8`-independent sets `J' 0 = {0, ..., 7}` and `J' 1 = {8, ..., 15}` (`a = 8`,
`(7 * 8) / 8 + 1 = 8`) joined by a perfect matching `x ~ x + 8` form an `InducedFree (cycleGraph 6)`
graph `G` with `subIndepNum G univ = 8` whose blocks conflict in `threeEighthsConflictGraph G 8 J'`
(since max complete pairs are `1 × 1`, strictly below `(3 * 8) / 8 + 1 = 4`) while exhibiting exact
quadratic cross-non-edges `bipNonedges G (J' 0) (J' 1) = 56` (`8 ^ 2 = 64 < 36 * 56 = 2016`). -/
theorem eightMatching16_threeEighthsConflict_witness :
    ∃ (G : SimpleGraph (Fin 16)) (_ : DecidableRel G.Adj) (J' : Fin 2 → Finset (Fin 16)),
      InducedFree (cycleGraph 6) G ∧
      subIndepNum G Finset.univ = 8 ∧
      ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint J' ∧
      (∀ t : Fin 2, G.IsIndepSet ((J' t) : Set (Fin 16)) ∧ (J' t).card = (7 * 8) / 8 + 1) ∧
      (threeEighthsConflictGraph G 8 J').Adj 0 1 ∧
      bipNonedges G (J' 0) (J' 1) = 56 := by
  let J' : Fin 2 → Finset (Fin 16) :=
    ![Finset.univ.filter (fun x : Fin 16 => x.1 < 8),
      Finset.univ.filter (fun x : Fin 16 => 8 ≤ x.1)]
  -- Max degree `1` forbids any induced `P_3`, hence `InducedFree (cycleGraph 6)`!
  have hfree : InducedFree (cycleGraph 6) eightMatching16Graph := by
    refine ⟨fun emb => ?_⟩
    have h01 : eightMatching16Graph.Adj (emb 0) (emb 1) :=
      emb.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 0 1)
    have h21 : eightMatching16Graph.Adj (emb 2) (emb 1) :=
      emb.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 2 1)
    have huniq : ∀ u v w : Fin 16,
        eightMatching16Graph.Adj u w → eightMatching16Graph.Adj v w → u = v := by decide
    exact absurd (emb.injective (huniq (emb 0) (emb 2) (emb 1) h01 h21))
      (by decide : (0 : Fin 6) ≠ 2)
  have hdisj : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint J' := by
    intro t₁ _ t₂ _ hne
    revert t₁ t₂ hne; decide
  have hJ'_props :
      ∀ t : Fin 2,
        eightMatching16Graph.IsIndepSet ((J' t) : Set (Fin 16)) ∧ (J' t).card = (7 * 8) / 8 + 1 := by
    intro t
    fin_cases t <;> refine ⟨?_, by decide⟩
    · intro x hx y hy hne hadj
      have hx' : x ∈ J' 0 := hx; have hy' : y ∈ J' 0 := hy
      revert x y hx' hy' hne hadj; decide
    · intro x hx y hy hne hadj
      have hx' : x ∈ J' 1 := hx; have hy' : y ∈ J' 1 := hy
      revert x y hx' hy' hne hadj; decide
  have hind_eq : subIndepNum eightMatching16Graph Finset.univ = 8 := by
    apply le_antisymm
    · obtain ⟨I, _, hI_ind, hI_card⟩ :=
        exists_isIndepSet_card_eq_subIndepNum eightMatching16Graph Finset.univ
      rw [← hI_card]
      let proj : Fin 16 → Fin 8 := fun x => ⟨x.1 % 8, Nat.mod_lt _ (by decide)⟩
      have hinj_I : Set.InjOn proj (I : Set (Fin 16)) := by
        intro x hx y hy heq
        have hmod : x.1 % 8 = y.1 % 8 := congrArg Fin.val heq
        by_contra hne
        have hadj_xy : ∀ u v : Fin 16, u ≠ v → u.1 % 8 = v.1 % 8 →
            eightMatching16Graph.Adj u v := by decide
        exact hI_ind hx hy hne (hadj_xy x y hne hmod)
      calc I.card = (I.image proj).card := (Finset.card_image_of_injOn hinj_I).symm
        _ ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 8 := by simp
    · have h0 := card_le_subIndepNum_of_subset (Finset.subset_univ (J' 0)) (hJ'_props 0).1
      rw [(hJ'_props 0).2] at h0
      exact h0
  have hadj_cf : (threeEighthsConflictGraph eightMatching16Graph 8 J').Adj 0 1 := by
    refine ⟨by decide, ?_⟩
    rintro ⟨A', _, B', _, hAc, hBc, _, hadj_cp⟩
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
    have hA2 : 1 < A'.card := by omega
    obtain ⟨a₁, ha₁, a₂, ha₂, hne_a⟩ := Finset.one_lt_card.mp hA2
    have huniq : ∀ u v w : Fin 16,
        eightMatching16Graph.Adj u w → eightMatching16Graph.Adj v w → u = v := by decide
    exact hne_a (huniq a₁ a₂ b (hadj_cp a₁ ha₁ b hb) (hadj_cp a₂ ha₂ b hb))
  have hnon56 : bipNonedges eightMatching16Graph (J' 0) (J' 1) = 56 := by decide
  exact ⟨eightMatching16Graph, instDecidableEightMatching16Adj, J',
    hfree, hind_eq, hdisj, hJ'_props, hadj_cf, hnon56⟩

end TruthMines.ErdosHajnal
