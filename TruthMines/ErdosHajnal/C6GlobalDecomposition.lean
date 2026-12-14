/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.IterativeSparsification

/-!
# Global High-Density vs. Multi-Block Ramsey Decomposition for Single-Forbidden `C_6`

This module bridges the **small-independence high-density regime** (`α ≤ 2` and bounded-independence
residual cores) with our **multi-block VC-dimension `≤ 2` pure-fan regime**
(`BipartitePurePairs.lean` and `IterativeSparsification.lean`) for graphs forbidding **only** `C_6`
(`InducedFree (cycleGraph 6) G`, with zero assumption excluding `(cycleGraph 6)ᶜ`):

1. **`C_6` Independence Threshold (`α(C_6) = 3`) and Bounded-Independence High-Density Cores**
   (`cycleGraph_six_indepNum_eq_three`, `inducedFree_cycleGraph_six_of_indepNum_le_two`,
   `isClique_nonNeighbors_of_subIndepNum_le_two`,
   `two_mul_card_le_subCliqueNum_of_subIndepNum_le_two`,
   `exists_coSparse_of_subIndepNum_le`, `exists_isRestrictedSubgraph_of_subIndepNum_le`,
   `card_le_pow_subCliqueNum_add_one_of_subIndepNum_le`):
   * `(cycleGraph 6).indepNum = 3`, so every graph with `G.indepNum ≤ 2` (every co-triangle-free
     graph) is automatically `InducedFree (cycleGraph 6) G` and satisfies
     `2 * |R| ≤ ω(G[R]) * (ω(G[R]) + 3)`.
   * On any nonempty residual core `R ⊆ V(G)` with `subIndepNum G R ≤ a` (`a ≥ 1`), for every
     `0 < ε ≤ 1` there exists a nonempty **strictly `ε`-co-sparse** subset `S ⊆ R`
     (`IsRestrictedSubgraph G ε S`) of size `ε ^ (a - 1) * |R| ≤ |S|`, together with the clique
     lower bound `|R| ≤ (subCliqueNum G R + 1) ^ a`.
2. **Induced-`P_4` Private-Neighborhood Anticomplete Pair Theorem in `C_6`-Free Graphs**
   (`isAnticompletePair_privateNeighbors_of_induced_P4_of_inducedFree_cycleGraph_six`):
   around **every** induced `P_4` `(v₁, v₂, v₃, v₄)` in a single-forbidden induced-`C_6`-free graph
   `G`, the private endpoint neighborhoods avoiding the interior `{v₂, v₃}` form an **exact**
   anticomplete pair (`IsAnticompletePair G X₁ X₄`).
3. **Greedy Independent-Set Core Partition and Multi-Step Ramsey Pure-Blockade Extraction**
   (`exists_indep_packing_and_bounded_residual`,
   `isIndepSet_biUnion_of_isAnticompleteBlockade`,
   `exists_ramsey_pureBlockade_of_indep_family_of_inducedFree_cycleGraph_six`,
   `global_dichotomy_of_inducedFree_cycleGraph_six`):
   partitions any induced-`C_6`-free graph `G` into a bounded-independence high-density core `R`
   (`subIndepNum G R ≤ s - 1`) and pairwise disjoint `s`-element independent sets `I₀, …, I_{r-1}`,
   proving that either `R` covers half the graph (yielding both an `ε ^ (s - 2)`-sized `ε`-co-sparse
   Rödl subset and `(n / 2) ≤ (ω(G) + 1) ^ (s - 1)`), or `r < ramseyBlockCount p q` (`n < 2 * s * N`),
   or Ramsey pure-fan iteration across `I₀, …, I_{N-1}` constructs **either** a complete blockade of
   length `p + 1` of polynomial-sized independent sets **or** an anticomplete blockade of length
   `q + 1` of independent sets whose union coalesces into a single independent set in `G`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: `α(C_6) = 3` and Bounded-Independence High-Density / Co-Sparse Cores -/

/-- `{0, 2, 4}` is a 3-element independent set in `cycleGraph 6`, and no independent set in
`cycleGraph 6` has cardinality `≥ 4` (since `{0,1}`, `{2,3}`, `{4,5}` partition `Fin 6` into three
edges), so `(cycleGraph 6).indepNum = 3`. -/
theorem cycleGraph_six_indepNum_eq_three : (cycleGraph 6).indepNum = 3 := by
  apply le_antisymm
  · unfold SimpleGraph.indepNum
    refine csSup_le ⟨0, ⟨∅, ⟨by simp, rfl⟩⟩⟩ ?_
    rintro m ⟨s, hs_ind, rfl⟩
    by_contra hgt
    have h4 : 4 ≤ s.card := by omega
    -- Partition `Fin 6` into the three edges `{0, 1}`, `{2, 3}`, `{4, 5}`:
    -- `s` can contain at most 1 vertex from each edge!
    have h01 : (s ∩ ({0, 1} : Finset (Fin 6))).card ≤ 1 := by
      by_contra h2
      have hsub : ({0, 1} : Finset (Fin 6)) ⊆ s := by
        have hle : (s ∩ ({0, 1} : Finset (Fin 6))).card ≤ ({0, 1} : Finset (Fin 6)).card :=
          Finset.card_le_card Finset.inter_subset_right
        have hc01 : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
        have heq_card : (s ∩ ({0, 1} : Finset (Fin 6))).card = ({0, 1} : Finset (Fin 6)).card := by
          omega
        have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right heq_card.ge
        rw [← heq]
        exact Finset.inter_subset_left
      have hadj : (cycleGraph 6).Adj 0 1 := by decide
      exact hs_ind (hsub (by decide)) (hsub (by decide)) (by decide) hadj
    have h23 : (s ∩ ({2, 3} : Finset (Fin 6))).card ≤ 1 := by
      by_contra h2
      have hsub : ({2, 3} : Finset (Fin 6)) ⊆ s := by
        have hle : (s ∩ ({2, 3} : Finset (Fin 6))).card ≤ ({2, 3} : Finset (Fin 6)).card :=
          Finset.card_le_card Finset.inter_subset_right
        have hc23 : ({2, 3} : Finset (Fin 6)).card = 2 := by decide
        have heq_card : (s ∩ ({2, 3} : Finset (Fin 6))).card = ({2, 3} : Finset (Fin 6)).card := by
          omega
        have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right heq_card.ge
        rw [← heq]
        exact Finset.inter_subset_left
      have hadj : (cycleGraph 6).Adj 2 3 := by decide
      exact hs_ind (hsub (by decide)) (hsub (by decide)) (by decide) hadj
    have h45 : (s ∩ ({4, 5} : Finset (Fin 6))).card ≤ 1 := by
      by_contra h2
      have hsub : ({4, 5} : Finset (Fin 6)) ⊆ s := by
        have hle : (s ∩ ({4, 5} : Finset (Fin 6))).card ≤ ({4, 5} : Finset (Fin 6)).card :=
          Finset.card_le_card Finset.inter_subset_right
        have hc45 : ({4, 5} : Finset (Fin 6)).card = 2 := by decide
        have heq_card : (s ∩ ({4, 5} : Finset (Fin 6))).card = ({4, 5} : Finset (Fin 6)).card := by
          omega
        have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right heq_card.ge
        rw [← heq]
        exact Finset.inter_subset_left
      have hadj : (cycleGraph 6).Adj 4 5 := by decide
      exact hs_ind (hsub (by decide)) (hsub (by decide)) (by decide) hadj
    have hcov : s ⊆ (s ∩ {0, 1}) ∪ ((s ∩ {2, 3}) ∪ (s ∩ {4, 5})) := by
      have huniv : ∀ y : Fin 6, y ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 6)) := by decide
      intro x hx
      have hx_u := huniv x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_u
      rcases hx_u with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hx]
    have hcard_le : s.card ≤ (s ∩ {0, 1}).card + (s ∩ {2, 3}).card + (s ∩ {4, 5}).card := by
      have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le (s ∩ ({2, 3} : Finset (Fin 6))) (s ∩ {4, 5})
      omega
    omega
  · let I₃ : Finset (Fin 6) := {0, 2, 4}
    have hcard : I₃.card = 3 := by decide
    have hind : (cycleGraph 6).IsIndepSet (I₃ : Set (Fin 6)) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      revert hx hy hxy
      fin_cases x <;> fin_cases y <;> decide
    rw [← hcard]
    exact card_le_indepNum_of_isIndepSet hind

/-- Every finite graph `G` with `G.indepNum ≤ 2` (i.e., every co-triangle-free graph) is
automatically `InducedFree (cycleGraph 6) G`. -/
theorem inducedFree_cycleGraph_six_of_indepNum_le_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2) :
    InducedFree (cycleGraph 6) G := by
  classical
  refine ⟨fun φ => ?_⟩
  let I₃ : Finset (Fin 6) := {0, 2, 4}
  let J₃ : Finset V := I₃.map φ.toEmbedding
  have hJ_card : J₃.card = 3 := by
    rw [Finset.card_map]
    decide
  have hJ_ind : G.IsIndepSet (J₃ : Set V) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    change ¬ G.Adj (φ i) (φ j)
    rw [φ.map_rel_iff]
    have hij : i ≠ j := fun h => hxy (congr_arg φ h)
    revert hi hj hij
    fin_cases i <;> fin_cases j <;> decide
  have h3_le : 3 ≤ G.indepNum := hJ_card ▸ card_le_indepNum_of_isIndepSet hJ_ind
  omega

/-- On any vertex subset `R` with `subIndepNum G R ≤ 2`, the non-neighborhood inside `R` of any
vertex `v ∈ R` is a **clique** in `G`. -/
theorem isClique_nonNeighbors_of_subIndepNum_le_two
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : Finset V} (hα : subIndepNum G R ≤ 2) {v : V} (hv : v ∈ R) :
    G.IsClique ((R.filter (fun w => v ≠ w ∧ ¬ G.Adj v w) : Finset V) : Set V) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
  by_contra hnot_adj
  let T : Finset V := {v, x, y}
  have hvx : v ≠ x := hx.2.1
  have hvy : v ≠ y := hy.2.1
  have hT_sub : T ⊆ R := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hv
    · exact hx.1
    · exact hy.1
  have hT_card : T.card = 3 := by
    dsimp only [T]
    rw [Finset.card_insert_of_notMem (by simp [hvx, hvy]),
      Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
  have hT_ind : G.IsIndepSet (T : Set V) := by
    intro a ha b hb hab
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hx.2.2
    · exact hy.2.2
    · exact fun h => hx.2.2 h.symm
    · exact (hab rfl).elim
    · exact hnot_adj
    · exact fun h => hy.2.2 h.symm
    · exact fun h => hnot_adj h.symm
    · exact (hab rfl).elim
  have h3_le : 3 ≤ subIndepNum G R := hT_card ▸ card_le_subIndepNum_of_subset hT_sub hT_ind
  omega

/-- On any subset `R` with `subIndepNum G R ≤ 2`, `2 * R.card ≤ subCliqueNum G R * (subCliqueNum G R + 3)`. -/
theorem two_mul_card_le_subCliqueNum_of_subIndepNum_le_two
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ {R : Finset V}, subIndepNum G R ≤ 2 →
      2 * R.card ≤ subCliqueNum G R * (subCliqueNum G R + 3) := by
  intro R
  induction hn : R.card using Nat.strong_induction_on generalizing R with
  | h k ih =>
    intro hα
    rw [← hn]
    rcases Finset.eq_empty_or_nonempty R with rfl | ⟨v, hv⟩
    · simp
    · let N : Finset V := R.filter (fun u => G.Adj v u)
      let M : Finset V := R.filter (fun w => v ≠ w ∧ ¬ G.Adj v w)
      have hN_sub : N ⊆ R := Finset.filter_subset _ R
      have hM_sub : M ⊆ R := Finset.filter_subset _ R
      have hv_not_N : v ∉ N := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
      have hN_lt : N.card < k := by
        rw [← hn]
        exact Finset.card_lt_card ⟨hN_sub, fun h => hv_not_N (h hv)⟩
      have hR_le : R.card ≤ 1 + N.card + M.card := by
        have hcov : R ⊆ insert v (N ∪ M) := by
          intro w hw
          by_cases hvw : v = w
          · subst hvw; exact Finset.mem_insert_self v _
          · by_cases hadj : G.Adj v w
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hw, hadj⟩))
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hw, hvw, hadj⟩))
        have h1 := (Finset.card_le_card hcov).trans (Finset.card_insert_le v (N ∪ M))
        have h2 := Finset.card_union_le N M
        omega
      have hM_cl : G.IsClique (M : Set V) :=
        isClique_nonNeighbors_of_subIndepNum_le_two hα hv
      have hM_le_w : M.card ≤ subCliqueNum G R := card_le_subCliqueNum_of_subset hM_sub hM_cl
      have hN_w_lt : subCliqueNum G N + 1 ≤ subCliqueNum G R := by
        obtain ⟨C, hCN, hC_cl, hC_eq⟩ := exists_isClique_card_eq_subCliqueNum G N
        have hv_not_C : v ∉ C := fun h => hv_not_N (hCN h)
        have hins_sub : insert v C ⊆ R :=
          Finset.insert_subset_iff.mpr ⟨hv, hCN.trans hN_sub⟩
        have hins_cl : G.IsClique ((insert v C : Finset V) : Set V) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
          · exact (hxy rfl).elim
          · exact (Finset.mem_filter.mp (hCN hy')).2
          · exact ((Finset.mem_filter.mp (hCN hx')).2).symm
          · exact hC_cl hx' hy' hxy
        have hle := card_le_subCliqueNum_of_subset hins_sub hins_cl
        rw [Finset.card_insert_of_notMem hv_not_C, hC_eq] at hle
        exact hle
      have hih_N : 2 * N.card ≤ subCliqueNum G N * (subCliqueNum G N + 3) :=
        ih N.card hN_lt rfl ((subIndepNum_mono hN_sub).trans hα)
      nlinarith

/-- **Exact `ε`-Co-Sparse Rödl Extraction on Bounded-Independence Cores**:
If `R` is nonempty with `subIndepNum G R ≤ a` (`a ≥ 1`), then for every `0 < ε ≤ 1` there exists a
nonempty subset `S ⊆ R` with `ε ^ (a - 1) * |R| ≤ |S|` in which every vertex `u ∈ S` has strictly
fewer than `ε * |S|` non-neighbors (`IsRestrictedSubgraph G ε S`). -/
theorem exists_coSparse_of_subIndepNum_le
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : ℕ) (ha : 1 ≤ a) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ {R : Finset V}, R.Nonempty → subIndepNum G R ≤ a →
      ∃ S : Finset V, S ⊆ R ∧ S.Nonempty ∧
        ε ^ (a - 1) * (R.card : ℝ) ≤ (S.card : ℝ) ∧
        (∀ u ∈ S, ((S.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card : ℝ) < ε * (S.card : ℝ)) := by
  induction a with
  | zero => omega
  | succ a ih =>
    intro R hR_ne hα
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · -- `a = 0`, so `subIndepNum G R ≤ 1`: `R` itself is a clique (zero non-edges)!
      refine ⟨R, Finset.Subset.refl R, hR_ne, by simp, fun u hu => ?_⟩
      have hempty : R.filter (fun v => u ≠ v ∧ ¬ G.Adj u v) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
        intro hvR hne
        by_contra hnot_adj
        have hpair_sub : ({u, v} : Finset V) ⊆ R := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hu
          · rw [Finset.mem_singleton.mp hz']; exact hvR
        have hpair_ind : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact hnot_adj
          · exact fun h => hnot_adj h.symm
          · exact (hxy rfl).elim
        have h2 := card_le_subIndepNum_of_subset hpair_sub hpair_ind
        rw [Finset.card_pair hne] at h2
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact mul_pos hε0 (Nat.cast_pos.mpr hR_ne.card_pos)
    · -- `1 ≤ a`, `subIndepNum G R ≤ a + 1`
      by_cases hall : ∀ u ∈ R,
          ((R.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card : ℝ) < ε * (R.card : ℝ)
      · refine ⟨R, Finset.Subset.refl R, hR_ne, ?_, hall⟩
        simp only [Nat.add_sub_cancel]
        have hpow_le1 : ε ^ a ≤ 1 := pow_le_one₀ hε0.le hε1
        calc
          ε ^ a * (R.card : ℝ) ≤ 1 * (R.card : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_le1 (Nat.cast_nonneg _)
          _ = (R.card : ℝ) := one_mul _
      · push Not at hall
        obtain ⟨u, huR, hu_ge⟩ := hall
        let M : Finset V := R.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)
        have hM_sub : M ⊆ R := Finset.filter_subset _ R
        have hM_ne : M.Nonempty := by
          refine Finset.card_pos.mp ?_
          have : (0 : ℝ) < (M.card : ℝ) :=
            lt_of_lt_of_le (mul_pos hε0 (Nat.cast_pos.mpr hR_ne.card_pos)) hu_ge
          exact_mod_cast this
        have hM_α : subIndepNum G M ≤ a := by
          obtain ⟨I, hIM, hI_ind, hI_eq⟩ := exists_isIndepSet_card_eq_subIndepNum G M
          have hu_not_I : u ∉ I := fun h => (Finset.mem_filter.mp (hIM h)).2.1 rfl
          have hins_sub : insert u I ⊆ R :=
            Finset.insert_subset_iff.mpr ⟨huR, hIM.trans hM_sub⟩
          have hins_ind : G.IsIndepSet ((insert u I : Finset V) : Set V) := by
            intro x hx y hy hxy
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
            rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
            · exact (hxy rfl).elim
            · exact (Finset.mem_filter.mp (hIM hy')).2.2
            · exact fun hadj => (Finset.mem_filter.mp (hIM hx')).2.2 hadj.symm
            · exact hI_ind hx' hy' hxy
          have hle := card_le_subIndepNum_of_subset hins_sub hins_ind
          rw [Finset.card_insert_of_notMem hu_not_I, hI_eq] at hle
          omega
        obtain ⟨S, hSM, hS_ne, hS_card, hS_co⟩ := ih ha_pos hM_ne hM_α
        refine ⟨S, hSM.trans hM_sub, hS_ne, ?_, hS_co⟩
        simp only [Nat.add_sub_cancel]
        have ha1 : a - 1 + 1 = a := by omega
        calc
          ε ^ a * (R.card : ℝ)
              = ε ^ (a - 1) * (ε * (R.card : ℝ)) := by
                conv_lhs => rw [← ha1, pow_succ]
                ring
          _ ≤ ε ^ (a - 1) * (M.card : ℝ) :=
                mul_le_mul_of_nonneg_left hu_ge (by positivity)
          _ ≤ (S.card : ℝ) := hS_card

theorem exists_isRestrictedSubgraph_of_subIndepNum_le
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {R : Finset V} (hR_ne : R.Nonempty) (hα : subIndepNum G R ≤ a) :
    ∃ S : Finset V, S ⊆ R ∧ S.Nonempty ∧
      ε ^ (a - 1) * (R.card : ℝ) ≤ (S.card : ℝ) ∧ IsRestrictedSubgraph G ε S := by
  obtain ⟨S, hSR, hS_ne, hS_card, hS_co⟩ :=
    exists_coSparse_of_subIndepNum_le G a ha hε0 hε1 hR_ne hα
  exact ⟨S, hSR, hS_ne, hS_card, Or.inr hS_co⟩

/-- **Erdős–Szekeres Polynomial Clique Lower Bound on Bounded-Independence Cores**:
For every vertex subset `R ⊆ V(G)` and every `a : ℕ`, if `subIndepNum G R ≤ a` then
`R.card ≤ (subCliqueNum G R + 1) ^ a`. -/
theorem card_le_pow_subCliqueNum_add_one_of_subIndepNum_le
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (w a : ℕ) {R : Finset V},
      subCliqueNum G R ≤ w → subIndepNum G R ≤ a → R.card ≤ (w + 1) ^ a := by
  intro w a
  induction hsum : w + a using Nat.strong_induction_on generalizing w a with
  | h s ih =>
    intro R hw ha
    rcases Finset.eq_empty_or_nonempty R with rfl | ⟨v, hv⟩
    · simp
    · rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · exfalso
        have h1 : 1 ≤ subIndepNum G R := one_le_subIndepNum ⟨v, hv⟩
        omega
      · rcases Nat.eq_zero_or_pos w with rfl | hw_pos
        · exfalso
          have h1 : 1 ≤ subCliqueNum G R := one_le_subCliqueNum ⟨v, hv⟩
          omega
        · let N : Finset V := R.filter (fun u => G.Adj v u)
          let M : Finset V := R.filter (fun u => v ≠ u ∧ ¬ G.Adj v u)
          have hN_sub : N ⊆ R := Finset.filter_subset _ R
          have hM_sub : M ⊆ R := Finset.filter_subset _ R
          have hv_not_N : v ∉ N := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
          have hN_w : subCliqueNum G N ≤ w - 1 := by
            obtain ⟨C, hCN, hC_cl, hC_eq⟩ := exists_isClique_card_eq_subCliqueNum G N
            have hv_not_C : v ∉ C := fun h => hv_not_N (hCN h)
            have hins_cl : G.IsClique ((insert v C : Finset V) : Set V) := by
              intro x hx y hy hxy
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
              · exact (hxy rfl).elim
              · exact (Finset.mem_filter.mp (hCN hy')).2
              · exact ((Finset.mem_filter.mp (hCN hx')).2).symm
              · exact hC_cl hx' hy' hxy
            have hle := card_le_subCliqueNum_of_subset
              (Finset.insert_subset_iff.mpr ⟨hv, hCN.trans hN_sub⟩) hins_cl
            rw [Finset.card_insert_of_notMem hv_not_C, hC_eq] at hle
            omega
          have hM_a : subIndepNum G M ≤ a - 1 := by
            obtain ⟨I, hIM, hI_ind, hI_eq⟩ := exists_isIndepSet_card_eq_subIndepNum G M
            have hu_not_I : v ∉ I := fun h => (Finset.mem_filter.mp (hIM h)).2.1 rfl
            have hins_ind : G.IsIndepSet ((insert v I : Finset V) : Set V) := by
              intro x hx y hy hxy
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
              · exact (hxy rfl).elim
              · exact (Finset.mem_filter.mp (hIM hy')).2.2
              · exact fun hadj => (Finset.mem_filter.mp (hIM hx')).2.2 hadj.symm
              · exact hI_ind hx' hy' hxy
            have hle := card_le_subIndepNum_of_subset
              (Finset.insert_subset_iff.mpr ⟨hv, hIM.trans hM_sub⟩) hins_ind
            rw [Finset.card_insert_of_notMem hu_not_I, hI_eq] at hle
            omega
          have hN_card : N.card ≤ w ^ a := by
            have hlt : (w - 1) + a < s := by omega
            have h1 := ih ((w - 1) + a) hlt (w - 1) a rfl hN_w ((subIndepNum_mono hN_sub).trans ha)
            rwa [Nat.sub_add_cancel hw_pos] at h1
          have hM_card : M.card ≤ (w + 1) ^ (a - 1) := by
            have hlt : w + (a - 1) < s := by omega
            exact ih (w + (a - 1)) hlt w (a - 1) rfl ((subCliqueNum_mono hM_sub).trans hw) hM_a
          have hR_le : R.card ≤ 1 + N.card + M.card := by
            have hcov : R ⊆ insert v (N ∪ M) := by
              intro u hu
              by_cases hvu : v = u
              · subst hvu; exact Finset.mem_insert_self v _
              · by_cases hadj : G.Adj v u
                · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨hu, hadj⟩))
                · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨hu, hvu, hadj⟩))
            have h1 := (Finset.card_le_card hcov).trans (Finset.card_insert_le v (N ∪ M))
            have h2 := Finset.card_union_le N M
            omega
          -- Split `a = 1` (`M = ∅`) vs. `a ≥ 2` (`w ^ a' + 1 ≤ (w + 1) ^ a'`)
          rcases a with _ | a'
          · omega
          · rcases a' with _ | a''
            · -- `a = 1`: `subIndepNum G M ≤ 0` forces `M = ∅`, so `M.card = 0`
              have hM_empty : M = ∅ := by
                by_contra hne
                have h1 := one_le_subIndepNum (G := G) (Finset.nonempty_iff_ne_empty.mpr hne)
                omega
              rw [hM_empty, Finset.card_empty] at hR_le
              simp only [zero_add, pow_one] at hN_card ⊢
              omega
            · -- `a' = a'' + 1 ≥ 1`: `w ^ (a'' + 1) + 1 ≤ (w + 1) ^ (a'' + 1)`
              simp only [Nat.add_sub_cancel] at hM_card
              have hpow_succ_le : w ^ (a'' + 1) + 1 ≤ (w + 1) ^ (a'' + 1) := by
                have h1 : w ^ a'' ≤ (w + 1) ^ a'' :=
                  Nat.pow_le_pow_left (Nat.le_succ w) a''
                have h2 : 1 ≤ (w + 1) ^ a'' := Nat.one_le_pow a'' (w + 1) (by omega)
                have hmul1 : w ^ a'' * w ≤ (w + 1) ^ a'' * w := Nat.mul_le_mul_right w h1
                rw [pow_succ w a'', pow_succ (w + 1) a'', Nat.mul_succ]
                omega
              have hmul : (w ^ (a'' + 1) + 1) * w ≤ (w + 1) ^ (a'' + 1) * w :=
                Nat.mul_le_mul_right w hpow_succ_le
              rw [Nat.add_mul, one_mul] at hmul
              rw [pow_succ w (a'' + 1)] at hN_card
              rw [pow_succ (w + 1) (a'' + 1), Nat.mul_succ]
              omega

/-! ## Part 2: Induced-`P_4` Private-Neighborhood Anticomplete Pair in `C_6`-Free Graphs -/

/-- **Induced-`P_4` Private-Neighborhood Anticomplete Pair Theorem**:
In any single-forbidden induced-`C_6`-free graph `G` (requiring **only**
`InducedFree (cycleGraph 6) G`), let `(v₁, v₂, v₃, v₄)` be an induced `P_4`. Then inside any vertex
set `U`, the private neighbors `X₁` of `v₁` (non-adjacent to `v₂, v₃, v₄`) and the private
neighbors `X₄` of `v₄` (non-adjacent to `v₁, v₂, v₃`) are **completely anticomplete** to each
other (`IsAnticompletePair G X₁ X₄`). -/
theorem isAnticompletePair_privateNeighbors_of_induced_P4_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {v₁ v₂ v₃ v₄ : V}
    (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (h13 : ¬ G.Adj v₁ v₃) (h14 : ¬ G.Adj v₁ v₄) (h24 : ¬ G.Adj v₂ v₄)
    (U : Finset V) :
    let X₁ := U.filter (fun x =>
      x ∉ ({v₁, v₂, v₃, v₄} : Finset V) ∧
      G.Adj x v₁ ∧ ¬ G.Adj x v₂ ∧ ¬ G.Adj x v₃ ∧ ¬ G.Adj x v₄)
    let X₄ := U.filter (fun y =>
      y ∉ ({v₁, v₂, v₃, v₄} : Finset V) ∧
      G.Adj y v₄ ∧ ¬ G.Adj y v₁ ∧ ¬ G.Adj y v₂ ∧ ¬ G.Adj y v₃)
    IsAnticompletePair G X₁ X₄ := by
  intro X₁ X₄
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hz₁ hz₄
    have h1 := (Finset.mem_filter.mp hz₁).2.2.1
    have h2 := (Finset.mem_filter.mp hz₄).2.2.2.1
    exact h2 h1
  · intro x hx₁ y hx₄ hxy
    obtain ⟨_, _, hxv1, hxv2, hxv3, hxv4⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨_, _, hyv4, hyv1, hyv2, hyv3⟩ := Finset.mem_filter.mp hx₄
    -- `(v₁, v₂, v₃, v₄, y, x)` forms an induced `cycleGraph 6`!
    let w : Fin 6 → V
      | ⟨0, _⟩ => v₁
      | ⟨1, _⟩ => v₂
      | ⟨2, _⟩ => v₃
      | ⟨3, _⟩ => v₄
      | ⟨4, _⟩ => y
      | ⟨5, _⟩ => x
    have emb : cycleGraph 6 ↪g G := embedding_cycleGraph_six_of_spec w (by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals
        try (exfalso; revert hij; decide)
      · -- (0, 1): v₁, v₂ -> True
        simpa [w] using h12
      · -- (0, 2): v₁, v₃ -> False
        simpa [w] using h13
      · -- (0, 3): v₁, v₄ -> False
        simpa [w] using h14
      · -- (0, 4): v₁, y -> False
        simpa [w, adj_comm G] using hyv1
      · -- (0, 5): v₁, x -> True
        simpa [w, adj_comm G] using hxv1
      · -- (1, 2): v₂, v₃ -> True
        simpa [w] using h23
      · -- (1, 3): v₂, v₄ -> False
        simpa [w] using h24
      · -- (1, 4): v₂, y -> False
        simpa [w, adj_comm G] using hyv2
      · -- (1, 5): v₂, x -> False
        simpa [w, adj_comm G] using hxv2
      · -- (2, 3): v₃, v₄ -> True
        simpa [w] using h34
      · -- (2, 4): v₃, y -> False
        simpa [w, adj_comm G] using hyv3
      · -- (2, 5): v₃, x -> False
        simpa [w, adj_comm G] using hxv3
      · -- (3, 4): v₄, y -> True
        simpa [w, adj_comm G] using hyv4
      · -- (3, 5): v₄, x -> False
        simpa [w, adj_comm G] using hxv4
      · -- (4, 5): y, x -> True
        simpa [w, adj_comm G] using hxy)
    exact hfree.false emb

/-! ## Part 3: Greedy Independent-Set Core Decomposition and Ramsey Pure-Blockade Extraction -/

/-- **Maximal Disjoint `s`-Independent-Set Packing and Bounded-Independence Core Partition**:
For any graph `G`, finite vertex subset `U`, and block size `s ≥ 1`, `U` decomposes into a residual
core `R ⊆ U` with `subIndepNum G R ≤ s - 1` and a family `I : Fin r → Finset V` of pairwise disjoint
`s`-element independent sets in `U \ R` such that `U.card = R.card + r * s`. -/
theorem exists_indep_packing_and_bounded_residual
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) {s : ℕ} (hs : 1 ≤ s) :
    ∀ (U : Finset V),
      ∃ (r : ℕ) (R : Finset V) (I : Fin r → Finset V),
        R ⊆ U ∧
        subIndepNum G R ≤ s - 1 ∧
        (∀ j : Fin r, I j ⊆ U ∧ Disjoint R (I j) ∧ G.IsIndepSet ((I j) : Set V) ∧
          (I j).card = s) ∧
        (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (I j₁) (I j₂)) ∧
        U.card = R.card + r * s := by
  intro U
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | h k ih =>
    rw [← hn]
    by_cases hhas : s ≤ subIndepNum G U
    · obtain ⟨I₀, hI₀U, hI₀_ind, hI₀_eq⟩ := exists_isIndepSet_card_eq_subIndepNum G U
      rw [← hI₀_eq] at hhas
      obtain ⟨A, hAI₀, hA_card⟩ := Finset.exists_subset_card_eq hhas
      have hAU : A ⊆ U := hAI₀.trans hI₀U
      have hA_ind : G.IsIndepSet (A : Set V) := hI₀_ind.mono (Finset.coe_subset.mpr hAI₀)
      let U' : Finset V := U \ A
      have hU'_card_add : U'.card + s = U.card := by
        rw [← hA_card]
        exact Finset.card_sdiff_add_card_eq_card hAU
      have hU'_lt : U'.card < k := by omega
      obtain ⟨r, R, I, hRU', hR_α, hI_props, hI_disj, hU'_eq⟩ := ih U'.card hU'_lt U' rfl
      have hdisj_AU' : Disjoint U' A := Finset.sdiff_disjoint
      let I_new : Fin (r + 1) → Finset V := fun j =>
        if h : j.1 < r then I ⟨j.1, h⟩ else A
      refine ⟨r + 1, R, I_new, hRU'.trans Finset.sdiff_subset, hR_α, ?_, ?_, ?_⟩
      · intro j
        dsimp only [I_new]
        split_ifs with h
        · obtain ⟨hsub, hdisjR, hind, hcard⟩ := hI_props ⟨j.1, h⟩
          exact ⟨hsub.trans Finset.sdiff_subset, hdisjR, hind, hcard⟩
        · exact ⟨hAU, hdisj_AU'.mono_left hRU', hA_ind, hA_card⟩
      · intro j₁ j₂ hne
        dsimp only [I_new]
        by_cases h₁ : j₁.1 < r <;> by_cases h₂ : j₂.1 < r <;>
          simp only [h₁, h₂, ↓reduceDIte]
        · refine hI_disj ⟨j₁.1, h₁⟩ ⟨j₂.1, h₂⟩ ?_
          intro heq
          apply hne
          have hv := congr_arg Fin.val heq
          dsimp only at hv
          exact Fin.ext hv
        · exact hdisj_AU'.mono_left (hI_props ⟨j₁.1, h₁⟩).1
        · exact (hdisj_AU'.mono_left (hI_props ⟨j₂.1, h₂⟩).1).symm
        · exfalso
          apply hne
          ext
          omega
      · rw [Nat.add_mul, one_mul]
        omega
    · refine ⟨0, U, Fin.elim0, Finset.Subset.refl U, by omega,
        fun j => j.elim0, fun j => j.elim0, by simp⟩

/-- The disjoint union of an anticomplete blockade of independent sets is a single independent set
whose cardinality equals the sum of the block cardinalities. -/
theorem isIndepSet_biUnion_of_isAnticompleteBlockade
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {q : ℕ} {D : Fin q → Finset V}
    (hD_ind : ∀ j : Fin q, G.IsIndepSet ((D j) : Set V))
    (hanti : IsAnticompleteBlockade G D) :
    G.IsIndepSet ((Finset.univ.biUnion D : Finset V) : Set V) ∧
      (Finset.univ.biUnion D).card = ∑ j : Fin q, (D j).card := by
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin q)),
      ∀ j ∈ (Finset.univ : Finset (Fin q)), i ≠ j → Disjoint (D i) (D j) :=
    fun i _ j _ hij => (hanti i j hij).1
  refine ⟨?_, Finset.card_biUnion hdisj⟩
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hy
  by_cases hij : i = j
  · subst hij
    exact hD_ind i hxi hyj hxy
  · exact (hanti i j hij).2 x hxi y hyj

/-- Pascal-triangle Ramsey block count `N(p, q) = (p + q).choose p` for extracting either a complete
blockade of length `p + 1` or an anticomplete blockade of length `q + 1`. -/
def ramseyBlockCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | p + 1, q + 1 => ramseyBlockCount p (q + 1) + ramseyBlockCount (p + 1) q

theorem one_le_ramseyBlockCount (p q : ℕ) : 1 ≤ ramseyBlockCount p q := by
  induction p generalizing q with
  | zero => simp [ramseyBlockCount]
  | succ p ih =>
    rcases q with _ | q
    · simp [ramseyBlockCount]
    · simp only [ramseyBlockCount]
      have := ih (q + 1)
      omega

/-- Fractional-power exponent `(1 / 5) ^ (p + q)` retained on each block after `(p, q)` Ramsey
pure-fan refinement steps. -/
noncomputable def ramseyExpon (p q : ℕ) : ℝ :=
  (1 / 5 : ℝ) ^ (p + q)

theorem ramseyExpon_pos (p q : ℕ) : 0 < ramseyExpon p q := by
  unfold ramseyExpon; positivity

theorem ramseyExpon_le_one (p q : ℕ) : ramseyExpon p q ≤ 1 := by
  unfold ramseyExpon
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Positive multiplicative constant retained on each block after `(p, q)` Ramsey pure-fan
refinement steps. -/
noncomputable def ramseyConst : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | p + 1, q + 1 =>
    min (1 / ((4 : ℝ) ^ (ramseyBlockCount p (q + 1) + ramseyBlockCount (p + 1) q)))
      (min (ramseyConst p (q + 1)) (ramseyConst (p + 1) q) / 34)

theorem ramseyConst_pos (p q : ℕ) : 0 < ramseyConst p q := by
  induction hsum : p + q using Nat.strong_induction_on generalizing p q with
  | h s ih =>
    rcases p with _ | p
    · simp [ramseyConst]
    · rcases q with _ | q
      · simp [ramseyConst]
      · simp only [ramseyConst]
        have h1 : 0 < ramseyConst p (q + 1) := ih (p + (q + 1)) (by omega) p (q + 1) rfl
        have h2 : 0 < ramseyConst (p + 1) q := ih ((p + 1) + q) (by omega) (p + 1) q rfl
        exact lt_min (by positivity) (div_pos (lt_min h1 h2) (by norm_num))

/-- **Multi-Step Ramsey Complete-Blockade vs. Anticomplete-Coalescence Theorem Across Independent
Sets in Single-Forbidden Induced-`C_6`-Free Graphs**:
Given `ramseyBlockCount p q` pairwise disjoint independent sets `I` of cardinality at least `L ≥ 1`
in an induced-`C_6`-free graph `G` (requiring **only** `InducedFree (cycleGraph 6) G`), `G` contains
**either**:
1. a **complete blockade** `D : Fin (p + 1) → Finset V` of nonempty independent subsets with
   `ramseyConst p q * L ^ (ramseyExpon p q) ≤ |D r|` for every `r` (inducing a complete
   `(p + 1)`-partite subgraph in `G`), **or**
2. an **anticomplete blockade** `D : Fin (q + 1) → Finset V` of nonempty independent subsets with
   `ramseyConst p q * L ^ (ramseyExpon p q) ≤ |D r|` for every `r` (whose disjoint union is a single
   independent set in `G`). -/
theorem exists_ramsey_pureBlockade_of_indep_family_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G) :
    ∀ (p q : ℕ) {L : ℝ} (_hL : 1 ≤ L)
      (I : Fin (ramseyBlockCount p q) → Finset V)
      (_hI_disj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
      (_hI_ind : ∀ i, G.IsIndepSet ((I i) : Set V))
      (_hI_card : ∀ i, L ≤ ((I i).card : ℝ)),
      (∃ D : Fin (p + 1) → Finset V,
        (∀ r, D r ⊆ Finset.univ.biUnion I ∧ (D r).Nonempty ∧
          G.IsIndepSet ((D r) : Set V) ∧
          ramseyConst p q * (L ^ ramseyExpon p q) ≤ ((D r).card : ℝ)) ∧
        IsCompleteBlockade G D) ∨
      (∃ D : Fin (q + 1) → Finset V,
        (∀ r, D r ⊆ Finset.univ.biUnion I ∧ (D r).Nonempty ∧
          G.IsIndepSet ((D r) : Set V) ∧
          ramseyConst p q * (L ^ ramseyExpon p q) ≤ ((D r).card : ℝ)) ∧
        IsAnticompleteBlockade G D) := by
  classical
  intro p q
  induction hsum : p + q using Nat.strong_induction_on generalizing p q with
  | h s ih =>
    intro L hL I hI_disj hI_ind hI_card
    have hI_ne : ∀ i, (I i).Nonempty := by
      intro i
      refine Finset.card_pos.mp ?_
      have : (0 : ℝ) < ((I i).card : ℝ) := lt_of_lt_of_le (by norm_num) (hL.trans (hI_card i))
      exact_mod_cast this
    rcases p with _ | p
    · -- Base `p = 0`: single block `D 0 = I 0` is vacuously a complete blockade of length `1`
      left
      let i₀ : Fin (ramseyBlockCount 0 q) := ⟨0, by simp [ramseyBlockCount]⟩
      refine ⟨fun _ => I i₀, fun _ => ⟨?_, hI_ne i₀, hI_ind i₀, ?_⟩, ?_⟩
      · intro x hx
        exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, hx⟩
      · simp only [ramseyConst, one_mul]
        exact (Real.rpow_le_self_of_one_le hL (ramseyExpon_le_one 0 q)).trans (hI_card i₀)
      · intro r₁ r₂ hne
        exact (hne (Fin.ext (by omega))).elim
    · rcases q with _ | q
      · -- Base `q = 0`: single block `D 0 = I 0` is vacuously an anticomplete blockade of length `1`
        right
        let i₀ : Fin (ramseyBlockCount (p + 1) 0) := ⟨0, by simp [ramseyBlockCount]⟩
        refine ⟨fun _ => I i₀, fun _ => ⟨?_, hI_ne i₀, hI_ind i₀, ?_⟩, ?_⟩
        · intro x hx
          exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, hx⟩
        · simp only [ramseyConst, one_mul]
          exact (Real.rpow_le_self_of_one_le hL (ramseyExpon_le_one (p + 1) 0)).trans (hI_card i₀)
        · intro r₁ r₂ hne
          exact (hne (Fin.ext (by omega))).elim
      · -- Inductive step `(p + 1, q + 1)`
        let N₁ : ℕ := ramseyBlockCount p (q + 1)
        let N₂ : ℕ := ramseyBlockCount (p + 1) q
        have hN₁_ge1 : 1 ≤ N₁ := one_le_ramseyBlockCount p (q + 1)
        have hN₂_ge1 : 1 ≤ N₂ := one_le_ramseyBlockCount (p + 1) q
        let k : ℕ := N₁ + N₂ - 1
        have hk_eq : k + 1 = ramseyBlockCount (p + 1) (q + 1) := by
          simp only [ramseyBlockCount]
          dsimp only [k, N₁, N₂]
          omega
        let eN : Fin (k + 1) ≃ Fin (ramseyBlockCount (p + 1) (q + 1)) := finCongr hk_eq
        let A : Finset V := I (eN 0)
        let B : Fin k → Finset V := fun j => I (eN j.succ)
        have hdisjAB : ∀ j : Fin k, Disjoint A (B j) :=
          fun j => hI_disj (eN 0) (eN j.succ) (fun h => Fin.succ_ne_zero j (eN.injective h).symm)
        have hdisjBB : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) :=
          fun j₁ j₂ hne => hI_disj _ _ (fun h => hne (Fin.succ_inj.mp (eN.injective h)))
        obtain ⟨A_star, B_star, hAsA, hAs_ne, hBs_sub, hAs_card, hBs_card, hpure⟩ :=
          exists_pure_fan_of_indep_family_of_inducedFree_cycleGraph_six hfree
            (hI_ind (eN 0)) (hI_ne (eN 0)) k B hdisjAB
            (fun j => hI_ind (eN j.succ)) (fun j => hI_ne (eN j.succ))
        have hAs_U : A_star ⊆ Finset.univ.biUnion I :=
          hAsA.trans (Finset.subset_biUnion_of_mem I (Finset.mem_univ (eN 0)))
        have hAs_ind : G.IsIndepSet (A_star : Set V) :=
          (hI_ind (eN 0)).mono (Finset.coe_subset.mpr hAsA)
        have hAs_size : ramseyConst (p + 1) (q + 1) * (L ^ ramseyExpon (p + 1) (q + 1)) ≤
            (A_star.card : ℝ) := by
          have hc_le : ramseyConst (p + 1) (q + 1) ≤ 1 / ((4 : ℝ) ^ (N₁ + N₂)) := by
            simp only [ramseyConst]
            exact min_le_left _ _
          have hk_le : k ≤ N₁ + N₂ := by dsimp only [k]; omega
          have h4_le : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (N₁ + N₂) :=
            pow_le_pow_right₀ (by norm_num) hk_le
          have hinv_le : 1 / ((4 : ℝ) ^ (N₁ + N₂)) ≤ 1 / ((4 : ℝ) ^ k) :=
            one_div_le_one_div_of_le (by positivity) h4_le
          have hL_pow : L ^ ramseyExpon (p + 1) (q + 1) ≤ L :=
            Real.rpow_le_self_of_one_le hL (ramseyExpon_le_one (p + 1) (q + 1))
          calc
            ramseyConst (p + 1) (q + 1) * (L ^ ramseyExpon (p + 1) (q + 1))
                ≤ (1 / ((4 : ℝ) ^ k)) * L :=
                  mul_le_mul (hc_le.trans hinv_le) hL_pow (by positivity) (by positivity)
            _ = L / ((4 : ℝ) ^ k) := one_div_mul_eq_div _ _
            _ ≤ ((A.card : ℝ)) / ((4 : ℝ) ^ k) :=
                  div_le_div_of_nonneg_right (hI_card (eN 0)) (by positivity)
            _ ≤ (A_star.card : ℝ) := hAs_card
        let L₁ : ℝ := max 1 (L ^ (1 / 5 : ℝ) / 34)
        have hL₁_ge1 : 1 ≤ L₁ := le_max_left _ _
        have hBs_L₁ : ∀ j : Fin k, L₁ ≤ ((B_star j).card : ℝ) := by
          intro j
          refine max_le ?_ ?_
          · exact_mod_cast (hBs_sub j).2.card_pos
          · calc
              L ^ (1 / 5 : ℝ) / 34
                  ≤ ((B j).card : ℝ) ^ (1 / 5 : ℝ) / 34 := by
                    refine div_le_div_of_nonneg_right ?_ (by norm_num)
                    exact Real.rpow_le_rpow (by linarith) (hI_card (eN j.succ)) (by norm_num)
              _ ≤ ((B_star j).card : ℝ) := hBs_card j
        -- Common block-size scaling helper from `(p', q')` with `p' + q' = p + q + 1`
        have hscale : ∀ {c' : ℝ},
            ramseyConst (p + 1) (q + 1) ≤ c' / 34 → 0 < c' →
            ramseyConst (p + 1) (q + 1) * (L ^ ramseyExpon (p + 1) (q + 1)) ≤
              c' * (L₁ ^ ((1 / 5 : ℝ) ^ (p + q + 1))) := by
          intro c' hc' hc'_pos
          let γ : ℝ := (1 / 5 : ℝ) ^ (p + q + 1)
          have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
          have hγ_le1 : γ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have h34_pow : (34 : ℝ) ^ γ ≤ 34 := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 34) hγ_le1
          have hL₁_pow : (L ^ (1 / 5 : ℝ) / 34) ^ γ ≤ L₁ ^ γ :=
            Real.rpow_le_rpow (by positivity) (le_max_right _ _) hγ_pos.le
          have hrew : (L ^ (1 / 5 : ℝ) / 34) ^ γ =
              (L ^ ramseyExpon (p + 1) (q + 1)) / ((34 : ℝ) ^ γ) := by
            rw [Real.div_rpow (by positivity) (by norm_num),
              ← Real.rpow_mul (by linarith : 0 ≤ L)]
            congr 1
            apply congr_arg (Real.rpow L)
            unfold ramseyExpon
            dsimp only [γ]
            rw [show (p + 1) + (q + 1) = (p + q + 1) + 1 by omega, pow_succ]
            ring
          have hdiv_ge : (L ^ ramseyExpon (p + 1) (q + 1)) / 34 ≤
              (L ^ ramseyExpon (p + 1) (q + 1)) / ((34 : ℝ) ^ γ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h34_pow
          calc
            ramseyConst (p + 1) (q + 1) * (L ^ ramseyExpon (p + 1) (q + 1))
                ≤ (c' / 34) * (L ^ ramseyExpon (p + 1) (q + 1)) :=
                  mul_le_mul_of_nonneg_right hc' (by positivity)
            _ = c' * ((L ^ ramseyExpon (p + 1) (q + 1)) / 34) := by ring
            _ ≤ c' * L₁ ^ γ :=
                  mul_le_mul_of_nonneg_left (hdiv_ge.trans (hrew ▸ hL₁_pow)) hc'_pos.le
        let J_comp : Finset (Fin k) :=
          (Finset.univ : Finset (Fin k)).filter (fun j => IsCompletePair G A_star (B_star j))
        let J_anti : Finset (Fin k) :=
          (Finset.univ : Finset (Fin k)).filter (fun j => ¬ IsCompletePair G A_star (B_star j))
        have hJ_part : J_comp.card + J_anti.card = k := by
          simpa using Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin k))) (fun j => IsCompletePair G A_star (B_star j))
        by_cases hbranch : N₁ ≤ J_comp.card
        · -- `J_comp` has at least `N₁ = ramseyBlockCount p (q + 1)` blocks complete to `A_star`
          obtain ⟨J₁, hJ₁_sub, hJ₁_card⟩ := Finset.exists_subset_card_eq hbranch
          let e₁ : Fin N₁ ≃ ↥J₁ := (Fintype.equivFinOfCardEq (by simp [hJ₁_card])).symm
          let I' : Fin N₁ → Finset V := fun r => B_star (e₁ r).1
          have hI'_U : Finset.univ.biUnion I' ⊆ Finset.univ.biUnion I := by
            intro x hx
            obtain ⟨r, _, hxr⟩ := Finset.mem_biUnion.mp hx
            exact Finset.mem_biUnion.mpr ⟨eN (e₁ r).1.succ, Finset.mem_univ _,
              (hBs_sub (e₁ r).1).1 hxr⟩
          have hAs_comp_I' : IsCompletePair G A_star (Finset.univ.biUnion I') := by
            refine ⟨?_, ?_⟩
            · rw [Finset.disjoint_biUnion_right]
              intro r _
              exact (hdisjAB (e₁ r).1).mono hAsA (hBs_sub (e₁ r).1).1
            · intro a ha b hb
              obtain ⟨r, _, hbr⟩ := Finset.mem_biUnion.mp hb
              exact (Finset.mem_filter.mp (hJ₁_sub (e₁ r).2)).2.2 a ha b hbr
          have hI'_disj : ∀ r₁ r₂ : Fin N₁, r₁ ≠ r₂ → Disjoint (I' r₁) (I' r₂) := by
            intro r₁ r₂ hne
            have hne_val : (e₁ r₁).1 ≠ (e₁ r₂).1 :=
              fun h => hne (e₁.injective (Subtype.ext h))
            exact (hdisjBB _ _ hne_val).mono (hBs_sub _).1 (hBs_sub _).1
          have hI'_ind : ∀ r : Fin N₁, G.IsIndepSet ((I' r) : Set V) :=
            fun r => (hI_ind _).mono (Finset.coe_subset.mpr (hBs_sub _).1)
          have hih := ih (p + (q + 1)) (by omega) p (q + 1) rfl hL₁_ge1 I' hI'_disj hI'_ind
            (fun r => hBs_L₁ (e₁ r).1)
          have hc_le : ramseyConst (p + 1) (q + 1) ≤ ramseyConst p (q + 1) / 34 := by
            simp only [ramseyConst]
            exact (min_le_right _ _).trans
              (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
          have hsc := hscale hc_le (ramseyConst_pos p (q + 1))
          have hexp_eq : ramseyExpon p (q + 1) = (1 / 5 : ℝ) ^ (p + q + 1) := by
            unfold ramseyExpon; ring_nf
          rw [← hexp_eq] at hsc
          rcases hih with ⟨D, hD_props, hD_comp⟩ | ⟨D, hD_props, hD_anti⟩
          · -- Prepend `A_star` to `D` to form a complete blockade of length `p + 2`
            left
            let D_new : Fin (p + 2) → Finset V := fun idx =>
              if h0 : idx.1 = 0 then A_star else D ⟨idx.1 - 1, by omega⟩
            refine ⟨D_new, fun idx => ?_, ?_⟩
            · dsimp only [D_new]
              split_ifs with h0
              · exact ⟨hAs_U, hAs_ne, hAs_ind, hAs_size⟩
              · obtain ⟨hDU, hDne, hDind, hDsz⟩ := hD_props ⟨idx.1 - 1, by omega⟩
                exact ⟨hDU.trans hI'_U, hDne, hDind, hsc.trans hDsz⟩
            · intro i₁ i₂ hne
              dsimp only [D_new]
              split_ifs with h₁ h₂
              · exfalso; apply hne; ext; omega
              · exact ⟨hAs_comp_I'.1.mono_right (hD_props _).1,
                  fun a ha b hb => hAs_comp_I'.2 a ha b ((hD_props _).1 hb)⟩
              · exact ⟨(hAs_comp_I'.1.mono_right (hD_props _).1).symm,
                  fun b hb a ha => (hAs_comp_I'.2 a ha b ((hD_props _).1 hb)).symm⟩
              · refine hD_comp ⟨i₁.1 - 1, by omega⟩ ⟨i₂.1 - 1, by omega⟩ ?_
                intro heq
                apply hne
                have hv := congr_arg Fin.val heq
                dsimp only at hv
                ext; omega
          · -- Already an anticomplete blockade of length `q + 2`
            right
            refine ⟨D, fun r => ?_, hD_anti⟩
            obtain ⟨hDU, hDne, hDind, hDsz⟩ := hD_props r
            exact ⟨hDU.trans hI'_U, hDne, hDind, hsc.trans hDsz⟩
        · -- `J_anti` has at least `N₂ = ramseyBlockCount (p + 1) q` blocks anticomplete to `A_star`
          have hbranch₂ : N₂ ≤ J_anti.card := by dsimp only [k] at hJ_part; omega
          obtain ⟨J₂, hJ₂_sub, hJ₂_card⟩ := Finset.exists_subset_card_eq hbranch₂
          let e₂ : Fin N₂ ≃ ↥J₂ := (Fintype.equivFinOfCardEq (by simp [hJ₂_card])).symm
          let I' : Fin N₂ → Finset V := fun r => B_star (e₂ r).1
          have hI'_U : Finset.univ.biUnion I' ⊆ Finset.univ.biUnion I := by
            intro x hx
            obtain ⟨r, _, hxr⟩ := Finset.mem_biUnion.mp hx
            exact Finset.mem_biUnion.mpr ⟨eN (e₂ r).1.succ, Finset.mem_univ _,
              (hBs_sub (e₂ r).1).1 hxr⟩
          have hAs_anti_I' : IsAnticompletePair G A_star (Finset.univ.biUnion I') := by
            refine ⟨?_, ?_⟩
            · rw [Finset.disjoint_biUnion_right]
              intro r _
              exact (hdisjAB (e₂ r).1).mono hAsA (hBs_sub (e₂ r).1).1
            · intro a ha b hb
              obtain ⟨r, _, hbr⟩ := Finset.mem_biUnion.mp hb
              have hnc := (Finset.mem_filter.mp (hJ₂_sub (e₂ r).2)).2
              rcases hpure (e₂ r).1 with hci | hai
              · exact (hnc hci).elim
              · exact hai.2 a ha b hbr
          have hI'_disj : ∀ r₁ r₂ : Fin N₂, r₁ ≠ r₂ → Disjoint (I' r₁) (I' r₂) := by
            intro r₁ r₂ hne
            have hne_val : (e₂ r₁).1 ≠ (e₂ r₂).1 :=
              fun h => hne (e₂.injective (Subtype.ext h))
            exact (hdisjBB _ _ hne_val).mono (hBs_sub _).1 (hBs_sub _).1
          have hI'_ind : ∀ r : Fin N₂, G.IsIndepSet ((I' r) : Set V) :=
            fun r => (hI_ind _).mono (Finset.coe_subset.mpr (hBs_sub _).1)
          have hih := ih ((p + 1) + q) (by omega) (p + 1) q rfl hL₁_ge1 I' hI'_disj hI'_ind
            (fun r => hBs_L₁ (e₂ r).1)
          have hc_le : ramseyConst (p + 1) (q + 1) ≤ ramseyConst (p + 1) q / 34 := by
            simp only [ramseyConst]
            exact (min_le_right _ _).trans
              (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
          have hsc := hscale hc_le (ramseyConst_pos (p + 1) q)
          have hexp_eq : ramseyExpon (p + 1) q = (1 / 5 : ℝ) ^ (p + q + 1) := by
            unfold ramseyExpon; ring_nf
          rw [← hexp_eq] at hsc
          rcases hih with ⟨D, hD_props, hD_comp⟩ | ⟨D, hD_props, hD_anti⟩
          · -- Already a complete blockade of length `p + 2`
            left
            refine ⟨D, fun r => ?_, hD_comp⟩
            obtain ⟨hDU, hDne, hDind, hDsz⟩ := hD_props r
            exact ⟨hDU.trans hI'_U, hDne, hDind, hsc.trans hDsz⟩
          · -- Prepend `A_star` to `D` to form an anticomplete blockade of length `q + 2`
            right
            let D_new : Fin (q + 2) → Finset V := fun idx =>
              if h0 : idx.1 = 0 then A_star else D ⟨idx.1 - 1, by omega⟩
            refine ⟨D_new, fun idx => ?_, ?_⟩
            · dsimp only [D_new]
              split_ifs with h0
              · exact ⟨hAs_U, hAs_ne, hAs_ind, hAs_size⟩
              · obtain ⟨hDU, hDne, hDind, hDsz⟩ := hD_props ⟨idx.1 - 1, by omega⟩
                exact ⟨hDU.trans hI'_U, hDne, hDind, hsc.trans hDsz⟩
            · intro i₁ i₂ hne
              dsimp only [D_new]
              split_ifs with h₁ h₂
              · exfalso; apply hne; ext; omega
              · exact ⟨hAs_anti_I'.1.mono_right (hD_props _).1,
                  fun a ha b hb => hAs_anti_I'.2 a ha b ((hD_props _).1 hb)⟩
              · exact ⟨(hAs_anti_I'.1.mono_right (hD_props _).1).symm,
                  fun b hb a ha hadj => hAs_anti_I'.2 a ha b ((hD_props _).1 hb) hadj.symm⟩
              · refine hD_anti ⟨i₁.1 - 1, by omega⟩ ⟨i₂.1 - 1, by omega⟩ ?_
                intro heq
                apply hne
                have hv := congr_arg Fin.val heq
                dsimp only at hv
                ext; omega

/-! ## Part 4: Master Global Dichotomy Theorem for Single-Forbidden `C_6`-Free Graphs -/

/-- **Unified Global High-Density vs. Multi-Block Ramsey Dichotomy for Single-Forbidden `C_6`**:
For every `n`-vertex graph `G` (`n ≥ 1`) forbidding **only** `C_6` (`InducedFree (cycleGraph 6) G`),
every target independent-set size `s ≥ 2`, every sparsity parameter `0 < ε ≤ 1`, and every Ramsey
blockade parameters `p, q : ℕ`, at least one of the following three global structures holds in `G`:
1. **High-Density Co-Sparse Rödl + Polynomial-Clique Core**: `G` contains a residual core `R` of
   size `n ≤ 2 * |R|` with `subIndepNum G R ≤ s - 1`, yielding **both** a nonempty `ε`-restricted
   subset `S ⊆ R` of size `(ε ^ (s - 2) / 2) * n ≤ |S|` **and** `n ≤ 2 * (G.cliqueNum + 1) ^ (s - 1)`.
2. **Large-Scale Independent Block Regime**: `n < 2 * ramseyBlockCount p q * s` (so `s` is already
   linear in `n / ramseyBlockCount p q`).
3. **Multi-Block Ramsey Complete-Blockade or Coalesced-Independent-Set Regime**: `G` contains either
   a complete blockade `D : Fin (p + 1) → Finset (Fin n)` of nonempty independent sets each of size
   `≥ ramseyConst p q * s ^ (ramseyExpon p q)`, or an anticomplete blockade
   `D : Fin (q + 1) → Finset (Fin n)` of nonempty independent sets whose union `Finset.univ.biUnion D`
   is a **single independent set** in `G` of size
   `≥ (q + 1) * ramseyConst p q * s ^ (ramseyExpon p q)`. -/
theorem global_dichotomy_of_inducedFree_cycleGraph_six
    {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (p q : ℕ) :
    ((∃ S : Finset (Fin n), S.Nonempty ∧
        (ε ^ (s - 2) / 2) * (n : ℝ) ≤ (S.card : ℝ) ∧ IsRestrictedSubgraph G ε S) ∧
      n ≤ 2 * (G.cliqueNum + 1) ^ (s - 1)) ∨
    n < 2 * ramseyBlockCount p q * s ∨
    (∃ D : Fin (p + 1) → Finset (Fin n),
      (∀ r, (D r).Nonempty ∧ G.IsIndepSet ((D r) : Set (Fin n)) ∧
        ramseyConst p q * ((s : ℝ) ^ ramseyExpon p q) ≤ ((D r).card : ℝ)) ∧
      IsCompleteBlockade G D) ∨
    (∃ I_coal : Finset (Fin n),
      G.IsIndepSet (I_coal : Set (Fin n)) ∧
      ((q + 1 : ℕ) : ℝ) * (ramseyConst p q * ((s : ℝ) ^ ramseyExpon p q)) ≤ (I_coal.card : ℝ)) := by
  obtain ⟨r, R, I, _, hR_α, hI_props, hI_disj, hcard_eq⟩ :=
    exists_indep_packing_and_bounded_residual G (by omega : 1 ≤ s)
      (Finset.univ : Finset (Fin n))
  have huniv : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  rw [huniv] at hcard_eq
  by_cases hR_half : n ≤ 2 * R.card
  · -- Branch 1: High-density bounded-independence residual core `R` has `|R| ≥ n / 2`
    left
    have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
    have hs1 : 1 ≤ s - 1 := by omega
    obtain ⟨S, _, hS_ne, hS_card, hS_rest⟩ :=
      exists_isRestrictedSubgraph_of_subIndepNum_le G hs1 hε0 hε1 hR_ne hR_α
    have hs2 : s - 1 - 1 = s - 2 := by omega
    rw [hs2] at hS_card
    have hR_r : (n : ℝ) / 2 ≤ (R.card : ℝ) := by
      have hr : (n : ℝ) ≤ 2 * (R.card : ℝ) := by exact_mod_cast hR_half
      linarith
    have hS_n : (ε ^ (s - 2) / 2) * (n : ℝ) ≤ (S.card : ℝ) := by
      calc
        (ε ^ (s - 2) / 2) * (n : ℝ)
            = ε ^ (s - 2) * ((n : ℝ) / 2) := by ring
        _ ≤ ε ^ (s - 2) * (R.card : ℝ) :=
              mul_le_mul_of_nonneg_left hR_r (by positivity)
        _ ≤ (S.card : ℝ) := hS_card
    have hR_cl : R.card ≤ (G.cliqueNum + 1) ^ (s - 1) :=
      card_le_pow_subCliqueNum_add_one_of_subIndepNum_le G G.cliqueNum (s - 1)
        (subCliqueNum_le_cliqueNum G R) hR_α
    exact ⟨⟨S, hS_ne, hS_n, hS_rest⟩, by omega⟩
  · -- `2 * R.card < n`, so `2 * (r * s) > n`
    have hrs_gt : n < 2 * (r * s) := by omega
    by_cases hr_small : r < ramseyBlockCount p q
    · -- Branch 2: `r < ramseyBlockCount p q`, so `n < 2 * ramseyBlockCount p q * s`
      right; left
      have hle : r * s ≤ (ramseyBlockCount p q - 1) * s := Nat.mul_le_mul_right s (by omega)
      have hN_ge1 := one_le_ramseyBlockCount p q
      nlinarith
    · -- Branch 3: `ramseyBlockCount p q ≤ r`: extract first `N` blocks and run Ramsey blockade
      right; right
      have hr_ge : ramseyBlockCount p q ≤ r := not_lt.mp hr_small
      let I₀ : Fin (ramseyBlockCount p q) → Finset (Fin n) :=
        fun i => I ⟨i.1, lt_of_lt_of_le i.2 hr_ge⟩
      have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
      have hI₀_disj : ∀ i j : Fin (ramseyBlockCount p q), i ≠ j → Disjoint (I₀ i) (I₀ j) := by
        intro i j hij
        refine hI_disj _ _ ?_
        intro heq
        apply hij
        have hv := congr_arg Fin.val heq
        dsimp only at hv
        exact Fin.ext hv
      have hI₀_ind : ∀ i, G.IsIndepSet ((I₀ i) : Set (Fin n)) :=
        fun i => (hI_props _).2.2.1
      have hI₀_card : ∀ i, (s : ℝ) ≤ ((I₀ i).card : ℝ) := by
        intro i
        dsimp only [I₀]
        rw [(hI_props _).2.2.2]
      rcases exists_ramsey_pureBlockade_of_indep_family_of_inducedFree_cycleGraph_six
        hfree p q hs_ge1 I₀ hI₀_disj hI₀_ind hI₀_card with
        ⟨D, hD_props, hD_comp⟩ | ⟨D, hD_props, hD_anti⟩
      · left
        exact ⟨D, fun idx => ⟨(hD_props idx).2.1, (hD_props idx).2.2.1, (hD_props idx).2.2.2⟩,
          hD_comp⟩
      · right
        obtain ⟨hind_bi, hcard_bi⟩ :=
          isIndepSet_biUnion_of_isAnticompleteBlockade (fun idx => (hD_props idx).2.2.1) hD_anti
        refine ⟨Finset.univ.biUnion D, hind_bi, ?_⟩
        rw [hcard_bi, Nat.cast_sum]
        calc
          ((q + 1 : ℕ) : ℝ) * (ramseyConst p q * ((s : ℝ) ^ ramseyExpon p q))
              = ∑ _idx : Fin (q + 1), (ramseyConst p q * ((s : ℝ) ^ ramseyExpon p q)) := by
                simp
          _ ≤ ∑ idx : Fin (q + 1), ((D idx).card : ℝ) :=
                Finset.sum_le_sum fun idx _ => (hD_props idx).2.2.2

end TruthMines.ErdosHajnal
