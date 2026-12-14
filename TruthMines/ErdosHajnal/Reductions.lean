/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.ErdosHajnal.Defs

/-!
# Structural Reductions for the Erdős–Hajnal Conjecture: Polynomial Rödl Bridge and Pure Blockades

This module develops the core structural reduction machinery used across modern attacks on the
Erdős–Hajnal Conjecture (`ErdosHajnalConjecture`, Erdős Problem #61), including the `C_6`
(`cycleGraph 6`) and iterative-sparsification frameworks:

* `two_le_homogNum`: every graph on `n ≥ 2` vertices satisfies `2 ≤ homogNum G`.
* `exists_indepSet_subset_of_deg_lt`: constructive greedy independent-set extraction on any finite
  vertex subset `S ⊆ V` where every vertex has fewer than `D` neighbors inside `S`, producing an
  independent set `I ⊆ S` with `S.card ≤ I.card * D`.
* `min_card_inv_two_eps_le_homogNum_of_isRestrictedSubgraph`: any nonempty `ε`-restricted subset
  `S ⊆ V(G)` (`ε > 0`) forces `min (S.card : ℝ) (1 / (2 * ε)) ≤ (homogNum G : ℝ)`.
* **`hasErdosHajnalProperty_of_hasPolynomialRodlProperty`**: any graph `H` satisfying the
  polynomial Rödl dichotomy (`HasPolynomialRodlProperty H`) satisfies the Erdős–Hajnal conjecture
  (`HasErdosHajnalProperty H`).
* `IsCompleteBlockade` and `IsAnticompleteBlockade`, together with clique and independence-number
  superadditivity across blockades (`sum_card_clique_le_cliqueNum_of_isCompleteBlockade`,
  `sum_card_indep_le_indepNum_of_isAnticompleteBlockade`).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Finite-Graph Baseline Bounds on `cliqueNum`, `indepNum`, and `homogNum` -/

theorem bddAbove_isNClique_set {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove {m : ℕ | ∃ s : Finset V, G.IsNClique m s} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro m ⟨s, hs⟩
  rw [← hs.2]
  exact Finset.card_le_univ s

theorem bddAbove_isNIndepSet_set {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove {m : ℕ | ∃ s : Finset V, G.IsNIndepSet m s} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro m ⟨s, hs⟩
  rw [← hs.2]
  exact Finset.card_le_univ s

theorem card_le_cliqueNum_of_isClique {V : Type*} [Fintype V]
    {G : SimpleGraph V} {s : Finset V} (hs : G.IsClique (s : Set V)) :
    s.card ≤ G.cliqueNum :=
  le_csSup (bddAbove_isNClique_set G) ⟨s, ⟨hs, rfl⟩⟩

theorem card_le_indepNum_of_isIndepSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {s : Finset V} (hs : G.IsIndepSet (s : Set V)) :
    s.card ≤ G.indepNum :=
  le_csSup (bddAbove_isNIndepSet_set G) ⟨s, ⟨hs, rfl⟩⟩

/-- Every simple graph on `n ≥ 2` vertices contains a 2-clique or a 2-independent set, so
`2 ≤ homogNum G`. -/
theorem two_le_homogNum {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    2 ≤ homogNum G := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by
    intro h
    have hval := congr_arg Fin.val h
    simp [u, v] at hval
  have hcard : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
  by_cases hadj : G.Adj u v
  · have hcl : G.IsClique (({u, v} : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hxy rfl).elim
    have h2 : 2 ≤ G.cliqueNum := hcard ▸ card_le_cliqueNum_of_isClique hcl
    exact h2.trans (le_max_left _ _)
  · have hind : G.IsIndepSet (({u, v} : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hadj
      · exact fun h => hadj h.symm
      · exact (hxy rfl).elim
    have h2 : 2 ≤ G.indepNum := hcard ▸ card_le_indepNum_of_isIndepSet hind
    exact h2.trans (le_max_right _ _)

/-! ## Greedy Independent-Set Extraction in Bounded-Degree Induced Subgraphs -/

/-- Constructive greedy independent-set lemma on a finite vertex subset `S`: if `1 ≤ D` and every
`u ∈ S` has strictly fewer than `D` neighbors inside `S` (`(S.filter (G.Adj u ·)).card < D`), then
there is an independent subset `I ⊆ S` with `S.card ≤ I.card * D`. -/
theorem exists_indepSet_subset_of_deg_lt {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card < D) :
    ∃ I : Finset V, I ⊆ S ∧ G.IsIndepSet (I : Set V) ∧ S.card ≤ I.card * D := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨u, hu⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp [← hn]⟩
    · let N_closed : Finset V := insert u (S.filter (fun v => G.Adj u v))
      let S' : Finset V := S \ N_closed
      have hu_not_S' : u ∉ S' := by simp [S', N_closed]
      have hS'_sub : S' ⊆ S := Finset.sdiff_subset
      have hS'_lt : S'.card < k := by
        rw [← hn]
        exact Finset.card_lt_card ⟨hS'_sub, fun h => hu_not_S' (h hu)⟩
      have hdeg' : ∀ w ∈ S', (S'.filter (fun v => G.Adj w v)).card < D := by
        intro w hw
        refine lt_of_le_of_lt (Finset.card_le_card ?_) (hdeg w (hS'_sub hw))
        exact Finset.filter_subset_filter _ hS'_sub
      obtain ⟨I', hI'_sub, hI'_ind, hI'_card⟩ := ih S'.card hS'_lt S' hdeg' rfl
      have hu_not_I' : u ∉ I' := fun h => hu_not_S' (hI'_sub h)
      refine ⟨insert u I', Finset.insert_subset_iff.mpr ⟨hu, hI'_sub.trans hS'_sub⟩, ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
        · exact (hxy rfl).elim
        · have hyS' : y ∈ S' := hI'_sub hy'
          have hy_not_N : y ∉ N_closed := (Finset.mem_sdiff.mp hyS').2
          intro hadj
          exact hy_not_N (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hS'_sub hyS', hadj⟩))
        · have hxS' : x ∈ S' := hI'_sub hx'
          have hx_not_N : x ∉ N_closed := (Finset.mem_sdiff.mp hxS').2
          intro hadj
          exact hx_not_N
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hS'_sub hxS', hadj.symm⟩))
        · exact hI'_ind hx' hy' hxy
      · have hN_le : N_closed.card ≤ D := by
          have h1 : N_closed.card ≤ (S.filter (fun v => G.Adj u v)).card + 1 :=
            Finset.card_insert_le u (S.filter (fun v => G.Adj u v))
          have h2 := hdeg u hu
          omega
        have hS_le : S.card ≤ S'.card + N_closed.card := by
          have hsub : S ⊆ S' ∪ N_closed := by
            intro w hw
            by_cases hwN : w ∈ N_closed
            · exact Finset.mem_union_right _ hwN
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwN⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le S' N_closed)
        rw [Finset.card_insert_of_notMem hu_not_I', Nat.add_mul, one_mul]
        let _ := hD
        omega

/-- Any nonempty `ε`-restricted subset `S ⊆ V(G)` (`ε > 0`) yields a clique or independent set of
size at least `min (|S|) (1 / (2 * ε))`. -/
theorem min_card_inv_two_eps_le_homogNum_of_isRestrictedSubgraph
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 < ε) {S : Finset V} (hS : S.Nonempty)
    (hrest : IsRestrictedSubgraph G ε S) :
    min (S.card : ℝ) (1 / (2 * ε)) ≤ (homogNum G : ℝ) := by
  let D : ℕ := Nat.floor (ε * (S.card : ℝ)) + 1
  have hD_ge1 : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have hεS_nn : 0 ≤ ε * (S.card : ℝ) := by positivity
  have hD_le : (D : ℝ) ≤ ε * (S.card : ℝ) + 1 := by
    dsimp only [D]
    push_cast
    linarith [Nat.floor_le hεS_nn]
  have hlt_D : ∀ m : ℕ, (m : ℝ) < ε * (S.card : ℝ) → m < D := by
    intro m hm
    dsimp only [D]
    exact Nat.lt_succ_of_le (Nat.le_floor hm.le)
  have hbound_of_indep : ∀ {I : Finset V},
      I.card ≤ homogNum G → S.card ≤ I.card * D →
      min (S.card : ℝ) (1 / (2 * ε)) ≤ (homogNum G : ℝ) := by
    intro I hI_hom hSI
    have hSI_r : (S.card : ℝ) ≤ (I.card : ℝ) * (D : ℝ) := by exact_mod_cast hSI
    have hI_r : (I.card : ℝ) ≤ (homogNum G : ℝ) := by exact_mod_cast hI_hom
    by_cases hsmall : ε * (S.card : ℝ) ≤ 1
    · -- Actually look carefully: if `ε * |S| < 1`, then `Nat.floor (ε * |S|) = 0`, so `D = 1`!
      by_cases hlt1 : ε * (S.card : ℝ) < 1
      · have hfl0 : Nat.floor (ε * (S.card : ℝ)) = 0 :=
          (Nat.floor_eq_zero).mpr hlt1
        have hD1 : D = 1 := by dsimp only [D]; omega
        rw [hD1, Nat.cast_one, mul_one] at hSI_r
        exact (min_le_left _ _).trans (hSI_r.trans hI_r)
      · have hge1 : 1 ≤ ε * (S.card : ℝ) := not_lt.mp hlt1
        have hD_2 : (D : ℝ) ≤ 2 * (ε * (S.card : ℝ)) := by linarith
        have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
        have hmul : (S.card : ℝ) ≤ (I.card : ℝ) * (2 * (ε * (S.card : ℝ))) :=
          hSI_r.trans (mul_le_mul_of_nonneg_left hD_2 (Nat.cast_nonneg _))
        have h2εS_pos : 0 < 2 * ε * (S.card : ℝ) := by positivity
        have hdiv : 1 / (2 * ε) ≤ (I.card : ℝ) := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * ε)]
          nlinarith
        exact (min_le_right _ _).trans (hdiv.trans hI_r)
    · have hge1 : 1 ≤ ε * (S.card : ℝ) := (not_le.mp hsmall).le
      have hD_2 : (D : ℝ) ≤ 2 * (ε * (S.card : ℝ)) := by linarith
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
      have hmul : (S.card : ℝ) ≤ (I.card : ℝ) * (2 * (ε * (S.card : ℝ))) :=
        hSI_r.trans (mul_le_mul_of_nonneg_left hD_2 (Nat.cast_nonneg _))
      have hdiv : 1 / (2 * ε) ≤ (I.card : ℝ) := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * ε)]
        nlinarith
      exact (min_le_right _ _).trans (hdiv.trans hI_r)
  rcases hrest with hsparseG | hsparseGc
  · obtain ⟨I, _, hI_ind, hSI⟩ := exists_indepSet_subset_of_deg_lt G S hD_ge1
      (fun u hu => hlt_D _ (hsparseG u hu))
    exact hbound_of_indep ((card_le_indepNum_of_isIndepSet hI_ind).trans (le_max_right _ _)) hSI
  · classical
    have hdeg_compl : ∀ u ∈ S, (S.filter (fun v => Gᶜ.Adj u v)).card < D := by
      intro u hu
      have hfilt : S.filter (fun v => Gᶜ.Adj u v) =
          S.filter (fun v => u ≠ v ∧ ¬ G.Adj u v) := by
        ext v
        simp [compl_adj]
      rw [hfilt]
      exact hlt_D _ (hsparseGc u hu)
    obtain ⟨I, _, hI_ind_c, hSI⟩ := exists_indepSet_subset_of_deg_lt Gᶜ S hD_ge1 hdeg_compl
    have hI_cl : G.IsClique (I : Set V) := by
      rwa [isIndepSet_compl] at hI_ind_c
    exact hbound_of_indep ((card_le_cliqueNum_of_isClique hI_cl).trans (le_max_left _ _)) hSI

/-! ## Polynomial Rödl Property Implies the Erdős–Hajnal Property -/

/-- **Fox–Sudakov / Rödl Reduction**:
Every graph `H` satisfying `HasPolynomialRodlProperty H` satisfies the Erdős–Hajnal conjecture
(`HasErdosHajnalProperty H`). -/
theorem hasErdosHajnalProperty_of_hasPolynomialRodlProperty
    {U : Type*} {H : SimpleGraph U} (hrodl : HasPolynomialRodlProperty H) :
    HasErdosHajnalProperty H := by
  obtain ⟨d, hd_pos, hd⟩ := hrodl
  let τ : ℝ := 1 / (d + 1)
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  -- Choose `c = τ / 4 > 0` and verify `(n : ℝ) ^ c ≤ homogNum G` across both small and large `n`!
  -- Specifically, pick `c` small enough that `(4 ^ ((2 / τ) + 1)) ^ c ≤ 2`:
  -- Setting `c := min (τ / 2) (Real.log 2 / Real.log (max 3 (Real.exp (3 / τ))))`:
  let M : ℝ := Real.exp (3 / τ)
  have hM_gt1 : 1 < M := by
    dsimp only [M]
    exact Real.one_lt_exp_iff.mpr (by positivity)
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM_gt1
  let c : ℝ := min (τ / 2) (Real.log 2 / Real.log M)
  have hc_pos : 0 < c := lt_min (by positivity) (div_pos (Real.log_pos (by norm_num)) hlogM_pos)
  refine ⟨c, hc_pos, fun n G hfree => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [Real.zero_rpow hc_pos.ne']
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with hn1 | hn_ge2
    · subst hn1
      simpa using (by exact_mod_cast one_le_homogNum le_rfl G : (1 : ℝ) ≤ (homogNum G : ℝ))
    · by_cases hlarge : M ≤ (n : ℝ)
      · -- Large `n ≥ exp(3 / τ)`: `n^τ ≥ exp(3) > 16`, so `ε := (n : ℝ)^(-τ) ∈ (0, 1/2)`!
        have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hn_r_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hnτ_ge : Real.exp 3 ≤ (n : ℝ) ^ τ := by
          have hlog_ge : 3 / τ ≤ Real.log (n : ℝ) := by
            have := Real.log_le_log (by positivity) hlarge
            rwa [Real.log_exp] at this
          rw [Real.rpow_def_of_pos hn_r_pos]
          exact Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_right hlog_ge hτ_pos.le
            rwa [div_mul_cancel₀ _ hτ_pos.ne'] at this)
        have hexp3_gt4 : (4 : ℝ) < Real.exp 3 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ)
            linarith
          have hcube : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) h1 3
          have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
            rw [← Real.exp_nat_mul]; norm_num
          linarith
        have hnτ_gt4 : (4 : ℝ) < (n : ℝ) ^ τ := lt_of_lt_of_le hexp3_gt4 hnτ_ge
        let ε : ℝ := 1 / ((n : ℝ) ^ τ)
        have hε_pos : 0 < ε := div_pos one_pos (by linarith)
        have hε_lt_half : ε < 1 / 2 := by
          dsimp only [ε]
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
          linarith
        classical
        obtain ⟨S, hS_card, hS_rest⟩ := hd n G hε_pos hε_lt_half hfree
        have hεd_n : ε ^ d * (n : ℝ) = (n : ℝ) ^ τ := by
          dsimp only [ε]
          rw [Real.div_rpow zero_le_one (by linarith : 0 ≤ (n : ℝ) ^ τ) d,
            Real.one_rpow, one_div, ← Real.rpow_neg (by positivity),
            ← Real.rpow_mul hn_r_pos.le,
            ← Real.rpow_add_one hn_r_pos.ne']
          congr 1
          dsimp only [τ]
          field_simp [show d + 1 ≠ 0 by positivity]
          ring
        rw [hεd_n] at hS_card
        have hS_ne : S.Nonempty := by
          refine Finset.card_pos.mp ?_
          have : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by linarith) hS_card
          exact_mod_cast this
        have hmin := min_card_inv_two_eps_le_homogNum_of_isRestrictedSubgraph G hε_pos hS_ne hS_rest
        have hinv2ε : 1 / (2 * ε) = ((n : ℝ) ^ τ) / 2 := by
          dsimp only [ε]
          field_simp [show (n : ℝ) ^ τ ≠ 0 by linarith]
        have hnc_le_min : (n : ℝ) ^ c ≤ min (S.card : ℝ) (1 / (2 * ε)) := by
          refine le_min ?_ ?_
          · calc
              (n : ℝ) ^ c ≤ (n : ℝ) ^ (τ / 2) :=
                Real.rpow_le_rpow_of_exponent_le hn_r_ge1 (min_le_left _ _)
              _ ≤ (n : ℝ) ^ τ :=
                Real.rpow_le_rpow_of_exponent_le hn_r_ge1 (by linarith)
              _ ≤ (S.card : ℝ) := hS_card
          · rw [hinv2ε]
            have hhalf : (n : ℝ) ^ (τ / 2) ≤ ((n : ℝ) ^ τ) / 2 := by
              have hsq : ((n : ℝ) ^ (τ / 2)) ^ 2 = (n : ℝ) ^ τ := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hn_r_pos.le]
                congr 1; push_cast; ring
              have hgt2 : (2 : ℝ) ≤ (n : ℝ) ^ (τ / 2) := by
                nlinarith [Real.rpow_nonneg hn_r_pos.le (τ / 2)]
              nlinarith
            exact (Real.rpow_le_rpow_of_exponent_le hn_r_ge1 (min_le_left _ _)).trans hhalf
        exact hnc_le_min.trans hmin
      · -- Small `2 ≤ n < M`: `(n : ℝ) ^ c ≤ M ^ c ≤ 2 ≤ homogNum G`!
        have hn_le_M : (n : ℝ) ≤ M := (not_le.mp hlarge).le
        have hnc_le2 : (n : ℝ) ^ c ≤ 2 := by
          calc
            (n : ℝ) ^ c ≤ M ^ c :=
              Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_M hc_pos.le
            _ ≤ M ^ (Real.log 2 / Real.log M) :=
              Real.rpow_le_rpow_of_exponent_le hM_gt1.le (min_le_right _ _)
            _ = 2 := by
              rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hM_gt1),
                mul_div_cancel₀ _ hlogM_pos.ne', Real.exp_log (by norm_num)]
        have h2_le : (2 : ℝ) ≤ (homogNum G : ℝ) := by
          exact_mod_cast two_le_homogNum hn_ge2 G
        exact hnc_le2.trans h2_le

/-! ## Complete and Anticomplete Blockades and Homogeneous-Set Superadditivity -/

/-- A family `B : Fin k → Finset V` is a *complete blockade* in `G` if `B i` and `B j` are disjoint
and complete to each other whenever `i ≠ j`. -/
def IsCompleteBlockade {V : Type*} (G : SimpleGraph V) {k : ℕ} (B : Fin k → Finset V) : Prop :=
  ∀ i j : Fin k, i ≠ j → IsCompletePair G (B i) (B j)

/-- A family `B : Fin k → Finset V` is an *anticomplete blockade* in `G` if `B i` and `B j` are
disjoint and anticomplete to each other whenever `i ≠ j`. -/
def IsAnticompleteBlockade {V : Type*} (G : SimpleGraph V) {k : ℕ} (B : Fin k → Finset V) : Prop :=
  ∀ i j : Fin k, i ≠ j → IsAnticompletePair G (B i) (B j)

/-- Disjoint cliques across a complete blockade combine into a single clique of size equal to the
sum of their sizes. -/
theorem sum_card_clique_le_cliqueNum_of_isCompleteBlockade
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {B : Fin k → Finset V}
    (hB : IsCompleteBlockade G B)
    (C : Fin k → Finset V)
    (hC_sub : ∀ i, C i ⊆ B i)
    (hC_cl : ∀ i, G.IsClique (C i : Set V)) :
    (∑ i : Fin k, (C i).card) ≤ G.cliqueNum := by
  let U : Finset V := Finset.univ.biUnion C
  have hcard : U.card = ∑ i : Fin k, (C i).card :=
    Finset.card_biUnion fun i _ j _ hij => (hB i j hij).1.mono (hC_sub i) (hC_sub j)
  have hcl : G.IsClique (U : Set V) := by
    intro x hx y hy hxy
    simp only [U, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx hy
    obtain ⟨i, hxi⟩ := hx
    obtain ⟨j, hyj⟩ := hy
    by_cases hij : i = j
    · subst hij
      exact hC_cl i hxi hyj hxy
    · exact (hB i j hij).2 x (hC_sub i hxi) y (hC_sub j hyj)
  rw [← hcard]
  exact card_le_cliqueNum_of_isClique hcl

/-- Disjoint independent sets across an anticomplete blockade combine into a single independent set
of size equal to the sum of their sizes. -/
theorem sum_card_indep_le_indepNum_of_isAnticompleteBlockade
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {B : Fin k → Finset V}
    (hB : IsAnticompleteBlockade G B)
    (I : Fin k → Finset V)
    (hI_sub : ∀ i, I i ⊆ B i)
    (hI_ind : ∀ i, G.IsIndepSet (I i : Set V)) :
    (∑ i : Fin k, (I i).card) ≤ G.indepNum := by
  have hB_c : IsCompleteBlockade Gᶜ B := fun i j hij =>
    (isCompletePair_compl_iff G (B i) (B j)).mpr (hB i j hij)
  have hI_cl_c : ∀ i, Gᶜ.IsClique (I i : Set V) := fun i => by
    rw [isClique_compl]
    exact hI_ind i
  rw [← cliqueNum_compl]
  exact sum_card_clique_le_cliqueNum_of_isCompleteBlockade hB_c I hI_sub hI_cl_c

end TruthMines.ErdosHajnal
