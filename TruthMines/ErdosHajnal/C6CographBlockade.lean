/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6GlobalDecomposition

/-!
# Cograph (`P_4`-Free) Complete Decomposition, Induced-`P_4` / `2K_2` Pure Pairs, and Complete-Blockade Internal Recursion for Single-Forbidden `C_6`

This module combines three structural engines for single-forbidden `C_6`
(`InducedFree (cycleGraph 6) G`, with zero assumption excluding `(cycleGraph 6)ᶜ`):

1. **Seinsche's Cograph (`P_4`-Free) Complete Decomposition and Sharp `1/4`-Linear Pure Pairs**
   (`pathGraph`, `HasInducedP4`, `hasInducedP4_iff_not_inducedFree_pathGraph_four`,
   `hasInducedP4_compl_iff`, `exists_spanning_purePair_or_hasInducedP4`,
   `card_le_subCliqueNum_mul_subIndepNum_of_not_hasInducedP4`,
   `hasErdosHajnalProperty_pathGraph_four`, `exists_quarter_purePair_of_not_hasInducedP4`,
   `pawGraph`, `not_hasInducedP4_pawGraph`, `not_exists_two_by_two_purePair_pawGraph`):
   * Formalizes Seinsche's theorem (*J. Combin. Theory Ser. B* **16**, 191–193, 1974): every finite
     vertex subset `U` with `2 ≤ |U|` and `¬ HasInducedP4 G U` admits a spanning complete or
     anticomplete partition `U = A ∪ B`, yielding `|U| ≤ subCliqueNum G U * subIndepNum G U` and
     the sharp exponent `1 / 2` for `HasErdosHajnalProperty (pathGraph 4)`.
   * Proves via cotree spine-peeling that **every** `P_4`-free subset `U` (`2 ≤ |U|`) contains an
     exact pure pair `(A, B)` of sizes `|U| ≤ 4 * |A|` and `|U| ≤ 4 * |B|`, and certifies on the
     4-vertex `pawGraph` that the constant `1 / 4` is tight.
2. **Induced-`P_4` and Induced-`2K_2` Pure-Pair & Invariant-Drop Decomposition in `C_6`-Free Graphs**
   (`isCompletePair_crossBridges_of_induced_twoK2_of_inducedFree_cycleGraph_six`,
   `isAnticompletePair_p4Odd_rightWing`, `subIndepNum_add_two_le_of_p4_rightWing`,
   `isAnticompletePair_p4Even_leftWing`, `subIndepNum_add_two_le_of_p4_leftWing`,
   `cograph_or_p4_linear_decomposition_of_inducedFree_cycleGraph_six`):
   * Proves the dual `2K_2` cross-bridge complete-pair theorem for single-forbidden `C_6`.
   * Combines Seinsche's `1/4`-linear cograph pure pair with the induced-`P_4` private-neighborhood
     anticomplete pair `(X₁, X₄)` and wing anticomplete pairs `({v₁, v₃}, X₄ ∪ M₄)` /
     `({v₂, v₄}, X₁ ∪ M₄)` to establish a linear-scale pure-pair / `α`-drop / `ω`-drop trichotomy
     on every subset `U` (`32 ≤ |U|`) of a single-forbidden `C_6`-free graph.
3. **Internal Recursion Inside Complete `(p + 1)`-Partite Blockades and Polynomial-Scale Dichotomies**
   (`not_hasInducedP4_biUnion_of_isCompleteBlockade_of_isIndepSet`,
   `exists_quarter_purePair_of_isCompleteBlockade_of_isIndepSet`,
   `sum_cograph_cards_and_p4_clique_boost_of_isCompleteBlockade`,
   `exists_flattened_completeBlockade`, `exists_flattened_anticompleteBlockade`,
   `isCompleteBlockade_select_of_inner`,
   `polynomial_scale_completeBlockade_or_sublinearIndepCore_of_inducedFree_cycleGraph_six`,
   `fixed_threshold_rodl_or_many_indep_blocks_of_inducedFree_cycleGraph_six`):
   * Proves that every complete blockade of independent sets induces a `P_4`-free cograph union
     with an automatic `1/4`-linear pure pair, bounds the total size of cograph blocks in any
     general complete blockade by `ω(G[U]) * α(G[U])` while every non-cograph block boosts `ω` by
     at least `2`, formalizes two-level operadic complete/anticomplete blockade flattening, and
     derives explicit polynomial-scale complete-blockade and Rödl dichotomies for `cycleGraph 6`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Seinsche's Cograph (`P_4`-Free) Complete Decomposition & Sharp `1/4`-Linear Pure Pairs -/

/-- The `k`-vertex path graph `P_k` on `Fin k`, with `i` adjacent to `j` iff `|i - j| = 1`. -/
def pathGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩

instance instDecidableRelPathGraphAdj (k : ℕ) : DecidableRel (pathGraph k).Adj :=
  fun i j => inferInstanceAs (Decidable (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))

/-- `HasInducedP4 G U` holds when `U` contains four vertices `(v₁, v₂, v₃, v₄)` inducing a path `P_4`
with edges `v₁ ~ v₂ ~ v₃ ~ v₄` and non-edges `v₁ ≁ v₃`, `v₁ ≁ v₄`, `v₂ ≁ v₄` (pairwise
distinctness follows automatically from irreflexivity and these 6 conditions). -/
def HasInducedP4 {V : Type*} (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∃ v₁ ∈ U, ∃ v₂ ∈ U, ∃ v₃ ∈ U, ∃ v₄ ∈ U,
    G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧
    ¬ G.Adj v₁ v₃ ∧ ¬ G.Adj v₁ v₄ ∧ ¬ G.Adj v₂ v₄

instance instDecidableHasInducedP4 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    Decidable (HasInducedP4 G U) := by
  unfold HasInducedP4
  infer_instance

theorem HasInducedP4.mono {V : Type*} {G : SimpleGraph V} {U₁ U₂ : Finset V}
    (h : U₁ ⊆ U₂) (hp4 : HasInducedP4 G U₁) : HasInducedP4 G U₂ := by
  obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, v₄, hv₄, h12, h23, h34, h13, h14, h24⟩ := hp4
  exact ⟨v₁, h hv₁, v₂, h hv₂, v₃, h hv₃, v₄, h hv₄, h12, h23, h34, h13, h14, h24⟩

/-- Exact equivalence between `HasInducedP4 G U` and the failure of `InducedFree (pathGraph 4)` on
the canonical induced graph `induceFinGraph G U`. -/
theorem hasInducedP4_iff_not_inducedFree_pathGraph_four
    {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    HasInducedP4 G U ↔ ¬ InducedFree (pathGraph 4) (induceFinGraph G U) := by
  constructor
  · rintro ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, v₄, hv₄, h12, h23, h34, h13, h14, h24⟩ hfree
    have hne12 : v₁ ≠ v₂ := G.ne_of_adj h12
    have hne23 : v₂ ≠ v₃ := G.ne_of_adj h23
    have hne34 : v₃ ≠ v₄ := G.ne_of_adj h34
    have hne13 : v₁ ≠ v₃ := fun heq => h14 (heq ▸ h34)
    have hne14 : v₁ ≠ v₄ := fun heq => h13 (heq ▸ h34.symm)
    have hne24 : v₂ ≠ v₄ := fun heq => h14 (heq ▸ h12)
    let w : Fin 4 → ↥U
      | ⟨0, _⟩ => ⟨v₁, hv₁⟩
      | ⟨1, _⟩ => ⟨v₂, hv₂⟩
      | ⟨2, _⟩ => ⟨v₃, hv₃⟩
      | ⟨3, _⟩ => ⟨v₄, hv₄⟩
    let f : Fin 4 → Fin U.card := fun i => (induceFinEquiv U).symm (w i)
    have hfw : ∀ i : Fin 4, (induceFinEquiv U (f i)).1 = (w i).1 := by
      intro i; simp [f]
    have emb : pathGraph 4 ↪g induceFinGraph G U :=
      { toFun := f
        inj' := by
          intro i j hij
          have hv : (w i).1 = (w j).1 := by
            rw [← hfw i, ← hfw j, hij]
          fin_cases i <;> fin_cases j <;> dsimp only [w] at hv
          all_goals first | rfl | exact (hne12 hv).elim | exact (hne12 hv.symm).elim |
            exact (hne13 hv).elim | exact (hne13 hv.symm).elim |
            exact (hne14 hv).elim | exact (hne14 hv.symm).elim |
            exact (hne23 hv).elim | exact (hne23 hv.symm).elim |
            exact (hne24 hv).elim | exact (hne24 hv.symm).elim |
            exact (hne34 hv).elim | exact (hne34 hv.symm).elim
        map_rel_iff' := by
          intro i j
          change G.Adj (induceFinEquiv U (f i)).1 (induceFinEquiv U (f j)).1 ↔
            (pathGraph 4).Adj i j
          rw [hfw i, hfw j]
          fin_cases i <;> fin_cases j <;> dsimp only [w]
          · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
              fun h => ((by decide : ¬ (pathGraph 4).Adj 0 0) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => h12⟩
          · exact ⟨fun h => (h13 h).elim,
              fun h => ((by decide : ¬ (pathGraph 4).Adj 0 2) h).elim⟩
          · exact ⟨fun h => (h14 h).elim,
              fun h => ((by decide : ¬ (pathGraph 4).Adj 0 3) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => h12.symm⟩
          · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
              fun h => ((by decide : ¬ (pathGraph 4).Adj 1 1) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => h23⟩
          · exact ⟨fun h => (h24 h).elim,
              fun h => ((by decide : ¬ (pathGraph 4).Adj 1 3) h).elim⟩
          · exact ⟨fun h => (h13 h.symm).elim,
              fun h => ((by decide : ¬ (pathGraph 4).Adj 2 0) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => h23.symm⟩
          · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
              fun h => ((by decide : ¬ (pathGraph 4).Adj 2 2) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => h34⟩
          · exact ⟨fun h => (h14 h.symm).elim,
              fun h => ((by decide : ¬ (pathGraph 4).Adj 3 0) h).elim⟩
          · exact ⟨fun h => (h24 h.symm).elim,
              fun h => ((by decide : ¬ (pathGraph 4).Adj 3 1) h).elim⟩
          · exact ⟨fun _ => by decide, fun _ => h34.symm⟩
          · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
              fun h => ((by decide : ¬ (pathGraph 4).Adj 3 3) h).elim⟩ }
    exact hfree.false emb
  · intro hnot
    rw [InducedFree, not_isEmpty_iff] at hnot
    obtain ⟨φ⟩ := hnot
    let u : Fin 4 → ↥U := fun i => induceFinEquiv U (φ i)
    refine ⟨(u 0).1, (u 0).2, (u 1).1, (u 1).2, (u 2).1, (u 2).2, (u 3).1, (u 3).2,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact φ.map_rel_iff.mpr (by decide : (pathGraph 4).Adj 0 1)
    · exact φ.map_rel_iff.mpr (by decide : (pathGraph 4).Adj 1 2)
    · exact φ.map_rel_iff.mpr (by decide : (pathGraph 4).Adj 2 3)
    · intro h; exact (by decide : ¬ (pathGraph 4).Adj 0 2) (φ.map_rel_iff.mp h)
    · intro h; exact (by decide : ¬ (pathGraph 4).Adj 0 3) (φ.map_rel_iff.mp h)
    · intro h; exact (by decide : ¬ (pathGraph 4).Adj 1 3) (φ.map_rel_iff.mp h)

/-- Self-complementarity of `P_4`: `(v₁, v₂, v₃, v₄)` is an induced `P_4` in `G` iff
`(v₂, v₄, v₁, v₃)` is an induced `P_4` in `Gᶜ`. -/
theorem hasInducedP4_compl_iff {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    HasInducedP4 Gᶜ U ↔ HasInducedP4 G U := by
  have hdir : ∀ {H : SimpleGraph V}, HasInducedP4 H U → HasInducedP4 Hᶜ U := by
    rintro H ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, v₄, hv₄, h12, h23, h34, h13, h14, h24⟩
    have hne13 : v₁ ≠ v₃ := fun heq => h14 (heq ▸ h34)
    have hne14 : v₁ ≠ v₄ := fun heq => h13 (heq ▸ h34.symm)
    have hne24 : v₂ ≠ v₄ := fun heq => h14 (heq ▸ h12)
    refine ⟨v₂, hv₂, v₄, hv₄, v₁, hv₁, v₃, hv₃,
      ⟨hne24, h24⟩, ⟨hne14.symm, fun h => h14 h.symm⟩, ⟨hne13, h13⟩,
      ?_, ?_, ?_⟩
    · intro hc; exact hc.2 h12.symm
    · intro hc; exact hc.2 h23
    · intro hc; exact hc.2 h34.symm
  exact ⟨fun h => compl_compl G ▸ hdir h, hdir⟩

/-- Helper step for Seinsche's theorem: adding a vertex `u ∈ U` to an anticomplete partition
`U.erase u = A₀ ∪ B₀` either yields a spanning pure partition of `U` or produces an induced `P_4`
in `U` via a minimum-cardinality anticomplete component containing a non-neighbor of `u`. -/
private theorem step_of_anticomplete_erase
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {U : Finset V} {u : V} (hu : u ∈ U)
    {A₀ B₀ : Finset V} (hA₀ : A₀.Nonempty) (hB₀ : B₀.Nonempty)
    (hU'_eq : A₀ ∪ B₀ = U.erase u) (hanti₀ : IsAnticompletePair G A₀ B₀) :
    HasInducedP4 G U ∨
    ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = U ∧ IsPurePair G A B := by
  classical
  let U' : Finset V := U.erase u
  have hu_not_U' : u ∉ U' := Finset.notMem_erase u U
  have hins_U' : insert u U' = U := Finset.insert_erase hu
  have hU'_sub : U' ⊆ U := Finset.erase_subset u U
  have hA₀_U' : A₀ ⊆ U' := by
    change A₀ ⊆ U.erase u
    rw [← hU'_eq]; exact Finset.subset_union_left
  have hB₀_U' : B₀ ⊆ U' := by
    change B₀ ⊆ U.erase u
    rw [← hU'_eq]; exact Finset.subset_union_right
  have hU'_ne : U'.Nonempty := hA₀.mono hA₀_U'
  by_cases hall_non : ∀ z ∈ U', ¬ G.Adj u z
  · right
    refine ⟨{u}, U', Finset.singleton_nonempty u, hU'_ne, ?_, Or.inr ⟨?_, ?_⟩⟩
    · simpa [Finset.singleton_union] using hins_U'
    · exact Finset.disjoint_singleton_left.mpr hu_not_U'
    · intro x hx z hz
      rw [Finset.mem_singleton.mp hx]
      exact hall_non z hz
  · push Not at hall_non
    by_cases hall_adj : ∀ z ∈ U', G.Adj u z
    · right
      refine ⟨{u}, U', Finset.singleton_nonempty u, hU'_ne, ?_, Or.inl ⟨?_, ?_⟩⟩
      · simpa [Finset.singleton_union] using hins_U'
      · exact Finset.disjoint_singleton_left.mpr hu_not_U'
      · intro x hx z hz
        rw [Finset.mem_singleton.mp hx]
        exact hall_adj z hz
    · push Not at hall_adj
      obtain ⟨x₀, hx₀U', hnot_ux₀⟩ := hall_adj
      by_contra hno
      push Not at hno
      obtain ⟨hno_p4, hno_pure⟩ := hno
      let ℱ : Finset (Finset V) := U'.powerset.filter (fun C =>
        C.Nonempty ∧ (U' \ C).Nonempty ∧ IsAnticompletePair G C (U' \ C) ∧
        ∃ x ∈ C, ¬ G.Adj u x)
      have hℱ_ne : ℱ.Nonempty := by
        have hx₀_ab : x₀ ∈ A₀ ∪ B₀ := by rwa [hU'_eq]
        rcases Finset.mem_union.mp hx₀_ab with hx₀A | hx₀B
        · refine ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA₀_U',
            hA₀, ?_, ?_, ⟨x₀, hx₀A, hnot_ux₀⟩⟩⟩
          · have hsdiff : U' \ A₀ = B₀ := by
              change (U.erase u) \ A₀ = B₀
              rw [← hU'_eq, Finset.union_sdiff_cancel_left hanti₀.1]
            rwa [hsdiff]
          · have hsdiff : U' \ A₀ = B₀ := by
              change (U.erase u) \ A₀ = B₀
              rw [← hU'_eq, Finset.union_sdiff_cancel_left hanti₀.1]
            rwa [hsdiff]
        · refine ⟨B₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB₀_U',
            hB₀, ?_, ?_, ⟨x₀, hx₀B, hnot_ux₀⟩⟩⟩
          · have hsdiff : U' \ B₀ = A₀ := by
              change (U.erase u) \ B₀ = A₀
              rw [← hU'_eq, Finset.union_sdiff_cancel_right hanti₀.1]
            rwa [hsdiff]
          · have hsdiff : U' \ B₀ = A₀ := by
              change (U.erase u) \ B₀ = A₀
              rw [← hU'_eq, Finset.union_sdiff_cancel_right hanti₀.1]
            rw [hsdiff]
            exact ⟨hanti₀.1.symm, fun b hb a ha hadj => hanti₀.2 a ha b hb hadj.symm⟩
      have hex_k : ∃ k : ℕ, ∃ C ∈ ℱ, C.card = k :=
        let ⟨C₀, hC₀⟩ := hℱ_ne; ⟨C₀.card, C₀, hC₀, rfl⟩
      let k₀ : ℕ := Nat.find hex_k
      obtain ⟨C, hCℱ, hC_card⟩ := Nat.find_spec hex_k
      obtain ⟨hCU'_pow, hC_ne, hU'C_ne, hantiC, ⟨x₁, hx₁C, hnot_ux₁⟩⟩ :=
        Finset.mem_filter.mp hCℱ
      have hCU' : C ⊆ U' := Finset.mem_powerset.mp hCU'_pow
      have hu_not_C : u ∉ C := fun h => hu_not_U' (hCU' h)
      -- `u` must have at least one neighbor in `C`
      have hex_C_adj : ∃ y ∈ C, G.Adj u y := by
        by_contra hnone
        push Not at hnone
        refine hno_pure C (insert u (U' \ C)) hC_ne (Finset.insert_nonempty u _) ?_
          (Or.inr ⟨?_, ?_⟩)
        · rw [Finset.union_insert, Finset.union_sdiff_of_subset hCU', hins_U']
        · exact Finset.disjoint_insert_right.mpr ⟨hu_not_C, hantiC.1⟩
        · intro c hc w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact fun hadj => hnone c hc hadj.symm
          · exact hantiC.2 c hc w hw'
      -- `u` must also have at least one neighbor in `U' \ C`
      have hex_out_adj : ∃ w ∈ U' \ C, G.Adj u w := by
        by_contra hnone
        push Not at hnone
        refine hno_pure (U' \ C) (insert u C) hU'C_ne (Finset.insert_nonempty u _) ?_
          (Or.inr ⟨?_, ?_⟩)
        · rw [Finset.union_insert, Finset.sdiff_union_of_subset hCU', hins_U']
        · refine Finset.disjoint_insert_right.mpr ⟨?_, hantiC.1.symm⟩
          exact fun h => hu_not_U' (Finset.sdiff_subset h)
        · intro w hw c hc
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact fun hadj => hnone w hw hadj.symm
          · exact fun hadj => hantiC.2 c hc' w hw hadj.symm
      obtain ⟨y₁, hy₁C, huy₁⟩ := hex_C_adj
      obtain ⟨w, hw_out, huw⟩ := hex_out_adj
      let C_pos : Finset V := C.filter (fun z => G.Adj u z)
      let C_neg : Finset V := C.filter (fun z => ¬ G.Adj u z)
      have hC_pos_ne : C_pos.Nonempty := ⟨y₁, Finset.mem_filter.mpr ⟨hy₁C, huy₁⟩⟩
      have hC_neg_ne : C_neg.Nonempty := ⟨x₁, Finset.mem_filter.mpr ⟨hx₁C, hnot_ux₁⟩⟩
      have hC_neg_lt : C_neg.card < k₀ := by
        dsimp only [k₀]
        rw [← hC_card]
        refine Finset.card_lt_card ⟨Finset.filter_subset _ C, ?_⟩
        intro hsub
        have hy₁_neg := hsub hy₁C
        exact (Finset.mem_filter.mp hy₁_neg).2 huy₁
      -- By minimality of `C.card = k₀`, `C_neg` and `C_pos` cannot be anticomplete
      have hex_edge_in_C : ∃ x' ∈ C_neg, ∃ y' ∈ C_pos, G.Adj y' x' := by
        by_contra hno_edge
        push Not at hno_edge
        have hC_neg_in_ℱ : C_neg ∈ ℱ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            ((Finset.filter_subset _ C).trans hCU'), hC_neg_ne, ?_, ?_,
            ⟨x₁, Finset.mem_filter.mpr ⟨hx₁C, hnot_ux₁⟩, hnot_ux₁⟩⟩
          · refine hU'C_ne.mono ?_
            exact Finset.sdiff_subset_sdiff (Finset.Subset.refl U') (Finset.filter_subset _ C)
          · refine ⟨Finset.disjoint_sdiff, ?_⟩
            intro a ha b hb hadj
            have haC : a ∈ C := (Finset.mem_filter.mp ha).1
            obtain ⟨hbU', hb_not_neg⟩ := Finset.mem_sdiff.mp hb
            by_cases hbC : b ∈ C
            · have hb_adj : G.Adj u b := by
                by_contra hnot_ub
                exact hb_not_neg (Finset.mem_filter.mpr ⟨hbC, hnot_ub⟩)
              exact hno_edge a ha b (Finset.mem_filter.mpr ⟨hbC, hb_adj⟩) hadj.symm
            · exact hantiC.2 a haC b (Finset.mem_sdiff.mpr ⟨hbU', hbC⟩) hadj
        exact Nat.find_min hex_k hC_neg_lt ⟨C_neg, hC_neg_in_ℱ, rfl⟩
      obtain ⟨x', hx'_neg, y', hy'_pos, hy'x'⟩ := hex_edge_in_C
      have hx'C : x' ∈ C := (Finset.mem_filter.mp hx'_neg).1
      have hnot_ux' : ¬ G.Adj u x' := (Finset.mem_filter.mp hx'_neg).2
      have hy'C : y' ∈ C := (Finset.mem_filter.mp hy'_pos).1
      have huy' : G.Adj u y' := (Finset.mem_filter.mp hy'_pos).2
      have hwU : w ∈ U := hU'_sub (Finset.sdiff_subset hw_out)
      have hy'U : y' ∈ U := hU'_sub (hCU' hy'C)
      have hx'U : x' ∈ U := hU'_sub (hCU' hx'C)
      -- `(w, u, y', x')` is an induced `P_4` in `U`!
      refine hno_p4 ⟨w, hwU, u, hu, y', hy'U, x', hx'U,
        huw.symm, huy', hy'x', ?_, ?_, hnot_ux'⟩
      · exact fun hwy' => hantiC.2 y' hy'C w hw_out hwy'.symm
      · exact fun hwx' => hantiC.2 x' hx'C w hw_out hwx'.symm

/-- **Seinsche's Cograph (`P_4`-Free) Complete Decomposition Theorem**
(Seinsche, *J. Combin. Theory Ser. B* **16**, 191–193, 1974):
Every finite vertex subset `U` of cardinality `2 ≤ U.card` either contains an induced `P_4`
(`HasInducedP4 G U`) or partitions into two nonempty pure parts (`U = A ∪ B` with `IsPurePair G A B`). -/
theorem exists_spanning_purePair_or_hasInducedP4
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ {U : Finset V}, 2 ≤ U.card →
      HasInducedP4 G U ∨
      ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = U ∧ IsPurePair G A B := by
  intro U
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | h k ih =>
    intro hk2
    rcases eq_or_lt_of_le hk2 with rfl | hk_gt2
    · -- Base `U.card = 2`
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hn
      right
      refine ⟨{x}, {y}, Finset.singleton_nonempty x, Finset.singleton_nonempty y, ?_, ?_⟩
      · simp
      · have hdisj : Disjoint ({x} : Finset V) {y} := Finset.disjoint_singleton.mpr hxy
        by_cases hadj : G.Adj x y
        · left
          refine ⟨hdisj, fun a ha b hb => ?_⟩
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
          exact hadj
        · right
          refine ⟨hdisj, fun a ha b hb => ?_⟩
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
          exact hadj
    · -- Inductive step `U.card = k ≥ 3`
      have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hU_ne
      let U' : Finset V := U.erase u
      have hU'_card : U'.card = k - 1 := by
        rw [Finset.card_erase_of_mem hu, hn]
      have hU'_lt : U'.card < k := by omega
      have hU'_ge2 : 2 ≤ U'.card := by omega
      rcases ih U'.card hU'_lt rfl hU'_ge2 with hp4' | ⟨A₀, B₀, hA₀, hB₀, hU'_eq, hpure₀⟩
      · left
        exact hp4'.mono (Finset.erase_subset u U)
      · rcases hpure₀ with hcomp₀ | hanti₀
        · -- Pass to `Gᶜ`, where `(A₀, B₀)` is anticomplete
          have hanti_c : IsAnticompletePair Gᶜ A₀ B₀ :=
            ⟨hcomp₀.1, fun a ha b hb hc => hc.2 (hcomp₀.2 a ha b hb)⟩
          rcases step_of_anticomplete_erase Gᶜ hu hA₀ hB₀ hU'_eq hanti_c with
            hp4_c | ⟨A, B, hA, hB, hAB, hpure_c⟩
          · left; exact (hasInducedP4_compl_iff G U).mp hp4_c
          · right; exact ⟨A, B, hA, hB, hAB, (isPurePair_compl_iff G A B).mp hpure_c⟩
        · exact step_of_anticomplete_erase G hu hA₀ hB₀ hU'_eq hanti₀

/-- **Cograph Perfect Multiplicative Bound**:
Every `P_4`-free vertex subset `U` satisfies `U.card ≤ subCliqueNum G U * subIndepNum G U`. -/
theorem card_le_subCliqueNum_mul_subIndepNum_of_not_hasInducedP4
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ {U : Finset V}, ¬ HasInducedP4 G U →
      U.card ≤ subCliqueNum G U * subIndepNum G U := by
  intro U
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | h k ih =>
    intro hfree
    rw [← hn]
    rcases k with _ | k₁
    · rw [Finset.card_eq_zero.mp hn]; simp
    · rcases k₁ with _ | k₂
      · have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
        have h1 := one_le_subCliqueNum (G := G) hU_ne
        have h2 := one_le_subIndepNum (G := G) hU_ne
        rw [hn]
        exact le_trans (by norm_num) (Nat.mul_le_mul h1 h2)
      · obtain ⟨A, B, hA_ne, hB_ne, hAB_eq, hpure⟩ :=
          (exists_spanning_purePair_or_hasInducedP4 G (U := U) (by omega)).resolve_left hfree
        have hAU : A ⊆ U := hAB_eq ▸ Finset.subset_union_left
        have hBU : B ⊆ U := hAB_eq ▸ Finset.subset_union_right
        have hdisj : Disjoint A B := by
          rcases hpure with hc | ha
          · exact hc.1
          · exact ha.1
        have hcard_sum : A.card + B.card = U.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hAB_eq]
        have hA_pos : 1 ≤ A.card := hA_ne.card_pos
        have hB_pos : 1 ≤ B.card := hB_ne.card_pos
        have hA_ih := ih A.card (by omega) rfl (fun h => hfree (h.mono hAU))
        have hB_ih := ih B.card (by omega) rfl (fun h => hfree (h.mono hBU))
        let blk : Fin 2 → Finset V := fun i => if i.1 = 0 then A else B
        have hblkU : ∀ i : Fin 2, blk i ⊆ U := by
          intro i; fin_cases i <;> simp [blk, hAU, hBU]
        rcases hpure with hcomp | hanti
        · have hB_comp : IsCompleteBlockade G blk := by
            intro i j hij
            fin_cases i <;> fin_cases j <;> try contradiction
            · simpa [blk] using hcomp
            · exact ⟨hcomp.1.symm, fun b hb a ha => (hcomp.2 a ha b hb).symm⟩
          have hsum_cl := sum_subCliqueNum_le_of_isCompleteBlockade hblkU hB_comp
          simp only [Fin.sum_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero,
            blk] at hsum_cl
          have hA_ind := subIndepNum_mono (G := G) hAU
          have hB_ind := subIndepNum_mono (G := G) hBU
          calc
            U.card = A.card + B.card := hcard_sum.symm
            _ ≤ subCliqueNum G A * subIndepNum G A + subCliqueNum G B * subIndepNum G B :=
                Nat.add_le_add hA_ih hB_ih
            _ ≤ subCliqueNum G A * subIndepNum G U + subCliqueNum G B * subIndepNum G U :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hA_ind) (Nat.mul_le_mul_left _ hB_ind)
            _ = (subCliqueNum G A + subCliqueNum G B) * subIndepNum G U := by ring
            _ ≤ subCliqueNum G U * subIndepNum G U := Nat.mul_le_mul_right _ hsum_cl
        · have hB_anti : IsAnticompleteBlockade G blk := by
            intro i j hij
            fin_cases i <;> fin_cases j <;> try contradiction
            · simpa [blk] using hanti
            · exact ⟨hanti.1.symm, fun b hb a ha hadj => hanti.2 a ha b hb hadj.symm⟩
          have hsum_ind := sum_subIndepNum_le_of_isAnticompleteBlockade hblkU hB_anti
          simp only [Fin.sum_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero,
            blk] at hsum_ind
          have hA_cl := subCliqueNum_mono (G := G) hAU
          have hB_cl := subCliqueNum_mono (G := G) hBU
          calc
            U.card = A.card + B.card := hcard_sum.symm
            _ ≤ subCliqueNum G A * subIndepNum G A + subCliqueNum G B * subIndepNum G B :=
                Nat.add_le_add hA_ih hB_ih
            _ ≤ subCliqueNum G U * subIndepNum G A + subCliqueNum G U * subIndepNum G B :=
                Nat.add_le_add (Nat.mul_le_mul_right _ hA_cl) (Nat.mul_le_mul_right _ hB_cl)
            _ = subCliqueNum G U * (subIndepNum G A + subIndepNum G B) := by ring
            _ ≤ subCliqueNum G U * subIndepNum G U := Nat.mul_le_mul_left _ hsum_ind

/-- Sharp Erdős–Hajnal exponent `1 / 2` for `P_4 = pathGraph 4`: every `n`-vertex `P_4`-free graph
`G` satisfies `(n : ℝ) ^ (1 / 2 : ℝ) ≤ (homogNum G : ℝ)`. -/
theorem sqrt_card_le_homogNum_of_inducedFree_pathGraph_four
    (n : ℕ) (G : SimpleGraph (Fin n)) (hfree : InducedFree (pathGraph 4) G) :
    (n : ℝ) ^ (1 / 2 : ℝ) ≤ (homogNum G : ℝ) := by
  classical
  have hno_p4 : ¬ HasInducedP4 G (Finset.univ : Finset (Fin n)) := by
    rw [hasInducedP4_iff_not_inducedFree_pathGraph_four, not_not]
    exact inducedFree_induceFinGraph hfree Finset.univ
  have hmul : n ≤ G.cliqueNum * G.indepNum := by
    have h1 := card_le_subCliqueNum_mul_subIndepNum_of_not_hasInducedP4 G hno_p4
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans (Nat.mul_le_mul (subCliqueNum_le_cliqueNum G Finset.univ)
      (subIndepNum_le_indepNum G Finset.univ))
  have hsq : (n : ℝ) ≤ (homogNum G : ℝ) ^ (2 : ℝ) := by
    have hcl : G.cliqueNum ≤ homogNum G := le_max_left _ _
    have hind : G.indepNum ≤ homogNum G := le_max_right _ _
    have hnat : n ≤ homogNum G * homogNum G := hmul.trans (Nat.mul_le_mul hcl hind)
    have hr : (n : ℝ) ≤ (homogNum G : ℝ) * (homogNum G : ℝ) := by exact_mod_cast hnat
    simpa [Real.rpow_two, sq] using hr
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul (Nat.cast_nonneg (homogNum G))] at hrpow
  norm_num at hrpow
  exact hrpow

/-- `P_4 = pathGraph 4` has the Erdős–Hajnal property (witnessed with sharp exponent `c = 1 / 2`). -/
theorem hasErdosHajnalProperty_pathGraph_four : HasErdosHajnalProperty (pathGraph 4) :=
  ⟨1 / 2, by norm_num, sqrt_card_le_homogNum_of_inducedFree_pathGraph_four⟩

/-- Cotree spine-peeling recursion: maintaining a disjoint partition `U = W ⊔ P_comp ⊔ P_anti` with
`P_comp` complete to `W`, `P_anti` anticomplete to `W`, and `|U| < 4 * |W|`, peeling the smaller
side of each pure split of `W` until `2 * |W| ≤ |U|` produces a pure pair `(A, B)` of sizes
`|U| ≤ 4 * |A|` and `|U| ≤ 4 * |B|`. -/
private theorem cograph_spine_peel
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hfree : ¬ HasInducedP4 G U) (hU2 : 2 ≤ U.card) :
    ∀ (W P_comp P_anti : Finset V),
      W ⊆ U → P_comp ⊆ U → P_anti ⊆ U →
      W.card + P_comp.card + P_anti.card = U.card →
      U.card < 4 * W.card →
      IsCompletePair G P_comp W →
      IsAnticompletePair G P_anti W →
      ∃ A ⊆ U, ∃ B ⊆ U,
        U.card ≤ 4 * A.card ∧ U.card ≤ 4 * B.card ∧ IsPurePair G A B := by
  intro W
  induction hw : W.card using Nat.strong_induction_on generalizing W with
  | h k ih =>
    intro P_comp P_anti hWU hPcU hPaU hsum h4W hcomp hanti
    rw [← hw] at hsum h4W
    by_cases hstop : 2 * W.card ≤ U.card
    · by_cases hPc_big : U.card ≤ 4 * P_comp.card
      · exact ⟨P_comp, hPcU, W, hWU, hPc_big, h4W.le, Or.inl hcomp⟩
      · have hPa_big : U.card ≤ 4 * P_anti.card := by omega
        exact ⟨P_anti, hPaU, W, hWU, hPa_big, h4W.le, Or.inr hanti⟩
    · have hW_ge2 : 2 ≤ W.card := by omega
      have hW_free : ¬ HasInducedP4 G W := fun h => hfree (h.mono hWU)
      obtain ⟨A₀, B₀, hA₀_ne, hB₀_ne, hAB_eq, hpure₀⟩ :=
        (exists_spanning_purePair_or_hasInducedP4 G hW_ge2).resolve_left hW_free
      -- Choose `(W₁, W₂)` as the pure split of `W` with `W₂.card ≤ W₁.card`
      have hex_ord : ∃ W₁ W₂ : Finset V,
          W₁.Nonempty ∧ W₂.Nonempty ∧ W₁ ∪ W₂ = W ∧ W₂.card ≤ W₁.card ∧
          IsPurePair G W₁ W₂ := by
        by_cases hle : B₀.card ≤ A₀.card
        · exact ⟨A₀, B₀, hA₀_ne, hB₀_ne, hAB_eq, hle, hpure₀⟩
        · refine ⟨B₀, A₀, hB₀_ne, hA₀_ne, Finset.union_comm B₀ A₀ ▸ hAB_eq, by omega, ?_⟩
          rcases hpure₀ with hc | ha_pair
          · exact Or.inl ⟨hc.1.symm, fun b hb a ha => (hc.2 a ha b hb).symm⟩
          · exact Or.inr ⟨ha_pair.1.symm, fun b hb a ha hadj => ha_pair.2 a ha b hb hadj.symm⟩
      obtain ⟨W₁, W₂, _, hW₂_ne, hW12_eq, hW2_le_W1, hpure12⟩ := hex_ord
      have hW₁_sub : W₁ ⊆ W := hW12_eq ▸ Finset.subset_union_left
      have hW₂_sub : W₂ ⊆ W := hW12_eq ▸ Finset.subset_union_right
      have hdisj12 : Disjoint W₁ W₂ := by
        rcases hpure12 with hc | ha
        · exact hc.1
        · exact ha.1
      have hcard12 : W₁.card + W₂.card = W.card := by
        rw [← Finset.card_union_of_disjoint hdisj12, hW12_eq]
      have hW₂_pos : 1 ≤ W₂.card := hW₂_ne.card_pos
      have hW₁_lt : W₁.card < k := by omega
      have h4W₁ : U.card < 4 * W₁.card := by omega
      rcases hpure12 with hcomp12 | hanti12
      · -- Append `W₂` to `P_comp`
        have hdisj_PcW₂ : Disjoint P_comp W₂ := hcomp.1.mono_right hW₂_sub
        have hcard_Pc' : (P_comp ∪ W₂).card = P_comp.card + W₂.card :=
          Finset.card_union_of_disjoint hdisj_PcW₂
        have hcomp' : IsCompletePair G (P_comp ∪ W₂) W₁ := by
          refine ⟨Finset.disjoint_union_left.mpr ⟨hcomp.1.mono_right hW₁_sub, hcomp12.1.symm⟩, ?_⟩
          intro x hx y hy
          rcases Finset.mem_union.mp hx with hxP | hxW₂
          · exact hcomp.2 x hxP y (hW₁_sub hy)
          · exact (hcomp12.2 y hy x hxW₂).symm
        have hanti' : IsAnticompletePair G P_anti W₁ :=
          ⟨hanti.1.mono_right hW₁_sub, fun x hx y hy => hanti.2 x hx y (hW₁_sub hy)⟩
        exact ih W₁.card hW₁_lt W₁ rfl (P_comp ∪ W₂) P_anti
          (hW₁_sub.trans hWU) (Finset.union_subset hPcU (hW₂_sub.trans hWU)) hPaU
          (by omega) h4W₁ hcomp' hanti'
      · -- Append `W₂` to `P_anti`
        have hdisj_PaW₂ : Disjoint P_anti W₂ := hanti.1.mono_right hW₂_sub
        have hcard_Pa' : (P_anti ∪ W₂).card = P_anti.card + W₂.card :=
          Finset.card_union_of_disjoint hdisj_PaW₂
        have hcomp' : IsCompletePair G P_comp W₁ :=
          ⟨hcomp.1.mono_right hW₁_sub, fun x hx y hy => hcomp.2 x hx y (hW₁_sub hy)⟩
        have hanti' : IsAnticompletePair G (P_anti ∪ W₂) W₁ := by
          refine ⟨Finset.disjoint_union_left.mpr ⟨hanti.1.mono_right hW₁_sub, hanti12.1.symm⟩, ?_⟩
          intro x hx y hy
          rcases Finset.mem_union.mp hx with hxP | hxW₂
          · exact hanti.2 x hxP y (hW₁_sub hy)
          · exact fun hadj => hanti12.2 y hy x hxW₂ hadj.symm
        exact ih W₁.card hW₁_lt W₁ rfl P_comp (P_anti ∪ W₂)
          (hW₁_sub.trans hWU) hPcU (Finset.union_subset hPaU (hW₂_sub.trans hWU))
          (by omega) h4W₁ hcomp' hanti'

/-- **Sharp `1/4`-Linear Pure-Pair Theorem for Cographs (`P_4`-Free Induced Subgraphs)**:
Every finite `P_4`-free vertex subset `U` (`¬ HasInducedP4 G U`) with `2 ≤ U.card` contains a pure
pair `A ⊆ U`, `B ⊆ U` (`IsPurePair G A B`) of sizes `U.card ≤ 4 * A.card` and
`U.card ≤ 4 * B.card`. -/
theorem exists_quarter_purePair_of_not_hasInducedP4
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hU2 : 2 ≤ U.card) (hfree : ¬ HasInducedP4 G U) :
    ∃ A ⊆ U, ∃ B ⊆ U,
      U.card ≤ 4 * A.card ∧ U.card ≤ 4 * B.card ∧ IsPurePair G A B :=
  cograph_spine_peel G hfree hU2 U ∅ ∅ (Finset.Subset.refl U) (Finset.empty_subset U)
    (Finset.empty_subset U) (by simp) (by omega)
    ⟨Finset.disjoint_empty_left U, fun _ hx => (Finset.notMem_empty _ hx).elim⟩
    ⟨Finset.disjoint_empty_left U, fun _ hx => (Finset.notMem_empty _ hx).elim⟩

/-- The 4-vertex **paw graph** on `Fin 4`: vertex `0` is universal (`0 ~ 1, 2, 3`), `{0, 1, 2}` is
a triangle (`1 ~ 2`), and vertex `3` is adjacent only to `0`. -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with h0 | h0 | ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inr (Or.inl h0)
    · exact Or.inl h0
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj :=
  fun i j => inferInstanceAs
    (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))))

/-- `pawGraph` is a cograph (`P_4`-free on `Fin 4`). -/
theorem not_hasInducedP4_pawGraph :
    ¬ HasInducedP4 pawGraph (Finset.univ : Finset (Fin 4)) := by
  rintro ⟨v₁, _, v₂, _, v₃, _, v₄, _, h12, h23, h34, h13, h14, h24⟩
  revert h12 h23 h34 h13 h14 h24
  fin_cases v₁ <;> fin_cases v₂ <;> fin_cases v₃ <;> fin_cases v₄ <;> decide

/-- **Tightness of the `1/4` Constant in `exists_quarter_purePair_of_not_hasInducedP4`**:
Although `pawGraph` is `P_4`-free on `4` vertices, it admits **no** `2 × 2` pure pair (`2 ≤ A.card`
and `2 ≤ B.card` with `IsPurePair pawGraph A B`), proving that the fraction `1 / 4` cannot be
improved above `1 / 4`. -/
theorem not_exists_two_by_two_purePair_pawGraph :
    ¬ ∃ A B : Finset (Fin 4), 2 ≤ A.card ∧ 2 ≤ B.card ∧ IsPurePair pawGraph A B := by
  have hcheck : ∀ A ∈ (Finset.univ : Finset (Finset (Fin 4))),
      ∀ B ∈ (Finset.univ : Finset (Finset (Fin 4))),
        ¬ (2 ≤ A.card ∧ 2 ≤ B.card ∧
          ((Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, pawGraph.Adj a b) ∨
           (Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ pawGraph.Adj a b))) := by
    decide
  rintro ⟨A, B, hA, hB, hpure⟩
  exact hcheck A (Finset.mem_univ A) B (Finset.mem_univ B) ⟨hA, hB, hpure⟩

/-! ## Part 2: Induced-`2K_2` Complete Pairs and Induced-`P_4` Multi-Zone Decomposition in `C_6`-Free Graphs -/

/-- **Induced-`2K_2` Cross-Bridge Complete-Pair Theorem for Single-Forbidden `C_6`**:
In any graph `G` forbidding **only** `C_6` (`InducedFree (cycleGraph 6) G`), let `{a₁, b₁}` and
`{a₂, b₂}` be two anticomplete edges (`G.Adj a₁ b₁`, `G.Adj a₂ b₂`, and no edges between
`{a₁, b₁}` and `{a₂, b₂}`). Then inside any vertex set `U`, the opposite cross-bridge fibers
`F₁ = {x ∈ U | x ~ b₁, b₂ ∧ x ≁ a₁, a₂}` and `F₂ = {y ∈ U | y ~ a₁, a₂ ∧ y ≁ b₁, b₂}` form an
**exact complete pair** (`IsCompletePair G F₁ F₂`), because any missing edge `x ≁ y` closes
`(a₁, b₁, x, b₂, a₂, y)` into an induced `cycleGraph 6`. -/
theorem isCompletePair_crossBridges_of_induced_twoK2_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {a₁ b₁ a₂ b₂ : V}
    (hab₁ : G.Adj a₁ b₁) (hab₂ : G.Adj a₂ b₂)
    (ha₁a₂ : ¬ G.Adj a₁ a₂) (ha₁b₂ : ¬ G.Adj a₁ b₂)
    (hb₁a₂ : ¬ G.Adj b₁ a₂) (hb₁b₂ : ¬ G.Adj b₁ b₂)
    (U : Finset V) :
    let Q : Finset V := {a₁, b₁, a₂, b₂}
    let F₁ := U.filter (fun x =>
      x ∉ Q ∧ G.Adj x b₁ ∧ G.Adj x b₂ ∧ ¬ G.Adj x a₁ ∧ ¬ G.Adj x a₂)
    let F₂ := U.filter (fun y =>
      y ∉ Q ∧ G.Adj y a₁ ∧ G.Adj y a₂ ∧ ¬ G.Adj y b₁ ∧ ¬ G.Adj y b₂)
    IsCompletePair G F₁ F₂ := by
  intro Q F₁ F₂
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    exact (Finset.mem_filter.mp hz₂).2.2.2.2.1 (Finset.mem_filter.mp hz₁).2.2.1
  · intro x hx₁ y hy₂
    by_contra hnot_xy
    obtain ⟨_, _, hxb₁, hxb₂, hxa₁, hxa₂⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨_, _, hya₁, hya₂, hyb₁, hyb₂⟩ := Finset.mem_filter.mp hy₂
    let w : Fin 6 → V
      | ⟨0, _⟩ => a₁
      | ⟨1, _⟩ => b₁
      | ⟨2, _⟩ => x
      | ⟨3, _⟩ => b₂
      | ⟨4, _⟩ => a₂
      | ⟨5, _⟩ => y
    have emb : cycleGraph 6 ↪g G := embedding_cycleGraph_six_of_spec w (by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals
        try (exfalso; revert hij; decide)
      · -- (0, 1): a₁, b₁ -> True
        simpa [w] using hab₁
      · -- (0, 2): a₁, x -> False
        simpa [w, adj_comm G] using hxa₁
      · -- (0, 3): a₁, b₂ -> False
        simpa [w] using ha₁b₂
      · -- (0, 4): a₁, a₂ -> False
        simpa [w] using ha₁a₂
      · -- (0, 5): a₁, y -> True
        simpa [w, adj_comm G] using hya₁
      · -- (1, 2): b₁, x -> True
        simpa [w, adj_comm G] using hxb₁
      · -- (1, 3): b₁, b₂ -> False
        simpa [w] using hb₁b₂
      · -- (1, 4): b₁, a₂ -> False
        simpa [w] using hb₁a₂
      · -- (1, 5): b₁, y -> False
        simpa [w, adj_comm G] using hyb₁
      · -- (2, 3): x, b₂ -> True
        simpa [w] using hxb₂
      · -- (2, 4): x, a₂ -> False
        simpa [w] using hxa₂
      · -- (2, 5): x, y -> False
        simpa [w] using hnot_xy
      · -- (3, 4): b₂, a₂ -> True
        simpa [w, adj_comm G] using hab₂
      · -- (3, 5): b₂, y -> False
        simpa [w, adj_comm G] using hyb₂
      · -- (4, 5): a₂, y -> True
        simpa [w, adj_comm G] using hya₂)
    exact hfree.false emb

/-- Every vertex subset containing an induced `P_4` has both `2 ≤ subCliqueNum G U` and
`2 ≤ subIndepNum G U`. -/
theorem two_le_subCliqueNum_and_subIndepNum_of_hasInducedP4
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    (hp4 : HasInducedP4 G U) :
    2 ≤ subCliqueNum G U ∧ 2 ≤ subIndepNum G U := by
  obtain ⟨v₁, hv₁, v₂, hv₂, v₃, _, v₄, hv₄, h12, _, h34, h13, h14, _⟩ := hp4
  have hne12 : v₁ ≠ v₂ := G.ne_of_adj h12
  have hne14 : v₁ ≠ v₄ := fun heq => h13 (heq ▸ h34.symm)
  constructor
  · let C : Finset V := {v₁, v₂}
    have hCU : C ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv₁
      · rw [Finset.mem_singleton.mp hx']; exact hv₂
    have hC_card : C.card = 2 := Finset.card_pair hne12
    have hC_cl : G.IsClique (C : Set V) := by
      intro a ha b hb hab
      simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact h12
      · exact h12.symm
      · exact (hab rfl).elim
    rw [← hC_card]
    exact card_le_subCliqueNum_of_subset hCU hC_cl
  · let I : Finset V := {v₁, v₄}
    have hIU : I ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv₁
      · rw [Finset.mem_singleton.mp hx']; exact hv₄
    have hI_card : I.card = 2 := Finset.card_pair hne14
    have hI_ind : G.IsIndepSet (I : Set V) := by
      intro a ha b hb hab
      simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact h14
      · exact fun h => h14 h.symm
      · exact (hab rfl).elim
    rw [← hI_card]
    exact card_le_subIndepNum_of_subset hIU hI_ind

/-- For any pivot vertex `v ∈ U`, the neighborhood `U.filter (G.Adj v)` has strictly smaller
sub-clique number: `subCliqueNum G (U.filter (G.Adj v)) + 1 ≤ subCliqueNum G U`. -/
theorem subCliqueNum_neighbors_add_one_le
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {v : V} (hv : v ∈ U) :
    subCliqueNum G (U.filter (fun z => G.Adj v z)) + 1 ≤ subCliqueNum G U := by
  let N : Finset V := U.filter (fun z => G.Adj v z)
  obtain ⟨C, hCN, hC_cl, hC_eq⟩ := exists_isClique_card_eq_subCliqueNum G N
  have hv_not_C : v ∉ C := fun h => G.loopless.irrefl v (Finset.mem_filter.mp (hCN h)).2
  have hins_U : insert v C ⊆ U :=
    Finset.insert_subset_iff.mpr ⟨hv, hCN.trans (Finset.filter_subset _ U)⟩
  have hins_cl : G.IsClique ((insert v C : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact (hab rfl).elim
    · exact (Finset.mem_filter.mp (hCN hb')).2
    · exact ((Finset.mem_filter.mp (hCN ha')).2).symm
    · exact hC_cl ha' hb' hab
  have hle := card_le_subCliqueNum_of_subset hins_U hins_cl
  rw [Finset.card_insert_of_notMem hv_not_C, hC_eq] at hle
  exact hle

/-- Around any induced `P_4` `(v₁, v₂, v₃, v₄)` in `U`, the 2-element independent set `{v₁, v₃}` is
anticomplete to `{z ∈ U \ {v₁, v₃} | ¬ G.Adj z v₁ ∧ ¬ G.Adj z v₃}`, forcing `subIndepNum` to drop
by at least `2` on every subset `Z ⊆ U` disjoint from and non-adjacent to `{v₁, v₃}`. -/
theorem subIndepNum_add_two_le_of_anticomplete_indep_pair
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {U Z : Finset V} (hZU : Z ⊆ U)
    {a b : V} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) (hnot_ab : ¬ G.Adj a b)
    (hanti : IsAnticompletePair G ({a, b} : Finset V) Z) :
    subIndepNum G Z + 2 ≤ subIndepNum G U := by
  obtain ⟨I, hIZ, hI_ind, hI_eq⟩ := exists_isIndepSet_card_eq_subIndepNum G Z
  have hdisj : Disjoint ({a, b} : Finset V) I := hanti.1.mono_right hIZ
  have hunion_U : ({a, b} : Finset V) ∪ I ⊆ U :=
    Finset.union_subset (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha
      · rw [Finset.mem_singleton.mp hx']; exact hb) (hIZ.trans hZU)
  have hunion_ind : G.IsIndepSet ((({a, b} : Finset V) ∪ I : Finset V) : Set V) := by
    refine (isIndepSet_union_of_isAnticompletePair ?_ hI_ind
      ⟨hdisj, fun x hx y hy => hanti.2 x hx y (hIZ hy)⟩).1
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hnot_ab
    · exact fun h => hnot_ab h.symm
    · exact (hxy rfl).elim
  have hle := card_le_subIndepNum_of_subset hunion_U hunion_ind
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab, hI_eq, add_comm] at hle
  exact hle

/-- Every vertex in the endpoint-bridge fiber `C₅ = {z ∈ U \ P | z ~ v₁ ∧ z ~ v₄ ∧ z ≁ v₂ ∧ z ≁ v₃}`
around an induced `P_4` `(v₁, v₂, v₃, v₄)` in `U` closes `(v₁, v₂, v₃, v₄, z)` into an induced
`cycleGraph 5` (`5`-hole) inside `induceFinGraph G U`. -/
theorem not_inducedFree_cycleGraph_five_of_endpointBridge
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {v₁ v₂ v₃ v₄ z : V}
    (hv₁ : v₁ ∈ U) (hv₂ : v₂ ∈ U) (hv₃ : v₃ ∈ U) (hv₄ : v₄ ∈ U) (hz : z ∈ U)
    (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (h13 : ¬ G.Adj v₁ v₃) (h14 : ¬ G.Adj v₁ v₄) (h24 : ¬ G.Adj v₂ v₄)
    (hz1 : G.Adj z v₁) (hz4 : G.Adj z v₄) (hz2 : ¬ G.Adj z v₂) (hz3 : ¬ G.Adj z v₃) :
    ¬ InducedFree (cycleGraph 5) (induceFinGraph G U) := by
  intro hfree5
  have hne12 : v₁ ≠ v₂ := G.ne_of_adj h12
  have hne23 : v₂ ≠ v₃ := G.ne_of_adj h23
  have hne34 : v₃ ≠ v₄ := G.ne_of_adj h34
  have hne13 : v₁ ≠ v₃ := fun heq => h14 (heq ▸ h34)
  have hne14 : v₁ ≠ v₄ := fun heq => h13 (heq ▸ h34.symm)
  have hne24 : v₂ ≠ v₄ := fun heq => h14 (heq ▸ h12)
  have hnez1 : z ≠ v₁ := G.ne_of_adj hz1
  have hnez4 : z ≠ v₄ := G.ne_of_adj hz4
  have hnez2 : z ≠ v₂ := fun heq => h24 (heq ▸ hz4)
  have hnez3 : z ≠ v₃ := fun heq => h13 (heq ▸ hz1).symm
  let w : Fin 5 → ↥U
    | ⟨0, _⟩ => ⟨v₁, hv₁⟩
    | ⟨1, _⟩ => ⟨v₂, hv₂⟩
    | ⟨2, _⟩ => ⟨v₃, hv₃⟩
    | ⟨3, _⟩ => ⟨v₄, hv₄⟩
    | ⟨4, _⟩ => ⟨z, hz⟩
  let f : Fin 5 → Fin U.card := fun i => (induceFinEquiv U).symm (w i)
  have hfw : ∀ i : Fin 5, (induceFinEquiv U (f i)).1 = (w i).1 := by
    intro i; simp [f]
  have emb : cycleGraph 5 ↪g induceFinGraph G U :=
    { toFun := f
      inj' := by
        intro i j hij
        have hv : (w i).1 = (w j).1 := by
          rw [← hfw i, ← hfw j, hij]
        fin_cases i <;> fin_cases j <;> dsimp only [w] at hv
        all_goals first | rfl |
          exact (hne12 hv).elim | exact (hne12 hv.symm).elim |
          exact (hne13 hv).elim | exact (hne13 hv.symm).elim |
          exact (hne14 hv).elim | exact (hne14 hv.symm).elim |
          exact (hne23 hv).elim | exact (hne23 hv.symm).elim |
          exact (hne24 hv).elim | exact (hne24 hv.symm).elim |
          exact (hne34 hv).elim | exact (hne34 hv.symm).elim |
          exact (hnez1 hv).elim | exact (hnez1 hv.symm).elim |
          exact (hnez2 hv).elim | exact (hnez2 hv.symm).elim |
          exact (hnez3 hv).elim | exact (hnez3 hv.symm).elim |
          exact (hnez4 hv).elim | exact (hnez4 hv.symm).elim
      map_rel_iff' := by
        intro i j
        change G.Adj (induceFinEquiv U (f i)).1 (induceFinEquiv U (f j)).1 ↔
          (cycleGraph 5).Adj i j
        rw [hfw i, hfw j]
        fin_cases i <;> fin_cases j <;> dsimp only [w]
        · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 0 0) h).elim⟩
        · exact ⟨fun _ => by decide, fun _ => h12⟩
        · exact ⟨fun h => (h13 h).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 0 2) h).elim⟩
        · exact ⟨fun h => (h14 h).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 0 3) h).elim⟩
        · exact ⟨fun _ => by decide, fun _ => hz1.symm⟩
        · exact ⟨fun _ => by decide, fun _ => h12.symm⟩
        · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 1 1) h).elim⟩
        · exact ⟨fun _ => by decide, fun _ => h23⟩
        · exact ⟨fun h => (h24 h).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 1 3) h).elim⟩
        · exact ⟨fun h => (hz2 h.symm).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 1 4) h).elim⟩
        · exact ⟨fun h => (h13 h.symm).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 2 0) h).elim⟩
        · exact ⟨fun _ => by decide, fun _ => h23.symm⟩
        · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 2 2) h).elim⟩
        · exact ⟨fun _ => by decide, fun _ => h34⟩
        · exact ⟨fun h => (hz3 h.symm).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 2 4) h).elim⟩
        · exact ⟨fun h => (h14 h.symm).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 3 0) h).elim⟩
        · exact ⟨fun h => (h24 h.symm).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 3 1) h).elim⟩
        · exact ⟨fun _ => by decide, fun _ => h34.symm⟩
        · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 3 3) h).elim⟩
        · exact ⟨fun _ => by decide, fun _ => hz4.symm⟩
        · exact ⟨fun _ => by decide, fun _ => hz1⟩
        · exact ⟨fun h => (hz2 h).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 4 1) h).elim⟩
        · exact ⟨fun h => (hz3 h).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 4 2) h).elim⟩
        · exact ⟨fun _ => by decide, fun _ => hz4⟩
        · exact ⟨fun h => (G.loopless.irrefl _ h).elim,
            fun h => ((by decide : ¬ (cycleGraph 5).Adj 4 4) h).elim⟩ }
  exact hfree5.false emb

/-- **Unified Cograph-or-`P_4` Linear Pure-Pair / Invariant-Drop Decomposition for Single-Forbidden
`C_6`-Free Graphs**:
In any single-forbidden induced-`C_6`-free graph `G` (`InducedFree (cycleGraph 6) G`), every finite
vertex subset `U` with `32 ≤ U.card` satisfies **at least one** of the following four linear-scale
structural alternatives:
1. **`(1 / 8)`-Linear Pure Pair**: `U` contains `A ⊆ U` and `B ⊆ U` with `U.card ≤ 8 * A.card`,
   `U.card ≤ 8 * B.card`, and `IsPurePair G A B` (covering both Seinsche's `1/4`-linear cograph
   pure pair when `U` is `P_4`-free and the balanced private-neighborhood anticomplete pair
   `(X₁, X₄)` around an induced `P_4`).
2. **`(3 / 16)`-Linear Double-Independence-Drop Wing**: `U` contains `Z ⊆ U` with
   `3 * U.card ≤ 16 * Z.card` and `subIndepNum G Z + 2 ≤ subIndepNum G U` (anticomplete to a
   2-element independent subset of `P_4`).
3. **`(3 / 16)`-Linear Interior-Pivot Clique-Drop**: `U` contains an interior `P_4` vertex `v ∈ U`
   whose neighborhood `N = U.filter (G.Adj v) ⊆ U` satisfies `3 * U.card ≤ 16 * N.card` and
   `subCliqueNum G N + 1 ≤ subCliqueNum G U`.
4. **`(3 / 16)`-Linear `5`-Hole Bridge Zone**: `U` is **not** `cycleGraph 5`-free and contains a
   `5`-hole-closing subset `C₅ ⊆ U` (`3 * U.card ≤ 16 * C₅.card`, every vertex of `C₅` adjacent to
   both endpoints and non-adjacent to both interior vertices of an induced `P_4`), with
   `subCliqueNum G C₅ + 1 ≤ subCliqueNum G U`. -/
theorem cograph_or_p4_linear_decomposition_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} (hU32 : 32 ≤ U.card) :
    (∃ A ⊆ U, ∃ B ⊆ U,
      U.card ≤ 8 * A.card ∧ U.card ≤ 8 * B.card ∧ IsPurePair G A B) ∨
    (∃ Z ⊆ U, 3 * U.card ≤ 16 * Z.card ∧ subIndepNum G Z + 2 ≤ subIndepNum G U) ∨
    (∃ v ∈ U, 3 * U.card ≤ 16 * (U.filter (fun z => G.Adj v z)).card ∧
      subCliqueNum G (U.filter (fun z => G.Adj v z)) + 1 ≤ subCliqueNum G U) ∨
    (¬ InducedFree (cycleGraph 5) (induceFinGraph G U) ∧
      ∃ C₅ ⊆ U, 3 * U.card ≤ 16 * C₅.card ∧ subCliqueNum G C₅ + 1 ≤ subCliqueNum G U) := by
  by_cases hp4 : HasInducedP4 G U
  · obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, v₄, hv₄, h12, h23, h34, h13, h14, h24⟩ := hp4
    have hne13 : v₁ ≠ v₃ := fun heq => h14 (heq ▸ h34)
    have hne24 : v₂ ≠ v₄ := fun heq => h14 (heq ▸ h12)
    let P : Finset V := {v₁, v₂, v₃, v₄}
    have hP_card : P.card ≤ 4 := by
      dsimp only [P]
      have h1 := Finset.card_insert_le v₁ ({v₂, v₃, v₄} : Finset V)
      have h2 := Finset.card_insert_le v₂ ({v₃, v₄} : Finset V)
      have h3 := Finset.card_insert_le v₃ ({v₄} : Finset V)
      rw [Finset.card_singleton] at h3
      omega
    let X₁ : Finset V := U.filter (fun x =>
      x ∉ P ∧ G.Adj x v₁ ∧ ¬ G.Adj x v₂ ∧ ¬ G.Adj x v₃ ∧ ¬ G.Adj x v₄)
    let X₄ : Finset V := U.filter (fun y =>
      y ∉ P ∧ G.Adj y v₄ ∧ ¬ G.Adj y v₁ ∧ ¬ G.Adj y v₂ ∧ ¬ G.Adj y v₃)
    let M₄ : Finset V := U.filter (fun z =>
      z ∉ P ∧ ¬ G.Adj z v₁ ∧ ¬ G.Adj z v₂ ∧ ¬ G.Adj z v₃ ∧ ¬ G.Adj z v₄)
    let C₅ : Finset V := U.filter (fun z =>
      z ∉ P ∧ G.Adj z v₁ ∧ G.Adj z v₄ ∧ ¬ G.Adj z v₂ ∧ ¬ G.Adj z v₃)
    let N₂ : Finset V := U.filter (fun z => G.Adj v₂ z)
    let N₃ : Finset V := U.filter (fun z => G.Adj v₃ z)
    have hanti_X : IsAnticompletePair G X₁ X₄ :=
      isAnticompletePair_privateNeighbors_of_induced_P4_of_inducedFree_cycleGraph_six
        hfree h12 h23 h34 h13 h14 h24 U
    by_cases hX_bal : U.card ≤ 8 * X₁.card ∧ U.card ≤ 8 * X₄.card
    · left
      exact ⟨X₁, Finset.filter_subset _ U, X₄, Finset.filter_subset _ U,
        hX_bal.1, hX_bal.2, Or.inr hanti_X⟩
    · -- Either `8 * X₁.card < U.card` or `8 * X₄.card < U.card`
      have hX_unbal : 8 * X₁.card < U.card ∨ 8 * X₄.card < U.card := by omega
      -- Common helper for `C₅` and interior pivots `N₂`, `N₃`
      have hC₅_N₁ : C₅ ⊆ U.filter (fun z => G.Adj v₁ z) := by
        intro z hz
        obtain ⟨hzU, _, hz1, _, _, _⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzU, hz1.symm⟩
      have hC₅_cl : subCliqueNum G C₅ + 1 ≤ subCliqueNum G U :=
        (Nat.add_le_add_right (subCliqueNum_mono hC₅_N₁) 1).trans
          (subCliqueNum_neighbors_add_one_le G hv₁)
      have hN₂_cl : subCliqueNum G N₂ + 1 ≤ subCliqueNum G U :=
        subCliqueNum_neighbors_add_one_le G hv₂
      have hN₃_cl : subCliqueNum G N₃ + 1 ≤ subCliqueNum G U :=
        subCliqueNum_neighbors_add_one_le G hv₃
      rcases hX_unbal with hX₁_small | hX₄_small
      · -- `X₁` is small: cover `U` by `P ∪ X₁ ∪ (X₄ ∪ M₄) ∪ N₂ ∪ N₃ ∪ C₅`
        let Z₄ : Finset V := X₄ ∪ M₄
        have hZ₄_U : Z₄ ⊆ U :=
          Finset.union_subset (Finset.filter_subset _ U) (Finset.filter_subset _ U)
        have hcov : U ⊆ P ∪ (X₁ ∪ (Z₄ ∪ (N₂ ∪ (N₃ ∪ C₅)))) := by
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
                    (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzU, hzv₃.symm⟩)))))
              · by_cases hzv₁ : G.Adj z v₁
                · by_cases hzv₄ : G.Adj z v₄
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_right _ (Finset.mem_union_right _
                        (Finset.mem_union_right _
                          (Finset.mem_filter.mpr ⟨hzU, hzP, hzv₁, hzv₄, hzv₂, hzv₃⟩)))))
                  · exact Finset.mem_union_right _ (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨hzU, hzP, hzv₁, hzv₂, hzv₃, hzv₄⟩))
                · by_cases hzv₄ : G.Adj z v₄
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_filter.mpr ⟨hzU, hzP, hzv₄, hzv₁, hzv₂, hzv₃⟩))))
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_left _ (Finset.mem_union_right _
                        (Finset.mem_filter.mpr ⟨hzU, hzP, hzv₁, hzv₂, hzv₃, hzv₄⟩))))
        have hcard_cov : U.card ≤ P.card + X₁.card + Z₄.card + N₂.card + N₃.card + C₅.card := by
          have hc1 := (Finset.card_le_card hcov).trans (Finset.card_union_le P _)
          have hc2 := Finset.card_union_le X₁ (Z₄ ∪ (N₂ ∪ (N₃ ∪ C₅)))
          have hc3 := Finset.card_union_le Z₄ (N₂ ∪ (N₃ ∪ C₅))
          have hc4 := Finset.card_union_le N₂ (N₃ ∪ C₅)
          have hc5 := Finset.card_union_le N₃ C₅
          omega
        by_cases hZ₄_big : 3 * U.card ≤ 16 * Z₄.card
        · right; left
          refine ⟨Z₄, hZ₄_U, hZ₄_big,
            subIndepNum_add_two_le_of_anticomplete_indep_pair G hZ₄_U hv₁ hv₃ hne13 h13 ?_⟩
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
        · by_cases hN₂_big : 3 * U.card ≤ 16 * N₂.card
          · right; right; left
            exact ⟨v₂, hv₂, hN₂_big, hN₂_cl⟩
          · by_cases hN₃_big : 3 * U.card ≤ 16 * N₃.card
            · right; right; left
              exact ⟨v₃, hv₃, hN₃_big, hN₃_cl⟩
            · have hC₅_big : 3 * U.card ≤ 16 * C₅.card := by omega
              have hC₅_ne : C₅.Nonempty := Finset.card_pos.mp (by omega)
              obtain ⟨z₀, hz₀⟩ := hC₅_ne
              obtain ⟨hz₀U, _, hz₀1, hz₀4, hz₀2, hz₀3⟩ := Finset.mem_filter.mp hz₀
              right; right; right
              exact ⟨not_inducedFree_cycleGraph_five_of_endpointBridge hv₁ hv₂ hv₃ hv₄ hz₀U
                h12 h23 h34 h13 h14 h24 hz₀1 hz₀4 hz₀2 hz₀3,
                ⟨C₅, Finset.filter_subset _ U, hC₅_big, hC₅_cl⟩⟩
      · -- `X₄` is small: cover `U` by `P ∪ X₄ ∪ (X₁ ∪ M₄) ∪ N₂ ∪ N₃ ∪ C₅`
        let Z₁ : Finset V := X₁ ∪ M₄
        have hZ₁_U : Z₁ ⊆ U :=
          Finset.union_subset (Finset.filter_subset _ U) (Finset.filter_subset _ U)
        have hcov : U ⊆ P ∪ (X₄ ∪ (Z₁ ∪ (N₂ ∪ (N₃ ∪ C₅)))) := by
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
                    (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzU, hzv₃.symm⟩)))))
              · by_cases hzv₄ : G.Adj z v₄
                · by_cases hzv₁ : G.Adj z v₁
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_right _ (Finset.mem_union_right _
                        (Finset.mem_union_right _
                          (Finset.mem_filter.mpr ⟨hzU, hzP, hzv₁, hzv₄, hzv₂, hzv₃⟩)))))
                  · exact Finset.mem_union_right _ (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨hzU, hzP, hzv₄, hzv₁, hzv₂, hzv₃⟩))
                · by_cases hzv₁ : G.Adj z v₁
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_filter.mpr ⟨hzU, hzP, hzv₁, hzv₂, hzv₃, hzv₄⟩))))
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_union_left _ (Finset.mem_union_right _
                        (Finset.mem_filter.mpr ⟨hzU, hzP, hzv₁, hzv₂, hzv₃, hzv₄⟩))))
        have hcard_cov : U.card ≤ P.card + X₄.card + Z₁.card + N₂.card + N₃.card + C₅.card := by
          have hc1 := (Finset.card_le_card hcov).trans (Finset.card_union_le P _)
          have hc2 := Finset.card_union_le X₄ (Z₁ ∪ (N₂ ∪ (N₃ ∪ C₅)))
          have hc3 := Finset.card_union_le Z₁ (N₂ ∪ (N₃ ∪ C₅))
          have hc4 := Finset.card_union_le N₂ (N₃ ∪ C₅)
          have hc5 := Finset.card_union_le N₃ C₅
          omega
        by_cases hZ₁_big : 3 * U.card ≤ 16 * Z₁.card
        · right; left
          refine ⟨Z₁, hZ₁_U, hZ₁_big,
            subIndepNum_add_two_le_of_anticomplete_indep_pair G hZ₁_U hv₂ hv₄ hne24 h24 ?_⟩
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
        · by_cases hN₂_big : 3 * U.card ≤ 16 * N₂.card
          · right; right; left
            exact ⟨v₂, hv₂, hN₂_big, hN₂_cl⟩
          · by_cases hN₃_big : 3 * U.card ≤ 16 * N₃.card
            · right; right; left
              exact ⟨v₃, hv₃, hN₃_big, hN₃_cl⟩
            · have hC₅_big : 3 * U.card ≤ 16 * C₅.card := by omega
              have hC₅_ne : C₅.Nonempty := Finset.card_pos.mp (by omega)
              obtain ⟨z₀, hz₀⟩ := hC₅_ne
              obtain ⟨hz₀U, _, hz₀1, hz₀4, hz₀2, hz₀3⟩ := Finset.mem_filter.mp hz₀
              right; right; right
              exact ⟨not_inducedFree_cycleGraph_five_of_endpointBridge hv₁ hv₂ hv₃ hv₄ hz₀U
                h12 h23 h34 h13 h14 h24 hz₀1 hz₀4 hz₀2 hz₀3,
                ⟨C₅, Finset.filter_subset _ U, hC₅_big, hC₅_cl⟩⟩
  · -- `¬ HasInducedP4 G U`: Seinsche's `1/4`-linear cograph pure pair gives `1/8`-linear pure pair
    left
    obtain ⟨A, hAU, B, hBU, hA_card, hB_card, hpure⟩ :=
      exists_quarter_purePair_of_not_hasInducedP4 G (by omega : 2 ≤ U.card) hp4
    exact ⟨A, hAU, B, hBU, by omega, by omega, hpure⟩

/-! ## Part 3: Internal Recursion Inside Complete `(p + 1)`-Partite Blockades & Two-Level Flattening -/

/-- Every nonempty independent set `S` is `0`-sparse and hence satisfies `IsRestrictedSubgraph G ε S`
for every `0 < ε`. -/
theorem isRestrictedSubgraph_of_isIndepSet
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS_ne : S.Nonempty) (hS_ind : G.IsIndepSet (S : Set V))
    {ε : ℝ} (hε : 0 < ε) :
    IsRestrictedSubgraph G ε S := by
  left
  intro u hu
  have hempty : S.filter (fun v => G.Adj u v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v hv hadj
    by_cases huv : u = v
    · subst huv; exact G.loopless.irrefl u hadj
    · exact hS_ind hu hv huv hadj
  rw [hempty, Finset.card_empty, Nat.cast_zero]
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  exact mul_pos hε hpos

/-- **Complete Multipartite Cograph Theorem**:
For any complete blockade `D : Fin k → Finset V` of independent sets (`∀ r, G.IsIndepSet (D r)` and
`IsCompleteBlockade G D`), the disjoint union `Finset.univ.biUnion D` induces a complete
multipartite graph and is therefore **`P_4`-free** (`¬ HasInducedP4 G (Finset.univ.biUnion D)`). -/
theorem not_hasInducedP4_biUnion_of_isCompleteBlockade_of_isIndepSet
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {D : Fin k → Finset V}
    (hD_ind : ∀ r : Fin k, G.IsIndepSet ((D r) : Set V))
    (hcomp : IsCompleteBlockade G D) :
    ¬ HasInducedP4 G (Finset.univ.biUnion D) := by
  rintro ⟨v₁, hv₁, v₂, hv₂, v₃, _, v₄, hv₄, h12, _, _, _, h14, h24⟩
  obtain ⟨r₁, _, hr₁⟩ := Finset.mem_biUnion.mp hv₁
  obtain ⟨r₂, _, hr₂⟩ := Finset.mem_biUnion.mp hv₂
  obtain ⟨r₄, _, hr₄⟩ := Finset.mem_biUnion.mp hv₄
  -- Non-adjacency in `Finset.univ.biUnion D` forces membership in the same block `D r`
  have hr14 : r₁ = r₄ := by
    by_contra hne
    exact h14 ((hcomp r₁ r₄ hne).2 v₁ hr₁ v₄ hr₄)
  have hr24 : r₂ = r₄ := by
    by_contra hne
    exact h24 ((hcomp r₂ r₄ hne).2 v₂ hr₂ v₄ hr₄)
  have hr12 : r₁ = r₂ := hr14.trans hr24.symm
  subst hr12
  exact hD_ind r₁ hr₁ hr₂ (G.ne_of_adj h12) h12

/-- Every complete blockade `D : Fin k → Finset V` of independent sets whose union `W` has
`2 ≤ W.card` automatically admits a sharp `1/4`-linear pure pair `(A, B)` inside `W` with
`W.card ≤ 4 * A.card` and `W.card ≤ 4 * B.card`. -/
theorem exists_quarter_purePair_of_isCompleteBlockade_of_isIndepSet
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {D : Fin k → Finset V}
    (hD_ind : ∀ r : Fin k, G.IsIndepSet ((D r) : Set V))
    (hcomp : IsCompleteBlockade G D)
    (hcard : 2 ≤ (Finset.univ.biUnion D).card) :
    ∃ A ⊆ Finset.univ.biUnion D, ∃ B ⊆ Finset.univ.biUnion D,
      (Finset.univ.biUnion D).card ≤ 4 * A.card ∧
      (Finset.univ.biUnion D).card ≤ 4 * B.card ∧
      IsPurePair G A B :=
  exists_quarter_purePair_of_not_hasInducedP4 G hcard
    (not_hasInducedP4_biUnion_of_isCompleteBlockade_of_isIndepSet hD_ind hcomp)

/-- **Internal Cograph- vs. `P_4`-Block Superadditive Amplification Inside Complete Blockades**:
Let `B : Fin k → Finset V` be any complete blockade of nonempty vertex subsets inside `U`
(`∀ r, B r ⊆ U ∧ (B r).Nonempty`, `IsCompleteBlockade G B`). Partition the blocks into cograph
blocks (`¬ HasInducedP4 G (B r)`) and `P_4`-bearing blocks (`HasInducedP4 G (B r)`). Then:
1. The **combined cardinality of all cograph blocks** is bounded by
   `subCliqueNum G U * subIndepNum G U`, and
2. Every `P_4`-bearing block contributes at least `2` to `subCliqueNum G U`, yielding
   `k + #{r | HasInducedP4 G (B r)} ≤ subCliqueNum G U`. -/
theorem sum_cograph_cards_and_p4_clique_boost_of_isCompleteBlockade
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {k : ℕ} {B : Fin k → Finset V}
    (hBU : ∀ r : Fin k, B r ⊆ U)
    (hB_ne : ∀ r : Fin k, (B r).Nonempty)
    (hcomp : IsCompleteBlockade G B) :
    (∑ r ∈ (Finset.univ : Finset (Fin k)).filter (fun r => ¬ HasInducedP4 G (B r)),
      (B r).card) ≤ subCliqueNum G U * subIndepNum G U ∧
    k + ((Finset.univ : Finset (Fin k)).filter (fun r => HasInducedP4 G (B r))).card ≤
      subCliqueNum G U := by
  let J_cog : Finset (Fin k) :=
    (Finset.univ : Finset (Fin k)).filter (fun r => ¬ HasInducedP4 G (B r))
  let J_p4 : Finset (Fin k) :=
    (Finset.univ : Finset (Fin k)).filter (fun r => HasInducedP4 G (B r))
  have hsum_cl : (∑ r : Fin k, subCliqueNum G (B r)) ≤ subCliqueNum G U :=
    sum_subCliqueNum_le_of_isCompleteBlockade hBU hcomp
  constructor
  · calc
      ∑ r ∈ J_cog, (B r).card
          ≤ ∑ r ∈ J_cog, subCliqueNum G (B r) * subIndepNum G (B r) := by
            refine Finset.sum_le_sum fun r hr => ?_
            exact card_le_subCliqueNum_mul_subIndepNum_of_not_hasInducedP4 G
              (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r ∈ J_cog, subCliqueNum G (B r) * subIndepNum G U := by
            refine Finset.sum_le_sum fun r _ => ?_
            exact Nat.mul_le_mul_left _ (subIndepNum_mono (hBU r))
      _ = (∑ r ∈ J_cog, subCliqueNum G (B r)) * subIndepNum G U :=
            (Finset.sum_mul J_cog (fun r => subCliqueNum G (B r)) (subIndepNum G U)).symm
      _ ≤ (∑ r : Fin k, subCliqueNum G (B r)) * subIndepNum G U := by
            refine Nat.mul_le_mul_right _ ?_
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ subCliqueNum G U * subIndepNum G U :=
            Nat.mul_le_mul_right _ hsum_cl
  · have hpart : J_p4.card + J_cog.card = k := by
      simpa [J_p4, J_cog] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k))) (fun r => HasInducedP4 G (B r))
    have hsplit : (∑ r : Fin k, subCliqueNum G (B r)) =
        (∑ r ∈ J_p4, subCliqueNum G (B r)) + (∑ r ∈ J_cog, subCliqueNum G (B r)) := by
      simpa [J_p4, J_cog] using (Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Fin k))) (p := fun r => HasInducedP4 G (B r))
        (f := fun r => subCliqueNum G (B r))).symm
    have hp4_ge : 2 * J_p4.card ≤ ∑ r ∈ J_p4, subCliqueNum G (B r) := by
      have h1 : ∑ _r ∈ J_p4, (2 : ℕ) ≤ ∑ r ∈ J_p4, subCliqueNum G (B r) :=
        Finset.sum_le_sum fun r hr =>
          (two_le_subCliqueNum_and_subIndepNum_of_hasInducedP4 (Finset.mem_filter.mp hr).2).1
      simpa [Nat.mul_comm] using h1
    have hcog_ge : J_cog.card ≤ ∑ r ∈ J_cog, subCliqueNum G (B r) := by
      have h1 : ∑ _r ∈ J_cog, (1 : ℕ) ≤ ∑ r ∈ J_cog, subCliqueNum G (B r) :=
        Finset.sum_le_sum fun r _ => one_le_subCliqueNum (hB_ne r)
      simpa using h1
    change k + J_p4.card ≤ subCliqueNum G U
    omega

/-- **Two-Level Operadic Complete-Blockade Flattening**:
If `B : Fin k → Finset V` is an outer complete blockade (`IsCompleteBlockade G B`) and inside each
block `B r` (`r : Fin k`) we have an inner complete blockade `E r : Fin m → Finset V` (`0 < m`,
`E r j ⊆ B r`, `IsCompleteBlockade G (E r)`), then flattening the two levels produces a single
complete blockade `F : Fin (k * m) → Finset V` of length `k * m` realizing every inner block
`E r j`. -/
theorem exists_flattened_completeBlockade
    {V : Type*} {G : SimpleGraph V}
    {k m : ℕ} (hm : 0 < m)
    {B : Fin k → Finset V} (hcompB : IsCompleteBlockade G B)
    {E : Fin k → Fin m → Finset V}
    (hEB : ∀ (r : Fin k) (j : Fin m), E r j ⊆ B r)
    (hcompE : ∀ r : Fin k, IsCompleteBlockade G (E r)) :
    ∃ F : Fin (k * m) → Finset V,
      (∀ idx : Fin (k * m), ∃ (r : Fin k) (j : Fin m), F idx = E r j) ∧
      (∀ (r : Fin k) (j : Fin m), ∃ idx : Fin (k * m), F idx = E r j) ∧
      IsCompleteBlockade G F := by
  let rOf : Fin (k * m) → Fin k :=
    fun idx => ⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr idx.2⟩
  let jOf : Fin (k * m) → Fin m :=
    fun idx => ⟨idx.1 % m, Nat.mod_lt idx.1 hm⟩
  let F : Fin (k * m) → Finset V := fun idx => E (rOf idx) (jOf idx)
  refine ⟨F, fun idx => ⟨rOf idx, jOf idx, rfl⟩, ?_, ?_⟩
  · intro r j
    have hlt : r.1 * m + j.1 < k * m := by
      have h1 : (r.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m r.2
      rw [Nat.add_mul, one_mul] at h1
      have hj := j.2
      omega
    let idx : Fin (k * m) := ⟨r.1 * m + j.1, hlt⟩
    refine ⟨idx, ?_⟩
    have hr : rOf idx = r := by
      ext
      dsimp only [rOf, idx]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
    have hj_eq : jOf idx = j := by
      ext
      dsimp only [jOf, idx]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    dsimp only [F]
    rw [hr, hj_eq]
  · intro idx₁ idx₂ hne
    by_cases hr_eq : rOf idx₁ = rOf idx₂
    · have hj_ne : jOf idx₁ ≠ jOf idx₂ := by
        intro hj_eq
        apply hne
        have hdiv : idx₁.1 / m = idx₂.1 / m := congr_arg Fin.val hr_eq
        have hmod : idx₁.1 % m = idx₂.1 % m := congr_arg Fin.val hj_eq
        ext
        rw [← Nat.div_add_mod idx₁.1 m, ← Nat.div_add_mod idx₂.1 m, hdiv, hmod]
      dsimp only [F]
      rw [hr_eq]
      exact hcompE (rOf idx₂) (jOf idx₁) (jOf idx₂) hj_ne
    · dsimp only [F]
      have hpair := hcompB (rOf idx₁) (rOf idx₂) hr_eq
      exact ⟨hpair.1.mono (hEB _ _) (hEB _ _),
        fun a ha b hb => hpair.2 a (hEB _ _ ha) b (hEB _ _ hb)⟩

/-- **Two-Level Operadic Anticomplete-Blockade Flattening**:
Dual to `exists_flattened_completeBlockade`, an outer anticomplete blockade `B : Fin k → Finset V`
whose blocks each contain an inner anticomplete blockade `E r : Fin m → Finset V` (`0 < m`)
flattens into a single anticomplete blockade `F : Fin (k * m) → Finset V` of length `k * m`. -/
theorem exists_flattened_anticompleteBlockade
    {V : Type*} {G : SimpleGraph V}
    {k m : ℕ} (hm : 0 < m)
    {B : Fin k → Finset V} (hantiB : IsAnticompleteBlockade G B)
    {E : Fin k → Fin m → Finset V}
    (hEB : ∀ (r : Fin k) (j : Fin m), E r j ⊆ B r)
    (hantiE : ∀ r : Fin k, IsAnticompleteBlockade G (E r)) :
    ∃ F : Fin (k * m) → Finset V,
      (∀ idx : Fin (k * m), ∃ (r : Fin k) (j : Fin m), F idx = E r j) ∧
      (∀ (r : Fin k) (j : Fin m), ∃ idx : Fin (k * m), F idx = E r j) ∧
      IsAnticompleteBlockade G F := by
  have hcompB_c : IsCompleteBlockade Gᶜ B := fun i j hij =>
    (isCompletePair_compl_iff G (B i) (B j)).mpr (hantiB i j hij)
  have hcompE_c : ∀ r : Fin k, IsCompleteBlockade Gᶜ (E r) := fun r i j hij =>
    (isCompletePair_compl_iff G (E r i) (E r j)).mpr (hantiE r i j hij)
  obtain ⟨F, hF1, hF2, hcompF_c⟩ := exists_flattened_completeBlockade hm hcompB_c hEB hcompE_c
  exact ⟨F, hF1, hF2, fun i j hij => (isCompletePair_compl_iff G (F i) (F j)).mp (hcompF_c i j hij)⟩

/-- **Mixed Complete-of-Anticomplete Selection & Simultaneous Invariant Lower Bounds**:
If `B : Fin k → Finset V` is a complete blockade inside `U` (`1 ≤ k`) and each `B r` contains an
anticomplete blockade `E r : Fin m → Finset V` of nonempty sub-blocks (`E r j ⊆ B r`), then:
1. Any choice `sel : Fin k → Fin m` selects a complete blockade `fun r => E r (sel r)` of length `k`,
2. `m ≤ subIndepNum G U`, and
3. `k ≤ subCliqueNum G U`. -/
theorem isCompleteBlockade_select_of_inner_anticomplete
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {B : Fin k → Finset V} (hBU : ∀ r : Fin k, B r ⊆ U) (hcompB : IsCompleteBlockade G B)
    {E : Fin k → Fin m → Finset V}
    (hEB : ∀ (r : Fin k) (j : Fin m), E r j ⊆ B r)
    (hE_ne : ∀ (r : Fin k) (j : Fin m), (E r j).Nonempty)
    (hantiE : ∀ r : Fin k, IsAnticompleteBlockade G (E r)) :
    (∀ sel : Fin k → Fin m, IsCompleteBlockade G (fun r => E r (sel r))) ∧
    m ≤ subIndepNum G U ∧
    k ≤ subCliqueNum G U := by
  refine ⟨?_, ?_, ?_⟩
  · intro sel r₁ r₂ hne
    have hpair := hcompB r₁ r₂ hne
    exact ⟨hpair.1.mono (hEB r₁ (sel r₁)) (hEB r₂ (sel r₂)),
      fun a ha b hb => hpair.2 a (hEB r₁ (sel r₁) ha) b (hEB r₂ (sel r₂) hb)⟩
  · let r₀ : Fin k := ⟨0, hk⟩
    have h1 := sum_subIndepNum_le_of_isAnticompleteBlockade
      (fun j : Fin m => (hEB r₀ j).trans (hBU r₀)) (hantiE r₀)
    have h2 : ∑ _j : Fin m, (1 : ℕ) ≤ ∑ j : Fin m, subIndepNum G (E r₀ j) :=
      Finset.sum_le_sum fun j _ => one_le_subIndepNum (hE_ne r₀ j)
    simpa using h2.trans h1
  · let j₀ : Fin m := ⟨0, hm⟩
    have hB_ne : ∀ r : Fin k, (B r).Nonempty :=
      fun r => (hE_ne r j₀).mono (hEB r j₀)
    have h1 := sum_subCliqueNum_le_of_isCompleteBlockade hBU hcompB
    have h2 : ∑ _r : Fin k, (1 : ℕ) ≤ ∑ r : Fin k, subCliqueNum G (B r) :=
      Finset.sum_le_sum fun r _ => one_le_subCliqueNum (hB_ne r)
    simpa using h2.trans h1

/-! ## Part 4: Polynomial-Scale Complete-Blockade & Rödl Dichotomies for Single-Forbidden `C_6` -/

/-- **Polynomial-Scale Complete-Blockade vs. Bounded-Independence Core Dichotomy for Single-Forbidden
`C_6`**:
For every Ramsey blockade parameters `p, q : ℕ` and every `n`-vertex graph `G` with
`4 * ramseyBlockCount p q ≤ n` forbidding **only** `C_6` (`InducedFree (cycleGraph 6) G`), at least
one of the following three global outcomes holds:
1. **Half-Graph Sub-Threshold Residual Core**: `G` contains a residual core `R` covering at least
   half the vertices (`n ≤ 2 * R.card`) whose independence number satisfies
   `subIndepNum G R < n / (2 * ramseyBlockCount p q)`.
2. **Polynomial-Scale Complete `(p + 1)`-Partite Cograph Blockade of Independent Sets**: `G`
   contains a complete blockade `D : Fin (p + 1) → Finset (Fin n)` (`IsCompleteBlockade G D`) of
   nonempty independent sets each of explicit polynomial size
   `ramseyConst p q * ((n : ℝ) / (4 * ramseyBlockCount p q)) ^ (ramseyExpon p q) ≤ (D r).card`,
   whose union `Finset.univ.biUnion D` is `P_4`-free (`¬ HasInducedP4 G (Finset.univ.biUnion D)`),
   with `p + 1 ≤ G.cliqueNum` and `IsRestrictedSubgraph G ε (D 0)` for **every** `0 < ε`.
3. **Coalesced Polynomial-Scale Independent Set**: `G` contains an independent set `I_coal` of size
   `(q + 1) * ramseyConst p q * ((n : ℝ) / (4 * ramseyBlockCount p q)) ^ (ramseyExpon p q) ≤ I_coal.card`,
   satisfying `IsRestrictedSubgraph G ε I_coal` for **every** `0 < ε`. -/
theorem polynomial_scale_completeBlockade_or_sublinearIndepCore_of_inducedFree_cycleGraph_six
    (p q : ℕ) {n : ℕ} (hn : 4 * ramseyBlockCount p q ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G) :
    (∃ R : Finset (Fin n), n ≤ 2 * R.card ∧
      subIndepNum G R < n / (2 * ramseyBlockCount p q)) ∨
    (∃ D : Fin (p + 1) → Finset (Fin n),
      (∀ r, (D r).Nonempty ∧ G.IsIndepSet ((D r) : Set (Fin n)) ∧
        ramseyConst p q *
          (((n : ℝ) / (4 * (ramseyBlockCount p q : ℝ))) ^ ramseyExpon p q) ≤
            ((D r).card : ℝ)) ∧
      IsCompleteBlockade G D ∧
      ¬ HasInducedP4 G (Finset.univ.biUnion D) ∧
      p + 1 ≤ G.cliqueNum ∧
      (∀ {ε : ℝ}, 0 < ε → IsRestrictedSubgraph G ε (D 0))) ∨
    (∃ I_coal : Finset (Fin n),
      I_coal.Nonempty ∧
      G.IsIndepSet (I_coal : Set (Fin n)) ∧
      ((q + 1 : ℕ) : ℝ) *
        (ramseyConst p q *
          (((n : ℝ) / (4 * (ramseyBlockCount p q : ℝ))) ^ ramseyExpon p q)) ≤
            (I_coal.card : ℝ) ∧
      (∀ {ε : ℝ}, 0 < ε → IsRestrictedSubgraph G ε I_coal)) := by
  let N : ℕ := ramseyBlockCount p q
  have hN_pos : 1 ≤ N := one_le_ramseyBlockCount p q
  let s : ℕ := n / (2 * N)
  have hs_ge2 : 2 ≤ s := by
    dsimp only [s]
    have h4 : 2 * (2 * N) ≤ n := by dsimp only [N]; omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * N)).mpr h4
  have hn_le_4Ns : n ≤ 4 * N * s := by
    have hdiv_add : (2 * N) * s + n % (2 * N) = n := Nat.div_add_mod n (2 * N)
    have hmod_lt : n % (2 * N) < 2 * N := Nat.mod_lt n (by omega)
    nlinarith
  have hs_lower : (n : ℝ) / (4 * (N : ℝ)) ≤ (s : ℝ) := by
    have h4N_pos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
    rw [div_le_iff₀ h4N_pos]
    have hr : (n : ℝ) ≤ (4 * N * s : ℕ) := by exact_mod_cast hn_le_4Ns
    push_cast at hr
    linarith
  have hscale_pow :
      ramseyConst p q * (((n : ℝ) / (4 * (N : ℝ))) ^ ramseyExpon p q) ≤
        ramseyConst p q * ((s : ℝ) ^ ramseyExpon p q) := by
    refine mul_le_mul_of_nonneg_left ?_ (ramseyConst_pos p q).le
    exact Real.rpow_le_rpow (by positivity) hs_lower (ramseyExpon_pos p q).le
  obtain ⟨r, R, I, _, hR_α, hI_props, hI_disj, hcard_eq⟩ :=
    exists_indep_packing_and_bounded_residual G (by omega : 1 ≤ s)
      (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at hcard_eq
  by_cases hR_half : n ≤ 2 * R.card
  · left
    refine ⟨R, hR_half, ?_⟩
    change subIndepNum G R < s
    omega
  · -- Since `2 * R.card < n` and `2 * N * s ≤ n`, we must have `N ≤ r`!
    have hrs_gt : n < 2 * (r * s) := by omega
    have h2Ns_le : 2 * N * s ≤ n := by
      rw [Nat.mul_comm (2 * N) s]
      exact Nat.div_mul_le_self n (2 * N)
    have hr_ge : N ≤ r := by
      by_contra hr_lt
      have hle : r * s ≤ (N - 1) * s := Nat.mul_le_mul_right s (by omega)
      nlinarith
    right
    let I₀ : Fin N → Finset (Fin n) :=
      fun i => I ⟨i.1, lt_of_lt_of_le i.2 hr_ge⟩
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
    have hI₀_disj : ∀ i j : Fin N, i ≠ j → Disjoint (I₀ i) (I₀ j) := by
      intro i j hij
      refine hI_disj _ _ ?_
      intro heq
      apply hij
      have hv := congr_arg Fin.val heq
      dsimp only at hv
      exact Fin.ext hv
    have hI₀_ind : ∀ i : Fin N, G.IsIndepSet ((I₀ i) : Set (Fin n)) :=
      fun i => (hI_props _).2.2.1
    have hI₀_card : ∀ i : Fin N, (s : ℝ) ≤ ((I₀ i).card : ℝ) := by
      intro i
      dsimp only [I₀]
      rw [(hI_props _).2.2.2]
    rcases exists_ramsey_pureBlockade_of_indep_family_of_inducedFree_cycleGraph_six
      hfree p q hs_ge1 I₀ hI₀_disj hI₀_ind hI₀_card with
      ⟨D, hD_props, hD_comp⟩ | ⟨D, hD_props, hD_anti⟩
    · left
      have hcl_ge : p + 1 ≤ G.cliqueNum := by
        have h1 := sum_subCliqueNum_le_of_isCompleteBlockade
          (U := (Finset.univ : Finset (Fin n))) (fun idx => Finset.subset_univ (D idx)) hD_comp
        have h2 : ∑ _idx : Fin (p + 1), (1 : ℕ) ≤ ∑ idx : Fin (p + 1), subCliqueNum G (D idx) :=
          Finset.sum_le_sum fun idx _ => one_le_subCliqueNum (hD_props idx).2.1
        have h3 : p + 1 ≤ subCliqueNum G (Finset.univ : Finset (Fin n)) := by
          simpa using h2.trans h1
        exact h3.trans (subCliqueNum_le_cliqueNum G Finset.univ)
      refine ⟨D, fun idx => ⟨(hD_props idx).2.1, (hD_props idx).2.2.1,
        hscale_pow.trans (hD_props idx).2.2.2⟩,
        hD_comp,
        not_hasInducedP4_biUnion_of_isCompleteBlockade_of_isIndepSet
          (fun idx => (hD_props idx).2.2.1) hD_comp,
        hcl_ge,
        fun hε => isRestrictedSubgraph_of_isIndepSet (hD_props 0).2.1 (hD_props 0).2.2.1 hε⟩
    · right
      obtain ⟨hind_bi, hcard_bi⟩ :=
        isIndepSet_biUnion_of_isAnticompleteBlockade (fun idx => (hD_props idx).2.2.1) hD_anti
      let I_coal : Finset (Fin n) := Finset.univ.biUnion D
      have hI_coal_ne : I_coal.Nonempty :=
        (hD_props 0).2.1.mono (Finset.subset_biUnion_of_mem D (Finset.mem_univ 0))
      have hI_coal_sz :
          ((q + 1 : ℕ) : ℝ) *
            (ramseyConst p q * (((n : ℝ) / (4 * (N : ℝ))) ^ ramseyExpon p q)) ≤
              (I_coal.card : ℝ) := by
        dsimp only [I_coal]
        rw [hcard_bi, Nat.cast_sum]
        calc
          ((q + 1 : ℕ) : ℝ) *
              (ramseyConst p q * (((n : ℝ) / (4 * (N : ℝ))) ^ ramseyExpon p q))
              ≤ ((q + 1 : ℕ) : ℝ) * (ramseyConst p q * ((s : ℝ) ^ ramseyExpon p q)) :=
                mul_le_mul_of_nonneg_left hscale_pow (by positivity)
          _ = ∑ _idx : Fin (q + 1), (ramseyConst p q * ((s : ℝ) ^ ramseyExpon p q)) := by simp
          _ ≤ ∑ idx : Fin (q + 1), ((D idx).card : ℝ) :=
                Finset.sum_le_sum fun idx _ => (hD_props idx).2.2.2
      exact ⟨I_coal, hI_coal_ne, hind_bi, hI_coal_sz,
        fun hε => isRestrictedSubgraph_of_isIndepSet hI_coal_ne hind_bi hε⟩

/-- **Constant-Threshold Co-Sparse Polynomial-Rödl vs. Linear Independent-Block Packing Dichotomy
for Single-Forbidden `C_6`**:
For any fixed block size `s ≥ 2`, sparsity parameter `0 < ε ≤ 1`, and `n`-vertex graph `G` (`1 ≤ n`)
with `InducedFree (cycleGraph 6) G`, **either**:
1. `G` already contains **both** a linear-in-`n`, polynomial-in-`ε` co-sparse Rödl subset `S`
   (`(ε ^ (s - 2) / 2) * n ≤ S.card`, `IsRestrictedSubgraph G ε S`) **and** a polynomial clique
   (`n ≤ 2 * (G.cliqueNum + 1) ^ (s - 1)`), **or**
2. `G` contains `r` pairwise disjoint `s`-element independent sets `I : Fin r → Finset (Fin n)`
   covering more than half the vertices (`n < 2 * (r * s)`), so that for every `(p, q)` with
   `ramseyBlockCount p q ≤ r`, `G` admits either a complete `(p + 1)`-partite cograph blockade of
   independent sets of size `≥ ramseyConst p q * s ^ (ramseyExpon p q)` or a coalesced independent
   set of size `≥ (q + 1) * ramseyConst p q * s ^ (ramseyExpon p q)`. -/
theorem fixed_threshold_rodl_or_many_indep_blocks_of_inducedFree_cycleGraph_six
    {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((∃ S : Finset (Fin n), S.Nonempty ∧
        (ε ^ (s - 2) / 2) * (n : ℝ) ≤ (S.card : ℝ) ∧ IsRestrictedSubgraph G ε S) ∧
      n ≤ 2 * (G.cliqueNum + 1) ^ (s - 1)) ∨
    (∃ (r : ℕ) (I : Fin r → Finset (Fin n)),
      n < 2 * (r * s) ∧
      (∀ j : Fin r, G.IsIndepSet ((I j) : Set (Fin n)) ∧ (I j).card = s) ∧
      (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (I j₁) (I j₂)) ∧
      (∀ p q : ℕ, ramseyBlockCount p q ≤ r →
        (∃ D : Fin (p + 1) → Finset (Fin n),
          (∀ idx, (D idx).Nonempty ∧ G.IsIndepSet ((D idx) : Set (Fin n)) ∧
            ramseyConst p q * ((s : ℝ) ^ ramseyExpon p q) ≤ ((D idx).card : ℝ)) ∧
          IsCompleteBlockade G D ∧
          ¬ HasInducedP4 G (Finset.univ.biUnion D)) ∨
        (∃ I_coal : Finset (Fin n),
          G.IsIndepSet (I_coal : Set (Fin n)) ∧
          ((q + 1 : ℕ) : ℝ) * (ramseyConst p q * ((s : ℝ) ^ ramseyExpon p q)) ≤
            (I_coal.card : ℝ)))) := by
  obtain ⟨r, R, I, _, hR_α, hI_props, hI_disj, hcard_eq⟩ :=
    exists_indep_packing_and_bounded_residual G (by omega : 1 ≤ s)
      (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at hcard_eq
  by_cases hR_half : n ≤ 2 * R.card
  · left
    have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨S, _, hS_ne, hS_card, hS_rest⟩ :=
      exists_isRestrictedSubgraph_of_subIndepNum_le G (by omega : 1 ≤ s - 1) hε0 hε1 hR_ne hR_α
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
  · right
    refine ⟨r, I, by omega, fun j => ⟨(hI_props j).2.2.1, (hI_props j).2.2.2⟩, hI_disj, ?_⟩
    intro p q hr_ge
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
    rcases exists_ramsey_pureBlockade_of_indep_family_of_inducedFree_cycleGraph_six
      hfree p q hs_ge1 I₀ hI₀_disj (fun i => (hI_props _).2.2.1)
      (fun i => by dsimp only [I₀]; rw [(hI_props _).2.2.2]) with
      ⟨D, hD_props, hD_comp⟩ | ⟨D, hD_props, hD_anti⟩
    · left
      exact ⟨D, fun idx => ⟨(hD_props idx).2.1, (hD_props idx).2.2.1, (hD_props idx).2.2.2⟩,
        hD_comp,
        not_hasInducedP4_biUnion_of_isCompleteBlockade_of_isIndepSet
          (fun idx => (hD_props idx).2.2.1) hD_comp⟩
    · right
      obtain ⟨hind_bi, hcard_bi⟩ :=
        isIndepSet_biUnion_of_isAnticompleteBlockade (fun idx => (hD_props idx).2.2.1) hD_anti
      refine ⟨Finset.univ.biUnion D, hind_bi, ?_⟩
      rw [hcard_bi, Nat.cast_sum]
      calc
        ((q + 1 : ℕ) : ℝ) * (ramseyConst p q * ((s : ℝ) ^ ramseyExpon p q))
            = ∑ _idx : Fin (q + 1), (ramseyConst p q * ((s : ℝ) ^ ramseyExpon p q)) := by simp
        _ ≤ ∑ idx : Fin (q + 1), ((D idx).card : ℝ) :=
              Finset.sum_le_sum fun idx _ => (hD_props idx).2.2.2

/-- **Iterated Cograph-or-`P_4` Pure-Pair vs. Invariant-Drop Core Theorem for Single-Forbidden
`C_6`**:
Iterating `cograph_or_p4_linear_decomposition_of_inducedFree_cycleGraph_six` for `t` steps on any
subset `U` satisfying `32 * 16 ^ t ≤ 3 ^ t * U.card` in a single-forbidden induced-`C_6`-free graph
`G` (`InducedFree (cycleGraph 6) G`) **either**:
1. extracts an **exact pure pair `A ⊆ U`, `B ⊆ U` (`IsPurePair G A B`)** of sizes
   `3 ^ t * U.card ≤ 8 * 16 ^ t * A.card` and `3 ^ t * U.card ≤ 8 * 16 ^ t * B.card`, **or**
2. produces a remaining linear-scale core `W ⊆ U` (`32 ≤ W.card` and
   `3 ^ t * U.card ≤ 16 ^ t * W.card`) together with step counts `t_α + t_ω = t` certifying
   simultaneous additive invariant drops
   `subIndepNum G W + 2 * t_α ≤ subIndepNum G U` and `subCliqueNum G W + t_ω ≤ subCliqueNum G U`
   (in particular `2 * t + 3 ≤ subIndepNum G U + 2 * subCliqueNum G U`). -/
theorem iterated_purePair_or_core_drop_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G) :
    ∀ (t : ℕ) {U : Finset V}, 32 * 16 ^ t ≤ 3 ^ t * U.card →
      (∃ A ⊆ U, ∃ B ⊆ U,
        3 ^ t * U.card ≤ 8 * 16 ^ t * A.card ∧
        3 ^ t * U.card ≤ 8 * 16 ^ t * B.card ∧
        IsPurePair G A B) ∨
      (∃ (W : Finset V) (t_α t_ω : ℕ),
        W ⊆ U ∧ 32 ≤ W.card ∧
        3 ^ t * U.card ≤ 16 ^ t * W.card ∧
        t_α + t_ω = t ∧
        subIndepNum G W + 2 * t_α ≤ subIndepNum G U ∧
        subCliqueNum G W + t_ω ≤ subCliqueNum G U ∧
        2 * t + 3 ≤ subIndepNum G U + 2 * subCliqueNum G U) := by
  intro t
  induction t with
  | zero =>
    intro U hU
    simp only [pow_zero, mul_one, one_mul] at hU ⊢
    right
    have hW_ne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hcl1 := one_le_subCliqueNum (G := G) hW_ne
    have hind1 := one_le_subIndepNum (G := G) hW_ne
    exact ⟨U, 0, 0, Finset.Subset.refl U, hU, le_rfl, rfl, by omega, by omega, by omega⟩
  | succ t ih =>
    intro U hU
    have h3_pos : 0 < 3 ^ t := Nat.pos_of_ne_zero (by positivity)
    have h16_pos : 0 < 16 ^ t := Nat.pos_of_ne_zero (by positivity)
    have h3_le16 : 3 ^ t ≤ 16 ^ t := Nat.pow_le_pow_left (by norm_num) t
    have hU32 : 32 ≤ U.card := by
      rw [pow_succ 16 t, pow_succ 3 t] at hU
      nlinarith
    rcases cograph_or_p4_linear_decomposition_of_inducedFree_cycleGraph_six hfree hU32 with
      ⟨A, hAU, B, hBU, hA8, hB8, hpure⟩ |
      ⟨Z, hZU, hZ_sz, hZ_ind⟩ |
      ⟨v, _, hN_sz, hN_cl⟩ |
      ⟨_, C₅, hC₅U, hC₅_sz, hC₅_cl⟩
    · left
      refine ⟨A, hAU, B, hBU, ?_, ?_, hpure⟩
      · rw [pow_succ 3 t, pow_succ 16 t]; nlinarith
      · rw [pow_succ 3 t, pow_succ 16 t]; nlinarith
    · -- Double-independence-drop wing `Z ⊆ U`
      have hZ_budget : 32 * 16 ^ t ≤ 3 ^ t * Z.card := by
        rw [pow_succ 16 t, pow_succ 3 t] at hU
        nlinarith
      rcases ih hZ_budget with
        ⟨A, hAZ, B, hBZ, hA_sz, hB_sz, hpure⟩ |
        ⟨W, t_α, t_ω, hWZ, hW32, hW_sz, hsum_t, hW_ind, hW_cl, _⟩
      · left
        refine ⟨A, hAZ.trans hZU, B, hBZ.trans hZU, ?_, ?_, hpure⟩
        · rw [pow_succ 3 t, pow_succ 16 t]; nlinarith
        · rw [pow_succ 3 t, pow_succ 16 t]; nlinarith
      · right
        have hZ_cl : subCliqueNum G Z ≤ subCliqueNum G U := subCliqueNum_mono hZU
        have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
        have hcl1 := one_le_subCliqueNum (G := G) hW_ne
        have hind1 := one_le_subIndepNum (G := G) hW_ne
        refine ⟨W, t_α + 1, t_ω, hWZ.trans hZU, hW32, ?_, by omega, by omega, by omega, by omega⟩
        rw [pow_succ 3 t, pow_succ 16 t]
        nlinarith
    · -- Interior-pivot neighborhood `N = U.filter (G.Adj v)`
      let N : Finset V := U.filter (fun z => G.Adj v z)
      change 3 * U.card ≤ 16 * N.card at hN_sz
      change subCliqueNum G N + 1 ≤ subCliqueNum G U at hN_cl
      have hNU : N ⊆ U := Finset.filter_subset _ U
      have hN_budget : 32 * 16 ^ t ≤ 3 ^ t * N.card := by
        rw [pow_succ 16 t, pow_succ 3 t] at hU
        nlinarith
      rcases ih hN_budget with
        ⟨A, hAN, B, hBN, hA_sz, hB_sz, hpure⟩ |
        ⟨W, t_α, t_ω, hWN, hW32, hW_sz, hsum_t, hW_ind, hW_cl, _⟩
      · left
        refine ⟨A, hAN.trans hNU, B, hBN.trans hNU, ?_, ?_, hpure⟩
        · rw [pow_succ 3 t, pow_succ 16 t]; nlinarith
        · rw [pow_succ 3 t, pow_succ 16 t]; nlinarith
      · right
        have hN_ind : subIndepNum G N ≤ subIndepNum G U := subIndepNum_mono hNU
        have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
        have hcl1 := one_le_subCliqueNum (G := G) hW_ne
        have hind1 := one_le_subIndepNum (G := G) hW_ne
        refine ⟨W, t_α, t_ω + 1, hWN.trans hNU, hW32, ?_, by omega, by omega, by omega, by omega⟩
        rw [pow_succ 3 t, pow_succ 16 t]
        nlinarith
    · -- `5`-hole bridge zone `C₅ ⊆ U`
      have hC₅_budget : 32 * 16 ^ t ≤ 3 ^ t * C₅.card := by
        rw [pow_succ 16 t, pow_succ 3 t] at hU
        nlinarith
      rcases ih hC₅_budget with
        ⟨A, hAC, B, hBC, hA_sz, hB_sz, hpure⟩ |
        ⟨W, t_α, t_ω, hWC, hW32, hW_sz, hsum_t, hW_ind, hW_cl, _⟩
      · left
        refine ⟨A, hAC.trans hC₅U, B, hBC.trans hC₅U, ?_, ?_, hpure⟩
        · rw [pow_succ 3 t, pow_succ 16 t]; nlinarith
        · rw [pow_succ 3 t, pow_succ 16 t]; nlinarith
      · right
        have hC₅_ind : subIndepNum G C₅ ≤ subIndepNum G U := subIndepNum_mono hC₅U
        have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
        have hcl1 := one_le_subCliqueNum (G := G) hW_ne
        have hind1 := one_le_subIndepNum (G := G) hW_ne
        refine ⟨W, t_α, t_ω + 1, hWC.trans hC₅U, hW32, ?_, by omega, by omega, by omega, by omega⟩
        rw [pow_succ 3 t, pow_succ 16 t]
        nlinarith

end TruthMines.ErdosHajnal
