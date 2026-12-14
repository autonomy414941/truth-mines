/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6CoSparseAndPrism

/-!
# Bonferroni Multi-Block Complete-Blockade Amplification, Two-Stage Co-Sparsity Zooming, and Continuous-Potential Multiplicative-`α`-Drop Closure for Single-Forbidden `C_6`

This module addresses the intermediate density regime `m ^ (-o(1)) ≪ p ≪ 1` isolated in
`C6CoSparseAndPrism.lean` by developing three quantitative mechanisms for single-forbidden `C_6`
(`cycleGraph 6`) and its 3-prism complement `(cycleGraph 6)ᶜ`:

1. **Multi-Vertex Simultaneous Fiber Shattering & Bonferroni `r`-Block Complete-Blockade Amplification**
   (`isCompleteBlockade_codegreeOne_fibers_of_nonedge_indepSet_of_inducedFree_cycleGraph_six`,
   `bonferroni_nonedge_amplification_of_family`,
   `exists_heavy_subBlockade_of_sum_le_and_upper`,
   `bonferroni_multiBlock_completeBlockade_or_doubleIndepDrop_of_inducedFree_cycleGraph_six`):
   * Across any non-edge `u ≁ v` in a single-forbidden `C_6`-free graph `G` and any `k`-element
     independent probe `I : Fin k → V` inside `A = N(v) \ N[u]` (dually, a `k`-clique inside
     `N_F(u) \ N_F[v]` in a 3-prism-free graph `F`), the `k` co-degree-1 fibers
     `D i = {b ∈ B | ¬ G.Adj b (I i) ∧ ∀ j ≠ i, G.Adj b (I j)}` form an **exact `k`-block complete
     blockade** (`IsCompleteBlockade G D`).
   * Proves the unconditional **Bonferroni second-moment amplification inequality** bounding the
     first-moment non-degree sum `S₁ = ∑ i, nondeg_B(I i)` by `(∑ i, |D i|) + ∑_{i ≠ j} |W_{i,j}|`.
     When `k ≈ 1 / (2 p)` vertices have non-degree `≈ p |B|` (`S₁ = Θ(|B|)` independent of `p`!) and
     upper non-degree `≤ Δ` (`Δ ≈ 2 p |B|`), either an off-diagonal pair `W_{i,j}` achieves a high-mass
     double-independence drop (`α - 2`) or heavy-block filtering extracts an **`r`-block complete
     blockade** with `S₁ < 4 * Δ * r` (`r = Ω(1 / p)` growing with `1 / p`!) and per-block size
     `S₁ ≤ 4 * k * |D' s|` (`|D' s| = Ω(p |B|)`), defeating `p → 0` decay in polynomial-blockade
     induction.
2. **Two-Stage Non-Neighborhood / 3-Prism Neighborhood Density Amplification**
   (`two_stage_coSparse_clique_or_dense_nonedge_triple`):
   * Zooms into high-non-degree neighborhoods `M_u` at arbitrary intermediate scales `(p, q)`:
     either `U` yields a co-sparse clique of size `≥ min (|U| / 2) (1 / (8 p))`, or `M_u` (`|M_u| ≥ p |U|`)
     yields an amplified co-sparse clique of size `≥ min (p |U| / 2) (1 / (8 q))` (boosting `1 / p`
     to `1 / p²` at `q = p²`), or `M_u` contains an internal high-non-degree non-edge `u ≁ v`
     generating `≥ q |M_u| ≥ p q |U|` distinct 3-element independent sets `{u, v, w}`.
3. **Continuous-Potential `(K^c · ρ^E = 1)` Multiplicative-`α`-Drop & Complete-Pair Closure Engine**
   (`subCliqueNum_rpow_of_completePair_or_mulIndepDrop`,
   `hasErdosHajnalProperty_cycleGraph_six_of_completePair_or_mulIndepDrop`):
   * Replaces additive `α - 2` drops with any fixed-ratio multiplicative independence drop
     `(subIndepNum G Z : ℝ) ≤ ρ * (subIndepNum G W : ℝ)` (`0 < ρ < 1`) at any fixed vertex-density
     ratio `1 / K` (`K ≥ 2` arbitrary), balancing `(K : ℝ) ^ c * ρ ^ E = 1` down to `subIndepNum ≤ 2`
     and choosing `δ > 0` with `δ * E ≤ c / 2` to close `HasErdosHajnalProperty (cycleGraph 6)`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Multi-Vertex Simultaneous Shattering & Bonferroni Complete-Blockade Amplification -/

/-- **`k`-Block Co-Degree-1 Complete Blockade Across a Non-Edge in Single-Forbidden `C_6`**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, let `u ≁ v` be any non-edge, and let
`I : Fin k → V` be any pairwise non-adjacent family inside
`A = U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a)`.
Then inside `B = U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)`, the `k` co-degree-1
fibers `D i = B.filter (fun b => ¬ G.Adj b (I i) ∧ ∀ j : Fin k, j ≠ i → G.Adj b (I j))` form an
**exact `k`-block complete blockade** (`IsCompleteBlockade G D`). -/
theorem isCompleteBlockade_codegreeOne_fibers_of_nonedge_indepSet_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {u v : V} (hnot_uv : ¬ G.Adj u v)
    (U : Finset V)
    {k : ℕ} (I : Fin k → V)
    (hI_A : ∀ i : Fin k, I i ∈ U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a))
    (hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j)) :
    let B := U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)
    let D : Fin k → Finset V := fun i =>
      B.filter (fun b => ¬ G.Adj b (I i) ∧ ∀ j : Fin k, j ≠ i → G.Adj b (I j))
    IsCompleteBlockade G D := by
  intro B D i j hij
  have hcomp := isCompletePair_crossPrivate_of_two_nonedges_of_inducedFree_cycleGraph_six
    hfree hnot_uv U (hI_A i) (hI_A j) (hI_ind i j hij)
  dsimp only at hcomp
  have hDi_sub : D i ⊆ B.filter (fun b => ¬ G.Adj b (I i) ∧ G.Adj b (I j)) := by
    intro b hb
    obtain ⟨hbB, hni, hall⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hbB, hni, hall j hij.symm⟩
  have hDj_sub : D j ⊆ B.filter (fun b => G.Adj b (I i) ∧ ¬ G.Adj b (I j)) := by
    intro b hb
    obtain ⟨hbB, hnj, hall⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hbB, hall i hij, hnj⟩
  exact ⟨hcomp.1.mono hDi_sub hDj_sub,
    fun x hx y hy => hcomp.2 x (hDi_sub hx) y (hDj_sub hy)⟩

/-- **Bonferroni Second-Moment Non-Edge Amplification Inequality**:
For any graph `G`, finite vertex subset `B`, and probe family `I : Fin k → V`, let
`D i = B.filter (fun b => ¬ G.Adj b (I i) ∧ ∀ j ≠ i, G.Adj b (I j))` be the co-degree-1 fibers.
Then the total first-moment non-degree sum `∑ i, |{b ∈ B | b ≁ I i}|` is bounded above by the
total mass `∑ i, |D i|` of the co-degree-1 fibers plus the off-diagonal second-moment sum
`∑ (i, j) ∈ offDiag, |{b ∈ B | b ≁ I i ∧ b ≁ I j}|`. -/
theorem bonferroni_nonedge_amplification_of_family
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) {k : ℕ} (I : Fin k → V) :
    let D : Fin k → Finset V := fun i =>
      B.filter (fun b => ¬ G.Adj b (I i) ∧ ∀ j : Fin k, j ≠ i → G.Adj b (I j))
    (∑ i : Fin k, (B.filter (fun b => ¬ G.Adj b (I i))).card) ≤
      (∑ i : Fin k, (D i).card) +
      ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag,
        (B.filter (fun b => ¬ G.Adj b (I p.1) ∧ ¬ G.Adj b (I p.2))).card := by
  intro D
  simp only [D, Finset.card_filter]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k))) (t := B),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin k))) (t := B),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin k)).offDiag) (t := B),
      ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  let M_b : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => ¬ G.Adj b (I i))
  have hLHS : (∑ x : Fin k, if ¬ G.Adj b (I x) then 1 else 0) = M_b.card := by
    rw [← Finset.card_filter]
  have hRHS2 : (∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag,
      if ¬ G.Adj b (I p.1) ∧ ¬ G.Adj b (I p.2) then 1 else 0) =
      M_b.card * M_b.card - M_b.card := by
    rw [← Finset.card_filter]
    have hfilt_eq : (Finset.univ : Finset (Fin k)).offDiag.filter
        (fun p => ¬ G.Adj b (I p.1) ∧ ¬ G.Adj b (I p.2)) = M_b.offDiag := by
      ext ⟨i, j⟩
      simp only [M_b, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      tauto
    rw [hfilt_eq, Finset.offDiag_card]
  rw [hLHS, hRHS2]
  by_cases he0 : M_b.card = 0
  · rw [he0]; omega
  · by_cases he1 : M_b.card = 1
    · obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp he1
      have hi₀_mem : i₀ ∈ M_b := by rw [hi₀_eq]; simp
      have hni₀ : ¬ G.Adj b (I i₀) := (Finset.mem_filter.mp hi₀_mem).2
      have hall : ∀ j : Fin k, j ≠ i₀ → G.Adj b (I j) := by
        intro j hj
        by_contra hnj
        have hj_mem : j ∈ M_b := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnj⟩
        rw [hi₀_eq] at hj_mem
        exact hj (Finset.mem_singleton.mp hj_mem)
      have h1_le : 1 ≤ ∑ i : Fin k,
          if ¬ G.Adj b (I i) ∧ ∀ j : Fin k, j ≠ i → G.Adj b (I j) then 1 else 0 := by
        let g : Fin k → ℕ := fun i =>
          if ¬ G.Adj b (I i) ∧ ∀ j : Fin k, j ≠ i → G.Adj b (I j) then 1 else 0
        have hg : g i₀ = 1 := by
          dsimp only [g]
          split_ifs with hc
          · rfl
          · exact (hc ⟨hni₀, hall⟩).elim
        have hle := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
        rw [hg] at hle
        exact hle
      rw [he1]
      omega
    · have hge2 : 2 ≤ M_b.card := by omega
      have hsq : 2 * M_b.card ≤ M_b.card * M_b.card := Nat.mul_le_mul_right M_b.card hge2
      omega

/-- **Heavy Sub-Blockade Extraction under Regularized Block Upper Bound**:
Given a `k`-block complete blockade `D : Fin k → Finset V` inside `B` (`1 ≤ k`) whose total mass
satisfies `S₁ ≤ 2 * ∑ i, |D i|` (`1 ≤ S₁`) and whose individual block sizes are bounded above by
`|D i| ≤ Δ`, filtering out blocks of size `< S₁ / (4 * k)` extracts an `r`-block complete
sub-blockade `D' : Fin r → Finset V` with **`S₁ < 4 * Δ * r`** and **`S₁ ≤ 4 * k * |D' s|`** for
every `s : Fin r`. -/
theorem exists_heavy_subBlockade_of_sum_le_and_upper
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {B : Finset V} {k S₁ Δ : ℕ} (hk : 1 ≤ k) (hS₁ : 1 ≤ S₁)
    {D : Fin k → Finset V} (hD_sub : ∀ i : Fin k, D i ⊆ B)
    (hD_comp : IsCompleteBlockade G D)
    (hsum : S₁ ≤ 2 * ∑ i : Fin k, (D i).card)
    (hupper : ∀ i : Fin k, (D i).card ≤ Δ) :
    ∃ (r : ℕ) (D' : Fin r → Finset V),
      S₁ < 4 * Δ * r ∧
      (∀ s : Fin r, D' s ⊆ B ∧ (D' s).Nonempty ∧ S₁ ≤ 4 * k * (D' s).card) ∧
      IsCompleteBlockade G D' := by
  let J : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => S₁ ≤ 4 * k * (D i).card)
  let J_light : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => ¬ (S₁ ≤ 4 * k * (D i).card))
  have hsplit : (∑ i ∈ J, (D i).card) + (∑ i ∈ J_light, (D i).card) =
      ∑ i : Fin k, (D i).card :=
    Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin k => S₁ ≤ 4 * k * (D i).card) (fun i => (D i).card)
  have hlight_bound : 4 * k * (∑ i ∈ J_light, (D i).card) < k * S₁ := by
    have h1 : 4 * k * (∑ i ∈ J_light, (D i).card) = ∑ i ∈ J_light, 4 * k * (D i).card :=
      Finset.mul_sum J_light (fun i => (D i).card) (4 * k)
    have h2 : ∑ i ∈ J_light, 4 * k * (D i).card ≤ ∑ _i ∈ J_light, (S₁ - 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hlt : 4 * k * (D i).card < S₁ := not_le.mp (Finset.mem_filter.mp hi).2
      omega
    rw [Finset.sum_const, smul_eq_mul] at h2
    have hcard_le : J_light.card ≤ k := by
      simpa using Finset.card_le_univ J_light
    have h3 : J_light.card * (S₁ - 1) ≤ k * (S₁ - 1) :=
      Nat.mul_le_mul_right (S₁ - 1) hcard_le
    have h4 : k * (S₁ - 1) < k * S₁ :=
      Nat.mul_lt_mul_of_pos_left (by omega : S₁ - 1 < S₁) (by omega : 0 < k)
    omega
  have hheavy_sum : S₁ < 4 * (∑ i ∈ J, (D i).card) := by
    have htot : 2 * (k * S₁) ≤ 4 * k * (∑ i : Fin k, (D i).card) := by
      have hm := Nat.mul_le_mul_left (2 * k) hsum
      linarith
    have hsub : k * S₁ < k * (4 * (∑ i ∈ J, (D i).card)) := by
      have : 4 * k * (∑ i : Fin k, (D i).card) =
          k * (4 * (∑ i ∈ J, (D i).card)) + 4 * k * (∑ i ∈ J_light, (D i).card) := by
        rw [← hsplit]; ring
      omega
    exact (Nat.mul_lt_mul_left (by omega : 0 < k)).mp hsub
  have hJ_upper : ∑ i ∈ J, (D i).card ≤ J.card * Δ := by
    have h := Finset.sum_le_sum (s := J) (fun i _ => hupper i)
    rwa [Finset.sum_const, smul_eq_mul] at h
  have hr_bound : S₁ < 4 * Δ * J.card := by
    have : 4 * (∑ i ∈ J, (D i).card) ≤ 4 * (J.card * Δ) :=
      Nat.mul_le_mul_left 4 hJ_upper
    linarith
  let e : Fin J.card ≃ ↥J := induceFinEquiv J
  let D' : Fin J.card → Finset V := fun s => D (e s).1
  refine ⟨J.card, D', hr_bound, ?_, ?_⟩
  · intro s
    have hmem : (e s).1 ∈ J := (e s).2
    have hge : S₁ ≤ 4 * k * (D' s).card := (Finset.mem_filter.mp hmem).2
    have hne : (D' s).Nonempty := by
      refine Finset.card_pos.mp ?_
      by_contra h0
      have hc0 : (D' s).card = 0 := by omega
      rw [hc0, mul_zero] at hge
      omega
    exact ⟨hD_sub (e s).1, hne, hge⟩
  · intro s₁ s₂ hs12
    have hne_val : (e s₁).1 ≠ (e s₂).1 := fun heq =>
      hs12 (e.injective (Subtype.ext heq))
    exact hD_comp (e s₁).1 (e s₂).1 hne_val

/-- **Bonferroni Multi-Block Complete-Blockade vs. Double-Independence-Drop Amplification Theorem**:
In any single-forbidden `C_6`-free graph `G` (`InducedFree (cycleGraph 6) G`), let `u ≁ v` be a
non-edge in `U`, and let `I : Fin k → V` (`1 ≤ k`, `Function.Injective I`) be an independent probe
family inside `A = U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a)` (`∀ i ≠ j, I i ≁ I j`).
Let `B = U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)` and
`S₁ = ∑ i : Fin k, (B.filter (fun b => ¬ G.Adj b (I i))).card`, with `1 ≤ S₁` and per-vertex upper
bound `(B.filter (fun b => ¬ G.Adj b (I i))).card ≤ Δ`. Then **at least one** of the following holds:
1. **Multi-Block Complete-Blockade Amplification**: `B` contains an `r`-block complete blockade
   `D' : Fin r → Finset V` (`IsCompleteBlockade G D'`) with **`S₁ < 4 * Δ * r`** (`r ≤ subCliqueNum G U`)
   and **`S₁ ≤ 4 * k * (D' s).card`** for all `s : Fin r`.
2. **High-Mass Off-Diagonal Double-Independence Drop**: `2 ≤ k` and there exist `i ≠ j` in `Fin k`
   such that `W = B.filter (fun b => ¬ G.Adj b (I i) ∧ ¬ G.Adj b (I j))` satisfies
   **`S₁ ≤ 2 * (k * (k - 1)) * W.card`** and **`subIndepNum G W + 2 ≤ subIndepNum G U`**. -/
theorem bonferroni_multiBlock_completeBlockade_or_doubleIndepDrop_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} {u v : V} (hnot_uv : ¬ G.Adj u v)
    {k Δ : ℕ} (hk : 1 ≤ k) (I : Fin k → V) (hI_inj : Function.Injective I)
    (hI_A : ∀ i : Fin k, I i ∈ U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a))
    (hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j))
    (hS₁ : 1 ≤ ∑ i : Fin k,
      ((U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)).filter
        (fun b => ¬ G.Adj b (I i))).card)
    (hupper : ∀ i : Fin k,
      ((U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)).filter
        (fun b => ¬ G.Adj b (I i))).card ≤ Δ) :
    let B := U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)
    let S₁ := ∑ i : Fin k, (B.filter (fun b => ¬ G.Adj b (I i))).card
    (∃ (r : ℕ) (D' : Fin r → Finset V),
      S₁ < 4 * Δ * r ∧
      r ≤ subCliqueNum G U ∧
      (∀ s : Fin r, D' s ⊆ B ∧ (D' s).Nonempty ∧ S₁ ≤ 4 * k * (D' s).card) ∧
      IsCompleteBlockade G D') ∨
    (2 ≤ k ∧ ∃ i j : Fin k, i ≠ j ∧
      S₁ ≤ 2 * (k * (k - 1)) *
        (B.filter (fun b => ¬ G.Adj b (I i) ∧ ¬ G.Adj b (I j))).card ∧
      subIndepNum G (B.filter (fun b => ¬ G.Adj b (I i) ∧ ¬ G.Adj b (I j))) + 2 ≤
        subIndepNum G U) := by
  intro B S₁
  let D : Fin k → Finset V := fun i =>
    B.filter (fun b => ¬ G.Adj b (I i) ∧ ∀ j : Fin k, j ≠ i → G.Adj b (I j))
  have hD_comp : IsCompleteBlockade G D :=
    isCompleteBlockade_codegreeOne_fibers_of_nonedge_indepSet_of_inducedFree_cycleGraph_six
      hfree hnot_uv U I hI_A hI_ind
  have hbonf := bonferroni_nonedge_amplification_of_family G B I
  dsimp only at hbonf
  by_cases hfirst : S₁ ≤ 2 * ∑ i : Fin k, (D i).card
  · left
    have hD_upper : ∀ i : Fin k, (D i).card ≤ Δ := by
      intro i
      refine (Finset.card_le_card ?_).trans (hupper i)
      intro b hb
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2.1⟩
    obtain ⟨r, D', hr_bound, hD'_props, hD'_comp⟩ :=
      exists_heavy_subBlockade_of_sum_le_and_upper hk hS₁
        (fun i => Finset.filter_subset _ B) hD_comp hfirst hD_upper
    have hr_le_cl : r ≤ subCliqueNum G U := by
      have hsum_cl := sum_subCliqueNum_le_of_isCompleteBlockade
        (U := U) (fun s => (hD'_props s).1.trans (Finset.filter_subset _ U)) hD'_comp
      have h1_sum : r ≤ ∑ s : Fin r, subCliqueNum G (D' s) := by
        have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
          (fun s _ => one_le_subCliqueNum (G := G) (hD'_props s).2.1)
        simpa using h
      exact h1_sum.trans hsum_cl
    exact ⟨r, D', hr_bound, hr_le_cl, hD'_props, hD'_comp⟩
  · right
    let W_pair : Fin k × Fin k → Finset V := fun p =>
      B.filter (fun b => ¬ G.Adj b (I p.1) ∧ ¬ G.Adj b (I p.2))
    have hsecond : S₁ ≤ 2 * ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, (W_pair p).card := by
      dsimp only [S₁, D, W_pair] at hbonf hfirst ⊢
      omega
    have hoff_ne : (Finset.univ : Finset (Fin k)).offDiag.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty, mul_zero] at hsecond
      dsimp only [S₁, B] at hsecond
      omega
    obtain ⟨p₀, hp₀_mem⟩ := hoff_ne
    have hp₀_ne : p₀.1 ≠ p₀.2 := (Finset.mem_offDiag.mp hp₀_mem).2.2
    have hk2 : 2 ≤ k := by
      by_contra hlt2
      have hk1 : k = 1 := by omega
      subst hk1
      exact hp₀_ne (Subsingleton.elim _ _)
    have hoff_card : (Finset.univ : Finset (Fin k)).offDiag.card = k * (k - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      rcases k with _ | k'
      · omega
      · rw [Nat.mul_succ, Nat.add_sub_cancel]; rfl
    -- Pigeonhole over `(Finset.univ : Finset (Fin k)).offDiag`
    obtain ⟨p_max, hp_mem, hp_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin k)).offDiag
        (fun p => (W_pair p).card) ⟨p₀, hp₀_mem⟩
    have hsum_le_max : ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, (W_pair p).card ≤
        (k * (k - 1)) * (W_pair p_max).card := by
      have h := Finset.sum_le_sum (fun p hp => hp_max p hp)
      rwa [Finset.sum_const, smul_eq_mul, hoff_card] at h
    have hS₁_le_max : S₁ ≤ 2 * (k * (k - 1)) * (W_pair p_max).card := by
      calc
        S₁ ≤ 2 * ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag, (W_pair p).card := hsecond
        _ ≤ 2 * ((k * (k - 1)) * (W_pair p_max).card) := Nat.mul_le_mul_left 2 hsum_le_max
        _ = 2 * (k * (k - 1)) * (W_pair p_max).card := by ring
    have hij_ne : p_max.1 ≠ p_max.2 := (Finset.mem_offDiag.mp hp_mem).2.2
    have hIi_ne : I p_max.1 ≠ I p_max.2 := fun heq => hij_ne (hI_inj heq)
    obtain ⟨hIiU, _, _, huIi, _⟩ := Finset.mem_filter.mp (hI_A p_max.1)
    obtain ⟨hIjU, _, _, huIj, _⟩ := Finset.mem_filter.mp (hI_A p_max.2)
    have hW_sub : W_pair p_max ⊆ U.filter (fun z =>
        z ≠ I p_max.1 ∧ z ≠ I p_max.2 ∧ ¬ G.Adj (I p_max.1) z ∧ ¬ G.Adj (I p_max.2) z) := by
      intro z hz
      obtain ⟨hzB, h1, h2⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzU, _, _, huz, _⟩ := Finset.mem_filter.mp hzB
      exact Finset.mem_filter.mpr
        ⟨hzU, ⟨fun heq => huIi (heq ▸ huz), fun heq => huIj (heq ▸ huz),
          fun h => h1 h.symm, fun h => h2 h.symm⟩⟩
    have hdrop2 : subIndepNum G (W_pair p_max) + 2 ≤ subIndepNum G U :=
      (Nat.add_le_add_right (subIndepNum_mono hW_sub) 2).trans
        (subIndepNum_add_two_le_of_common_nonneighbors_nonedge G
          hIiU hIjU hIi_ne (hI_ind p_max.1 p_max.2 hij_ne))
    exact ⟨hk2, p_max.1, p_max.2, hij_ne, hS₁_le_max, hdrop2⟩

/-! ## Part 2: Two-Stage Non-Neighborhood / 3-Prism Neighborhood Density Amplification -/

/-- **Two-Stage Co-Sparsity Density Amplification Theorem**:
For any graph `G`, nonempty subset `U`, and intermediate density parameters `0 < p`, `0 < q`:
1. **Stage-1 Co-Sparse Clique**: `U` contains a clique `C ⊆ U` of size
   `min (|U| / 2) (1 / (8 * p)) ≤ |C|`, **or**
2. **Stage-2 Amplified Co-Sparse Clique**: `U` contains a high-non-degree pivot `u ∈ U` whose
   non-neighborhood `M_u` (`p * |U| ≤ |M_u|`) contains a clique `C ⊆ U` of amplified size
   `min (p * |U| / 2) (1 / (8 * q)) ≤ |C|` (at `q = p²`, boosting `1 / (8 p)` to `1 / (8 p²)`), **or**
3. **Dense Common Non-Neighborhood (`p * q * |U| ≤ |M_{u,v}|`)**: there exists a non-edge `u ≁ v`
   in `U` (`u ≠ v`, `¬ G.Adj u v`) whose common non-neighborhood
   `M_{u,v} = U.filter (fun w => u ≠ w ∧ v ≠ w ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w)` satisfies
   `(p * q) * |U| ≤ |M_{u,v}|` and `subIndepNum G M_{u,v} + 2 ≤ subIndepNum G U`, and **either**
   `M_{u,v}` itself is a clique (giving `(p * q) * |U| ≤ subCliqueNum G U`) **or** `4 ≤ subIndepNum G U`. -/
theorem two_stage_coSparse_clique_or_dense_nonedge_triple
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hU : U.Nonempty) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∃ C ⊆ U, G.IsClique (C : Set V) ∧
      min ((U.card : ℝ) / 2) (1 / (8 * p)) ≤ (C.card : ℝ)) ∨
    (∃ C ⊆ U, G.IsClique (C : Set V) ∧
      min ((p * (U.card : ℝ)) / 2) (1 / (8 * q)) ≤ (C.card : ℝ)) ∨
    (∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ ¬ G.Adj u v ∧
      let M_uv := U.filter (fun w => u ≠ w ∧ v ≠ w ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w)
      (p * q) * (U.card : ℝ) ≤ (M_uv.card : ℝ) ∧
      subIndepNum G M_uv + 2 ≤ subIndepNum G U ∧
      ((G.IsClique (M_uv : Set V) ∧ (p * q) * (U.card : ℝ) ≤ (subCliqueNum G U : ℝ)) ∨
       4 ≤ subIndepNum G U)) := by
  rcases coSparse_clique_or_high_nondeg_dichotomy G hU hp with
    hcl1 | ⟨u, huU, hu_deg, _⟩
  · exact Or.inl hcl1
  · let M_u := U.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
    have hMu_pos_r : (0 : ℝ) < (M_u.card : ℝ) := lt_of_lt_of_le (by positivity) hu_deg
    have hMu_ne : M_u.Nonempty := Finset.card_pos.mp (by exact_mod_cast hMu_pos_r)
    rcases coSparse_clique_or_high_nondeg_dichotomy G hMu_ne hq with
      ⟨C, hCMu, hC_cl, hC_min⟩ | ⟨v, hvMu, hv_deg, hv_cases⟩
    · refine Or.inr (Or.inl ⟨C, hCMu.trans (Finset.filter_subset _ U), hC_cl, ?_⟩)
      exact (min_le_min (by linarith) le_rfl).trans hC_min
    · right; right
      obtain ⟨hvU, huv_ne, hnot_uv⟩ := Finset.mem_filter.mp hvMu
      let M_uv := U.filter (fun w => u ≠ w ∧ v ≠ w ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w)
      have hMuv_eq : M_u.filter (fun w => v ≠ w ∧ ¬ G.Adj v w) = M_uv := by
        ext w
        simp only [M_u, M_uv, Finset.mem_filter]
        tauto
      rw [hMuv_eq] at hv_deg hv_cases
      have hpq_le : (p * q) * (U.card : ℝ) ≤ (M_uv.card : ℝ) := by
        calc
          (p * q) * (U.card : ℝ) = q * (p * (U.card : ℝ)) := by ring
          _ ≤ q * (M_u.card : ℝ) := mul_le_mul_of_nonneg_left hu_deg hq.le
          _ ≤ (M_uv.card : ℝ) := hv_deg
      have hMuv_sub : M_uv ⊆ U.filter (fun z => z ≠ u ∧ z ≠ v ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z) := by
        intro z hz
        obtain ⟨hzU, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzU, h1.symm, h2.symm, h3, h4⟩
      have hdrop2 : subIndepNum G M_uv + 2 ≤ subIndepNum G U :=
        (Nat.add_le_add_right (subIndepNum_mono hMuv_sub) 2).trans
          (subIndepNum_add_two_le_of_common_nonneighbors_nonedge G huU hvU huv_ne hnot_uv)
      refine ⟨u, huU, v, hvU, huv_ne, hnot_uv, hpq_le, hdrop2, ?_⟩
      rcases hv_cases with ⟨hcl_Muv, _⟩ |
          ⟨w₁, hw₁M, w₂, hw₂M, hvw₁, hvw₂, hne12, hnot_vw₁, hnot_vw₂, hnot12, _⟩
      · left
        have hle : (M_uv.card : ℝ) ≤ (subCliqueNum G U : ℝ) := by
          exact_mod_cast card_le_subCliqueNum_of_subset (Finset.filter_subset _ U) hcl_Muv
        exact ⟨hcl_Muv, hpq_le.trans hle⟩
      · right
        -- `{w₁, w₂} ⊆ M_uv` is a 2-independent set, so `2 ≤ subIndepNum G M_uv`, hence `4 ≤ subIndepNum G U`!
        have hw12_sub : ({w₁, w₂} : Finset V) ⊆ M_uv := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hw₁M).1,
               (Finset.mem_filter.mp hw₁M).2.1,
               hvw₁,
               (Finset.mem_filter.mp hw₁M).2.2,
               hnot_vw₁⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hw₂M).1,
               (Finset.mem_filter.mp hw₂M).2.1,
               hvw₂,
               (Finset.mem_filter.mp hw₂M).2.2,
               hnot_vw₂⟩
        have hw12_ind : G.IsIndepSet (({w₁, w₂} : Finset V) : Set V) := by
          intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact hnot12
          · exact fun h => hnot12 h.symm
          · exact (hab rfl).elim
        have h2_le_Muv : 2 ≤ subIndepNum G M_uv := by
          have hle := card_le_subIndepNum_of_subset hw12_sub hw12_ind
          rwa [Finset.card_pair hne12] at hle
        omega

/-! ## Part 3: Continuous-Potential `(K^c · ρ^E = 1)` Multiplicative-`α`-Drop Closure Engine -/

/-- **Continuous-Potential `(K^c · ρ^E = 1)` Complete-Pair & Multiplicative-`α`-Drop Potential Bound**:
Let `K ≥ 2`, `M₁ ≥ 3`, `γ > 0`, and `0 < ρ < 1`. Set
`c = min (min γ (1 / 3)) (Real.log 2 / Real.log K)` and `E = (c * Real.log K) / (- Real.log ρ)`.
If every subset `W ⊆ U₀` with `M₁ ≤ W.card` and `3 ≤ subIndepNum G W` satisfies **at least one** of:
1. `(W.card : ℝ) ^ γ ≤ (subCliqueNum G W : ℝ)`,
2. `W` admits a `(1 / K)`-linear complete pair (`W.card ≤ K * X.card`, `W.card ≤ K * Y.card`,
   `IsCompletePair G X Y`), or
3. `W` admits a `(1 / K)`-linear **multiplicative independence-drop** subset `Z ⊆ W`
   (`W.card ≤ K * Z.card` and `(subIndepNum G Z : ℝ) ≤ ρ * (subIndepNum G W : ℝ)`),
then **every** nonempty `W ⊆ U₀` satisfies
`(W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ)`. -/
theorem subCliqueNum_rpow_of_completePair_or_mulIndepDrop
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {K M₁ : ℕ} (hK : 2 ≤ K) (hM₁ : 3 ≤ M₁)
    {γ ρ : ℝ} (hγ : 0 < γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {U₀ : Finset V}
    (hdich : ∀ W ⊆ U₀, M₁ ≤ W.card → 3 ≤ subIndepNum G W →
      (W.card : ℝ) ^ γ ≤ (subCliqueNum G W : ℝ) ∨
      (∃ X ⊆ W, ∃ Y ⊆ W, W.card ≤ K * X.card ∧ W.card ≤ K * Y.card ∧ IsCompletePair G X Y) ∨
      (∃ Z ⊆ W, W.card ≤ K * Z.card ∧ (subIndepNum G Z : ℝ) ≤ ρ * (subIndepNum G W : ℝ))) :
    let c : ℝ := min (min γ (1 / 3)) (Real.log 2 / Real.log (K : ℝ))
    let E : ℝ := (c * Real.log (K : ℝ)) / (- Real.log ρ)
    ∀ {W : Finset V}, W ⊆ U₀ → W.Nonempty →
      (W.card : ℝ) ^ c ≤
        (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
  intro c E
  have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK_gt1
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hneg_logρ_pos : 0 < - Real.log ρ := neg_pos.mpr hlogρ_neg
  have hc_pos : 0 < c :=
    lt_min (lt_min hγ (by norm_num)) (div_pos (Real.log_pos (by norm_num)) hlogK_pos)
  have hE_pos : 0 < E := div_pos (mul_pos hc_pos hlogK_pos) hneg_logρ_pos
  have hM₁_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁)
  have hM₁c_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) ^ c := Real.one_le_rpow hM₁_ge1 hc_pos.le
  have hKc_le2 : (K : ℝ) ^ c ≤ 2 := by
    calc
      (K : ℝ) ^ c ≤ (K : ℝ) ^ (Real.log 2 / Real.log (K : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hK_gt1.le (min_le_right _ _)
      _ = 2 := by
        rw [Real.rpow_def_of_pos (by positivity),
          mul_div_cancel₀ _ hlogK_pos.ne', Real.exp_log (by norm_num)]
  have hKρ : (K : ℝ) ^ c * ρ ^ E = 1 := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < K),
        Real.rpow_def_of_pos hρ0, ← Real.exp_add]
    have hlogρ_ne : Real.log ρ ≠ 0 := hlogρ_neg.ne
    have hcancel : Real.log (K : ℝ) * c + Real.log ρ * E = 0 := by
      dsimp only [E]
      field_simp [hlogρ_ne]
      ring
    rw [hcancel, Real.exp_zero]
  have hmain : ∀ (k : ℕ) (W : Finset V), W.card = k → W ⊆ U₀ → W.Nonempty →
      (W.card : ℝ) ^ c ≤
        (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro W hw hWU₀ hW_ne
      have h1_le_ind : (1 : ℝ) ≤ (subIndepNum G W : ℝ) := by
        exact_mod_cast one_le_subIndepNum hW_ne
      have h1_le_indE : (1 : ℝ) ≤ (subIndepNum G W : ℝ) ^ E :=
        Real.one_le_rpow h1_le_ind hE_pos.le
      have h1_le_pot : (1 : ℝ) ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E :=
        one_le_mul_of_one_le_of_one_le hM₁c_ge1 h1_le_indE
      by_cases hlarge : M₁ ≤ W.card
      · by_cases hα3 : 3 ≤ subIndepNum G W
        · rcases hdich W hWU₀ hlarge hα3 with
            hcl_base | ⟨X, hXW, Y, hYW, hWX, hWY, hcomp⟩ | ⟨Z, hZW, hWZ, hZρ⟩
          · -- Direct polynomial-clique base case
            have hW_ge1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW_ne.card_pos
            have hc_le_γ : c ≤ γ := (min_le_left _ _).trans (min_le_left _ _)
            calc
              (W.card : ℝ) ^ c ≤ (W.card : ℝ) ^ γ :=
                Real.rpow_le_rpow_of_exponent_le hW_ge1 hc_le_γ
              _ ≤ (subCliqueNum G W : ℝ) := hcl_base
              _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
                nlinarith [Nat.cast_nonneg (α := ℝ) (subCliqueNum G W)]
          · -- Binary `(1 / K)`-complete-pair step
            have hX_pos : 0 < X.card := by
              by_contra h0; have hx0 : X.card = 0 := by omega
              rw [hx0, mul_zero] at hWX; omega
            have hY_pos : 0 < Y.card := by
              by_contra h0; have hy0 : Y.card = 0 := by omega
              rw [hy0, mul_zero] at hWY; omega
            have hXY_sum : X.card + Y.card ≤ W.card := by
              rw [← Finset.card_union_of_disjoint hcomp.1]
              exact Finset.card_le_card (Finset.union_subset hXW hYW)
            have ihX := ih X.card (by omega) X rfl (hXW.trans hWU₀) (Finset.card_pos.mp hX_pos)
            have ihY := ih Y.card (by omega) Y rfl (hYW.trans hWU₀) (Finset.card_pos.mp hY_pos)
            have hindX : (subIndepNum G X : ℝ) ^ E ≤ (subIndepNum G W : ℝ) ^ E :=
              Real.rpow_le_rpow (Nat.cast_nonneg _)
                (by exact_mod_cast subIndepNum_mono hXW) hE_pos.le
            have hindY : (subIndepNum G Y : ℝ) ^ E ≤ (subIndepNum G W : ℝ) ^ E :=
              Real.rpow_le_rpow (Nat.cast_nonneg _)
                (by exact_mod_cast subIndepNum_mono hYW) hE_pos.le
            have hsup : subCliqueNum G X + subCliqueNum G Y ≤ subCliqueNum G W := by
              obtain ⟨CX, hCX, hCX_cl, hCX_eq⟩ := exists_isClique_card_eq_subCliqueNum G X
              obtain ⟨CY, hCY, hCY_cl, hCY_eq⟩ := exists_isClique_card_eq_subCliqueNum G Y
              have hdisj_C : Disjoint CX CY := hcomp.1.mono hCX hCY
              have hunion_W : CX ∪ CY ⊆ W :=
                Finset.union_subset (hCX.trans hXW) (hCY.trans hYW)
              have hunion_cl : G.IsClique ((CX ∪ CY : Finset V) : Set V) := by
                intro u₁ hu₁ u₂ hu₂ hne12
                simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu₁ hu₂
                rcases hu₁ with hu₁X | hu₁Y <;> rcases hu₂ with hu₂X | hu₂Y
                · exact hCX_cl hu₁X hu₂X hne12
                · exact hcomp.2 u₁ (hCX hu₁X) u₂ (hCY hu₂Y)
                · exact (hcomp.2 u₂ (hCX hu₂X) u₁ (hCY hu₁Y)).symm
                · exact hCY_cl hu₁Y hu₂Y hne12
              have hle := card_le_subCliqueNum_of_subset hunion_W hunion_cl
              rwa [Finset.card_union_of_disjoint hdisj_C, hCX_eq, hCY_eq] at hle
            have hsup_r :
                (subCliqueNum G X : ℝ) + (subCliqueNum G Y : ℝ) ≤ (subCliqueNum G W : ℝ) := by
              exact_mod_cast hsup
            have hWc_le_KX : (W.card : ℝ) ^ c ≤ (K : ℝ) ^ c * (X.card : ℝ) ^ c := by
              have hr : (W.card : ℝ) ≤ (K : ℝ) * (X.card : ℝ) := by exact_mod_cast hWX
              calc
                (W.card : ℝ) ^ c ≤ ((K : ℝ) * (X.card : ℝ)) ^ c :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hr hc_pos.le
                _ = (K : ℝ) ^ c * (X.card : ℝ) ^ c :=
                  Real.mul_rpow (Nat.cast_nonneg K) (Nat.cast_nonneg X.card)
            have hWc_le_KY : (W.card : ℝ) ^ c ≤ (K : ℝ) ^ c * (Y.card : ℝ) ^ c := by
              have hr : (W.card : ℝ) ≤ (K : ℝ) * (Y.card : ℝ) := by exact_mod_cast hWY
              calc
                (W.card : ℝ) ^ c ≤ ((K : ℝ) * (Y.card : ℝ)) ^ c :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hr hc_pos.le
                _ = (K : ℝ) ^ c * (Y.card : ℝ) ^ c :=
                  Real.mul_rpow (Nat.cast_nonneg K) (Nat.cast_nonneg Y.card)
            have hsum_ge : (W.card : ℝ) ^ c ≤ (X.card : ℝ) ^ c + (Y.card : ℝ) ^ c := by
              nlinarith [Real.rpow_nonneg (Nat.cast_nonneg X.card) c,
                Real.rpow_nonneg (Nat.cast_nonneg Y.card) c]
            have ihX' : (X.card : ℝ) ^ c ≤
                (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G X : ℝ) :=
              ihX.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hindX (by positivity)) (Nat.cast_nonneg _))
            have ihY' : (Y.card : ℝ) ^ c ≤
                (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G Y : ℝ) :=
              ihY.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hindY (by positivity)) (Nat.cast_nonneg _))
            calc
              (W.card : ℝ) ^ c ≤ (X.card : ℝ) ^ c + (Y.card : ℝ) ^ c := hsum_ge
              _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E *
                    ((subCliqueNum G X : ℝ) + (subCliqueNum G Y : ℝ)) := by linarith
              _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) :=
                mul_le_mul_of_nonneg_left hsup_r (by positivity)
          · -- Unary `(1 / K)`-multiplicative `α`-drop step (`K^c * ρ^E = 1`)
            have hZ_pos : 0 < Z.card := by
              by_contra h0; have hz0 : Z.card = 0 := by omega
              rw [hz0, mul_zero] at hWZ; omega
            have hZ_lt_W : Z.card < W.card := by
              have hle : Z.card ≤ W.card := Finset.card_le_card hZW
              rcases eq_or_lt_of_le hle with heq | hlt
              · exfalso
                have hZW_eq : Z = W := Finset.eq_of_subset_of_card_le hZW heq.symm.le
                rw [hZW_eq] at hZρ
                nlinarith
              · exact hlt
            have ihZ := ih Z.card (by omega) Z rfl (hZW.trans hWU₀) (Finset.card_pos.mp hZ_pos)
            have hZρ_E : (subIndepNum G Z : ℝ) ^ E ≤ ρ ^ E * (subIndepNum G W : ℝ) ^ E := by
              calc
                (subIndepNum G Z : ℝ) ^ E ≤ (ρ * (subIndepNum G W : ℝ)) ^ E :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hZρ hE_pos.le
                _ = ρ ^ E * (subIndepNum G W : ℝ) ^ E :=
                  Real.mul_rpow hρ0.le (Nat.cast_nonneg _)
            have hcl_Z : (subCliqueNum G Z : ℝ) ≤ (subCliqueNum G W : ℝ) := by
              exact_mod_cast subCliqueNum_mono hZW
            have hWc_le_KZ : (W.card : ℝ) ^ c ≤ (K : ℝ) ^ c * (Z.card : ℝ) ^ c := by
              have hr : (W.card : ℝ) ≤ (K : ℝ) * (Z.card : ℝ) := by exact_mod_cast hWZ
              calc
                (W.card : ℝ) ^ c ≤ ((K : ℝ) * (Z.card : ℝ)) ^ c :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hr hc_pos.le
                _ = (K : ℝ) ^ c * (Z.card : ℝ) ^ c :=
                  Real.mul_rpow (Nat.cast_nonneg K) (Nat.cast_nonneg Z.card)
            calc
              (W.card : ℝ) ^ c ≤ (K : ℝ) ^ c * (Z.card : ℝ) ^ c := hWc_le_KZ
              _ ≤ (K : ℝ) ^ c *
                    ((M₁ : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E * (subCliqueNum G Z : ℝ)) :=
                mul_le_mul_of_nonneg_left ihZ (by positivity)
              _ ≤ (K : ℝ) ^ c *
                    ((M₁ : ℝ) ^ c * (ρ ^ E * (subIndepNum G W : ℝ) ^ E) *
                      (subCliqueNum G W : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul (mul_le_mul_of_nonneg_left hZρ_E (by positivity))
                  hcl_Z (Nat.cast_nonneg _) (by positivity)
              _ = ((K : ℝ) ^ c * ρ ^ E) *
                    ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ)) := by
                ring
              _ = (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
                rw [hKρ, one_mul]
        · -- Co-triangle-free base case (`subIndepNum G W ≤ 2` and `3 ≤ M₁ ≤ W.card`)
          have hα2 : subIndepNum G W ≤ 2 := by omega
          have hcotri := two_mul_card_le_subCliqueNum_of_subIndepNum_le_two G hα2
          have hw_ge2 : 2 ≤ subCliqueNum G W := by
            have h6 : 6 ≤ subCliqueNum G W * (subCliqueNum G W + 3) := by omega
            by_contra hlt2
            have h01 : subCliqueNum G W = 0 ∨ subCliqueNum G W = 1 := by omega
            rcases h01 with h0 | h1
            · rw [h0] at h6; omega
            · rw [h1] at h6; omega
          have hW_le_w3 : W.card ≤ (subCliqueNum G W) ^ 3 := by
            have hw_sq : 4 ≤ subCliqueNum G W * subCliqueNum G W :=
              Nat.mul_le_mul hw_ge2 hw_ge2
            have hcube : subCliqueNum G W * (subCliqueNum G W + 3) ≤
                2 * (subCliqueNum G W) ^ 3 := by
              rw [pow_three]
              nlinarith
            omega
          have hr_cube : (W.card : ℝ) ≤ (subCliqueNum G W : ℝ) ^ (3 : ℝ) := by
            have hnat : (W.card : ℝ) ≤ (subCliqueNum G W : ℝ) ^ (3 : ℕ) := by
              exact_mod_cast hW_le_w3
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact hnat
          have hw_rpow : (W.card : ℝ) ^ (1 / 3 : ℝ) ≤ (subCliqueNum G W : ℝ) := by
            have hrp := Real.rpow_le_rpow (Nat.cast_nonneg _) hr_cube (by norm_num : (0 : ℝ) ≤ 1 / 3)
            rw [← Real.rpow_mul (Nat.cast_nonneg (subCliqueNum G W))] at hrp
            norm_num at hrp
            exact hrp
          have hW_ge1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW_ne.card_pos
          have hc_le_13 : c ≤ 1 / 3 := (min_le_left _ _).trans (min_le_right _ _)
          calc
            (W.card : ℝ) ^ c ≤ (W.card : ℝ) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hW_ge1 hc_le_13
            _ ≤ (subCliqueNum G W : ℝ) := hw_rpow
            _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) (subCliqueNum G W)]
      · -- Small leaf (`W.card < M₁`)
        have hW_le_M₁ : (W.card : ℝ) ≤ (M₁ : ℝ) := by
          have : W.card ≤ M₁ := (not_le.mp hlarge).le
          exact_mod_cast this
        have h1_le_cl : (1 : ℝ) ≤ (subCliqueNum G W : ℝ) := by
          exact_mod_cast one_le_subCliqueNum hW_ne
        have h1_le_prod : (1 : ℝ) ≤ (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) :=
          one_le_mul_of_one_le_of_one_le h1_le_indE h1_le_cl
        calc
          (W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hW_le_M₁ hc_pos.le
          _ ≤ (M₁ : ℝ) ^ c * ((subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ)) := by
            nlinarith [Real.rpow_nonneg (Nat.cast_nonneg M₁) c]
          _ = (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by ring
  exact fun {W} hWU₀ hW_ne => hmain W.card W rfl hWU₀ hW_ne

/-- **Unconditional Closure of `HasErdosHajnalProperty (cycleGraph 6)` from Arbitrary-Scale Complete Pairs or Multiplicative `α`-Drops**:
If there exist constants `K ≥ 2`, `M₁ ≥ 3`, `γ > 0`, and `0 < ρ < 1` (for instance `ρ = 999 / 1000`
and `K = 10 ^ 100`) such that on the `(1 / K)`-pure-pair-free `P_4 ∧ 2K_2 ∧ C_4` high-density core
`H` (`(H.indepNum : ℝ) ≤ (m : ℝ) ^ δ` at `δ = min (1 / 4) (c / (2 * E))`), every subset `W` with
`M₁ ≤ W.card` and `3 ≤ subIndepNum H W` admits either a polynomial clique `W.card ^ γ ≤ subCliqueNum H W`,
a `(1 / K)`-linear complete pair, or a `(1 / K)`-linear **multiplicative independence-drop**
`(subIndepNum H Z : ℝ) ≤ ρ * (subIndepNum H W : ℝ)`, then **`HasErdosHajnalProperty (cycleGraph 6)`
holds unconditionally for all finite graphs**. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_completePair_or_mulIndepDrop
    {K M₁ : ℕ} (hK : 2 ≤ K) (hM₁ : 3 ≤ M₁)
    {γ ρ : ℝ} (hγ : 0 < γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hdich :
      let c : ℝ := min (min γ (1 / 3)) (Real.log 2 / Real.log (K : ℝ))
      let E : ℝ := (c * Real.log (K : ℝ)) / (- Real.log ρ)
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
          (W.card : ℝ) ^ γ ≤ (subCliqueNum H W : ℝ) ∨
          (∃ X ⊆ W, ∃ Y ⊆ W, W.card ≤ K * X.card ∧ W.card ≤ K * Y.card ∧ IsCompletePair H X Y) ∨
          (∃ Z ⊆ W, W.card ≤ K * Z.card ∧
            (subIndepNum H Z : ℝ) ≤ ρ * (subIndepNum H W : ℝ))) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  let c : ℝ := min (min γ (1 / 3)) (Real.log 2 / Real.log (K : ℝ))
  let E : ℝ := (c * Real.log (K : ℝ)) / (- Real.log ρ)
  let δ : ℝ := min (1 / 4) (c / (2 * E))
  have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK_gt1
  have hneg_logρ_pos : 0 < - Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  have hc_pos : 0 < c :=
    lt_min (lt_min hγ (by norm_num)) (div_pos (Real.log_pos (by norm_num)) hlogK_pos)
  have hE_pos : 0 < E := div_pos (mul_pos hc_pos hlogK_pos) hneg_logρ_pos
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hc_pos (by positivity))
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let d_nat : ℕ := Nat.ceil (4 / c) + 1
  have hd_pos : (0 : ℝ) < (d_nat : ℝ) := by dsimp only [d_nat]; positivity
  have h4c_le : 4 / c ≤ (d_nat : ℝ) := by
    have h1 : 4 / c ≤ (Nat.ceil (4 / c) : ℝ) := Nat.le_ceil (4 / c)
    dsimp only [d_nat]
    push_cast
    linarith
  let M₀ : ℕ := M₁ ^ d_nat + 2
  refine hasErdosHajnalProperty_cycleGraph_six_of_arbitraryScale_purePairFree_core
    hK hδ_pos hδ_lt (by positivity : 0 < c / 4) (M₀ := M₀) ?_
  intro m H _ hM₀_le hfreeH hindH hnopureH hp4H h2k2H hc4H
  have hm_ge1 : 1 ≤ m := by dsimp only [M₀] at hM₀_le; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  have hm_r_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
  have hpot := subCliqueNum_rpow_of_completePair_or_mulIndepDrop
    H hK hM₁ hγ hρ0 hρ1 (U₀ := (Finset.univ : Finset (Fin m)))
    (fun W _ hW_M₁ hW_α3 => hdich m hm_ge1 H hfreeH hindH hnopureH hp4H h2k2H hc4H W hW_M₁ hW_α3)
    (W := Finset.univ) (Finset.Subset.refl _)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  rw [Finset.card_univ, Fintype.card_fin] at hpot
  -- Bound `(M₁ : ℝ) ^ c ≤ (m : ℝ) ^ (c / 4)`
  have hM₁c_le : (M₁ : ℝ) ^ c ≤ (m : ℝ) ^ (c / 4) := by
    have hM₁_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁)
    have hc_le1 : c ≤ 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num)
    have h1 : (M₁ : ℝ) ^ c ≤ (M₁ : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM₁_ge1 hc_le1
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
  -- Bound `(subIndepNum H Finset.univ : ℝ) ^ E ≤ (m : ℝ) ^ (c / 2)`
  have hindE_le : (subIndepNum H Finset.univ : ℝ) ^ E ≤ (m : ℝ) ^ (c / 2) := by
    have h1 : (subIndepNum H Finset.univ : ℝ) ≤ (m : ℝ) ^ δ :=
      (by exact_mod_cast subIndepNum_le_indepNum H Finset.univ :
        (subIndepNum H Finset.univ : ℝ) ≤ (H.indepNum : ℝ)).trans hindH
    have h2 : (subIndepNum H Finset.univ : ℝ) ^ E ≤ ((m : ℝ) ^ δ) ^ E :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hE_pos.le
    have h3 : ((m : ℝ) ^ δ) ^ E = (m : ℝ) ^ (δ * E) :=
      (Real.rpow_mul hm_pos.le δ E).symm
    have hδE_le : δ * E ≤ c / 2 := by
      have hmin : δ ≤ c / (2 * E) := min_le_right _ _
      have := mul_le_mul_of_nonneg_right hmin hE_pos.le
      field_simp [hE_pos.ne'] at this ⊢
      linarith
    exact (h3 ▸ h2).trans (Real.rpow_le_rpow_of_exponent_le hm_r_ge1 hδE_le)
  have hcl_le : (subCliqueNum H Finset.univ : ℝ) ≤ (H.cliqueNum : ℝ) := by
    exact_mod_cast subCliqueNum_le_cliqueNum H Finset.univ
  have hcomb : (m : ℝ) ^ c ≤
      ((m : ℝ) ^ (c / 4) * (m : ℝ) ^ (c / 2)) * (H.cliqueNum : ℝ) := by
    refine hpot.trans ?_
    exact mul_le_mul (mul_le_mul hM₁c_le hindE_le (by positivity) (by positivity))
      hcl_le (Nat.cast_nonneg _) (by positivity)
  have hsplit_c : (m : ℝ) ^ c = ((m : ℝ) ^ (c / 4) * (m : ℝ) ^ (c / 2)) * (m : ℝ) ^ (c / 4) := by
    rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
    congr 1
    ring
  have hfactor_pos : (0 : ℝ) < (m : ℝ) ^ (c / 4) * (m : ℝ) ^ (c / 2) := by positivity
  have hcl_ge : (m : ℝ) ^ (c / 4) ≤ (H.cliqueNum : ℝ) :=
    le_of_mul_le_mul_left (hsplit_c ▸ hcomb) hfactor_pos
  exact hcl_ge.trans (by exact_mod_cast le_max_left H.cliqueNum H.indepNum)

end TruthMines.ErdosHajnal
