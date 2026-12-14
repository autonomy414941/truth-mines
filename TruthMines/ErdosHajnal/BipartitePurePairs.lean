/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Fintype.Pi
public import TruthMines.ErdosHajnal.C6Structure

/-!
# Bipartite VC-Dimension Packing, Ultra-Homogeneity, and Polynomial Pure Pairs for Single-Forbidden `C_6`

This module bridges the single-forbidden `C_6` (`cycleGraph 6`) bipartite crown / VC-dimension `≤ 2`
obstruction (`not_isShatteredBy_of_inducedFree_cycleGraph_six` in `C6Structure.lean`) to explicit
quantitative `ε`-ultra-homogeneous pairs and **asymmetric polynomial-by-linear pure pairs**:

1. **Sauer–Shelah Trace Bound for Graph Neighborhoods**
   (`card_traces_le_sum_choose_of_not_isShatteredBy`): if no subset of `B₀` of size `≥ d + 1` is
   shattered by `P`, then the number of distinct neighborhood traces `{b ∈ B₀ | G.Adj a b}` for
   `a ∈ P` is at most `∑ k ∈ Iic d, m.choose k` whenever `B₀.card ≤ m`.
2. **Haussler-Type `L¹` Packing Bound via `m`-Tuple Double Counting**
   (`card_packing_le_two_mul_sum_choose`, `card_packing_le_of_not_isShatteredBy_three`):
   if `P ⊆ A` is `δ`-separated in symmetric-difference distance across `B` and no `3`-subset of `B`
   is shattered by `A`, then `(P.card : ℝ) ≤ 5200 / δ ^ 4` for all `0 < δ < 1`.
3. **`ε`-Ultra-Homogeneous Linear-by-Linear Bipartite Decomposition**
   (`exists_epsPurePair_of_not_isShatteredBy_three`,
   `exists_epsPurePair_of_indepSet_of_inducedFree_cycleGraph_six`):
   between any two nonempty disjoint independent sets `A, B` in a single-forbidden induced-`C_6`-free
   graph `G` (requiring **only** `InducedFree (cycleGraph 6) G`), for every `0 < ε < 1` there exist
   `A₁ ⊆ A` with `(ε ^ 4 / 83200) * |A| ≤ |A₁|` and `B₁ ⊆ B` with `|B| / 2 ≤ |B₁|` that are
   `ε`-complete or `ε`-anticomplete from `A₁` into `B₁`.
4. **Asymmetric Polynomial-by-Linear Exact Pure-Pair Theorem**
   (`exists_purePair_of_not_isShatteredBy_three`,
   `exists_purePair_of_indepSet_of_inducedFree_cycleGraph_six`,
   `exists_linearLeft_purePair_of_indepSet_of_inducedFree_cycleGraph_six`,
   `exists_purePair_of_clique_of_inducedFree_prism`):
   extracts an **exact** pure pair `IsPurePair G A' B'` (`A' ⊆ A`, `B' ⊆ B`) with
   `(|A| : ℝ) ^ (1 / 5 : ℝ) / 34 ≤ |A'|` and `|B| / 4 ≤ |B'|` (and symmetrically
   `|A| / 4 ≤ |A'|` and `(|B| : ℝ) ^ (1 / 5 : ℝ) / 34 ≤ |B'|`), keeping linear retention on one side
   so multi-block refinement across `k` independent sets loses only `4⁻ᵏ` on the hub block.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Sauer–Shelah Neighborhood Trace Bound -/

/-- If no subset of `B₀` of size `≥ d + 1` is shattered by `P`, then the number of distinct
neighborhood intersections `B₀.filter (G.Adj a ·)` as `a` ranges over `P` is at most
`∑ k ∈ Finset.Iic d, m.choose k` for any `m ≥ B₀.card`. -/
theorem card_traces_le_sum_choose_of_not_isShatteredBy
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P B₀ : Finset V} {d m : ℕ} (hm : B₀.card ≤ m)
    (hvc : ∀ X ⊆ B₀, d + 1 ≤ X.card → ¬ IsShatteredBy G (P : Set V) X) :
    (P.image (fun a => B₀.filter (fun b => G.Adj a b))).card ≤
      ∑ k ∈ Finset.Iic d, m.choose k := by
  let 𝒜 : Finset (Finset V) := P.image (fun a => B₀.filter (fun b => G.Adj a b))
  have h1 : 𝒜.card ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
  have hsub : 𝒜.shatterer ⊆ (Finset.Iic d).biUnion B₀.powersetCard := by
    intro s hs
    have hshat : 𝒜.Shatters s := Finset.mem_shatterer.mp hs
    obtain ⟨u, hu𝒜, hsu⟩ := hshat.exists_superset
    obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hu𝒜
    have hsB₀ : s ⊆ B₀ := hsu.trans (Finset.filter_subset _ B₀)
    have hs_graph : IsShatteredBy G (P : Set V) s := by
      intro Y hYs
      obtain ⟨w, hw𝒜, hsw⟩ := hshat hYs
      obtain ⟨a, haP, rfl⟩ := Finset.mem_image.mp hw𝒜
      refine ⟨a, haP, fun x hxs => ?_⟩
      have hxB₀ : x ∈ B₀ := hsB₀ hxs
      have hmem : x ∈ s ∩ B₀.filter (fun b => G.Adj a b) ↔ x ∈ Y := by rw [hsw]
      simp only [Finset.mem_inter, Finset.mem_filter, hxs, hxB₀, true_and] at hmem
      exact hmem
    have hcard_le : s.card ≤ d := by
      by_contra hnot
      exact hvc s hsB₀ (by omega) hs_graph
    exact Finset.mem_biUnion.mpr ⟨s.card, Finset.mem_Iic.mpr hcard_le,
      Finset.mem_powersetCard.mpr ⟨hsB₀, rfl⟩⟩
  calc
    𝒜.card ≤ 𝒜.shatterer.card := h1
    _ ≤ ((Finset.Iic d).biUnion B₀.powersetCard).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.Iic d, (B₀.powersetCard k).card := Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.Iic d, B₀.card.choose k := by
          refine Finset.sum_congr rfl fun k _ => Finset.card_powersetCard k B₀
    _ ≤ ∑ k ∈ Finset.Iic d, m.choose k :=
          Finset.sum_le_sum fun k _ => Nat.choose_le_choose k hm

/-! ## Part 2: Elementary Fiber Cauchy–Schwarz and `L¹` Tuple Packing Bound -/

/-- Elementary Cauchy–Schwarz inequality on a `Finset`:
`(∑ y ∈ S, f y) ^ 2 ≤ S.card * ∑ y ∈ S, (f y) ^ 2`. -/
theorem sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ y ∈ S, f y) ^ 2 ≤ (S.card : ℝ) * ∑ y ∈ S, (f y) ^ 2 := by
  have hnn : 0 ≤ ∑ y₁ ∈ S, ∑ y₂ ∈ S, (f y₁ - f y₂) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ y₁ ∈ S, ∑ y₂ ∈ S, (f y₁ - f y₂) ^ 2 =
      2 * ((S.card : ℝ) * ∑ y ∈ S, (f y) ^ 2) - 2 * (∑ y ∈ S, f y) ^ 2 := by
    have hinner : ∀ y₁ : α,
        ∑ y₂ ∈ S, (f y₁ - f y₂) ^ 2 =
          (S.card : ℝ) * (f y₁) ^ 2 - (2 * ∑ y₂ ∈ S, f y₂) * f y₁ + ∑ y₂ ∈ S, (f y₂) ^ 2 := by
      intro y₁
      have hsub : ∀ y₂ : α, (f y₁ - f y₂) ^ 2 =
          (f y₁) ^ 2 - 2 * f y₁ * f y₂ + (f y₂) ^ 2 := fun _ => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Partitioning `P` into fibers of `τ : V → β` yields at least `P.card² / (P.image τ).card - P.card`
distinct ordered pairs `(a₁, a₂) ∈ P ×ˢ P` (`a₁ ≠ a₂`) with `τ a₁ = τ a₂`. -/
theorem card_offDiag_eq_trace_ge {V β : Type*} [DecidableEq V] [DecidableEq β]
    (P : Finset V) (τ : V → β) {K : ℕ} (hK_pos : 1 ≤ K) (hK : (P.image τ).card ≤ K) :
    (P.card : ℝ) ^ 2 / (K : ℝ) - (P.card : ℝ) ≤
      (((P ×ˢ P).filter (fun p => p.1 ≠ p.2 ∧ τ p.1 = τ p.2)).card : ℝ) := by
  let 𝒜 : Finset β := P.image τ
  let F : β → Finset V := fun Y => P.filter (fun a => τ a = Y)
  have hsum_F : ∑ Y ∈ 𝒜, (F Y).card = P.card := by
    have hbi : 𝒜.biUnion F = P := by
      ext a
      simp only [𝒜, F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, haP, _⟩
        exact haP
      · intro haP
        exact ⟨τ a, ⟨a, haP, rfl⟩, haP, rfl⟩
    have hdisj : ∀ Y₁ ∈ 𝒜, ∀ Y₂ ∈ 𝒜, Y₁ ≠ Y₂ → Disjoint (F Y₁) (F Y₂) := by
      intro Y₁ _ Y₂ _ hne
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      have h1 := (Finset.mem_filter.mp ha₁).2
      have h2 := (Finset.mem_filter.mp ha₂).2
      exact hne (h1.symm.trans h2)
    rw [← hbi, Finset.card_biUnion hdisj]
  let G_Y : β → Finset (V × V) := fun Y => (F Y ×ˢ F Y).filter (fun p => p.1 ≠ p.2)
  have hdisj_G : ∀ Y₁ ∈ 𝒜, ∀ Y₂ ∈ 𝒜, Y₁ ≠ Y₂ → Disjoint (G_Y Y₁) (G_Y Y₂) := by
    intro Y₁ _ Y₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).2
    exact hne (h1.symm.trans h2)
  have hsub_G : 𝒜.biUnion G_Y ⊆ (P ×ˢ P).filter (fun p => p.1 ≠ p.2 ∧ τ p.1 = τ p.2) := by
    intro p hp
    obtain ⟨Y, _, hpY⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hp_prod, hp_ne⟩ := Finset.mem_filter.mp hpY
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
    obtain ⟨hp1P, hτ1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hp2P, hτ2⟩ := Finset.mem_filter.mp hp2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1P, hp2P⟩, hp_ne, hτ1.trans hτ2.symm⟩
  have hcard_GY : ∀ Y : β, ((G_Y Y).card : ℝ) = ((F Y).card : ℝ) ^ 2 - ((F Y).card : ℝ) := by
    intro Y
    have hpart := Finset.card_filter_add_card_filter_not (s := F Y ×ˢ F Y) (fun p => p.1 ≠ p.2)
    have hdiag : ((F Y ×ˢ F Y).filter (fun p => ¬ (p.1 ≠ p.2))).card = (F Y).card := by
      have heq : (F Y ×ˢ F Y).filter (fun p => ¬ (p.1 ≠ p.2)) =
          (F Y).image (fun a => (a, a)) := by
        ext ⟨a, b⟩
        simp only [not_ne_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩
          exact ⟨a, ha, rfl⟩
        · rintro ⟨c, hc, hpair⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact ⟨⟨hc, hc⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hprod : (F Y ×ˢ F Y).card = (F Y).card * (F Y).card := Finset.card_product _ _
    have hpart_r : ((G_Y Y).card : ℝ) + ((F Y).card : ℝ) =
        ((F Y).card : ℝ) * ((F Y).card : ℝ) := by
      have hnat : (G_Y Y).card + (F Y).card = (F Y).card * (F Y).card := by
        dsimp only [G_Y]
        omega
      exact_mod_cast hnat
    linarith [sq ((F Y).card : ℝ)]
  have hcs := sq_sum_le_card_mul_sum_sq 𝒜 (fun Y => ((F Y).card : ℝ))
  have hsum_r : ∑ Y ∈ 𝒜, ((F Y).card : ℝ) = (P.card : ℝ) := by exact_mod_cast hsum_F
  rw [hsum_r] at hcs
  have hK_r : (𝒜.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcs_K : (P.card : ℝ) ^ 2 ≤ (K : ℝ) * ∑ Y ∈ 𝒜, ((F Y).card : ℝ) ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_right hK_r (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hdiv : (P.card : ℝ) ^ 2 / (K : ℝ) ≤ ∑ Y ∈ 𝒜, ((F Y).card : ℝ) ^ 2 := by
    rw [div_le_iff₀ hK_pos_r]
    linarith
  have hbi_le : ((𝒜.biUnion G_Y).card : ℝ) ≤
      (((P ×ˢ P).filter (fun p => p.1 ≠ p.2 ∧ τ p.1 = τ p.2)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_G
  have hbi_eq : ((𝒜.biUnion G_Y).card : ℝ) =
      (∑ Y ∈ 𝒜, ((F Y).card : ℝ) ^ 2) - (P.card : ℝ) := by
    rw [Finset.card_biUnion hdisj_G, Nat.cast_sum]
    simp_rw [hcard_GY, Finset.sum_sub_distrib, hsum_r]
  linarith

/-- **Haussler-Type `L¹` Packing Bound for Bounded VC-Dimension**:
Let `B` be nonempty and let `P ⊆ A` have the property that no subset of `B` of size `≥ d + 1` is
shattered by `A`, and every pair of distinct vertices `a₁ ≠ a₂` in `P` disagrees on at least
`δ * |B|` vertices of `B` (`0 ≤ δ ≤ 1`). Then for every `m : ℕ` such that
`(1 - δ) ^ m ≤ 1 / (2 * K)` where `K = ∑ k ∈ Iic d, m.choose k`, we have
`(P.card : ℝ) ≤ 2 * (K : ℝ)`. -/
theorem card_packing_le_two_mul_sum_choose
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B P : Finset V} (hPA : P ⊆ A) (hB : B.Nonempty)
    {d m : ℕ} {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hvc : ∀ X ⊆ B, d + 1 ≤ X.card → ¬ IsShatteredBy G (A : Set V) X)
    (hsep : ∀ a₁ ∈ P, ∀ a₂ ∈ P, a₁ ≠ a₂ →
      δ * (B.card : ℝ) ≤
        ((B.filter (fun b => ¬ (G.Adj a₁ b ↔ G.Adj a₂ b))).card : ℝ))
    (hm : (1 - δ) ^ m ≤ 1 / (2 * ((∑ k ∈ Finset.Iic d, m.choose k : ℕ) : ℝ))) :
    (P.card : ℝ) ≤ 2 * ((∑ k ∈ Finset.Iic d, m.choose k : ℕ) : ℝ) := by
  let K : ℕ := ∑ k ∈ Finset.Iic d, m.choose k
  have hK_ge1 : 1 ≤ K := by
    have h0 : (0 : ℕ) ∈ Finset.Iic d := Finset.mem_Iic.mpr (Nat.zero_le d)
    calc
      1 = m.choose 0 := (Nat.choose_zero_right m).symm
      _ ≤ ∑ k ∈ Finset.Iic d, m.choose k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  rcases Finset.eq_empty_or_nonempty P with rfl | hP
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · let T : Finset (Fin m → V) := Fintype.piFinset (fun _ : Fin m => B)
    let Q : Finset (V × V) := (P ×ˢ P).filter (fun p => p.1 ≠ p.2)
    have hT_card : T.card = B.card ^ m := by simp [T, Fintype.piFinset, Finset.card_pi]
    have hvc_P : ∀ X ⊆ B, d + 1 ≤ X.card → ¬ IsShatteredBy G (P : Set V) X := by
      intro X hXB hXcard hshat
      refine hvc X hXB hXcard fun Y hYX => ?_
      obtain ⟨a, haP, haY⟩ := hshat Y hYX
      exact ⟨a, hPA haP, haY⟩
    -- Double-counted sum of agreeing `(f, (a₁, a₂))` pairs
    let S : ℝ := ∑ f ∈ T,
      ((Q.filter (fun p => ∀ i : Fin m, (G.Adj p.1 (f i) ↔ G.Adj p.2 (f i)))).card : ℝ)
    -- Lower bound: for each `f ∈ T`, `X = univ.image f ⊆ B` has `X.card ≤ m`
    have hS_lower : ((B.card : ℝ) ^ m) * ((P.card : ℝ) ^ 2 / (K : ℝ) - (P.card : ℝ)) ≤ S := by
      have hterm : ∀ f ∈ T,
          (P.card : ℝ) ^ 2 / (K : ℝ) - (P.card : ℝ) ≤
            ((Q.filter (fun p => ∀ i : Fin m, (G.Adj p.1 (f i) ↔ G.Adj p.2 (f i)))).card : ℝ) := by
        intro f hf
        let X : Finset V := Finset.univ.image f
        have hXB : X ⊆ B := by
          intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact Fintype.mem_piFinset.mp hf i
        have hX_le : X.card ≤ m :=
          (Finset.card_image_le).trans (by simp)
        let τ : V → Finset V := fun a => X.filter (fun b => G.Adj a b)
        have htraces : (P.image τ).card ≤ K :=
          card_traces_le_sum_choose_of_not_isShatteredBy G hX_le
            (fun Z hZX => hvc_P Z (hZX.trans hXB))
        have hfib := card_offDiag_eq_trace_ge P τ hK_ge1 htraces
        have hsub : (P ×ˢ P).filter (fun p => p.1 ≠ p.2 ∧ τ p.1 = τ p.2) ⊆
            Q.filter (fun p => ∀ i : Fin m, (G.Adj p.1 (f i) ↔ G.Adj p.2 (f i))) := by
          intro p hp
          obtain ⟨hpP, hne, hτeq⟩ := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpP, hne⟩, fun i => ?_⟩
          have hfi : f i ∈ X := Finset.mem_image_of_mem f (Finset.mem_univ i)
          have hmem : f i ∈ τ p.1 ↔ f i ∈ τ p.2 := by rw [hτeq]
          simpa [τ, hfi] using hmem
        exact hfib.trans (by exact_mod_cast Finset.card_le_card hsub)
      calc
        ((B.card : ℝ) ^ m) * ((P.card : ℝ) ^ 2 / (K : ℝ) - (P.card : ℝ))
            = (T.card : ℝ) * ((P.card : ℝ) ^ 2 / (K : ℝ) - (P.card : ℝ)) := by
              rw [hT_card, Nat.cast_pow]
        _ = ∑ _f ∈ T, ((P.card : ℝ) ^ 2 / (K : ℝ) - (P.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S := Finset.sum_le_sum hterm
    -- Upper bound: swap sums over `f ∈ T` and `p ∈ Q`
    have hS_upper : S ≤ ((Q.card : ℝ)) * ((1 - δ) ^ m * ((B.card : ℝ) ^ m)) := by
      have hswap : S = ∑ p ∈ Q,
          ((T.filter (fun f => ∀ i : Fin m, (G.Adj p.1 (f i) ↔ G.Adj p.2 (f i)))).card : ℝ) := by
        dsimp only [S]
        simp_rw [Finset.card_filter, Nat.cast_sum]
        rw [Finset.sum_comm]
      rw [hswap]
      have hp_bound : ∀ p ∈ Q,
          ((T.filter (fun f => ∀ i : Fin m, (G.Adj p.1 (f i) ↔ G.Adj p.2 (f i)))).card : ℝ) ≤
            (1 - δ) ^ m * ((B.card : ℝ) ^ m) := by
        intro p hp
        obtain ⟨hp_prod, hp_ne⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
        let B_ag : Finset V := B.filter (fun b => G.Adj p.1 b ↔ G.Adj p.2 b)
        let B_df : Finset V := B.filter (fun b => ¬ (G.Adj p.1 b ↔ G.Adj p.2 b))
        have hpart : B_ag.card + B_df.card = B.card :=
          Finset.card_filter_add_card_filter_not _
        have hdf_ge : δ * (B.card : ℝ) ≤ (B_df.card : ℝ) := hsep p.1 hp1 p.2 hp2 hp_ne
        have hag_le : (B_ag.card : ℝ) ≤ (1 - δ) * (B.card : ℝ) := by
          have hpart_r : (B_ag.card : ℝ) + (B_df.card : ℝ) = (B.card : ℝ) := by
            exact_mod_cast hpart
          linarith
        have hT_eq : T.filter (fun f => ∀ i : Fin m, (G.Adj p.1 (f i) ↔ G.Adj p.2 (f i))) =
            Fintype.piFinset (fun _ : Fin m => B_ag) := by
          ext f
          simp only [T, B_ag, Finset.mem_filter, Fintype.mem_piFinset]
          exact ⟨fun ⟨hfB, hiff⟩ i => ⟨hfB i, hiff i⟩,
            fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
        have hcard_pi : (Fintype.piFinset (fun _ : Fin m => B_ag)).card = B_ag.card ^ m := by
          simp [Fintype.piFinset, Finset.card_pi]
        rw [hT_eq, hcard_pi, Nat.cast_pow]
        calc
          (B_ag.card : ℝ) ^ m ≤ ((1 - δ) * (B.card : ℝ)) ^ m :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hag_le m
          _ = (1 - δ) ^ m * ((B.card : ℝ) ^ m) := mul_pow _ _ _
      calc
        ∑ p ∈ Q, ((T.filter (fun f => ∀ i : Fin m,
            (G.Adj p.1 (f i) ↔ G.Adj p.2 (f i)))).card : ℝ)
            ≤ ∑ _p ∈ Q, ((1 - δ) ^ m * ((B.card : ℝ) ^ m)) := Finset.sum_le_sum hp_bound
        _ = (Q.card : ℝ) * ((1 - δ) ^ m * ((B.card : ℝ) ^ m)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hQ_le : (Q.card : ℝ) ≤ (P.card : ℝ) * ((P.card : ℝ) - 1) := by
      have hpart := Finset.card_filter_add_card_filter_not (s := P ×ˢ P) (fun p => p.1 ≠ p.2)
      have hdiag : (P.card : ℝ) ≤ (((P ×ˢ P).filter (fun p => ¬ (p.1 ≠ p.2))).card : ℝ) := by
        have hsub : P.image (fun a => (a, a)) ⊆ (P ×ˢ P).filter (fun p => ¬ (p.1 ≠ p.2)) := by
          intro p hp
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, not_not.mpr rfl⟩
        have hinj : Function.Injective (fun a : V => (a, a)) := fun _ _ h => (Prod.mk.inj h).1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective P hinj] at hle
        exact_mod_cast hle
      have hpart_r : (Q.card : ℝ) + (((P ×ˢ P).filter (fun p => ¬ (p.1 ≠ p.2))).card : ℝ) =
          (P.card : ℝ) * (P.card : ℝ) := by
        have hprod : (P ×ˢ P).card = P.card * P.card := Finset.card_product P P
        dsimp only [Q]
        exact_mod_cast (hpart.trans hprod)
      linarith
    have hBm_pos : (0 : ℝ) < (B.card : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hB.card_pos) m
    have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
    have h1_sub_nn : 0 ≤ (1 - δ) ^ m := pow_nonneg (by linarith) m
    have hcomb : ((B.card : ℝ) ^ m) * ((P.card : ℝ) ^ 2 / (K : ℝ) - (P.card : ℝ)) ≤
        ((P.card : ℝ) * ((P.card : ℝ) - 1)) * ((1 - δ) ^ m * ((B.card : ℝ) ^ m)) :=
      (hS_lower.trans hS_upper).trans
        (mul_le_mul_of_nonneg_right hQ_le (mul_nonneg h1_sub_nn hBm_pos.le))
    have hcancel_B : (P.card : ℝ) ^ 2 / (K : ℝ) - (P.card : ℝ) ≤
        ((P.card : ℝ) * ((P.card : ℝ) - 1)) * (1 - δ) ^ m := by
      have hrew : ((P.card : ℝ) * ((P.card : ℝ) - 1)) * ((1 - δ) ^ m * ((B.card : ℝ) ^ m)) =
          ((B.card : ℝ) ^ m) * (((P.card : ℝ) * ((P.card : ℝ) - 1)) * (1 - δ) ^ m) := by ring
      rw [hrew] at hcomb
      exact le_of_mul_le_mul_left hcomb hBm_pos
    have hP_ge1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP.card_pos
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : (P.card : ℝ) ^ 2 / (K : ℝ) - (P.card : ℝ) ≤
        ((P.card : ℝ) * ((P.card : ℝ) - 1)) * (1 / (2 * (K : ℝ))) :=
      hcancel_B.trans (mul_le_mul_of_nonneg_left hm (by nlinarith))
    -- Multiply by `2 * K > 0` and divide by `P.card > 0`
    have hmul2K : 2 * (P.card : ℝ) ^ 2 - 2 * (K : ℝ) * (P.card : ℝ) ≤
        (P.card : ℝ) * ((P.card : ℝ) - 1) := by
      have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hstep h2K_pos.le
      have hL : (2 * (K : ℝ)) * ((P.card : ℝ) ^ 2 / (K : ℝ) - (P.card : ℝ)) =
          2 * (P.card : ℝ) ^ 2 - 2 * (K : ℝ) * (P.card : ℝ) := by
        field_simp [hK_pos.ne']
      have hR : (2 * (K : ℝ)) * (((P.card : ℝ) * ((P.card : ℝ) - 1)) * (1 / (2 * (K : ℝ)))) =
          (P.card : ℝ) * ((P.card : ℝ) - 1) := by
        field_simp [hK_pos.ne']
      linarith
    nlinarith

/-- Elementary Bernoulli inequality `1 + r * x ≤ (1 + x) ^ r` for `0 ≤ x`. -/
theorem one_add_mul_le_pow {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    1 + (r : ℝ) * x ≤ (1 + x) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    push_cast
    rw [pow_succ]
    have h1x : 0 ≤ 1 + x := by linarith
    have hmul : (1 + (r : ℝ) * x) * (1 + x) ≤ (1 + x) ^ r * (1 + x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hrx2 : 0 ≤ (r : ℝ) * x ^ 2 := mul_nonneg hr_nn (sq_nonneg x)
    linarith

/-- Quadratic upper bound `∑ k ∈ Iic 2, m.choose k ≤ m ^ 2 + 1` for all `m : ℕ`. -/
theorem sum_Iic_two_choose_le (m : ℕ) :
    ∑ k ∈ Finset.Iic 2, m.choose k ≤ m ^ 2 + 1 := by
  have hIic : (Finset.Iic 2 : Finset ℕ) = {0, 1, 2} := by decide
  rw [hIic, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Nat.choose_zero_right, Nat.choose_one_right]
  have h2 : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel] at h2
    nlinarith

/-- **Explicit Polynomial `O(δ⁻⁴)` Packing Bound for VC-Dimension `≤ 2`**:
Whenever `B` is nonempty, `P ⊆ A`, `0 < δ < 1`, no `3`-element subset of `B` is shattered by `A`,
and `P` is `δ`-separated on `B`, we have `(P.card : ℝ) ≤ 5200 / δ ^ 4`. -/
theorem card_packing_le_of_not_isShatteredBy_three
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B P : Finset V} (hPA : P ⊆ A) (hB : B.Nonempty)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hvc : ∀ X ⊆ B, 3 ≤ X.card → ¬ IsShatteredBy G (A : Set V) X)
    (hsep : ∀ a₁ ∈ P, ∀ a₂ ∈ P, a₁ ≠ a₂ →
      δ * (B.card : ℝ) ≤
        ((B.filter (fun b => ¬ (G.Adj a₁ b ↔ G.Adj a₂ b))).card : ℝ)) :
    (P.card : ℝ) ≤ 5200 / (δ ^ 4) := by
  let r : ℕ := Nat.floor (8 / (δ ^ 2)) + 1
  let m : ℕ := 4 * r
  let K : ℕ := ∑ k ∈ Finset.Iic 2, m.choose k
  have hr_gt : 8 / (δ ^ 2) < (r : ℝ) := by
    dsimp only [r]
    push_cast
    exact Nat.lt_floor_add_one _
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by
    dsimp only [r]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
    dsimp only [m]
    push_cast
    linarith
  have hK_le : (K : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
    have h1 : (K : ℝ) ≤ (m : ℝ) ^ 2 + 1 := by exact_mod_cast sum_Iic_two_choose_le m
    nlinarith
  have h2K_le : 2 * (K : ℝ) ≤ 64 * (r : ℝ) ^ 2 := by
    have hm_eq : (m : ℝ) = 4 * (r : ℝ) := by dsimp only [m]; push_cast; ring
    nlinarith
  have hrδ2_gt : 8 < (r : ℝ) * (δ ^ 2) := by
    have hδ2_pos : 0 < δ ^ 2 := by positivity
    exact (div_lt_iff₀ hδ2_pos).mp hr_gt
  have hrδ_pow4 : 64 * (r : ℝ) ^ 2 < ((r : ℝ) * δ) ^ 4 := by
    have hsq : 64 < ((r : ℝ) * (δ ^ 2)) ^ 2 := by nlinarith
    have hr2_pos : 0 < (r : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
    have hmul : (r : ℝ) ^ 2 * 64 < (r : ℝ) ^ 2 * ((r : ℝ) * (δ ^ 2)) ^ 2 :=
      mul_lt_mul_of_pos_left hsq hr2_pos
    linarith [show (r : ℝ) ^ 2 * ((r : ℝ) * (δ ^ 2)) ^ 2 = ((r : ℝ) * δ) ^ 4 by ring]
  have hbern4 : ((r : ℝ) * δ) ^ 4 ≤ (1 + δ) ^ m := by
    have h1 : (r : ℝ) * δ ≤ 1 + (r : ℝ) * δ := by linarith
    have h2 : 1 + (r : ℝ) * δ ≤ (1 + δ) ^ r := one_add_mul_le_pow hδ0.le r
    have hpow : ((r : ℝ) * δ) ^ 4 ≤ ((1 + δ) ^ r) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (h1.trans h2) 4
    rwa [← pow_mul, mul_comm r 4] at hpow
  have h2K_lt_pow : 2 * (K : ℝ) < (1 + δ) ^ m := lt_of_le_of_lt h2K_le (lt_of_lt_of_le hrδ_pow4 hbern4)
  have hm_cond : (1 - δ) ^ m ≤ 1 / (2 * (K : ℝ)) := by
    have hprod_le : (1 - δ) * (1 + δ) ≤ 1 := by nlinarith
    have hprod_nn : 0 ≤ (1 - δ) * (1 + δ) := mul_nonneg (by linarith) (by linarith)
    have hpow_prod : (1 - δ) ^ m * (1 + δ) ^ m ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ hprod_nn hprod_le
    have h2K_pos : 0 < 2 * (K : ℝ) := by
      have hK_pos : 1 ≤ K := by
        have h0 : (0 : ℕ) ∈ Finset.Iic 2 := by decide
        calc
          1 = m.choose 0 := (Nat.choose_zero_right m).symm
          _ ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      linarith
    rw [le_div_iff₀ h2K_pos]
    calc
      (1 - δ) ^ m * (2 * (K : ℝ))
          ≤ (1 - δ) ^ m * (1 + δ) ^ m :=
            mul_le_mul_of_nonneg_left h2K_lt_pow.le (pow_nonneg (by linarith) m)
      _ ≤ 1 := hpow_prod
  have hpack := card_packing_le_two_mul_sum_choose G hPA hB hδ0.le hδ1.le hvc hsep hm_cond
  have hr_le : (r : ℝ) ≤ 9 / (δ ^ 2) := by
    have hfl : (Nat.floor (8 / (δ ^ 2)) : ℝ) ≤ 8 / (δ ^ 2) := Nat.floor_le (by positivity)
    have h1_lt : (1 : ℝ) ≤ 1 / (δ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hr_cast : (r : ℝ) = (Nat.floor (8 / (δ ^ 2)) : ℝ) + 1 := by
      dsimp only [r]; push_cast; ring
    have h81 : 8 / (δ ^ 2) + 1 / (δ ^ 2) = 9 / (δ ^ 2) := by ring
    linarith
  have hr2_le : 64 * (r : ℝ) ^ 2 ≤ 5184 / (δ ^ 4) := by
    have hsq : (r : ℝ) ^ 2 ≤ (9 / (δ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hr_le 2
    calc
      64 * (r : ℝ) ^ 2 ≤ 64 * (9 / (δ ^ 2)) ^ 2 := by linarith
      _ = 5184 / (δ ^ 4) := by ring
  have h5184 : 5184 / (δ ^ 4) ≤ 5200 / (δ ^ 4) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact (hpack.trans h2K_le).trans (hr2_le.trans h5184)

/-! ## Part 3: Maximal Packing, `ε`-Ultra-Homogeneity, and Exact Polynomial Pure Pairs -/

/-- Existence of a maximal `δ`-separated subset `P ⊆ A` on `B` (`δ > 0`, `A, B` nonempty). -/
theorem exists_maximal_separated_subset
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Finset V,
      P ⊆ A ∧ P.Nonempty ∧
      (∀ a₁ ∈ P, ∀ a₂ ∈ P, a₁ ≠ a₂ →
        δ * (B.card : ℝ) ≤ ((B.filter (fun b => ¬ (G.Adj a₁ b ↔ G.Adj a₂ b))).card : ℝ)) ∧
      (∀ a ∈ A, ∃ p ∈ P,
        ((B.filter (fun b => ¬ (G.Adj a b ↔ G.Adj p b))).card : ℝ) < δ * (B.card : ℝ)) := by
  classical
  have hδB_pos : 0 < δ * (B.card : ℝ) := mul_pos hδ (Nat.cast_pos.mpr hB.card_pos)
  obtain ⟨a₀, ha₀⟩ := hA
  have haux : ∀ (R P₀ : Finset V),
      P₀ ⊆ A → R ⊆ A → P₀.Nonempty →
      (∀ a₁ ∈ P₀, ∀ a₂ ∈ P₀, a₁ ≠ a₂ →
        δ * (B.card : ℝ) ≤ ((B.filter (fun b => ¬ (G.Adj a₁ b ↔ G.Adj a₂ b))).card : ℝ)) →
      (∀ a ∈ A \ R, ∃ p ∈ P₀,
        ((B.filter (fun b => ¬ (G.Adj a b ↔ G.Adj p b))).card : ℝ) < δ * (B.card : ℝ)) →
      ∃ P : Finset V,
        P ⊆ A ∧ P.Nonempty ∧
        (∀ a₁ ∈ P, ∀ a₂ ∈ P, a₁ ≠ a₂ →
          δ * (B.card : ℝ) ≤ ((B.filter (fun b => ¬ (G.Adj a₁ b ↔ G.Adj a₂ b))).card : ℝ)) ∧
        (∀ a ∈ A, ∃ p ∈ P,
          ((B.filter (fun b => ¬ (G.Adj a b ↔ G.Adj p b))).card : ℝ) < δ * (B.card : ℝ)) := by
    intro R
    induction hn : R.card using Nat.strong_induction_on generalizing R with
    | h k ih =>
      intro P₀ hP₀A hRA hP₀_ne hP₀_sep hcov
      rcases Finset.eq_empty_or_nonempty R with rfl | ⟨u, huR⟩
      · refine ⟨P₀, hP₀A, hP₀_ne, hP₀_sep, fun a ha => ?_⟩
        exact hcov a (by simp [ha])
      · have hlt : (R.erase u).card < k := by
          rw [← hn]
          exact Finset.card_erase_lt_of_mem huR
        have hRE_sub : R.erase u ⊆ A := (Finset.erase_subset u R).trans hRA
        by_cases hclose : ∃ p ∈ P₀,
            ((B.filter (fun b => ¬ (G.Adj u b ↔ G.Adj p b))).card : ℝ) < δ * (B.card : ℝ)
        · refine ih (R.erase u).card hlt (R.erase u) rfl P₀ hP₀A hRE_sub hP₀_ne hP₀_sep ?_
          intro a ha
          obtain ⟨haA, ha_not⟩ := Finset.mem_sdiff.mp ha
          by_cases hau : a = u
          · subst hau; exact hclose
          · exact hcov a (Finset.mem_sdiff.mpr ⟨haA, fun haR =>
              ha_not (Finset.mem_erase.mpr ⟨hau, haR⟩)⟩)
        · have hclose' : ∀ p ∈ P₀,
              δ * (B.card : ℝ) ≤ ((B.filter (fun b => ¬ (G.Adj u b ↔ G.Adj p b))).card : ℝ) :=
            fun p hp => not_lt.mp fun hlt' => hclose ⟨p, hp, hlt'⟩
          refine ih (R.erase u).card hlt (R.erase u) rfl (insert u P₀)
            (Finset.insert_subset_iff.mpr ⟨hRA huR, hP₀A⟩) hRE_sub
            (Finset.insert_nonempty u P₀) ?_ ?_
          · intro a₁ ha₁ a₂ ha₂ hne
            rcases Finset.mem_insert.mp ha₁ with rfl | ha₁' <;>
              rcases Finset.mem_insert.mp ha₂ with rfl | ha₂'
            · exact (hne rfl).elim
            · exact hclose' a₂ ha₂'
            · have heq : B.filter (fun b => ¬ (G.Adj a₁ b ↔ G.Adj a₂ b)) =
                  B.filter (fun b => ¬ (G.Adj a₂ b ↔ G.Adj a₁ b)) := by
                ext b; simp [iff_comm]
              rw [heq]
              exact hclose' a₁ ha₁'
            · exact hP₀_sep a₁ ha₁' a₂ ha₂' hne
          · intro a ha
            obtain ⟨haA, ha_not⟩ := Finset.mem_sdiff.mp ha
            by_cases hau : a = u
            · subst hau
              refine ⟨a, Finset.mem_insert_self a P₀, ?_⟩
              simpa using hδB_pos
            · obtain ⟨p, hpP₀, hp_lt⟩ := hcov a (Finset.mem_sdiff.mpr ⟨haA, fun haR =>
                ha_not (Finset.mem_erase.mpr ⟨hau, haR⟩)⟩)
              exact ⟨p, Finset.mem_insert_of_mem hpP₀, hp_lt⟩
  refine haux (A.erase a₀) {a₀} (Finset.singleton_subset_iff.mpr ha₀) (Finset.erase_subset a₀ A)
    (Finset.singleton_nonempty a₀) ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ hne
    rw [Finset.mem_singleton] at ha₁ ha₂
    exact (hne (ha₁.trans ha₂.symm)).elim
  · intro a ha
    obtain ⟨haA, ha_not⟩ := Finset.mem_sdiff.mp ha
    have ha_eq : a = a₀ := by
      by_contra hne
      exact ha_not (Finset.mem_erase.mpr ⟨hne, haA⟩)
    subst ha_eq
    refine ⟨a, Finset.mem_singleton_self a, ?_⟩
    simpa using hδB_pos

/-- **`ε`-Ultra-Homogeneous Linear-by-Linear Bipartite Decomposition for VC-Dimension `≤ 2`**:
If `A` and `B` are nonempty finite sets such that no `3`-element subset of `B` is shattered by `A`,
then for every `0 < ε < 1`, there exist nonempty subsets `A₁ ⊆ A` and `B₁ ⊆ B` with
`(ε ^ 4 / 83200) * |A| ≤ |A₁|` and `|B| / 2 ≤ |B₁|` such that either every `a ∈ A₁` has strictly
fewer than `ε * |B₁|` non-neighbors in `B₁` (`ε`-complete) or every `a ∈ A₁` has strictly fewer than
`ε * |B₁|` neighbors in `B₁` (`ε`-anticomplete). -/
theorem exists_epsPurePair_of_not_isShatteredBy_three
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hvc : ∀ X ⊆ B, 3 ≤ X.card → ¬ IsShatteredBy G (A : Set V) X) :
    ∃ A₁ B₁ : Finset V,
      A₁ ⊆ A ∧ B₁ ⊆ B ∧ A₁.Nonempty ∧ B₁.Nonempty ∧
      (ε ^ 4 / 83200) * (A.card : ℝ) ≤ (A₁.card : ℝ) ∧
      (B.card : ℝ) / 2 ≤ (B₁.card : ℝ) ∧
      ((∀ a ∈ A₁, ((B₁.filter (fun b => ¬ G.Adj a b)).card : ℝ) < ε * (B₁.card : ℝ)) ∨
       (∀ a ∈ A₁, ((B₁.filter (fun b => G.Adj a b)).card : ℝ) < ε * (B₁.card : ℝ))) := by
  classical
  let δ : ℝ := ε / 2
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  obtain ⟨P, hPA, hP_ne, hP_sep, hP_cov⟩ := exists_maximal_separated_subset G hA hB hδ0
  have hP_card : (P.card : ℝ) ≤ 5200 / (δ ^ 4) :=
    card_packing_le_of_not_isShatteredBy_three G hPA hB hδ0 hδ1 hvc hP_sep
  have hP_card_ε : (P.card : ℝ) ≤ 83200 / (ε ^ 4) := by
    have heq : 5200 / (δ ^ 4) = 83200 / (ε ^ 4) := by dsimp only [δ]; ring
    rwa [heq] at hP_card
  -- Assign each `a ∈ A` to a covering center `φ a ∈ P`
  rcases hP_ne with ⟨p₀, hp₀P⟩
  have hP_ne : P.Nonempty := ⟨p₀, hp₀P⟩
  let φ : V → V := fun a =>
    if ha : a ∈ A then Classical.choose (hP_cov a ha) else p₀
  have hφ_eq : ∀ {a : V} (ha : a ∈ A), φ a = Classical.choose (hP_cov a ha) :=
    fun ha => dite_eq_left_of_eq_true (eq_true ha)
  have hφ_mem : ∀ a ∈ A, φ a ∈ P := by
    intro a ha
    rw [hφ_eq ha]
    exact (Classical.choose_spec (hP_cov a ha)).1
  have hφ_dist : ∀ a ∈ A,
      ((B.filter (fun b => ¬ (G.Adj a b ↔ G.Adj (φ a) b))).card : ℝ) < δ * (B.card : ℝ) := by
    intro a ha
    simpa only [hφ_eq ha] using (Classical.choose_spec (hP_cov a ha)).2
  -- Pigeonhole over `p ∈ P` for fibers `A.filter (fun a => φ a = p)`
  have hsum_fib : ∑ p ∈ P, (A.filter (fun a => φ a = p)).card = A.card := by
    have hbi : P.biUnion (fun p => A.filter (fun a => φ a = p)) = A := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, haA, _⟩ => haA, fun haA => ⟨φ a, hφ_mem a haA, haA, rfl⟩⟩
    have hdisj : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ →
        Disjoint (A.filter (fun a => φ a = p₁)) (A.filter (fun a => φ a = p₂)) := by
      intro p₁ _ p₂ _ hne
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
    calc
      ∑ p ∈ P, (A.filter (fun a => φ a = p)).card
          = (P.biUnion (fun p => A.filter (fun a => φ a = p))).card :=
            (Finset.card_biUnion hdisj).symm
      _ = A.card := by rw [hbi]
  have hex_p : ∃ p ∈ P, (A.card : ℝ) / (P.card : ℝ) ≤
      ((A.filter (fun a => φ a = p)).card : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hlt := Finset.sum_lt_sum_of_nonempty hP_ne hnot
    rw [Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hP_ne.card_pos.ne')] at hlt
    have hsum_r : ∑ p ∈ P, ((A.filter (fun a => φ a = p)).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hsum_fib
    linarith
  obtain ⟨p, hpP, hp_card⟩ := hex_p
  let A₁ : Finset V := A.filter (fun a => φ a = p)
  have hA₁_sub : A₁ ⊆ A := Finset.filter_subset _ A
  have hA₁_card : (ε ^ 4 / 83200) * (A.card : ℝ) ≤ (A₁.card : ℝ) := by
    have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP_ne.card_pos
    have hinv : ε ^ 4 / 83200 ≤ 1 / (P.card : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hP_pos]
      have hmul := (le_div_iff₀ (by positivity : 0 < ε ^ 4)).mp hP_card_ε
      linarith
    calc
      (ε ^ 4 / 83200) * (A.card : ℝ)
          ≤ (1 / (P.card : ℝ)) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _)
      _ = (A.card : ℝ) / (P.card : ℝ) := one_div_mul_eq_div _ _
      _ ≤ (A₁.card : ℝ) := hp_card
  have hA₁_ne : A₁.Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : (0 : ℝ) < (A₁.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by positivity) (Nat.cast_pos.mpr hA.card_pos)) hA₁_card
    exact_mod_cast hpos
  let B_pos : Finset V := B.filter (fun b => G.Adj p b)
  let B_neg : Finset V := B.filter (fun b => ¬ G.Adj p b)
  have hB_part : B_pos.card + B_neg.card = B.card :=
    Finset.card_filter_add_card_filter_not _
  by_cases hmaj : B.card ≤ 2 * B_pos.card
  · have hB₁_card : (B.card : ℝ) / 2 ≤ (B_pos.card : ℝ) := by
      have hr : (B.card : ℝ) ≤ 2 * (B_pos.card : ℝ) := by exact_mod_cast hmaj
      linarith
    have hB₁_ne : B_pos.Nonempty := by
      refine Finset.card_pos.mp ?_
      have : (0 : ℝ) < (B_pos.card : ℝ) :=
        lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hB.card_pos) (by norm_num)) hB₁_card
      exact_mod_cast this
    refine ⟨A₁, B_pos, hA₁_sub, Finset.filter_subset _ B, hA₁_ne, hB₁_ne,
      hA₁_card, hB₁_card, Or.inl (fun a ha => ?_)⟩
    obtain ⟨haA, hφa⟩ := Finset.mem_filter.mp ha
    have hsub : B_pos.filter (fun b => ¬ G.Adj a b) ⊆
        B.filter (fun b => ¬ (G.Adj a b ↔ G.Adj (φ a) b)) := by
      intro b hb
      obtain ⟨hb_pos, hna⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbB, hp_adj⟩ := Finset.mem_filter.mp hb_pos
      refine Finset.mem_filter.mpr ⟨hbB, ?_⟩
      rw [hφa]
      tauto
    have hle : ((B_pos.filter (fun b => ¬ G.Adj a b)).card : ℝ) ≤
        ((B.filter (fun b => ¬ (G.Adj a b ↔ G.Adj (φ a) b))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    calc
      ((B_pos.filter (fun b => ¬ G.Adj a b)).card : ℝ)
          < δ * (B.card : ℝ) := lt_of_le_of_lt hle (hφ_dist a haA)
      _ ≤ δ * (2 * (B_pos.card : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      _ = ε * (B_pos.card : ℝ) := by dsimp only [δ]; ring
  · have hneg_ge : B.card ≤ 2 * B_neg.card := by omega
    have hB₁_card : (B.card : ℝ) / 2 ≤ (B_neg.card : ℝ) := by
      have hr : (B.card : ℝ) ≤ 2 * (B_neg.card : ℝ) := by exact_mod_cast hneg_ge
      linarith
    have hB₁_ne : B_neg.Nonempty := by
      refine Finset.card_pos.mp ?_
      have : (0 : ℝ) < (B_neg.card : ℝ) :=
        lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hB.card_pos) (by norm_num)) hB₁_card
      exact_mod_cast this
    refine ⟨A₁, B_neg, hA₁_sub, Finset.filter_subset _ B, hA₁_ne, hB₁_ne,
      hA₁_card, hB₁_card, Or.inr (fun a ha => ?_)⟩
    obtain ⟨haA, hφa⟩ := Finset.mem_filter.mp ha
    have hsub : B_neg.filter (fun b => G.Adj a b) ⊆
        B.filter (fun b => ¬ (G.Adj a b ↔ G.Adj (φ a) b)) := by
      intro b hb
      obtain ⟨hb_neg, ha_adj⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbB, hp_nadj⟩ := Finset.mem_filter.mp hb_neg
      refine Finset.mem_filter.mpr ⟨hbB, ?_⟩
      rw [hφa]
      tauto
    have hle : ((B_neg.filter (fun b => G.Adj a b)).card : ℝ) ≤
        ((B.filter (fun b => ¬ (G.Adj a b ↔ G.Adj (φ a) b))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    calc
      ((B_neg.filter (fun b => G.Adj a b)).card : ℝ)
          < δ * (B.card : ℝ) := lt_of_le_of_lt hle (hφ_dist a haA)
      _ ≤ δ * (2 * (B_neg.card : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      _ = ε * (B_neg.card : ℝ) := by dsimp only [δ]; ring

/-- **Asymmetric Polynomial-by-Linear Exact Pure-Pair Theorem for VC-Dimension `≤ 2`**:
For any disjoint nonempty finite sets `A, B` such that no `3`-element subset of `B` is shattered by
`A`, there exist nonempty subsets `A' ⊆ A` and `B' ⊆ B` forming an **exact pure pair**
(`IsPurePair G A' B'`) with `(A.card : ℝ) ^ (1 / 5 : ℝ) / 34 ≤ (A'.card : ℝ)` and
`(B.card : ℝ) / 4 ≤ (B'.card : ℝ)`. -/
theorem exists_purePair_of_not_isShatteredBy_three
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hvc : ∀ X ⊆ B, 3 ≤ X.card → ¬ IsShatteredBy G (A : Set V) X) :
    ∃ A' B' : Finset V,
      A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
      (A.card : ℝ) ^ (1 / 5 : ℝ) / 34 ≤ (A'.card : ℝ) ∧
      (B.card : ℝ) / 4 ≤ (B'.card : ℝ) ∧
      IsPurePair G A' B' := by
  by_cases hsmall : (A.card : ℝ) < (34 : ℝ) ^ (5 : ℕ)
  · -- Small `A`: pick any singleton `{a₀} ⊆ A` and split `B` into neighbors vs. non-neighbors
    obtain ⟨a₀, ha₀⟩ := hA
    have hrpow_le : (A.card : ℝ) ^ (1 / 5 : ℝ) ≤ 34 := by
      have h1 : (A.card : ℝ) ^ (1 / 5 : ℝ) ≤ ((34 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hsmall.le (by norm_num)
      have h2 : ((34 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 34 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [h2] at h1
    have hA'_bound : (A.card : ℝ) ^ (1 / 5 : ℝ) / 34 ≤ (({a₀} : Finset V).card : ℝ) := by
      rw [Finset.card_singleton, Nat.cast_one]
      linarith
    let B_pos : Finset V := B.filter (fun b => G.Adj a₀ b)
    let B_neg : Finset V := B.filter (fun b => ¬ G.Adj a₀ b)
    have hpart : B_pos.card + B_neg.card = B.card :=
      Finset.card_filter_add_card_filter_not _
    by_cases hmaj : B.card ≤ 2 * B_pos.card
    · have hB'_card : (B.card : ℝ) / 4 ≤ (B_pos.card : ℝ) := by
        have hr : (B.card : ℝ) ≤ 2 * (B_pos.card : ℝ) := by exact_mod_cast hmaj
        have hnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
        linarith
      have hB'_ne : B_pos.Nonempty := by
        refine Finset.card_pos.mp ?_
        have : (0 : ℝ) < (B_pos.card : ℝ) :=
          lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hB.card_pos) (by norm_num)) hB'_card
        exact_mod_cast this
      refine ⟨{a₀}, B_pos, Finset.singleton_subset_iff.mpr ha₀, Finset.filter_subset _ B,
        Finset.singleton_nonempty a₀, hB'_ne, hA'_bound, hB'_card, Or.inl ⟨?_, ?_⟩⟩
      · exact hdisj.mono (Finset.singleton_subset_iff.mpr ha₀) (Finset.filter_subset _ B)
      · intro a ha b hb
        rw [Finset.mem_singleton] at ha
        subst ha
        exact (Finset.mem_filter.mp hb).2
    · have hneg_ge : B.card ≤ 2 * B_neg.card := by omega
      have hB'_card : (B.card : ℝ) / 4 ≤ (B_neg.card : ℝ) := by
        have hr : (B.card : ℝ) ≤ 2 * (B_neg.card : ℝ) := by exact_mod_cast hneg_ge
        have hnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
        linarith
      have hB'_ne : B_neg.Nonempty := by
        refine Finset.card_pos.mp ?_
        have : (0 : ℝ) < (B_neg.card : ℝ) :=
          lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hB.card_pos) (by norm_num)) hB'_card
        exact_mod_cast this
      refine ⟨{a₀}, B_neg, Finset.singleton_subset_iff.mpr ha₀, Finset.filter_subset _ B,
        Finset.singleton_nonempty a₀, hB'_ne, hA'_bound, hB'_card, Or.inr ⟨?_, ?_⟩⟩
      · exact hdisj.mono (Finset.singleton_subset_iff.mpr ha₀) (Finset.filter_subset _ B)
      · intro a ha b hb
        rw [Finset.mem_singleton] at ha
        subst ha
        exact (Finset.mem_filter.mp hb).2
  · -- Large `A ≥ 34⁵`: apply `ε`-ultra-homogeneous decomposition at `ε = 1 / (2 * k)`
    have hlarge : (34 : ℝ) ^ (5 : ℕ) ≤ (A.card : ℝ) := not_lt.mp hsmall
    have hrpow_ge : 34 ≤ (A.card : ℝ) ^ (1 / 5 : ℝ) := by
      have h1 : ((34 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) ≤ (A.card : ℝ) ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlarge (by norm_num)
      have h2 : ((34 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 34 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [h2] at h1
    let x : ℝ := (A.card : ℝ) ^ (1 / 5 : ℝ) / 17
    have hx_ge2 : 2 ≤ x := by dsimp only [x]; linarith
    let k : ℕ := Nat.floor x
    have hk_ge2 : 2 ≤ k := Nat.le_floor hx_ge2
    have hk_le_x : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hk_gt : (A.card : ℝ) ^ (1 / 5 : ℝ) / 34 ≤ (k : ℝ) := by
      have hgt : x - 1 < (k : ℝ) := Nat.sub_one_lt_floor x
      have hx2 : (A.card : ℝ) ^ (1 / 5 : ℝ) / 34 = x / 2 := by dsimp only [x]; ring
      linarith
    let ε : ℝ := 1 / (2 * (k : ℝ))
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hε0 : 0 < ε := by dsimp only [ε]; positivity
    have hε1 : ε < 1 := by
      dsimp only [ε]
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
      rw [div_lt_one (by positivity)]
      linarith
    obtain ⟨A₁, B₁, hA₁A, hB₁B, _, hB₁_ne, hA₁_card, hB₁_card, hbranch⟩ :=
      exists_epsPurePair_of_not_isShatteredBy_three G hA hB hε0 hε1 hvc
    have hk_le_A₁ : k ≤ A₁.card := by
      have hx5 : x ^ (5 : ℕ) = (A.card : ℝ) / ((17 : ℝ) ^ (5 : ℕ)) := by
        dsimp only [x]
        rw [div_pow, ← Real.rpow_natCast ((A.card : ℝ) ^ (1 / 5 : ℝ)) 5,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      have hk5_le : (k : ℝ) ^ (5 : ℕ) ≤ (A.card : ℝ) / ((17 : ℝ) ^ (5 : ℕ)) := by
        rw [← hx5]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_x 5
      have hk_r : (k : ℝ) ≤ (ε ^ 4 / 83200) * (A.card : ℝ) := by
        have hε4 : ε ^ 4 / 83200 = 1 / (1331200 * (k : ℝ) ^ 4) := by
          dsimp only [ε]; ring
        rw [hε4]
        have hdenom_pos : 0 < 1331200 * (k : ℝ) ^ 4 := by positivity
        rw [one_div_mul_eq_div, le_div_iff₀ hdenom_pos]
        have h17 : (1331200 : ℝ) * (k : ℝ) ^ 5 ≤ ((17 : ℝ) ^ (5 : ℕ)) * (k : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        have hA_ge : ((17 : ℝ) ^ (5 : ℕ)) * (k : ℝ) ^ 5 ≤ (A.card : ℝ) := by
          exact (le_div_iff₀' (by norm_num : (0 : ℝ) < (17 : ℝ) ^ (5 : ℕ))).mp hk5_le
        linarith [show (k : ℝ) * (1331200 * (k : ℝ) ^ 4) = 1331200 * (k : ℝ) ^ 5 by ring]
      exact_mod_cast (hk_r.trans hA₁_card)
    obtain ⟨A', hA'A₁, hA'_card⟩ := Finset.exists_subset_card_eq hk_le_A₁
    have hA'A : A' ⊆ A := hA'A₁.trans hA₁A
    have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
    have hA'_bound : (A.card : ℝ) ^ (1 / 5 : ℝ) / 34 ≤ (A'.card : ℝ) := by
      rwa [hA'_card]
    rcases hbranch with hcomp | hanti
    · -- `ε`-complete branch: delete all non-neighbors in `B₁` of vertices in `A'`
      let Bad : Finset V := A'.biUnion (fun a => B₁.filter (fun b => ¬ G.Adj a b))
      let B' : Finset V := B₁ \ Bad
      have hBad_lt : (Bad.card : ℝ) < (B₁.card : ℝ) / 2 := by
        have h1 : (Bad.card : ℝ) ≤
            ∑ a ∈ A', ((B₁.filter (fun b => ¬ G.Adj a b)).card : ℝ) := by
          exact_mod_cast (Finset.card_biUnion_le (s := A')
            (t := fun a => B₁.filter (fun b => ¬ G.Adj a b)))
        have h2 : ∑ a ∈ A', ((B₁.filter (fun b => ¬ G.Adj a b)).card : ℝ) <
            ∑ _a ∈ A', (ε * (B₁.card : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hA'_ne (fun a ha => hcomp a (hA'A₁ ha))
        rw [Finset.sum_const, nsmul_eq_mul, hA'_card] at h2
        have h3 : (k : ℝ) * (ε * (B₁.card : ℝ)) = (B₁.card : ℝ) / 2 := by
          dsimp only [ε]
          field_simp [hk_pos.ne']
        linarith
      have hB'_gt : (B₁.card : ℝ) / 2 < (B'.card : ℝ) := by
        have hsub : B₁ ⊆ B' ∪ Bad := by
          intro b hb
          by_cases hbBad : b ∈ Bad
          · exact Finset.mem_union_right _ hbBad
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, hbBad⟩)
        have hle : (B₁.card : ℝ) ≤ (B'.card : ℝ) + (Bad.card : ℝ) := by
          exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le B' Bad))
        linarith
      have hB'_bound : (B.card : ℝ) / 4 ≤ (B'.card : ℝ) := by linarith
      have hB'_ne : B'.Nonempty := by
        refine Finset.card_pos.mp ?_
        have : (0 : ℝ) < (B'.card : ℝ) :=
          lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hB.card_pos) (by norm_num)) hB'_bound
        exact_mod_cast this
      refine ⟨A', B', hA'A, Finset.sdiff_subset.trans hB₁B, hA'_ne, hB'_ne,
        hA'_bound, hB'_bound, Or.inl ⟨hdisj.mono hA'A (Finset.sdiff_subset.trans hB₁B), ?_⟩⟩
      intro a ha b hb
      obtain ⟨hbB₁, hb_not_bad⟩ := Finset.mem_sdiff.mp hb
      by_contra hnot_adj
      exact hb_not_bad (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hbB₁, hnot_adj⟩⟩)
    · -- `ε`-anticomplete branch: delete all neighbors in `B₁` of vertices in `A'`
      let Bad : Finset V := A'.biUnion (fun a => B₁.filter (fun b => G.Adj a b))
      let B' : Finset V := B₁ \ Bad
      have hBad_lt : (Bad.card : ℝ) < (B₁.card : ℝ) / 2 := by
        have h1 : (Bad.card : ℝ) ≤
            ∑ a ∈ A', ((B₁.filter (fun b => G.Adj a b)).card : ℝ) := by
          exact_mod_cast (Finset.card_biUnion_le (s := A')
            (t := fun a => B₁.filter (fun b => G.Adj a b)))
        have h2 : ∑ a ∈ A', ((B₁.filter (fun b => G.Adj a b)).card : ℝ) <
            ∑ _a ∈ A', (ε * (B₁.card : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hA'_ne (fun a ha => hanti a (hA'A₁ ha))
        rw [Finset.sum_const, nsmul_eq_mul, hA'_card] at h2
        have h3 : (k : ℝ) * (ε * (B₁.card : ℝ)) = (B₁.card : ℝ) / 2 := by
          dsimp only [ε]
          field_simp [hk_pos.ne']
        linarith
      have hB'_gt : (B₁.card : ℝ) / 2 < (B'.card : ℝ) := by
        have hsub : B₁ ⊆ B' ∪ Bad := by
          intro b hb
          by_cases hbBad : b ∈ Bad
          · exact Finset.mem_union_right _ hbBad
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, hbBad⟩)
        have hle : (B₁.card : ℝ) ≤ (B'.card : ℝ) + (Bad.card : ℝ) := by
          exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le B' Bad))
        linarith
      have hB'_bound : (B.card : ℝ) / 4 ≤ (B'.card : ℝ) := by linarith
      have hB'_ne : B'.Nonempty := by
        refine Finset.card_pos.mp ?_
        have : (0 : ℝ) < (B'.card : ℝ) :=
          lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hB.card_pos) (by norm_num)) hB'_bound
        exact_mod_cast this
      refine ⟨A', B', hA'A, Finset.sdiff_subset.trans hB₁B, hA'_ne, hB'_ne,
        hA'_bound, hB'_bound, Or.inr ⟨hdisj.mono hA'A (Finset.sdiff_subset.trans hB₁B), ?_⟩⟩
      intro a ha b hb hadj
      obtain ⟨hbB₁, hb_not_bad⟩ := Finset.mem_sdiff.mp hb
      exact hb_not_bad (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hbB₁, hadj⟩⟩)

/-! ## Part 4: Single-Forbidden `C_6` (`cycleGraph 6`) and Dual 3-Prism Pure-Pair Theorems -/

/-- Symmetry of `IsPurePair G A B`. -/
theorem isPurePair_comm {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    IsPurePair G A B ↔ IsPurePair G B A := by
  have hcomp : ∀ X Y : Finset V, IsCompletePair G X Y → IsCompletePair G Y X := by
    rintro X Y ⟨hd, h⟩
    exact ⟨hd.symm, fun b hb a ha => (h a ha b hb).symm⟩
  have hanti : ∀ X Y : Finset V, IsAnticompletePair G X Y → IsAnticompletePair G Y X := by
    rintro X Y ⟨hd, h⟩
    exact ⟨hd.symm, fun b hb a ha hadj => h a ha b hb hadj.symm⟩
  exact ⟨fun h => h.imp (hcomp A B) (hanti A B), fun h => h.imp (hcomp B A) (hanti B A)⟩

/-- **`ε`-Ultra-Homogeneous Linear-by-Linear Decomposition Between Independent Sets in
Single-Forbidden Induced-`C_6`-Free Graphs** (requiring **only** `InducedFree (cycleGraph 6) G`,
with no assumption on `(cycleGraph 6)ᶜ`). -/
theorem exists_epsPurePair_of_indepSet_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {A B : Finset V} (hA_ind : G.IsIndepSet (A : Set V)) (hB_ind : G.IsIndepSet (B : Set V))
    (hA : A.Nonempty) (hB : B.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ A₁ B₁ : Finset V,
      A₁ ⊆ A ∧ B₁ ⊆ B ∧ A₁.Nonempty ∧ B₁.Nonempty ∧
      (ε ^ 4 / 83200) * (A.card : ℝ) ≤ (A₁.card : ℝ) ∧
      (B.card : ℝ) / 2 ≤ (B₁.card : ℝ) ∧
      ((∀ a ∈ A₁, ((B₁.filter (fun b => ¬ G.Adj a b)).card : ℝ) < ε * (B₁.card : ℝ)) ∨
       (∀ a ∈ A₁, ((B₁.filter (fun b => G.Adj a b)).card : ℝ) < ε * (B₁.card : ℝ))) :=
  exists_epsPurePair_of_not_isShatteredBy_three G hA hB hε0 hε1 fun _X hXB hcard =>
    not_isShatteredBy_of_inducedFree_cycleGraph_six hfree hA_ind hB_ind
      (Finset.coe_subset.mpr hXB) hcard

/-- **Polynomial-by-Linear Exact Pure-Pair Theorem Between Independent Sets in Single-Forbidden
Induced-`C_6`-Free Graphs** (`(|A|)^(1/5) / 34 ≤ |A'|` and `|B| / 4 ≤ |B'|`). -/
theorem exists_purePair_of_indepSet_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA_ind : G.IsIndepSet (A : Set V)) (hB_ind : G.IsIndepSet (B : Set V))
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ A' B' : Finset V,
      A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
      (A.card : ℝ) ^ (1 / 5 : ℝ) / 34 ≤ (A'.card : ℝ) ∧
      (B.card : ℝ) / 4 ≤ (B'.card : ℝ) ∧
      IsPurePair G A' B' :=
  exists_purePair_of_not_isShatteredBy_three G hdisj hA hB fun _X hXB hcard =>
    not_isShatteredBy_of_inducedFree_cycleGraph_six hfree hA_ind hB_ind
      (Finset.coe_subset.mpr hXB) hcard

/-- **Linear-by-Polynomial Orientation Between Independent Sets in Single-Forbidden Induced-`C_6`-Free
Graphs** (`|A| / 4 ≤ |A'|` and `(|B|)^(1/5) / 34 ≤ |B'|`), obtained by applying
`exists_purePair_of_indepSet_of_inducedFree_cycleGraph_six` to `(B, A)`. -/
theorem exists_linearLeft_purePair_of_indepSet_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA_ind : G.IsIndepSet (A : Set V)) (hB_ind : G.IsIndepSet (B : Set V))
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ A' B' : Finset V,
      A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
      (A.card : ℝ) / 4 ≤ (A'.card : ℝ) ∧
      (B.card : ℝ) ^ (1 / 5 : ℝ) / 34 ≤ (B'.card : ℝ) ∧
      IsPurePair G A' B' := by
  obtain ⟨B', A', hB'B, hA'A, hB'_ne, hA'_ne, hB'_card, hA'_card, hpure⟩ :=
    exists_purePair_of_indepSet_of_inducedFree_cycleGraph_six hfree hdisj.symm hB_ind hA_ind hB hA
  exact ⟨A', B', hA'A, hB'B, hA'_ne, hB'_ne, hA'_card, hB'_card,
    (isPurePair_comm G B' A').mp hpure⟩

/-- **Dual Polynomial-by-Linear Exact Pure-Pair Theorem Between Disjoint Cliques in Single-Forbidden
3-Prism (`(cycleGraph 6)ᶜ`)-Free Graphs**. -/
theorem exists_purePair_of_clique_of_inducedFree_prism
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hfree : InducedFree (cycleGraph 6)ᶜ G)
    {K₁ K₂ : Finset V} (hdisj : Disjoint K₁ K₂)
    (hK₁_cl : G.IsClique (K₁ : Set V)) (hK₂_cl : G.IsClique (K₂ : Set V))
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) :
    ∃ K₁' K₂' : Finset V,
      K₁' ⊆ K₁ ∧ K₂' ⊆ K₂ ∧ K₁'.Nonempty ∧ K₂'.Nonempty ∧
      (K₁.card : ℝ) ^ (1 / 5 : ℝ) / 34 ≤ (K₁'.card : ℝ) ∧
      (K₂.card : ℝ) / 4 ≤ (K₂'.card : ℝ) ∧
      IsPurePair G K₁' K₂' := by
  classical
  have hfree_c : InducedFree (cycleGraph 6) Gᶜ := by
    have h1 := (inducedFree_compl_iff (cycleGraph 6)ᶜ G).mpr hfree
    rwa [compl_compl] at h1
  have hK₁_ind : Gᶜ.IsIndepSet (K₁ : Set V) := by rwa [isIndepSet_compl]
  have hK₂_ind : Gᶜ.IsIndepSet (K₂ : Set V) := by rwa [isIndepSet_compl]
  obtain ⟨K₁', K₂', h1, h2, hne1, hne2, hc1, hc2, hpure_c⟩ :=
    exists_purePair_of_indepSet_of_inducedFree_cycleGraph_six hfree_c hdisj hK₁_ind hK₂_ind hK₁ hK₂
  exact ⟨K₁', K₂', h1, h2, hne1, hne2, hc1, hc2, (isPurePair_compl_iff G K₁' K₂').mp hpure_c⟩

end TruthMines.ErdosHajnal
