/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Card
public import TruthMines.Core.Combinatorics.MaxFlowMinCut.MaxFlowMinCut
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# The König–Egerváry Theorem

This module proves the **König–Egerváry Theorem** (König 1931; Egerváry 1931; Diestel, *Graph
Theory*, 5th ed., Theorem 2.1.1; Schrijver, *Combinatorial Optimization*, Theorem 16.2) in two
complementary forms:

1. **Bipartite relation form** (`konig_egervary_rel`): for any binary relation `R : α → β → Prop`
   between finite types `α` and `β`, there exist a matching `M : Finset (α × β)` and a vertex
   cover `(U, W) : Finset α × Finset β` with `M.card = U.card + W.card`. The proof reduces
   directly to the Ford–Fulkerson Integrality Theorem (`maxFlow_minCut_integral`) on the standard
   bipartite flow network (unit-capacity source/sink arcs and high-capacity `|α| + |β| + 1`
   cross-arcs).
2. **Mathlib `SimpleGraph` form** (`konig_egervary_simpleGraph`, `konig_egervary_vertexCoverNum`,
   `iSup_isMatching_encard_eq_vertexCoverNum`): for any finite bipartite simple graph
   `G : SimpleGraph V` (`G.IsBipartite`), reusing Mathlib's `SimpleGraph.Subgraph.IsMatching`,
   `SimpleGraph.IsVertexCover`, and `SimpleGraph.vertexCoverNum`, the maximum matching cardinality
   equals `G.vertexCoverNum`.

## References

* D. König, *Gráfok és mátrixok*, Matematikai és Fizikai Lapok 38 (1931), 116–119.
* J. Egerváry, *Matrixok kombinatorius tulajdonságairól*, Matematikai és Fizikai Lapok 38
  (1931), 16–28.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer (2017),
  Chapter 2, Theorem 2.1.1.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003),
  Chapter 16 (Theorem 16.2).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Combinatorics.MaxFlowMinCut

open scoped BigOperators Classical

/-! ### Bipartite Relation Formulation -/

section BipartiteRelation

variable {α β : Type*}

/-- A finite set `M : Finset (α × β)` is a matching of the bipartite relation `R` if every pair
in `M` satisfies `R` and no two distinct pairs share a left or right endpoint. -/
def IsBipartiteMatching (R : α → β → Prop) (M : Finset (α × β)) : Prop :=
  (∀ e ∈ M, R e.1 e.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- A pair `(U, W)` is a vertex cover of the bipartite relation `R` if every edge `(a, b)` with
`R a b` has `a ∈ U` or `b ∈ W`. -/
def IsBipartiteVertexCover (R : α → β → Prop) (U : Finset α) (W : Finset β) : Prop :=
  ∀ a b, R a b → a ∈ U ∨ b ∈ W

/-- Weak duality for bipartite relations: every matching has cardinality at most the size of any
vertex cover. -/
theorem bipartiteMatching_card_le_vertexCover_card {R : α → β → Prop}
    {M : Finset (α × β)} {U : Finset α} {W : Finset β}
    (hM : IsBipartiteMatching R M) (hC : IsBipartiteVertexCover R U W) :
    M.card ≤ U.card + W.card := by
  let M₁ := M.filter (fun e => e.1 ∈ U)
  let M₂ := M.filter (fun e => e.1 ∉ U)
  have hsplit : M₁.card + M₂.card = M.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not M M (fun e => e.1 ∈ U)),
      Finset.filter_union_filter_not_eq]
  have h1 : M₁.card ≤ U.card := by
    have himg : (M₁.image Prod.fst).card = M₁.card :=
      Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq =>
        hM.2.1 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 heq
    rw [← himg]
    exact Finset.card_le_card fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
      exact (Finset.mem_filter.mp he).2
  have h2 : M₂.card ≤ W.card := by
    have himg : (M₂.image Prod.snd).card = M₂.card :=
      Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq =>
        hM.2.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 heq
    rw [← himg]
    exact Finset.card_le_card fun b hb => by
      rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨heM, hnotU⟩
      exact (hC e.1 e.2 (hM.1 e heM)).resolve_left hnotU
  omega

/-- **König–Egerváry Theorem** for finite bipartite relations (König 1931; Egerváry 1931;
Schrijver 2003, Theorem 16.2): there exist a matching `M` and a vertex cover `(U, W)` with
`M.card = U.card + W.card`. Derived from the Ford–Fulkerson Integrality Theorem. -/
theorem konig_egervary_rel [Fintype α] [Fintype β] (R : α → β → Prop) :
    ∃ (M : Finset (α × β)) (U : Finset α) (W : Finset β),
      IsBipartiteMatching R M ∧ IsBipartiteVertexCover R U W ∧ M.card = U.card + W.card := by
  let src : Bool ⊕ (α ⊕ β) := Sum.inl false
  let snk : Bool ⊕ (α ⊕ β) := Sum.inl true
  let lft : α → Bool ⊕ (α ⊕ β) := fun a => Sum.inr (Sum.inl a)
  let rgt : β → Bool ⊕ (α ⊕ β) := fun b => Sum.inr (Sum.inr b)
  let big : ℕ := Fintype.card α + Fintype.card β + 1
  let capNat : (Bool ⊕ (α ⊕ β)) → (Bool ⊕ (α ⊕ β)) → ℕ := fun u v =>
    match u, v with
    | Sum.inl false, Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr _), Sum.inl true => 1
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inr b) => if R a b then big else 0
    | _, _ => 0
  let N : FlowNetwork (Bool ⊕ (α ⊕ β)) :=
    FlowNetwork.ofNat capNat src snk (by simp [src, snk])
  obtain ⟨f, C, hf_int, hfC⟩ :=
    maxFlow_minCut_integral N (FlowNetwork.ofNat_isIntegral capNat src snk (by simp [src, snk]))
  have hval_zero_of_cap : ∀ u v, capNat u v = 0 → f.val u v = 0 := by
    intro u v h0
    have hle : f.val u v ≤ 0 := by
      have := f.le_cap u v
      simpa [N, FlowNetwork.ofNat, h0] using this
    exact le_antisymm hle (f.nonneg u v)
  -- Sum over `Bool ⊕ (α ⊕ β)` splits cleanly into `src`, `snk`, `lft a`, `rgt b`.
  have hsum_split : ∀ g : (Bool ⊕ (α ⊕ β)) → ℝ,
      ∑ x, g x = g src + g snk + (∑ a : α, g (lft a)) + (∑ b : β, g (rgt b)) := by
    intro g
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    dsimp only [src, snk, lft, rgt]
    linarith
  -- Every arc into `src` has capacity 0, and only `lft a` leaves `src` with capacity 1.
  have hval_eq_src : f.value = ∑ a : α, f.val src (lft a) := by
    change ∑ v, f.val src v - ∑ u, f.val u src = _
    rw [hsum_split (fun v => f.val src v), hsum_split (fun u => f.val u src)]
    have h1 : f.val src src = 0 := hval_zero_of_cap src src rfl
    have h2 : f.val src snk = 0 := hval_zero_of_cap src snk rfl
    have h3 : ∀ b : β, f.val src (rgt b) = 0 := fun b => hval_zero_of_cap src (rgt b) rfl
    have h4 : f.val snk src = 0 := hval_zero_of_cap snk src rfl
    have h5 : ∀ a : α, f.val (lft a) src = 0 := fun a => hval_zero_of_cap (lft a) src rfl
    have h6 : ∀ b : β, f.val (rgt b) src = 0 := fun b => hval_zero_of_cap (rgt b) src rfl
    simp [h1, h2, h3, h4, h5, h6]
  -- Flow conservation at `lft a`: `f(src, lft a) = ∑ b, f(lft a, rgt b)`.
  have hcons_left : ∀ a : α, f.val src (lft a) = ∑ b : β, f.val (lft a) (rgt b) := by
    intro a
    have hc := f.conservation (lft a) (by simp [lft, N, FlowNetwork.ofNat, src])
      (by simp [lft, N, FlowNetwork.ofNat, snk])
    rw [hsum_split (fun u => f.val u (lft a)), hsum_split (fun w => f.val (lft a) w)] at hc
    have h1 : f.val snk (lft a) = 0 := hval_zero_of_cap snk (lft a) rfl
    have h2 : ∀ a' : α, f.val (lft a') (lft a) = 0 := fun a' => hval_zero_of_cap (lft a') (lft a) rfl
    have h3 : ∀ b : β, f.val (rgt b) (lft a) = 0 := fun b => hval_zero_of_cap (rgt b) (lft a) rfl
    have h4 : f.val (lft a) src = 0 := hval_zero_of_cap (lft a) src rfl
    have h5 : f.val (lft a) snk = 0 := hval_zero_of_cap (lft a) snk rfl
    have h6 : ∀ a' : α, f.val (lft a) (lft a') = 0 := fun a' => hval_zero_of_cap (lft a) (lft a') rfl
    simp only [h1, h2, h3, h4, h5, h6, Finset.sum_const_zero, add_zero, zero_add] at hc
    exact hc
  -- Flow conservation at `rgt b`: `∑ a, f(lft a, rgt b) = f(rgt b, snk)`.
  have hcons_right : ∀ b : β, ∑ a : α, f.val (lft a) (rgt b) = f.val (rgt b) snk := by
    intro b
    have hc := f.conservation (rgt b) (by simp [rgt, N, FlowNetwork.ofNat, src])
      (by simp [rgt, N, FlowNetwork.ofNat, snk])
    rw [hsum_split (fun u => f.val u (rgt b)), hsum_split (fun w => f.val (rgt b) w)] at hc
    have h1 : f.val src (rgt b) = 0 := hval_zero_of_cap src (rgt b) rfl
    have h2 : f.val snk (rgt b) = 0 := hval_zero_of_cap snk (rgt b) rfl
    have h3 : ∀ b' : β, f.val (rgt b') (rgt b) = 0 := fun b' => hval_zero_of_cap (rgt b') (rgt b) rfl
    have h4 : f.val (rgt b) src = 0 := hval_zero_of_cap (rgt b) src rfl
    have h5 : ∀ a : α, f.val (rgt b) (lft a) = 0 := fun a => hval_zero_of_cap (rgt b) (lft a) rfl
    have h6 : ∀ b' : β, f.val (rgt b) (rgt b') = 0 := fun b' => hval_zero_of_cap (rgt b) (rgt b') rfl
    simp only [h1, h2, h3, h4, h5, h6, Finset.sum_const_zero, add_zero, zero_add] at hc
    exact hc
  have hrow_le_one : ∀ a : α, ∑ b : β, f.val (lft a) (rgt b) ≤ 1 := by
    intro a
    rw [← hcons_left a]
    simpa [N, FlowNetwork.ofNat, capNat, src, lft] using f.le_cap src (lft a)
  have hcol_le_one : ∀ b : β, ∑ a : α, f.val (lft a) (rgt b) ≤ 1 := by
    intro b
    rw [hcons_right b]
    simpa [N, FlowNetwork.ofNat, capNat, rgt, snk] using f.le_cap (rgt b) snk
  -- Every cross-edge flow value is `0` or `1`.
  have hzero_or_one : ∀ a b, f.val (lft a) (rgt b) = 0 ∨ f.val (lft a) (rgt b) = 1 := by
    intro a b
    rcases hf_int (lft a) (rgt b) with ⟨n, hn⟩
    have hle : f.val (lft a) (rgt b) ≤ 1 := by
      calc f.val (lft a) (rgt b) ≤ ∑ b' : β, f.val (lft a) (rgt b') :=
            Finset.single_le_sum (fun b' _ => f.nonneg (lft a) (rgt b')) (Finset.mem_univ b)
        _ ≤ 1 := hrow_le_one a
    rw [hn] at hle ⊢
    have hn_le : n ≤ 1 := by exact_mod_cast hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn_le with rfl | rfl
    · left; norm_num
    · right; norm_num
  -- Extract the matching `M`.
  let M : Finset (α × β) := Finset.univ.filter fun e => f.val (lft e.1) (rgt e.2) = 1
  have hM : IsBipartiteMatching R M := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      have h1 : f.val (lft e.1) (rgt e.2) = 1 := (Finset.mem_filter.mp he).2
      by_contra hnotR
      have h0 : f.val (lft e.1) (rgt e.2) = 0 :=
        hval_zero_of_cap (lft e.1) (rgt e.2) (by simp [capNat, lft, rgt, hnotR])
      linarith
    · intro e₁ he₁ e₂ he₂ hfst
      have h1 : f.val (lft e₁.1) (rgt e₁.2) = 1 := (Finset.mem_filter.mp he₁).2
      have h2 : f.val (lft e₁.1) (rgt e₂.2) = 1 := by
        rw [hfst]; exact (Finset.mem_filter.mp he₂).2
      by_contra hne
      have hsnd : e₁.2 ≠ e₂.2 := fun h => hne (Prod.ext hfst h)
      have hsum2 : f.val (lft e₁.1) (rgt e₁.2) + f.val (lft e₁.1) (rgt e₂.2) ≤
          ∑ b : β, f.val (lft e₁.1) (rgt b) :=
        Finset.add_le_sum (fun b _ => f.nonneg (lft e₁.1) (rgt b))
          (Finset.mem_univ e₁.2) (Finset.mem_univ e₂.2) hsnd
      linarith [hrow_le_one e₁.1]
    · intro e₁ he₁ e₂ he₂ hsnd
      have h1 : f.val (lft e₁.1) (rgt e₁.2) = 1 := (Finset.mem_filter.mp he₁).2
      have h2 : f.val (lft e₂.1) (rgt e₁.2) = 1 := by
        rw [hsnd]; exact (Finset.mem_filter.mp he₂).2
      by_contra hne
      have hfst : e₁.1 ≠ e₂.1 := fun h => hne (Prod.ext h hsnd)
      have hsum2 : f.val (lft e₁.1) (rgt e₁.2) + f.val (lft e₂.1) (rgt e₁.2) ≤
          ∑ a : α, f.val (lft a) (rgt e₁.2) :=
        Finset.add_le_sum (fun a _ => f.nonneg (lft a) (rgt e₁.2))
          (Finset.mem_univ e₁.1) (Finset.mem_univ e₂.1) hfst
      linarith [hcol_le_one e₁.2]
  have hM_val : (M.card : ℝ) = f.value := by
    rw [hval_eq_src]
    simp_rw [hcons_left]
    rw [← Fintype.sum_prod_type']
    have hite : ∀ e : α × β, f.val (lft e.1) (rgt e.2) = if e ∈ M then (1 : ℝ) else 0 := by
      intro e
      by_cases he : e ∈ M
      · simp only [he, ↓reduceIte]; exact (Finset.mem_filter.mp he).2
      · simp only [he, ↓reduceIte]
        rcases hzero_or_one e.1 e.2 with h0 | h1
        · exact h0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1⟩) he
    simp_rw [hite]
    simp
  -- Bound the minimum cut capacity strictly below `big`.
  have hC_lt_big : C.capacity < (big : ℝ) := by
    have hle := isMinimum_of_eq_flowValue hfC (STCut.sourceSingleton N)
    have hsrc_cap : (STCut.sourceSingleton N).capacity ≤ (Fintype.card α : ℝ) := by
      unfold STCut.capacity STCut.sourceSingleton
      simp only [Finset.sum_singleton]
      change ∑ v ∈ ({src} : Finset _)ᶜ, N.cap src v ≤ (Fintype.card α : ℝ)
      have hle_all : ∑ v ∈ ({src} : Finset _)ᶜ, N.cap src v ≤ ∑ v, N.cap src v :=
        Finset.sum_le_univ_sum_of_nonneg (fun v => N.cap_nonneg src v)
      have hall : ∑ v, N.cap src v = (Fintype.card α : ℝ) := by
        rw [hsum_split (fun v => N.cap src v)]
        simp [N, FlowNetwork.ofNat, capNat, src, snk, lft, rgt]
      linarith
    have hbig : (Fintype.card α : ℝ) < (big : ℝ) := by
      dsimp only [big]
      push_cast
      linarith
    linarith
  -- Extract the vertex cover `(U, W)` from the minimum cut `C`.
  let U : Finset α := Finset.univ.filter fun a => lft a ∉ C.S
  let W : Finset β := Finset.univ.filter fun b => rgt b ∈ C.S
  have hUW : IsBipartiteVertexCover R U W := by
    intro a b hab
    by_contra hnot
    push Not at hnot
    have ha_in : lft a ∈ C.S := by
      by_contra ha_out
      exact hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_out⟩)
    have hb_out : rgt b ∈ C.Sᶜ := by
      rw [Finset.mem_compl]
      intro hb_in
      exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_in⟩)
    have hge_big : (big : ℝ) ≤ C.capacity := by
      unfold STCut.capacity
      have hterm : N.cap (lft a) (rgt b) = (big : ℝ) := by
        simp [N, FlowNetwork.ofNat, capNat, lft, rgt, hab]
      rw [← hterm]
      calc N.cap (lft a) (rgt b)
          ≤ ∑ v ∈ C.Sᶜ, N.cap (lft a) v :=
            Finset.single_le_sum (fun v _ => N.cap_nonneg (lft a) v) hb_out
        _ ≤ ∑ u ∈ C.S, ∑ v ∈ C.Sᶜ, N.cap u v :=
            Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => N.cap_nonneg u v) ha_in
    linarith
  -- Lower-bound `C.capacity` by `U.card + W.card`.
  have hUW_le_C : (U.card + W.card : ℝ) ≤ C.capacity := by
    let S_src : Finset (Bool ⊕ (α ⊕ β)) := {src}
    let S_W : Finset (Bool ⊕ (α ⊕ β)) := W.image rgt
    have hdisj : Disjoint S_src S_W := by
      rw [Finset.disjoint_singleton_left]
      simp [S_W, src, rgt]
    have hsub : S_src ∪ S_W ⊆ C.S := by
      rw [Finset.union_subset_iff]
      refine ⟨Finset.singleton_subset_iff.mpr C.source_mem, ?_⟩
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      exact (Finset.mem_filter.mp hb).2
    have hcap_ge :
        (∑ v ∈ C.Sᶜ, N.cap src v) + ∑ u ∈ S_W, ∑ v ∈ C.Sᶜ, N.cap u v ≤ C.capacity := by
      unfold STCut.capacity
      calc (∑ v ∈ C.Sᶜ, N.cap src v) + ∑ u ∈ S_W, ∑ v ∈ C.Sᶜ, N.cap u v
          = ∑ u ∈ S_src ∪ S_W, ∑ v ∈ C.Sᶜ, N.cap u v := by
            rw [Finset.sum_union hdisj, Finset.sum_singleton]
        _ ≤ ∑ u ∈ C.S, ∑ v ∈ C.Sᶜ, N.cap u v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun u _ _ => Finset.sum_nonneg fun v _ => N.cap_nonneg u v)
    have hU_le : (U.card : ℝ) ≤ ∑ v ∈ C.Sᶜ, N.cap src v := by
      have hsubU : U.image lft ⊆ C.Sᶜ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        exact Finset.mem_compl.mpr (Finset.mem_filter.mp ha).2
      have hcardU : (U.image lft).card = U.card :=
        Finset.card_image_of_injective U fun _ _ h => by simpa [lft] using h
      calc (U.card : ℝ) = ∑ _ ∈ U.image lft, (1 : ℝ) := by simp [hcardU]
        _ = ∑ v ∈ U.image lft, N.cap src v := by
            apply Finset.sum_congr rfl
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
            simp [N, FlowNetwork.ofNat, capNat, src, lft]
        _ ≤ ∑ v ∈ C.Sᶜ, N.cap src v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubU (fun v _ _ => N.cap_nonneg src v)
    have hW_le : (W.card : ℝ) ≤ ∑ u ∈ S_W, ∑ v ∈ C.Sᶜ, N.cap u v := by
      have hcardW : S_W.card = W.card :=
        Finset.card_image_of_injective W fun _ _ h => by simpa [rgt] using h
      have hsnk_mem : snk ∈ C.Sᶜ := Finset.mem_compl.mpr C.sink_not_mem
      calc (W.card : ℝ) = ∑ _ ∈ S_W, (1 : ℝ) := by simp [hcardW]
        _ ≤ ∑ u ∈ S_W, ∑ v ∈ C.Sᶜ, N.cap u v := by
            apply Finset.sum_le_sum
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨b, _, rfl⟩
            have h1 : (1 : ℝ) = N.cap (rgt b) snk := by
              simp [N, FlowNetwork.ofNat, capNat, rgt, snk]
            rw [h1]
            exact Finset.single_le_sum (fun v _ => N.cap_nonneg (rgt b) v) hsnk_mem
    linarith
  have hweak := bipartiteMatching_card_le_vertexCover_card hM hUW
  have hge : U.card + W.card ≤ M.card := by
    have : ((U.card + W.card : ℕ) : ℝ) ≤ (M.card : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  exact ⟨M, U, W, hM, hUW, le_antisymm hweak hge⟩

end BipartiteRelation

/-! ### Mathlib `SimpleGraph` Formulation -/

section SimpleGraphKonig

variable {V : Type*}

/-- Weak duality for arbitrary simple graphs: the edge cardinality of any matching `M` is at most
the cardinality of any vertex cover `S` (using Mathlib's `SimpleGraph.Subgraph.IsMatching` and
`SimpleGraph.IsVertexCover`). -/
theorem subgraph_isMatching_encard_le_isVertexCover {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {S : Set V} (hS : G.IsVertexCover S) :
    M.edgeSet.encard ≤ S.encard := by
  have hex : ∀ e : M.edgeSet, ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ S := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : M.Adj u w := (SimpleGraph.Subgraph.mem_edgeSet (G' := M)).mp he
      rcases hS (M.adj_sub hadj) with hu | hw
      · exact ⟨u, Sym2.mem_mk_left u w, hu⟩
      · exact ⟨w, Sym2.mem_mk_right u w, hw⟩
  choose f hf_mem hf_S using hex
  have hinj : Function.Injective (fun e : M.edgeSet => (⟨f e, hf_S e⟩ : S)) := by
    intro e₁ e₂ hfeq
    have hfv : f e₁ = f e₂ := congrArg Subtype.val hfeq
    apply Subtype.ext
    rcases e₁ with ⟨s₁, hs₁⟩
    rcases e₂ with ⟨s₂, hs₂⟩
    dsimp only at hfv ⊢
    induction s₁ using Sym2.ind with
    | _ u₁ w₁ =>
      induction s₂ using Sym2.ind with
      | _ u₂ w₂ =>
        have h1 : M.Adj u₁ w₁ := (SimpleGraph.Subgraph.mem_edgeSet (G' := M)).mp hs₁
        have h2 : M.Adj u₂ w₂ := (SimpleGraph.Subgraph.mem_edgeSet (G' := M)).mp hs₂
        have hm1 : f ⟨s(u₁, w₁), hs₁⟩ = u₁ ∨ f ⟨s(u₁, w₁), hs₁⟩ = w₁ :=
          Sym2.mem_iff.mp (hf_mem ⟨s(u₁, w₁), hs₁⟩)
        have hm2 : f ⟨s(u₂, w₂), hs₂⟩ = u₂ ∨ f ⟨s(u₂, w₂), hs₂⟩ = w₂ :=
          Sym2.mem_iff.mp (hf_mem ⟨s(u₂, w₂), hs₂⟩)
        rcases hm1 with h1u | h1w <;> rcases hm2 with h2u | h2w
        · have hu : u₁ = u₂ := h1u.symm.trans (hfv.trans h2u)
          subst hu
          rw [hM.eq_of_adj_left h1 h2]
        · have hu : u₁ = w₂ := h1u.symm.trans (hfv.trans h2w)
          subst hu
          rw [hM.eq_of_adj_left h1 h2.symm, Sym2.eq_swap]
        · have hw : w₁ = u₂ := h1w.symm.trans (hfv.trans h2u)
          subst hw
          rw [hM.eq_of_adj_left h1.symm h2, Sym2.eq_swap]
        · have hw : w₁ = w₂ := h1w.symm.trans (hfv.trans h2w)
          subst hw
          rw [hM.eq_of_adj_right h1 h2]
  have hle := Function.Embedding.encard_le ⟨fun e => ⟨f e, hf_S e⟩, hinj⟩
  simpa [Set.encard_coe_eq_coe_finsetCard] using hle

/-- Every matching in a simple graph has at most `G.vertexCoverNum` edges. -/
theorem subgraph_isMatching_encard_le_vertexCoverNum {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.encard ≤ G.vertexCoverNum := by
  obtain ⟨S, hS_card, hS_cov⟩ := SimpleGraph.vertexCoverNum_exists G
  rw [← hS_card]
  exact subgraph_isMatching_encard_le_isVertexCover hM hS_cov

/-- **König–Egerváry Theorem** for finite bipartite `SimpleGraph`s (Diestel, Theorem 2.1.1;
Schrijver, Theorem 16.2): every finite bipartite simple graph admits a matching `M` and a vertex
cover `S` with `M.edgeSet.ncard = S.card`. -/
theorem konig_egervary_simpleGraph [Fintype V] {G : SimpleGraph V} (hG : G.IsBipartite) :
    ∃ (M : G.Subgraph) (S : Finset V),
      M.IsMatching ∧ G.IsVertexCover (S : Set V) ∧ M.edgeSet.ncard = S.card := by
  obtain ⟨A, B, hAB⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hG
  let α := {v : V // v ∈ A}
  let β := {v : V // v ∈ B}
  let R : α → β → Prop := fun a b => G.Adj a.1 b.1
  obtain ⟨M₀, U, W, hM₀, hUW, hcard⟩ := konig_egervary_rel R
  have hdisj : Disjoint A B := hAB.disjoint
  have hne_AB : ∀ (a : α) (b : β), a.1 ≠ b.1 :=
    fun a b h => Set.disjoint_left.mp hdisj a.2 (h ▸ b.2)
  let M : G.Subgraph :=
    { verts := {v : V | ∃ e ∈ M₀, v = e.1.1 ∨ v = e.2.1}
      Adj := fun v w => ∃ e ∈ M₀, (v = e.1.1 ∧ w = e.2.1) ∨ (v = e.2.1 ∧ w = e.1.1)
      adj_sub := by
        rintro v w ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hM₀.1 e he
        · exact (hM₀.1 e he).symm
      edge_vert := by
        rintro v w ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨e, he, Or.inl rfl⟩
        · exact ⟨e, he, Or.inr rfl⟩
      symm := ⟨by
        rintro v w ⟨e, he, h | h⟩
        · exact ⟨e, he, Or.inr ⟨h.2, h.1⟩⟩
        · exact ⟨e, he, Or.inl ⟨h.2, h.1⟩⟩⟩ }
  have hM_match : M.IsMatching := by
    rintro v ⟨e, he, rfl | rfl⟩
    · refine ⟨e.2.1, ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨e', he', ⟨h1, rfl⟩ | ⟨h1, _⟩⟩
      · have heq : e' = e := hM₀.2.1 e' he' e he (Subtype.ext h1.symm)
        rw [heq]
      · exact absurd h1 (hne_AB e.1 e'.2)
    · refine ⟨e.1.1, ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨e', he', ⟨h1, _⟩ | ⟨h1, rfl⟩⟩
      · exact absurd h1.symm (hne_AB e'.1 e.2)
      · have heq : e' = e := hM₀.2.2 e' he' e he (Subtype.ext h1.symm)
        rw [heq]
  have hM_edgeSet : M.edgeSet = (fun e : α × β => s(e.1.1, e.2.1)) '' (M₀ : Set (α × β)) := by
    ext s
    induction s using Sym2.ind with
    | _ v w =>
      constructor
      · intro hs
        rcases (SimpleGraph.Subgraph.mem_edgeSet (G' := M)).mp hs with
          ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨e, he, rfl⟩
        · exact ⟨e, he, Sym2.eq_swap⟩
      · rintro ⟨e, he, hseq⟩
        rw [← hseq]
        exact (SimpleGraph.Subgraph.mem_edgeSet (G' := M)).mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
  have hM_ncard : M.edgeSet.ncard = M₀.card := by
    rw [hM_edgeSet, ← Finset.coe_image, Set.ncard_coe_finset]
    apply Finset.card_image_of_injOn
    intro e₁ _ e₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · exact absurd h1 (hne_AB e₁.1 e₂.2)
  let S : Finset V := U.image Subtype.val ∪ W.image Subtype.val
  have hS_cov : G.IsVertexCover (S : Set V) := by
    intro v w hadj
    rcases hAB.mem_of_adj hadj with ⟨hvA, hwB⟩ | ⟨hvB, hwA⟩
    · rcases hUW ⟨v, hvA⟩ ⟨w, hwB⟩ hadj with hu | hw
      · left
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu))
      · right
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
    · rcases hUW ⟨w, hwA⟩ ⟨v, hvB⟩ hadj.symm with hu | hw
      · right
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu))
      · left
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
  have hS_disj : Disjoint (U.image Subtype.val) (W.image Subtype.val) := by
    rw [Finset.disjoint_left]
    intro v hvU hvW
    rcases Finset.mem_image.mp hvU with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hvW with ⟨b, _, hba⟩
    exact hne_AB a b hba.symm
  have hS_card : S.card = U.card + W.card := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hS_disj,
      Finset.card_image_of_injective U Subtype.val_injective,
      Finset.card_image_of_injective W Subtype.val_injective]
  exact ⟨M, S, hM_match, hS_cov, by rw [hM_ncard, hS_card, hcard]⟩

/-- **König–Egerváry Theorem** in terms of Mathlib's `SimpleGraph.vertexCoverNum`: every finite
bipartite simple graph has a matching whose edge cardinality equals `G.vertexCoverNum`. -/
theorem konig_egervary_vertexCoverNum [Fintype V] {G : SimpleGraph V} (hG : G.IsBipartite) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.encard = G.vertexCoverNum := by
  obtain ⟨M, S, hM, hS, hcard⟩ := konig_egervary_simpleGraph hG
  refine ⟨M, hM, le_antisymm (subgraph_isMatching_encard_le_vertexCoverNum hM) ?_⟩
  have hle : G.vertexCoverNum ≤ (S : Set V).encard := hS.vertexCoverNum_le
  have hM_fin : M.edgeSet.Finite := Set.toFinite M.edgeSet
  rw [← hM_fin.cast_ncard_eq, hcard, ← Set.encard_coe_eq_coe_finsetCard]
  exact hle

/-- Strong duality in `ℕ∞`: for any finite bipartite simple graph, the supremum of matching
cardinalities equals `G.vertexCoverNum`. -/
theorem iSup_isMatching_encard_eq_vertexCoverNum [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    (⨆ (M : G.Subgraph) (_ : M.IsMatching), M.edgeSet.encard) = G.vertexCoverNum := by
  apply le_antisymm
  · exact iSup₂_le fun _ hM => subgraph_isMatching_encard_le_vertexCoverNum hM
  · obtain ⟨M, hM, hEq⟩ := konig_egervary_vertexCoverNum hG
    rw [← hEq]
    exact le_iSup₂ (f := fun (M : G.Subgraph) (_ : M.IsMatching) => M.edgeSet.encard) M hM

end SimpleGraphKonig

end TruthMines.Core.Combinatorics.MaxFlowMinCut
