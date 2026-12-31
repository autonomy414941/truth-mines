/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Preorder.Chain
public import TruthMines.Core.Combinatorics.MaxFlowMinCut.KonigEgervary
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Height
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Dilworth's Chain-Decomposition Theorem and Mirsky's Dual Theorem

This module formalizes **Dilworth's Theorem** (Dilworth 1950; Fulkerson 1956; Diestel, *Graph
Theory*, 5th ed., Corollary 2.5.2; Schrijver, *Combinatorial Optimization*, Theorem 14.2) and
**Mirsky's Dual Theorem** (Mirsky 1971; Schrijver 2003, Chapter 14, §14.1) directly over Mathlib's
`PartialOrder`, `IsChain`, and `IsAntichain`.

## Main theorems

* `card_antichain_le_card_chainCover`: weak duality for Dilworth — every antichain has
  cardinality at most the number of chains in any chain cover.
* `dilworth`: **Dilworth's Theorem** for any finite partial order `(α, ≤)`: there exist an
  antichain `A : Finset α` and a partition `C : Finset (Finset α)` of `univ` into nonempty
  pairwise disjoint chains such that `A.card = C.card`. Proved via Fulkerson's 1956 reduction
  to the König–Egerváry Theorem (`konig_egervary_rel`) on the split bipartite graph `(α, α, <)`.
* `dilworth_finset`: Dilworth's Theorem for any finite subset `S : Finset α` of an arbitrary
  partial order `(α, ≤)`.
* `card_chain_le_card_antichainCover`: weak duality for Mirsky — every chain has cardinality at
  most the number of antichains in any antichain cover.
* `mirsky`: **Mirsky's Theorem** for any finite partial order `(α, ≤)`: there exist a chain
  `K : Finset α` and a partition `𝒜 : Finset (Finset α)` of `univ` into nonempty pairwise
  disjoint antichains such that `K.card = 𝒜.card`.
* `mirsky_finset`: Mirsky's Theorem for any finite subset `S : Finset α` of an arbitrary
  partial order `(α, ≤)`.
* `poset_chain_or_antichain`: chain–antichain product theorem: if `r * s < Fintype.card α`,
  then `α` contains either a chain of cardinality `> r` or an antichain of cardinality `> s`.

## References

* R. P. Dilworth, *A decomposition theorem for partially ordered sets*, Ann. of Math. (2) 51
  (1950), 161–166.
* D. R. Fulkerson, *Note on Dilworth's decomposition theorem for partially ordered sets*,
  Proc. Amer. Math. Soc. 7 (1956), 701–702.
* L. Mirsky, *A dual of Dilworth's decomposition theorem*, Amer. Math. Monthly 78 (1971),
  876–877.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer (2017),
  Chapter 2, Corollary 2.5.2.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003),
  Chapter 14 (§14.1–§14.2, Theorem 14.2).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Combinatorics.MaxFlowMinCut

open scoped Classical

/-! ### Weak Duality for Chains and Antichains -/

section WeakDuality

variable {α : Type*} [PartialOrder α]

/-- Weak duality for Dilworth's theorem: an antichain meets each chain in at most one element,
so its cardinality is at most the size of any family of chains covering it. -/
theorem card_antichain_le_card_chainCover {A : Finset α} {C : Finset (Finset α)}
    (hA : IsAntichain (· ≤ ·) (A : Set α))
    (hC : ∀ c ∈ C, IsChain (· ≤ ·) (c : Set α))
    (hcov : ∀ x ∈ A, ∃ c ∈ C, x ∈ c) :
    A.card ≤ C.card := by
  have hex : ∀ x : α, ∃ c : Finset α, x ∈ A → c ∈ C ∧ x ∈ c := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨c, hcC, hxc⟩ := hcov x hx
      exact ⟨c, fun _ => ⟨hcC, hxc⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose f hf using hex
  have hinj : Set.InjOn f (A : Set α) := by
    intro x hx y hy hxy
    by_contra hne
    have hfx := hf x (Finset.mem_coe.mp hx)
    have hfy := hf y (Finset.mem_coe.mp hy)
    rw [← hxy] at hfy
    have hchain := hC (f x) hfx.1
    rcases hchain hfx.2 hfy.2 hne with hle | hle
    · exact hA hx hy hne hle
    · exact hA hy hx (Ne.symm hne) hle
  calc A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ C.card := Finset.card_le_card fun c hc => by
        rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
        exact (hf x hx).1

/-- Weak duality for Mirsky's theorem: a chain meets each antichain in at most one element,
so its cardinality is at most the size of any family of antichains covering it. -/
theorem card_chain_le_card_antichainCover {K : Finset α} {𝒜 : Finset (Finset α)}
    (hK : IsChain (· ≤ ·) (K : Set α))
    (h𝒜 : ∀ a ∈ 𝒜, IsAntichain (· ≤ ·) (a : Set α))
    (hcov : ∀ x ∈ K, ∃ a ∈ 𝒜, x ∈ a) :
    K.card ≤ 𝒜.card := by
  have hex : ∀ x : α, ∃ a : Finset α, x ∈ K → a ∈ 𝒜 ∧ x ∈ a := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨a, ha𝒜, hxa⟩ := hcov x hx
      exact ⟨a, fun _ => ⟨ha𝒜, hxa⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose f hf using hex
  have hinj : Set.InjOn f (K : Set α) := by
    intro x hx y hy hxy
    by_contra hne
    have hfx := hf x (Finset.mem_coe.mp hx)
    have hfy := hf y (Finset.mem_coe.mp hy)
    rw [← hxy] at hfy
    have hanti := h𝒜 (f x) hfx.1
    rcases hK hx hy hne with hle | hle
    · exact hanti hfx.2 hfy.2 hne hle
    · exact hanti hfy.2 hfx.2 (Ne.symm hne) hle
  calc K.card = (K.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ 𝒜.card := Finset.card_le_card fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        exact (hf x hx).1

end WeakDuality

/-! ### Dilworth's Chain-Decomposition Theorem -/

section Dilworth

variable {α : Type*} [PartialOrder α]

/-- **Dilworth's Chain-Decomposition Theorem** (Dilworth 1950; Fulkerson 1956; Diestel,
Corollary 2.5.2; Schrijver 2003, Theorem 14.2): every finite partial order `(α, ≤)` admits an
antichain `A` and a partition `C` of `Finset.univ` into nonempty pairwise disjoint chains such
that `A.card = C.card`. Proved via Fulkerson's reduction to `konig_egervary_rel`. -/
theorem dilworth [Fintype α] [DecidableEq α] :
    ∃ (A : Finset α) (C : Finset (Finset α)),
      IsAntichain (· ≤ ·) (A : Set α) ∧
      (∀ c ∈ C, IsChain (· ≤ ·) (c : Set α)) ∧
      (∀ c ∈ C, c.Nonempty) ∧
      (C : Set (Finset α)).PairwiseDisjoint id ∧
      C.biUnion id = Finset.univ ∧
      A.card = C.card := by
  obtain ⟨M, U, W, hM, hUW, hcard⟩ := konig_egervary_rel (α := α) (β := α) (· < ·)
  let step : α → α → Prop := fun x y => (x, y) ∈ M
  have hstep_lt : ∀ {x y}, step x y → x < y := fun h => hM.1 _ h
  have hstep_right_uniq : ∀ {x y₁ y₂}, step x y₁ → step x y₂ → y₁ = y₂ := by
    intro x y₁ y₂ h1 h2
    exact congrArg Prod.snd (hM.2.1 (x, y₁) h1 (x, y₂) h2 rfl)
  have hstep_left_uniq : ∀ {x₁ x₂ y}, step x₁ y → step x₂ y → x₁ = x₂ := by
    intro x₁ x₂ y h1 h2
    exact congrArg Prod.fst (hM.2.2 (x₁, y) h1 (x₂, y) h2 rfl)
  have hrt_le : ∀ {x y}, Relation.ReflTransGen step x y → x ≤ y := by
    intro x y h
    induction h with
    | refl => exact le_rfl
    | tail _ hxy ih => exact ih.trans (le_of_lt (hstep_lt hxy))
  have hrt_linear : ∀ {r x y},
      Relation.ReflTransGen step r x → Relation.ReflTransGen step r y →
      Relation.ReflTransGen step x y ∨ Relation.ReflTransGen step y x := by
    intro r x y hrx hry
    induction hrx using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl hry
    | @head a b hab _ ih =>
      rcases Relation.ReflTransGen.cases_head hry with rfl | ⟨c, hac, hcy⟩
      · exact Or.inr (Relation.ReflTransGen.head hab ‹_›)
      · have hbc : b = c := hstep_right_uniq hab hac
        subst hbc
        exact ih hcy
  let starts : Finset α := Finset.univ.filter fun x => ∀ u, ¬ step u x
  -- Every vertex is reachable along `step` from a unique starting vertex in `starts`.
  have hex_start : ∀ y : α, ∃ r ∈ starts, Relation.ReflTransGen step r y := by
    have haux : ∀ n : ℕ, ∀ y : α, (Finset.univ.filter fun z => z < y).card ≤ n →
        ∃ r ∈ starts, Relation.ReflTransGen step r y := by
      intro n
      induction n with
      | zero =>
        intro y hy
        by_cases hpred : ∃ u, step u y
        · rcases hpred with ⟨u, huy⟩
          have hmem : u ∈ Finset.univ.filter (fun z => z < y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, hstep_lt huy⟩
          have hpos : 0 < (Finset.univ.filter fun z => z < y).card :=
            Finset.card_pos.mpr ⟨u, hmem⟩
          omega
        · push Not at hpred
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpred⟩, Relation.ReflTransGen.refl⟩
      | succ n ih =>
        intro y hy
        by_cases hpred : ∃ u, step u y
        · rcases hpred with ⟨u, huy⟩
          have hss : (Finset.univ.filter fun z => z < u) ⊂
              (Finset.univ.filter fun z => z < y) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz => Finset.mem_filter.mpr
              ⟨Finset.mem_univ z, lt_trans (Finset.mem_filter.mp hz).2 (hstep_lt huy)⟩, ?_⟩
            intro heq
            have hu_in : u ∈ Finset.univ.filter (fun z => z < y) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ u, hstep_lt huy⟩
            rw [← heq] at hu_in
            exact lt_irrefl u (Finset.mem_filter.mp hu_in).2
          have hlt : (Finset.univ.filter fun z => z < u).card <
              (Finset.univ.filter fun z => z < y).card := Finset.card_lt_card hss
          obtain ⟨r, hr, hru⟩ := ih u (by omega)
          exact ⟨r, hr, hru.tail huy⟩
        · push Not at hpred
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpred⟩, Relation.ReflTransGen.refl⟩
    intro y
    exact haux _ y le_rfl
  have huniq_start : ∀ {r₁ r₂ y : α}, r₁ ∈ starts → r₂ ∈ starts →
      Relation.ReflTransGen step r₁ y → Relation.ReflTransGen step r₂ y → r₁ = r₂ := by
    intro r₁ r₂ y hr₁ hr₂ h1 h2
    induction h1 with
    | refl =>
      rcases Relation.ReflTransGen.cases_tail h2 with rfl | ⟨u, _, huy⟩
      · rfl
      · exact absurd huy ((Finset.mem_filter.mp hr₁).2 u)
    | @tail b c _ hbc ih =>
      rcases Relation.ReflTransGen.cases_tail h2 with rfl | ⟨u, hru, huc⟩
      · exact absurd hbc ((Finset.mem_filter.mp hr₂).2 b)
      · have hbu : b = u := hstep_left_uniq hbc huc
        subst hbu
        exact ih hru
  let chainOf : α → Finset α := fun r => Finset.univ.filter fun y => Relation.ReflTransGen step r y
  let C : Finset (Finset α) := starts.image chainOf
  have hchainOf_self : ∀ r, r ∈ chainOf r := fun r =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, Relation.ReflTransGen.refl⟩
  have hchainOf_inj : Set.InjOn chainOf (starts : Set α) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hmem : r₁ ∈ chainOf r₂ := heq ▸ hchainOf_self r₁
    exact huniq_start (Finset.mem_coe.mp hr₁) (Finset.mem_coe.mp hr₂)
      Relation.ReflTransGen.refl (Finset.mem_filter.mp hmem).2
  have hC_chains : ∀ c ∈ C, IsChain (· ≤ ·) (c : Set α) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨r, _, rfl⟩
    intro x hx y hy _
    have hrx : Relation.ReflTransGen step r x := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hry : Relation.ReflTransGen step r y := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    rcases hrt_linear hrx hry with hxy | hyx
    · exact Or.inl (hrt_le hxy)
    · exact Or.inr (hrt_le hyx)
  have hC_nonempty : ∀ c ∈ C, c.Nonempty := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨r, _, rfl⟩
    exact ⟨r, hchainOf_self r⟩
  have hC_disj : (C : Set (Finset α)).PairwiseDisjoint id := by
    intro c₁ hc₁ c₂ hc₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hc₁) with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hc₂) with ⟨r₂, hr₂, rfl⟩
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have heq : r₁ = r₂ := huniq_start hr₁ hr₂
      (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
    exact hne (congrArg chainOf heq)
  have hC_cover : C.biUnion id = Finset.univ := by
    ext y
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨r, hr, hry⟩ := hex_start y
    exact ⟨chainOf r, Finset.mem_image_of_mem chainOf hr,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hry⟩⟩
  have hstarts_eq : starts = Finset.univ \ M.image Prod.snd := by
    ext x
    simp only [starts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_image, Prod.exists, exists_eq_right, not_exists]
    rfl
  have hC_card : C.card = Fintype.card α - M.card := by
    have hsnd_card : (M.image Prod.snd).card = M.card :=
      Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => hM.2.2 e₁ he₁ e₂ he₂ heq
    rw [Finset.card_image_of_injOn hchainOf_inj, hstarts_eq,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hsnd_card]
  -- Extract the antichain `A = univ \ (U ∪ W)`.
  let A : Finset α := Finset.univ \ (U ∪ W)
  have hA_anti : IsAntichain (· ≤ ·) (A : Set α) := by
    intro x hx y hy hne hle
    have hlt : x < y := lt_of_le_of_ne hle hne
    have hx' : x ∉ U ∪ W := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2
    have hy' : y ∉ U ∪ W := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hy)).2
    rcases hUW x y hlt with hxU | hyW
    · exact hx' (Finset.mem_union_left W hxU)
    · exact hy' (Finset.mem_union_right U hyW)
  have hA_ge : C.card ≤ A.card := by
    have hUW_card : (U ∪ W).card ≤ M.card := by
      rw [hcard]
      exact Finset.card_union_le U W
    have hA_card : A.card = Fintype.card α - (U ∪ W).card := by
      dsimp only [A]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    rw [hC_card, hA_card]
    omega
  have hA_le : A.card ≤ C.card :=
    card_antichain_le_card_chainCover hA_anti hC_chains fun x _ => by
      have hx : x ∈ C.biUnion id := hC_cover ▸ Finset.mem_univ x
      simpa using hx
  exact ⟨A, C, hA_anti, hC_chains, hC_nonempty, hC_disj, hC_cover, le_antisymm hA_le hA_ge⟩

/-- **Dilworth's Theorem for a finite subset `S`** of an arbitrary partial order `(α, ≤)`. -/
theorem dilworth_finset [DecidableEq α] (S : Finset α) :
    ∃ (A : Finset α) (C : Finset (Finset α)),
      A ⊆ S ∧
      IsAntichain (· ≤ ·) (A : Set α) ∧
      (∀ c ∈ C, IsChain (· ≤ ·) (c : Set α)) ∧
      (∀ c ∈ C, c.Nonempty) ∧
      (C : Set (Finset α)).PairwiseDisjoint id ∧
      C.biUnion id = S ∧
      A.card = C.card := by
  obtain ⟨A', C', hA', hC'_chains, hC'_ne, hC'_disj, hC'_cov, hcard⟩ :=
    dilworth (α := {x : α // x ∈ S})
  let lift : Finset {x : α // x ∈ S} → Finset α := fun s => s.image Subtype.val
  let A : Finset α := lift A'
  let C : Finset (Finset α) := C'.image lift
  have hlift_inj : Function.Injective lift := by
    intro s₁ s₂ h
    ext x
    have hx : x.1 ∈ lift s₁ ↔ x.1 ∈ lift s₂ := by rw [h]
    simpa [lift] using hx
  refine ⟨A, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    exact a.2
  · intro x hx y hy hne hle
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact hA' ha hb (fun h => hne (congrArg Subtype.val h)) hle
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
    intro x hx y hy hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact hC'_chains c' hc' ha hb (fun h => hne (congrArg Subtype.val h))
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
    exact (hC'_ne c' hc').image Subtype.val
  · intro c₁ hc₁ c₂ hc₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hc₁) with ⟨c₁', hc₁', rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hc₂) with ⟨c₂', hc₂', rfl⟩
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, haeq⟩
    have ha : a₁ = a₂ := Subtype.ext haeq.symm
    subst ha
    have hdisj := hC'_disj hc₁' hc₂' (fun h => hne (congrArg lift h))
    exact Finset.disjoint_left.mp hdisj ha₁ ha₂
  · ext x
    simp only [C, Finset.mem_biUnion, id_eq, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨c', _, rfl⟩, hxc⟩
      rcases Finset.mem_image.mp hxc with ⟨a, _, rfl⟩
      exact a.2
    · intro hx
      have hmem : (⟨x, hx⟩ : {y : α // y ∈ S}) ∈ Finset.univ := Finset.mem_univ _
      rw [← hC'_cov] at hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨c', hc', hac'⟩
      exact ⟨lift c', ⟨c', hc', rfl⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, hac', rfl⟩⟩
  · dsimp only [A, C, lift]
    rw [Finset.card_image_of_injective A' Subtype.val_injective,
      Finset.card_image_of_injective C' hlift_inj, hcard]

end Dilworth

/-! ### Mirsky's Dual Theorem -/

section Mirsky

variable {α : Type*} [PartialOrder α]

/-- Finite `ℕ`-valued specialization of Mathlib's `Set.chainHeight` on `Set.Iic x`. -/
private noncomputable def elemHeight [Fintype α] (x : α) : ℕ :=
  ((Set.Iic x).chainHeight (· ≤ ·)).toNat

private theorem elemHeight_cast [Fintype α] (x : α) :
    (elemHeight x : ℕ∞) = (Set.Iic x).chainHeight (· ≤ ·) :=
  ENat.natCast_toNat (Set.chainHeight_ne_top_of_finite (Set.Iic x) (· ≤ ·) (Set.toFinite _))

private theorem one_le_elemHeight [Fintype α] (x : α) : 1 ≤ elemHeight x := by
  have h1 : (1 : ℕ∞) ≤ (Set.Iic x).chainHeight (· ≤ ·) :=
    (Set.one_le_chainHeight_iff (Set.Iic x) (· ≤ ·)).mpr ⟨x, le_rfl⟩
  rw [← elemHeight_cast x] at h1
  exact_mod_cast h1

private theorem exists_chain_card_eq_elemHeight [Fintype α] (x : α) :
    ∃ c : Finset α, IsChain (· ≤ ·) (c : Set α) ∧ (∀ y ∈ c, y ≤ x) ∧ c.card = elemHeight x := by
  obtain ⟨t, ht_sub, ht_card, ht_chain⟩ :=
    Set.exists_eq_chainHeight_of_finite (Set.Iic x) (· ≤ ·) (Set.toFinite _)
  have hfin : t.Finite := Set.toFinite t
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · simpa [Set.Finite.coe_toFinset] using ht_chain
  · intro y hy
    exact ht_sub (hfin.mem_toFinset.mp hy)
  · have he : (hfin.toFinset.card : ℕ∞) = (elemHeight x : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset, ht_card, elemHeight_cast]
    exact Nat.cast_inj.mp he

private theorem elemHeight_strictMono [Fintype α] : StrictMono (elemHeight (α := α)) := by
  intro x y hxy
  obtain ⟨c, hchain, hle, hcard⟩ := exists_chain_card_eq_elemHeight x
  have hy_not_mem : y ∉ c := fun hy => not_lt_of_ge (hle y hy) hxy
  have hchain' : IsChain (· ≤ ·) ((insert y c : Finset α) : Set α) := by
    intro u hu v hv huv
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact absurd rfl huv
    · exact Or.inr ((hle v hv).trans (le_of_lt hxy))
    · exact Or.inl ((hle u hu).trans (le_of_lt hxy))
    · exact hchain hu hv huv
  have hsub' : ((insert y c : Finset α) : Set α) ⊆ Set.Iic y := by
    intro z hz
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz
    · exact le_rfl
    · exact (hle z hz).trans (le_of_lt hxy)
  have hle_enat : (((insert y c).card : ℕ) : ℕ∞) ≤ (elemHeight y : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, elemHeight_cast]
    exact Set.encard_le_chainHeight_of_isChain (Set.Iic y) _ hsub' hchain'
  have hle_nat : (insert y c).card ≤ elemHeight y := Nat.cast_le.mp hle_enat
  rw [Finset.card_insert_of_notMem hy_not_mem, hcard] at hle_nat
  omega

/-- **Mirsky's Theorem** (Mirsky 1971; Schrijver 2003, Chapter 14, §14.1): every finite partial order
`(α, ≤)` admits a chain `K` and a partition `𝒜` of `Finset.univ` into nonempty pairwise
disjoint antichains such that `K.card = 𝒜.card`. -/
theorem mirsky [Fintype α] [DecidableEq α] :
    ∃ (K : Finset α) (𝒜 : Finset (Finset α)),
      IsChain (· ≤ ·) (K : Set α) ∧
      (∀ a ∈ 𝒜, IsAntichain (· ≤ ·) (a : Set α)) ∧
      (∀ a ∈ 𝒜, a.Nonempty) ∧
      (𝒜 : Set (Finset α)).PairwiseDisjoint id ∧
      𝒜.biUnion id = Finset.univ ∧
      K.card = 𝒜.card := by
  by_cases hempty : (Finset.univ : Finset α).Nonempty
  · let H : ℕ := (Finset.univ : Finset α).sup elemHeight
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup Finset.univ hempty elemHeight
    obtain ⟨K, hK_chain, _, hK_card⟩ := exists_chain_card_eq_elemHeight x₀
    have hKH : K.card = H := by rw [hK_card, ← hx₀]
    have hK_inj : Set.InjOn elemHeight (K : Set α) := by
      intro u hu v hv heq
      by_contra hne
      rcases hK_chain hu hv hne with hle | hle
      · exact absurd heq (ne_of_lt (elemHeight_strictMono (lt_of_le_of_ne hle hne)))
      · exact absurd heq (ne_of_gt (elemHeight_strictMono (lt_of_le_of_ne hle (Ne.symm hne))))
    have hK_sub : K.image elemHeight ⊆ Finset.Icc 1 H := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨one_le_elemHeight x, Finset.le_sup (Finset.mem_univ x)⟩
    have hK_img_eq : K.image elemHeight = Finset.Icc 1 H := by
      apply Finset.eq_of_subset_of_card_le hK_sub
      rw [Finset.card_image_of_injOn hK_inj, hKH, Nat.card_Icc]
      have hH_pos : 1 ≤ H := by
        rcases hempty with ⟨x, _⟩
        exact (one_le_elemHeight x).trans (Finset.le_sup (Finset.mem_univ x))
      omega
    let level : ℕ → Finset α := fun k => Finset.univ.filter fun x => elemHeight x = k
    let 𝒜 : Finset (Finset α) := (Finset.Icc 1 H).image level
    have hlevel_ne : ∀ k ∈ Finset.Icc 1 H, (level k).Nonempty := by
      intro k hk
      rw [← hK_img_eq] at hk
      rcases Finset.mem_image.mp hk with ⟨x, _, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
    have hlevel_inj : Set.InjOn level (Finset.Icc 1 H : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      obtain ⟨x, hx⟩ := hlevel_ne k₁ (Finset.mem_coe.mp hk₁)
      have hx₂ : x ∈ level k₂ := heq ▸ hx
      exact (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx₂).2
    refine ⟨K, 𝒜, hK_chain, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
      intro x hx y hy hne hle
      have hlt : x < y := lt_of_le_of_ne hle hne
      have h1 : elemHeight x = k := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have h2 : elemHeight y = k := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      exact absurd (h1.trans h2.symm) (ne_of_lt (elemHeight_strictMono hlt))
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
      exact hlevel_ne k hk
    · intro a₁ ha₁ a₂ ha₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ha₁) with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ha₂) with ⟨k₂, _, rfl⟩
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have heq : k₁ = k₂ :=
        (Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2
      exact hne (congrArg level heq)
    · ext x
      simp only [𝒜, Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_univ, iff_true]
      refine ⟨level (elemHeight x),
        ⟨elemHeight x, Finset.mem_Icc.mpr ⟨one_le_elemHeight x,
          Finset.le_sup (Finset.mem_univ x)⟩, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
    · dsimp only [𝒜]
      rw [Finset.card_image_of_injOn hlevel_inj, hKH, Nat.card_Icc]
      have hH_pos : 1 ≤ H := by
        rcases hempty with ⟨x, _⟩
        exact (one_le_elemHeight x).trans (Finset.le_sup (Finset.mem_univ x))
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    refine ⟨∅, ∅, by simp, by simp, by simp, by simp, ?_, rfl⟩
    simp [hempty]

/-- **Mirsky's Theorem for a finite subset `S`** of an arbitrary partial order `(α, ≤)`. -/
theorem mirsky_finset [DecidableEq α] (S : Finset α) :
    ∃ (K : Finset α) (𝒜 : Finset (Finset α)),
      K ⊆ S ∧
      IsChain (· ≤ ·) (K : Set α) ∧
      (∀ a ∈ 𝒜, IsAntichain (· ≤ ·) (a : Set α)) ∧
      (∀ a ∈ 𝒜, a.Nonempty) ∧
      (𝒜 : Set (Finset α)).PairwiseDisjoint id ∧
      𝒜.biUnion id = S ∧
      K.card = 𝒜.card := by
  obtain ⟨K', 𝒜', hK', h𝒜'_anti, h𝒜'_ne, h𝒜'_disj, h𝒜'_cov, hcard⟩ :=
    mirsky (α := {x : α // x ∈ S})
  let lift : Finset {x : α // x ∈ S} → Finset α := fun s => s.image Subtype.val
  let K : Finset α := lift K'
  let 𝒜 : Finset (Finset α) := 𝒜'.image lift
  have hlift_inj : Function.Injective lift := by
    intro s₁ s₂ h
    ext x
    have hx : x.1 ∈ lift s₁ ↔ x.1 ∈ lift s₂ := by rw [h]
    simpa [lift] using hx
  refine ⟨K, 𝒜, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    exact a.2
  · intro x hx y hy hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact hK' ha hb (fun h => hne (congrArg Subtype.val h))
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    intro x hx y hy hne hle
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨v, hv, rfl⟩
    exact h𝒜'_anti a' ha' hu hv (fun h => hne (congrArg Subtype.val h)) hle
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    exact (h𝒜'_ne a' ha').image Subtype.val
  · intro a₁ ha₁ a₂ ha₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha₁) with ⟨a₁', ha₁', rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha₂) with ⟨a₂', ha₂', rfl⟩
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨u₂, hu₂, hueq⟩
    have hu : u₁ = u₂ := Subtype.ext hueq.symm
    subst hu
    have hdisj := h𝒜'_disj ha₁' ha₂' (fun h => hne (congrArg lift h))
    exact Finset.disjoint_left.mp hdisj hu₁ hu₂
  · ext x
    simp only [𝒜, Finset.mem_biUnion, id_eq, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a', _, rfl⟩, hxa⟩
      rcases Finset.mem_image.mp hxa with ⟨u, _, rfl⟩
      exact u.2
    · intro hx
      have hmem : (⟨x, hx⟩ : {y : α // y ∈ S}) ∈ Finset.univ := Finset.mem_univ _
      rw [← h𝒜'_cov] at hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨a', ha', hua'⟩
      exact ⟨lift a', ⟨a', ha', rfl⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, hua', rfl⟩⟩
  · dsimp only [K, 𝒜, lift]
    rw [Finset.card_image_of_injective K' Subtype.val_injective,
      Finset.card_image_of_injective 𝒜' hlift_inj, hcard]

/-- Chain–antichain product theorem (corollary of Mirsky's theorem): any finite partial order
with more than `r * s` elements contains either a chain of cardinality strictly greater than `r`
or an antichain of cardinality strictly greater than `s`. -/
theorem poset_chain_or_antichain [Fintype α] (r s : ℕ) (h : r * s < Fintype.card α) :
    (∃ K : Finset α, IsChain (· ≤ ·) (K : Set α) ∧ r < K.card) ∨
    (∃ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) ∧ s < A.card) := by
  obtain ⟨K, 𝒜, hK, h𝒜_anti, _, _, h𝒜_cov, hcard⟩ := mirsky (α := α)
  by_cases hr : r < K.card
  · exact Or.inl ⟨K, hK, hr⟩
  · right
    by_contra hno
    push Not at hno
    have hsum : (Finset.univ : Finset α).card ≤ 𝒜.card * s := by
      calc (Finset.univ : Finset α).card = (𝒜.biUnion id).card := by rw [h𝒜_cov]
        _ ≤ ∑ a ∈ 𝒜, a.card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ 𝒜, s := Finset.sum_le_sum fun a ha => hno a (h𝒜_anti a ha)
        _ = 𝒜.card * s := by simp
    have hle : 𝒜.card * s ≤ r * s := Nat.mul_le_mul_right s (by omega)
    rw [Finset.card_univ] at hsum
    omega

end Mirsky

end TruthMines.Core.Combinatorics.MaxFlowMinCut
