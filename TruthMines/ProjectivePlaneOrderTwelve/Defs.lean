import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Configuration
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective Planes of Order 12, Subplanes of Order 3, and Maximal-Arc `S(2, 4, 40)` Designs

This module establishes the foundational combinatorial incidence bridge from a finite projective
plane of order `12` (`Configuration.ProjectivePlane P L` with `ProjectivePlane.order P L = 12`)
containing an order-`3` subplane `(S_P, S_L)` to its `27`-point degree-`3` maximal arc of free
points, its `40`-point degree-`4` maximal arc `K = S_P ∪ F`, and the induced Steiner system
`S(2, 4, 40)` (`SteinerFourForty`), together with the abstract pairwise line-intersection theorem
for order-`3` subplanes inside any `S(2, 4, 40)`.
-/

set_option autoImplicit false

namespace TruthMines.ProjectivePlaneOrderTwelve

open scoped BigOperators
open Configuration

/-! ## Abstract Steiner systems `S(2, 4, 40)` -/

/-- A Steiner system `S(2, 4, 40)` on a `40`-element finite point type `V`: a family of `4`-element
blocks such that every pair of distinct points lies in a unique block. -/
structure SteinerFourForty (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The point set has cardinality `40`. -/
  card_points : Fintype.card V = 40
  /-- The family of `4`-element blocks. -/
  blocks : Finset (Finset V)
  /-- Every block has cardinality `4`. -/
  block_card : ∀ ⦃B : Finset V⦄, B ∈ blocks → B.card = 4
  /-- Every pair of distinct points lies in a unique block. -/
  existsUnique_block : ∀ ⦃x y : V⦄, x ≠ y → ∃! B : Finset V, B ∈ blocks ∧ x ∈ B ∧ y ∈ B

/-- An isomorphism between two `S(2, 4, 40)` Steiner systems. -/
structure SteinerIso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D₁ : SteinerFourForty V) (D₂ : SteinerFourForty W) where
  /-- Point bijection. -/
  toEquiv : V ≃ W
  /-- Block preservation in both directions. -/
  map_mem_blocks : ∀ {B : Finset V}, B.image toEquiv ∈ D₂.blocks ↔ B ∈ D₁.blocks

namespace SteinerFourForty

variable {V : Type*} [Fintype V] [DecidableEq V] (D : SteinerFourForty V)

/-- Two distinct blocks of `D` share at most one point. -/
theorem inter_card_le_one {B₁ B₂ : Finset V} (h₁ : B₁ ∈ D.blocks) (h₂ : B₂ ∈ D.blocks)
    (hne : B₁ ≠ B₂) : (B₁ ∩ B₂).card ≤ 1 := by
  by_contra hgt
  rw [Nat.not_le] at hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
  rw [Finset.mem_inter] at hx hy
  obtain ⟨B, -, huniq⟩ := D.existsUnique_block hxy
  have e₁ : B₁ = B := huniq B₁ ⟨h₁, hx.1, hy.1⟩
  have e₂ : B₂ = B := huniq B₂ ⟨h₂, hx.2, hy.2⟩
  exact hne (e₁.trans e₂.symm)

/-- The blocks of `D` passing through a point `x`. -/
def blocksThrough (x : V) : Finset (Finset V) :=
  D.blocks.filter (x ∈ ·)

/-- Every point of `D` lies in exactly `13` blocks (`(40 - 1) / (4 - 1) = 13`). -/
theorem card_blocksThrough (x : V) : (D.blocksThrough x).card = 13 := by
  have hunion : (D.blocksThrough x).biUnion (fun B => B.erase x) = Finset.univ.erase x := by
    ext y
    simp only [Finset.mem_biUnion, blocksThrough, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨B, -, ⟨hyx, -⟩⟩
      exact hyx
    · intro hyx
      obtain ⟨B, ⟨hB, hBx, hBy⟩, -⟩ := D.existsUnique_block (Ne.symm hyx)
      exact ⟨B, ⟨hB, hBx⟩, hyx, hBy⟩
  have hdisj : Set.PairwiseDisjoint (↑(D.blocksThrough x)) (fun B : Finset V => B.erase x) := by
    intro B₁ hB₁ B₂ hB₂ hne
    simp only [Finset.mem_coe, blocksThrough, Finset.mem_filter] at hB₁ hB₂
    change Disjoint (B₁.erase x) (B₂.erase x)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [Finset.mem_erase] at hy₁ hy₂
    obtain ⟨B, -, huniq⟩ := D.existsUnique_block (Ne.symm hy₁.1)
    exact hne ((huniq B₁ ⟨hB₁.1, hB₁.2, hy₁.2⟩).trans (huniq B₂ ⟨hB₂.1, hB₂.2, hy₂.2⟩).symm)
  have hcard_union : ((D.blocksThrough x).biUnion (fun B => B.erase x)).card =
      3 * (D.blocksThrough x).card := by
    rw [Finset.card_biUnion hdisj]
    have hsum : ∀ B ∈ D.blocksThrough x, (B.erase x).card = 3 := by
      intro B hB
      simp only [blocksThrough, Finset.mem_filter] at hB
      rw [Finset.card_erase_of_mem hB.2, D.block_card hB.1]
    rw [Finset.sum_const_nat hsum, mul_comm]
  have hcard_rhs : (Finset.univ.erase x).card = 39 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, D.card_points]
  rw [hunion] at hcard_union
  omega

/-- Every `S(2, 4, 40)` design has exactly `130` blocks (`40 * 13 / 4 = 130`). -/
theorem card_blocks : D.blocks.card = 130 := by
  have h1 : ∑ x : V, (D.blocksThrough x).card = 40 * 13 := by
    simp only [D.card_blocksThrough, Finset.sum_const, Finset.card_univ, D.card_points, smul_eq_mul]
  have h2 : ∑ x : V, (D.blocksThrough x).card = ∑ B ∈ D.blocks, B.card := by
    simp only [blocksThrough]
    rw [Finset.sum_congr rfl (fun x _ => Finset.card_filter (x ∈ ·) D.blocks)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [← Finset.card_filter, Finset.filter_univ_mem]
  have h3 : ∑ B ∈ D.blocks, B.card = D.blocks.card * 4 := by
    rw [Finset.sum_const_nat (fun B hB => D.block_card hB)]
  omega

/-- An order-`3` subplane of `D` is a `13`-element block-closed point subset `U ⊆ V`. -/
def IsOrderThreeSubplane (U : Finset V) : Prop :=
  U.card = 13 ∧
    ∀ ⦃x y : V⦄, x ∈ U → y ∈ U → x ≠ y →
      ∀ ⦃B : Finset V⦄, B ∈ D.blocks → x ∈ B → y ∈ B → B ⊆ U

/-- The blocks of `D` contained in a point subset `U`. -/
def internalBlocks (U : Finset V) : Finset (Finset V) :=
  D.blocks.filter (· ⊆ U)

/-- In an order-`3` subplane `U`, every point of `U` lies on exactly `4` internal blocks. -/
theorem card_internalBlocks_through {U : Finset V} (hU : D.IsOrderThreeSubplane U)
    {x : V} (hx : x ∈ U) : ((D.internalBlocks U).filter (x ∈ ·)).card = 4 := by
  have hunion : ((D.internalBlocks U).filter (x ∈ ·)).biUnion (fun B => B.erase x) =
      U.erase x := by
    ext y
    simp only [Finset.mem_biUnion, internalBlocks, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨B, ⟨⟨-, hBU⟩, -⟩, hyx, hyB⟩
      exact ⟨hyx, hBU hyB⟩
    · rintro ⟨hyx, hyU⟩
      obtain ⟨B, ⟨hB, hBx, hBy⟩, -⟩ := D.existsUnique_block (Ne.symm hyx)
      exact ⟨B, ⟨⟨hB, hU.2 hx hyU (Ne.symm hyx) hB hBx hBy⟩, hBx⟩, hyx, hBy⟩
  have hdisj : Set.PairwiseDisjoint (↑((D.internalBlocks U).filter (x ∈ ·)))
      (fun B : Finset V => B.erase x) := by
    intro B₁ hB₁ B₂ hB₂ hne
    simp only [Finset.mem_coe, internalBlocks, Finset.mem_filter] at hB₁ hB₂
    change Disjoint (B₁.erase x) (B₂.erase x)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [Finset.mem_erase] at hy₁ hy₂
    obtain ⟨B, -, huniq⟩ := D.existsUnique_block (Ne.symm hy₁.1)
    exact hne ((huniq B₁ ⟨hB₁.1.1, hB₁.2, hy₁.2⟩).trans
      (huniq B₂ ⟨hB₂.1.1, hB₂.2, hy₂.2⟩).symm)
  have hcard : (((D.internalBlocks U).filter (x ∈ ·)).biUnion (fun B => B.erase x)).card =
      3 * ((D.internalBlocks U).filter (x ∈ ·)).card := by
    rw [Finset.card_biUnion hdisj]
    have hsum : ∀ B ∈ (D.internalBlocks U).filter (x ∈ ·), (B.erase x).card = 3 := by
      intro B hB
      simp only [internalBlocks, Finset.mem_filter] at hB
      rw [Finset.card_erase_of_mem hB.2, D.block_card hB.1.1]
    rw [Finset.sum_const_nat hsum, mul_comm]
  have hrhs : (U.erase x).card = 12 := by
    rw [Finset.card_erase_of_mem hx, hU.1]
  rw [hunion] at hcard
  omega

/-- Every order-`3` subplane `U` of `D` contains exactly `13` internal blocks. -/
theorem card_internalBlocks {U : Finset V} (hU : D.IsOrderThreeSubplane U) :
    (D.internalBlocks U).card = 13 := by
  have h1 : ∑ x ∈ U, ((D.internalBlocks U).filter (x ∈ ·)).card = 13 * 4 := by
    rw [Finset.sum_const_nat (fun x hx => D.card_internalBlocks_through hU hx), hU.1]
  have h2 : ∑ x ∈ U, ((D.internalBlocks U).filter (x ∈ ·)).card =
      ∑ B ∈ D.internalBlocks U, B.card := by
    rw [Finset.sum_congr rfl (fun x _ => Finset.card_filter (x ∈ ·) (D.internalBlocks U))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun B hB => ?_)
    simp only [internalBlocks, Finset.mem_filter] at hB
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hB.2 h, h⟩⟩
  have h3 : ∑ B ∈ D.internalBlocks U, B.card = (D.internalBlocks U).card * 4 := by
    refine Finset.sum_const_nat (fun B hB => ?_)
    simp only [internalBlocks, Finset.mem_filter] at hB
    exact D.block_card hB.1
  omega

/-- Any two internal blocks of an order-`3` subplane `U` meet in at least one point of `U`. -/
theorem internalBlocks_inter_nonempty {U : Finset V} (hU : D.IsOrderThreeSubplane U)
    {B₁ B₂ : Finset V} (h₁ : B₁ ∈ D.internalBlocks U) (h₂ : B₂ ∈ D.internalBlocks U) :
    (B₁ ∩ B₂).Nonempty := by
  simp only [internalBlocks, Finset.mem_filter] at h₁ h₂
  by_cases heq : B₁ = B₂
  · subst heq
    rw [Finset.inter_self, ← Finset.card_pos, D.block_card h₁.1]
    omega
  · by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hB₂_pos : B₂.Nonempty := by
      rw [← Finset.card_pos, D.block_card h₂.1]; omega
    obtain ⟨p, hpB₂⟩ := hB₂_pos
    have hpU : p ∈ U := h₂.2 hpB₂
    have hp_not_B₁ : p ∉ B₁ := by
      intro hpB₁
      have : p ∈ B₁ ∩ B₂ := Finset.mem_inter.mpr ⟨hpB₁, hpB₂⟩
      rw [hempty] at this
      simp at this
    let joinBlock : ∀ q ∈ B₁, Finset V := fun q hq =>
      Classical.choose (D.existsUnique_block (fun hpq : p = q => hp_not_B₁ (hpq ▸ hq)))
    have hjoin_mem : ∀ (q : V) (hq : q ∈ B₁),
        joinBlock q hq ∈ (D.internalBlocks U).filter (p ∈ ·) ∧ q ∈ joinBlock q hq := by
      intro q hq
      have hne : p ≠ q := fun hpq => hp_not_B₁ (hpq ▸ hq)
      have hspec := (Classical.choose_spec (D.existsUnique_block hne)).1
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hspec.1, hU.2 hpU (h₁.2 hq) hne hspec.1 hspec.2.1 hspec.2.2⟩, hspec.2.1⟩, hspec.2.2⟩
    let img : Finset (Finset V) := B₁.attach.image (fun q => joinBlock q.1 q.2)
    have himg_sub : img ⊆ ((D.internalBlocks U).filter (p ∈ ·)).erase B₂ := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨⟨q, hq⟩, -, rfl⟩
      have hm := hjoin_mem q hq
      rw [Finset.mem_erase]
      refine ⟨?_, hm.1⟩
      intro hJB₂
      have hqB₂ : q ∈ B₂ := hJB₂ ▸ hm.2
      have : q ∈ B₁ ∩ B₂ := Finset.mem_inter.mpr ⟨hq, hqB₂⟩
      rw [hempty] at this
      simp at this
    have himg_card : img.card = 4 := by
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_attach, D.block_card h₁.1]
      · intro ⟨q₁, hq₁⟩ _ ⟨q₂, hq₂⟩ _ hEq
        ext
        by_contra hqne
        have hm₁ := hjoin_mem q₁ hq₁
        have hm₂ := hjoin_mem q₂ hq₂
        simp only [Finset.mem_filter, internalBlocks] at hm₁ hm₂
        have hEqJ : joinBlock q₁ hq₁ = joinBlock q₂ hq₂ := hEq
        have hJ_ne_B₁ : joinBlock q₁ hq₁ ≠ B₁ := by
          intro hJB₁
          exact hp_not_B₁ (hJB₁ ▸ hm₁.1.2)
        have hle := D.inter_card_le_one hm₁.1.1.1 h₁.1 hJ_ne_B₁
        have htwo : ({q₁, q₂} : Finset V) ⊆ joinBlock q₁ hq₁ ∩ B₁ := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hm₁.2, hq₁⟩
          · exact Finset.mem_inter.mpr ⟨hEqJ.symm ▸ hm₂.2, hq₂⟩
        have h2card : ({q₁, q₂} : Finset V).card = 2 := Finset.card_pair hqne
        have := Finset.card_le_card htwo
        omega
    have hB₂_in : B₂ ∈ (D.internalBlocks U).filter (p ∈ ·) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr h₂, hpB₂⟩
    have herase_card : (((D.internalBlocks U).filter (p ∈ ·)).erase B₂).card = 3 := by
      rw [Finset.card_erase_of_mem hB₂_in, D.card_internalBlocks_through hU hpU]
    have := Finset.card_le_card himg_sub
    omega

/-- Any two distinct internal blocks of an order-`3` subplane `U` meet in a single point of `U`. -/
theorem internalBlocks_inter_card_one {U : Finset V} (hU : D.IsOrderThreeSubplane U)
    {B₁ B₂ : Finset V} (h₁ : B₁ ∈ D.internalBlocks U) (h₂ : B₂ ∈ D.internalBlocks U)
    (hne : B₁ ≠ B₂) : (B₁ ∩ B₂).card = 1 := by
  have hpos : 0 < (B₁ ∩ B₂).card := Finset.card_pos.mpr (D.internalBlocks_inter_nonempty hU h₁ h₂)
  simp only [internalBlocks, Finset.mem_filter] at h₁ h₂
  have hle := D.inter_card_le_one h₁.1 h₂.1 hne
  omega

/-- Every block `B` of `D` meets any order-`3` subplane `U` in `1` or `4` points; in particular, no
block of `D` is disjoint from `U` (`13 + 13 * 9 = 130`). -/
theorem block_inter_subplane_nonempty {U : Finset V} (hU : D.IsOrderThreeSubplane U)
    {B : Finset V} (hB : B ∈ D.blocks) : (B ∩ U).Nonempty := by
  let tangents : Finset (Finset V) := D.blocks \ D.internalBlocks U
  have htan_inter_le : ∀ B' ∈ tangents, (B' ∩ U).card ≤ 1 := by
    intro B' hB'
    rw [Finset.mem_sdiff, internalBlocks, Finset.mem_filter] at hB'
    by_contra hgt
    rw [Nat.not_le] at hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_inter] at hx hy
    exact hB'.2 ⟨hB'.1, hU.2 hx.2 hy.2 hxy hB'.1 hx.1 hy.1⟩
  have hsum_tan : ∑ B' ∈ tangents, (B' ∩ U).card = 13 * 9 := by
    have hswap : ∑ B' ∈ tangents, (B' ∩ U).card =
        ∑ x ∈ U, (tangents.filter (x ∈ ·)).card := by
      trans (∑ B' ∈ tangents, ∑ x ∈ U, if x ∈ B' then 1 else 0)
      · refine Finset.sum_congr rfl (fun B' _ => ?_)
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.card_filter]
    have hconst : ∀ x ∈ U, (tangents.filter (x ∈ ·)).card = 9 := by
      intro x hx
      have hsub : (D.internalBlocks U).filter (x ∈ ·) ⊆ D.blocksThrough x := by
        intro B' hB'
        simp only [internalBlocks, blocksThrough, Finset.mem_filter] at hB' ⊢
        exact ⟨hB'.1.1, hB'.2⟩
      have hsdiff : tangents.filter (x ∈ ·) =
          D.blocksThrough x \ ((D.internalBlocks U).filter (x ∈ ·)) := by
        ext B'
        simp only [tangents, blocksThrough, Finset.mem_filter, Finset.mem_sdiff]
        tauto
      rw [hsdiff, Finset.card_sdiff_of_subset hsub, D.card_blocksThrough x,
        D.card_internalBlocks_through hU hx]
    rw [hswap, Finset.sum_const_nat hconst, hU.1]
  have htan_card : tangents.card = 117 := by
    have hsub : D.internalBlocks U ⊆ D.blocks := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub, D.card_blocks, D.card_internalBlocks hU]
  by_cases hBin : B ∈ D.internalBlocks U
  · simp only [internalBlocks, Finset.mem_filter] at hBin
    rw [Finset.inter_eq_left.mpr hBin.2, ← Finset.card_pos, D.block_card hBin.1]
    omega
  · have hBtan : B ∈ tangents := Finset.mem_sdiff.mpr ⟨hB, hBin⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hB0 : (B ∩ U).card = 0 := by rw [hempty]; rfl
    have hsplit : ∑ B' ∈ tangents, (B' ∩ U).card =
        (B ∩ U).card + ∑ B' ∈ tangents.erase B, (B' ∩ U).card := by
      rw [← Finset.add_sum_erase _ _ hBtan]
    have hrest_le : ∑ B' ∈ tangents.erase B, (B' ∩ U).card ≤ 116 := by
      calc ∑ B' ∈ tangents.erase B, (B' ∩ U).card
          ≤ ∑ _B' ∈ tangents.erase B, 1 :=
            Finset.sum_le_sum (fun B' hB' => htan_inter_le B' (Finset.mem_of_mem_erase hB'))
        _ = (tangents.erase B).card := by simp
        _ = 116 := by rw [Finset.card_erase_of_mem hBtan, htan_card]
    omega

/-- **Pairwise Subplane Line-Intersection Theorem (generalizing Tomar Lemma 7.3 to all
`S(2, 4, 40)` designs):**
Any two distinct order-`3` subplanes `U₁ ≠ U₂` of `D` intersect in a `4`-element block of `D`. -/
theorem subplane_inter_mem_blocks {U₁ U₂ : Finset V}
    (hU₁ : D.IsOrderThreeSubplane U₁) (hU₂ : D.IsOrderThreeSubplane U₂) (hne : U₁ ≠ U₂) :
    U₁ ∩ U₂ ∈ D.blocks := by
  have hInt₂_pos : (D.internalBlocks U₂).Nonempty := by
    rw [← Finset.card_pos, D.card_internalBlocks hU₂]; omega
  obtain ⟨B₀, hB₀⟩ := hInt₂_pos
  have hB₀_mem : B₀ ∈ D.blocks ∧ B₀ ⊆ U₂ := Finset.mem_filter.mp hB₀
  obtain ⟨p, hp⟩ := D.block_inter_subplane_nonempty hU₁ hB₀_mem.1
  rw [Finset.mem_inter] at hp
  have hex_not_p : ((D.internalBlocks U₂) \ ((D.internalBlocks U₂).filter (p ∈ ·))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      D.card_internalBlocks hU₂, D.card_internalBlocks_through hU₂ (hB₀_mem.2 hp.1)]
    omega
  obtain ⟨B₁, hB₁⟩ := hex_not_p
  rw [Finset.mem_sdiff, Finset.mem_filter] at hB₁
  have hB₁_mem : B₁ ∈ D.blocks ∧ B₁ ⊆ U₂ := Finset.mem_filter.mp hB₁.1
  obtain ⟨q, hq⟩ := D.block_inter_subplane_nonempty hU₁ hB₁_mem.1
  rw [Finset.mem_inter] at hq
  have hpq : p ≠ q := fun hEq => hB₁.2 ⟨hB₁.1, hEq ▸ hq.1⟩
  obtain ⟨L, ⟨hL_mem, hpL, hqL⟩, -⟩ := D.existsUnique_block hpq
  have hL_sub1 : L ⊆ U₁ := hU₁.2 hp.2 hq.2 hpq hL_mem hpL hqL
  have hL_sub2 : L ⊆ U₂ := hU₂.2 (hB₀_mem.2 hp.1) (hB₁_mem.2 hq.1) hpq hL_mem hpL hqL
  have hL_sub : L ⊆ U₁ ∩ U₂ := Finset.subset_inter hL_sub1 hL_sub2
  by_cases hEqL : U₁ ∩ U₂ = L
  · exact hEqL ▸ hL_mem
  · exfalso
    have hss : L ⊂ U₁ ∩ U₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hL_sub, Ne.symm hEqL⟩
    obtain ⟨r, hr12, hr_not_L⟩ := Finset.exists_of_ssubset hss
    rw [Finset.mem_inter] at hr12
    have hU₂_sub : U₂ ⊆ U₁ := by
      intro z hz
      by_cases hrz : r = z
      · exact hrz ▸ hr12.1
      · obtain ⟨M, ⟨hM_mem, hrM, hzM⟩, -⟩ := D.existsUnique_block hrz
        have hM_in2 : M ∈ D.internalBlocks U₂ :=
          Finset.mem_filter.mpr ⟨hM_mem, hU₂.2 hr12.2 hz hrz hM_mem hrM hzM⟩
        have hL_in2 : L ∈ D.internalBlocks U₂ :=
          Finset.mem_filter.mpr ⟨hL_mem, hL_sub2⟩
        obtain ⟨w, hw⟩ := D.internalBlocks_inter_nonempty hU₂ hM_in2 hL_in2
        rw [Finset.mem_inter] at hw
        have hrw : r ≠ w := fun h => hr_not_L (h ▸ hw.2)
        have hM_sub1 : M ⊆ U₁ := hU₁.2 hr12.1 (hL_sub1 hw.2) hrw hM_mem hrM hw.1
        exact hM_sub1 hzM
    have hEq12 : U₂ = U₁ := Finset.eq_of_subset_of_card_le hU₂_sub (by rw [hU₁.1, hU₂.1])
    exact hne hEq12.symm

end SteinerFourForty

/-! ## Bridge from Mathlib `Configuration.ProjectivePlane` of order `12` -/

section OrderTwelvePlane

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]
  [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
  [∀ (p : P) (l : L), Decidable (p ∈ l)]

/-- An embedded order-`3` subplane `(S_P, S_L)` inside an ambient projective plane `(P, L)`. -/
structure EmbeddedOrderThreeSubplane (P L : Type*) [Membership P L] [DecidableEq P]
    [DecidableEq L] [∀ (p : P) (l : L), Decidable (p ∈ l)] where
  /-- The `13` points of the subplane. -/
  points : Finset P
  /-- The `13` lines of the subplane. -/
  lines : Finset L
  /-- Point count `3² + 3 + 1 = 13`. -/
  card_points : points.card = 13
  /-- Line count `3² + 3 + 1 = 13`. -/
  card_lines : lines.card = 13
  /-- Every line of the subplane meets the subplane point set in `4` points. -/
  card_line_inter : ∀ ⦃l : L⦄, l ∈ lines → (points.filter (· ∈ l)).card = 4
  /-- Every pair of distinct subplane points lies on a subplane line. -/
  mkLine_mem : ∀ ⦃x y : P⦄, x ∈ points → y ∈ points → x ≠ y →
    ∃ l ∈ lines, x ∈ l ∧ y ∈ l

namespace EmbeddedOrderThreeSubplane

omit [DecidableEq P] [DecidableEq L] in
lemma line_card_eq_of_order (hord : ProjectivePlane.order P L = 12) (l : L) :
    (Finset.univ.filter (fun p : P => p ∈ l)).card = 13 := by
  have hpc := ProjectivePlane.pointCount_eq P l
  rw [hord] at hpc
  unfold pointCount at hpc
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hpc
  exact hpc

omit [DecidableEq P] [DecidableEq L] in
lemma lines_through_card_eq_of_order (hord : ProjectivePlane.order P L = 12) (x : P) :
    (Finset.univ.filter (fun l : L => x ∈ l)).card = 13 := by
  have hlc := ProjectivePlane.lineCount_eq L x
  rw [hord] at hlc
  unfold lineCount at hlc
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hlc
  exact hlc

omit [Fintype P] [Fintype L] in
/-- Every point of `π₀` lies on exactly `4` lines of `π₀`. -/
theorem card_lines_through (π₀ : EmbeddedOrderThreeSubplane P L) {x : P} (hx : x ∈ π₀.points) :
    (π₀.lines.filter (x ∈ ·)).card = 4 := by
  have hunion : (π₀.lines.filter (x ∈ ·)).biUnion
      (fun l => (π₀.points.filter (· ∈ l)).erase x) = π₀.points.erase x := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨l, -, hyx, hyP, -⟩
      exact ⟨hyx, hyP⟩
    · rintro ⟨hyx, hyP⟩
      obtain ⟨l, hl, hxl, hyl⟩ := π₀.mkLine_mem hx hyP (Ne.symm hyx)
      exact ⟨l, ⟨hl, hxl⟩, hyx, hyP, hyl⟩
  have hdisj : Set.PairwiseDisjoint (↑(π₀.lines.filter (x ∈ ·)))
      (fun l : L => (π₀.points.filter (· ∈ l)).erase x) := by
    intro l₁ hl₁ l₂ hl₂ hne
    simp only [Finset.mem_coe, Finset.mem_filter] at hl₁ hl₂
    change Disjoint ((π₀.points.filter (· ∈ l₁)).erase x) ((π₀.points.filter (· ∈ l₂)).erase x)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [Finset.mem_erase, Finset.mem_filter] at hy₁ hy₂
    rcases Nondegenerate.eq_or_eq hl₁.2 hy₁.2.2 hl₂.2 hy₂.2.2 with hxy | hll
    · exact hy₁.1 hxy.symm
    · exact hne hll
  have hcard : ((π₀.lines.filter (x ∈ ·)).biUnion
      (fun l => (π₀.points.filter (· ∈ l)).erase x)).card =
      3 * (π₀.lines.filter (x ∈ ·)).card := by
    rw [Finset.card_biUnion hdisj]
    have hsum : ∀ l ∈ π₀.lines.filter (x ∈ ·),
        ((π₀.points.filter (· ∈ l)).erase x).card = 3 := by
      intro l hl
      rw [Finset.mem_filter] at hl
      have hxin : x ∈ π₀.points.filter (· ∈ l) := Finset.mem_filter.mpr ⟨hx, hl.2⟩
      rw [Finset.card_erase_of_mem hxin, π₀.card_line_inter hl.1]
    rw [Finset.sum_const_nat hsum, mul_comm]
  have hrhs : (π₀.points.erase x).card = 12 := by
    rw [Finset.card_erase_of_mem hx, π₀.card_points]
  rw [hunion] at hcard
  omega

omit [Fintype P] [Fintype L] in
/-- Any two lines of `π₀` intersect inside `π₀`. -/
theorem lines_inter_in_points (π₀ : EmbeddedOrderThreeSubplane P L) {l₁ l₂ : L}
    (h₁ : l₁ ∈ π₀.lines) (h₂ : l₂ ∈ π₀.lines) (hne : l₁ ≠ l₂) :
    @HasPoints.mkPoint P L _ _ l₁ l₂ hne ∈ π₀.points := by
  let p : P := @HasPoints.mkPoint P L _ _ l₁ l₂ hne
  have hp_ax : p ∈ l₁ ∧ p ∈ l₂ := @HasPoints.mkPoint_ax P L _ _ l₁ l₂ hne
  change p ∈ π₀.points
  by_contra hp_not
  have h2_pos : (π₀.points.filter (· ∈ l₂)).Nonempty := by
    rw [← Finset.card_pos, π₀.card_line_inter h₂]; omega
  obtain ⟨q, hq⟩ := h2_pos
  rw [Finset.mem_filter] at hq
  let joinLine : ∀ r ∈ π₀.points.filter (· ∈ l₁), L := fun r hr =>
    Classical.choose (π₀.mkLine_mem hq.1 (Finset.mem_filter.mp hr).1
      (fun hqr => by
        have hr_l1 : q ∈ l₁ := hqr ▸ (Finset.mem_filter.mp hr).2
        rcases Nondegenerate.eq_or_eq hp_ax.1 hr_l1 hp_ax.2 hq.2 with hpq | hll
        · exact hp_not (hpq.symm ▸ hq.1)
        · exact hne hll))
  have hjoin_spec : ∀ (r : P) (hr : r ∈ π₀.points.filter (· ∈ l₁)),
      joinLine r hr ∈ (π₀.lines.filter (q ∈ ·)).erase l₂ ∧ r ∈ joinLine r hr := by
    intro r hr
    have hrf := Finset.mem_filter.mp hr
    have hqr : q ≠ r := fun hEq => by
      have hql1 : q ∈ l₁ := hEq ▸ hrf.2
      rcases Nondegenerate.eq_or_eq hp_ax.1 hql1 hp_ax.2 hq.2 with hpq | hll
      · exact hp_not (hpq.symm ▸ hq.1)
      · exact hne hll
    have hs := Classical.choose_spec (π₀.mkLine_mem hq.1 hrf.1 hqr)
    refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hs.1, hs.2.1⟩⟩, hs.2.2⟩
    intro hJl2
    have hrl2 : r ∈ l₂ := hJl2 ▸ hs.2.2
    rcases Nondegenerate.eq_or_eq hp_ax.1 hrf.2 hp_ax.2 hrl2 with hpr | hll
    · exact hp_not (hpr.symm ▸ hrf.1)
    · exact hne hll
  let img := (π₀.points.filter (· ∈ l₁)).attach.image (fun r => joinLine r.1 r.2)
  have himg_sub : img ⊆ (π₀.lines.filter (q ∈ ·)).erase l₂ := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨⟨r, hr⟩, -, rfl⟩
    exact (hjoin_spec r hr).1
  have himg_card : img.card = 4 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_attach, π₀.card_line_inter h₁]
    · intro ⟨r₁, hr₁⟩ _ ⟨r₂, hr₂⟩ _ hEq
      ext
      by_contra hrne
      have hs₁ := hjoin_spec r₁ hr₁
      have hs₂ := hjoin_spec r₂ hr₂
      have hEqJ : joinLine r₁ hr₁ = joinLine r₂ hr₂ := hEq
      have hr₁f := Finset.mem_filter.mp hr₁
      have hr₂f := Finset.mem_filter.mp hr₂
      rcases Nondegenerate.eq_or_eq hs₁.2 (hEqJ.symm ▸ hs₂.2) hr₁f.2 hr₂f.2 with hrr | hJl1
      · exact hrne hrr
      · have hql1 : q ∈ l₁ := hJl1 ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs₁.1)).2
        rcases Nondegenerate.eq_or_eq hp_ax.1 hql1 hp_ax.2 hq.2 with hpq | hll
        · exact hp_not (hpq.symm ▸ hq.1)
        · exact hne hll
  have hl2_in : l₂ ∈ π₀.lines.filter (q ∈ ·) := Finset.mem_filter.mpr ⟨h₂, hq.2⟩
  have herase_card : ((π₀.lines.filter (q ∈ ·)).erase l₂).card = 3 := by
    rw [Finset.card_erase_of_mem hl2_in, π₀.card_lines_through hq.1]
  have := Finset.card_le_card himg_sub
  omega

/-- The free points of `(P, L)` relative to `π₀` (points lying on no line of `π₀`). -/
def freePoints (π₀ : EmbeddedOrderThreeSubplane P L) : Finset P :=
  Finset.univ.filter (fun x => ∀ l ∈ π₀.lines, x ∉ l)

/-- The `40`-point set `K = π₀.points ∪ π₀.freePoints`. -/
def maximalArcFour (π₀ : EmbeddedOrderThreeSubplane P L) : Finset P :=
  π₀.points ∪ π₀.freePoints

/-- In a projective plane of order `12`, `π₀` has exactly `27` free points (`157 - 13 - 117`). -/
theorem card_freePoints (π₀ : EmbeddedOrderThreeSubplane P L)
    (hord : ProjectivePlane.order P L = 12) :
    π₀.freePoints.card = 27 := by
  have htot : Fintype.card P = 157 := by
    rw [ProjectivePlane.card_points P L, hord]; decide
  let nonFreeOutside : Finset P := π₀.lines.biUnion
    (fun l => (Finset.univ.filter (fun x : P => x ∈ l)) \ π₀.points)
  have hdisj_nf : Set.PairwiseDisjoint (↑π₀.lines)
      (fun l : L => (Finset.univ.filter (fun x : P => x ∈ l)) \ π₀.points) := by
    intro l₁ hl₁ l₂ hl₂ hne
    change Disjoint ((Finset.univ.filter (fun x : P => x ∈ l₁)) \ π₀.points)
      ((Finset.univ.filter (fun x : P => x ∈ l₂)) \ π₀.points)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have hmk := π₀.lines_inter_in_points hl₁ hl₂ hne
    have hax := @HasPoints.mkPoint_ax P L _ _ l₁ l₂ hne
    rcases Nondegenerate.eq_or_eq hx₁.1 hax.1 hx₂.1 hax.2 with hxp | hll
    · exact hx₁.2 (hxp ▸ hmk)
    · exact hne hll
  have hnf_card : nonFreeOutside.card = 117 := by
    rw [Finset.card_biUnion hdisj_nf]
    have hsum : ∀ l ∈ π₀.lines,
        ((Finset.univ.filter (fun x : P => x ∈ l)) \ π₀.points).card = 9 := by
      intro l hl
      have hsub : π₀.points.filter (· ∈ l) ⊆ Finset.univ.filter (fun x : P => x ∈ l) := by
        intro x hx; simp [(Finset.mem_filter.mp hx).2]
      have heq_sd : (Finset.univ.filter (fun x : P => x ∈ l)) \ π₀.points =
          (Finset.univ.filter (fun x : P => x ∈ l)) \ (π₀.points.filter (· ∈ l)) := by
        ext x; simp; tauto
      rw [heq_sd, Finset.card_sdiff_of_subset hsub, line_card_eq_of_order hord l,
        π₀.card_line_inter hl]
    rw [Finset.sum_const_nat hsum, π₀.card_lines]
  have hpart : π₀.freePoints = (Finset.univ \ π₀.points) \ nonFreeOutside := by
    ext x
    simp only [freePoints, nonFreeOutside, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion, not_exists, not_and]
    constructor
    · intro h
      refine ⟨?_, fun l hl hxl _ => h l hl hxl⟩
      intro hxP
      have hpos : (π₀.lines.filter (x ∈ ·)).Nonempty := by
        rw [← Finset.card_pos, π₀.card_lines_through hxP]; omega
      obtain ⟨l, hl⟩ := hpos
      rw [Finset.mem_filter] at hl
      exact h l hl.1 hl.2
    · rintro ⟨hxP, hnf⟩ l hl hxl
      exact hnf l hl hxl hxP
  have hsub1 : π₀.points ⊆ Finset.univ := Finset.subset_univ _
  have hsub2 : nonFreeOutside ⊆ Finset.univ \ π₀.points := by
    intro x hx
    simp only [nonFreeOutside, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hx ⊢
    rcases hx with ⟨_, -, _, hxP⟩
    exact hxP
  rw [hpart, Finset.card_sdiff_of_subset hsub2, Finset.card_sdiff_of_subset hsub1,
    Finset.card_univ, htot, π₀.card_points, hnf_card]

/-- `K = π₀.points ∪ π₀.freePoints` has exactly `40` points (`13 + 27 = 40`). -/
theorem card_maximalArcFour (π₀ : EmbeddedOrderThreeSubplane P L)
    (hord : ProjectivePlane.order P L = 12) :
    π₀.maximalArcFour.card = 40 := by
  have hdisj : Disjoint π₀.points π₀.freePoints := by
    rw [Finset.disjoint_left]
    intro x hxP hxF
    rw [freePoints, Finset.mem_filter] at hxF
    have hpos : (π₀.lines.filter (x ∈ ·)).Nonempty := by
      rw [← Finset.card_pos, π₀.card_lines_through hxP]; omega
    obtain ⟨l, hl⟩ := hpos
    rw [Finset.mem_filter] at hl
    exact hxF.2 l hl.1 hl.2
  rw [maximalArcFour, Finset.card_union_of_disjoint hdisj, π₀.card_points, π₀.card_freePoints hord]

/-- **Bruck Degree-`4` Maximal-Arc Property:**
In a projective plane of order `12`, every line `l : L` meets `K = π₀.maximalArcFour` in either
`0` points (external line) or `4` points (`l ∈ π₀.lines` or a tangent line). -/
theorem maximalArcFour_inter_card (π₀ : EmbeddedOrderThreeSubplane P L)
    (hord : ProjectivePlane.order P L = 12) (l : L) :
    (π₀.maximalArcFour.filter (· ∈ l)).card = 0 ∨
      (π₀.maximalArcFour.filter (· ∈ l)).card = 4 := by
  by_cases hlin : l ∈ π₀.lines
  · right
    have heq : π₀.maximalArcFour.filter (· ∈ l) = π₀.points.filter (· ∈ l) := by
      ext x
      simp only [maximalArcFour, freePoints, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hxP | hxF, hxl⟩
        · exact ⟨hxP, hxl⟩
        · exact False.elim (hxF l hlin hxl)
      · rintro ⟨hxP, hxl⟩
        exact ⟨Or.inl hxP, hxl⟩
    rw [heq, π₀.card_line_inter hlin]
  · have hinter_le : (π₀.points.filter (· ∈ l)).card ≤ 1 := by
      by_contra hgt
      rw [Nat.not_le] at hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
      simp only [Finset.mem_filter] at hx hy
      obtain ⟨l', hl', hxl', hyl'⟩ := π₀.mkLine_mem hx.1 hy.1 hxy
      rcases Nondegenerate.eq_or_eq hx.2 hy.2 hxl' hyl' with hEq | hll
      · exact hxy hEq
      · exact hlin (hll ▸ hl')
    let nonFreeOnL : Finset P := (Finset.univ.filter (fun x : P => x ∈ l)) \ π₀.maximalArcFour
    have hpartL : Finset.univ.filter (fun x : P => x ∈ l) =
        (π₀.maximalArcFour.filter (· ∈ l)) ∪ nonFreeOnL := by
      ext x
      simp only [nonFreeOnL, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      tauto
    have hdisjL : Disjoint (π₀.maximalArcFour.filter (· ∈ l)) nonFreeOnL := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [nonFreeOnL, Finset.mem_filter, Finset.mem_sdiff] at hx1 hx2
      exact hx2.2 hx1.1
    by_cases h0 : (π₀.points.filter (· ∈ l)).card = 0
    · left
      let meetPt : ∀ m ∈ π₀.lines, P := fun m hm =>
        @HasPoints.mkPoint P L _ _ l m (fun hlm : l = m => hlin (hlm ▸ hm))
      have hmeet_in : ∀ (m : L) (hm : m ∈ π₀.lines), meetPt m hm ∈ nonFreeOnL := by
        intro m hm
        have hlm : l ≠ m := fun h => hlin (h ▸ hm)
        have hax : meetPt m hm ∈ l ∧ meetPt m hm ∈ m := @HasPoints.mkPoint_ax P L _ _ l m hlm
        simp only [nonFreeOnL, maximalArcFour, freePoints, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_union, not_or, not_forall, Classical.not_not]
        refine ⟨hax.1, ?_, m, hm, hax.2⟩
        intro hpP
        have : meetPt m hm ∈ π₀.points.filter (· ∈ l) := Finset.mem_filter.mpr ⟨hpP, hax.1⟩
        have hpos := Finset.card_pos.mpr ⟨_, this⟩
        omega
      let img := π₀.lines.attach.image (fun m => meetPt m.1 m.2)
      have himg_sub : img ⊆ nonFreeOnL := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨⟨m, hm⟩, -, rfl⟩
        exact hmeet_in m hm
      have himg_card : img.card = 13 := by
        rw [Finset.card_image_of_injOn]
        · rw [Finset.card_attach, π₀.card_lines]
        · intro ⟨m₁, hm₁⟩ _ ⟨m₂, hm₂⟩ _ hEq
          ext
          by_contra hmne
          have hlm₁ : l ≠ m₁ := fun h => hlin (h ▸ hm₁)
          have hlm₂ : l ≠ m₂ := fun h => hlin (h ▸ hm₂)
          have hax₁ : meetPt m₁ hm₁ ∈ l ∧ meetPt m₁ hm₁ ∈ m₁ :=
            @HasPoints.mkPoint_ax P L _ _ l m₁ hlm₁
          have hax₂ : meetPt m₂ hm₂ ∈ l ∧ meetPt m₂ hm₂ ∈ m₂ :=
            @HasPoints.mkPoint_ax P L _ _ l m₂ hlm₂
          have hEqP : meetPt m₁ hm₁ = meetPt m₂ hm₂ := hEq
          have hmk12 := π₀.lines_inter_in_points hm₁ hm₂ hmne
          have hax12 := @HasPoints.mkPoint_ax P L _ _ m₁ m₂ hmne
          have hp_in_m2 : meetPt m₁ hm₁ ∈ m₂ := hEqP.symm ▸ hax₂.2
          rcases Nondegenerate.eq_or_eq hax₁.2 hax12.1 hp_in_m2 hax12.2 with hpeq | hmm
          · have hpP : meetPt m₁ hm₁ ∈ π₀.points := hpeq ▸ hmk12
            have : meetPt m₁ hm₁ ∈ π₀.points.filter (· ∈ l) :=
              Finset.mem_filter.mpr ⟨hpP, hax₁.1⟩
            have hpos := Finset.card_pos.mpr ⟨_, this⟩
            omega
          · exact hmne hmm
      have h13 : 13 ≤ nonFreeOnL.card := himg_card ▸ Finset.card_le_card himg_sub
      have hsumL := congrArg Finset.card hpartL
      rw [line_card_eq_of_order hord l, Finset.card_union_of_disjoint hdisjL] at hsumL
      omega
    · right
      have h1 : (π₀.points.filter (· ∈ l)).card = 1 := by omega
      obtain ⟨p₀, hp₀_eq⟩ := Finset.card_eq_one.mp h1
      have hp₀ : p₀ ∈ π₀.points ∧ p₀ ∈ l := by
        have : p₀ ∈ π₀.points.filter (· ∈ l) := by rw [hp₀_eq]; simp
        exact Finset.mem_filter.mp this
      let offLines := π₀.lines \ (π₀.lines.filter (p₀ ∈ ·))
      have hoff_card : offLines.card = 9 := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), π₀.card_lines,
          π₀.card_lines_through hp₀.1]
      let meetPt : ∀ m ∈ offLines, P := fun m hm =>
        @HasPoints.mkPoint P L _ _ l m (fun hlm : l = m => hlin (hlm ▸ (Finset.mem_sdiff.mp hm).1))
      have hbij_eq : nonFreeOnL = offLines.attach.image (fun m => meetPt m.1 m.2) := by
        ext x
        simp only [nonFreeOnL, maximalArcFour, freePoints, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_union, not_or, not_forall, Classical.not_not,
          Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨hxl, hxP, m, hm, hxm⟩
          have hp₀_not_m : p₀ ∉ m := by
            intro hp₀m
            have hxp₀ : x ≠ p₀ := fun h => hxP (h ▸ hp₀.1)
            rcases Nondegenerate.eq_or_eq hxl hp₀.2 hxm hp₀m with hEq | hlm
            · exact hxp₀ hEq
            · exact hlin (hlm ▸ hm)
          have hmoff : m ∈ offLines :=
            Finset.mem_sdiff.mpr ⟨hm, fun hf => hp₀_not_m (Finset.mem_filter.mp hf).2⟩
          refine ⟨m, hmoff, ?_⟩
          have hlm : l ≠ m := fun h => hlin (h ▸ hm)
          have hax : meetPt m hmoff ∈ l ∧ meetPt m hmoff ∈ m :=
            @HasPoints.mkPoint_ax P L _ _ l m hlm
          rcases Nondegenerate.eq_or_eq hax.1 hxl hax.2 hxm with hEq | hll
          · exact hEq
          · exact False.elim (hlm hll)
        · rintro ⟨m, hmoff, rfl⟩
          have hm := (Finset.mem_sdiff.mp hmoff).1
          have hp₀_not_m : p₀ ∉ m := fun h =>
            (Finset.mem_sdiff.mp hmoff).2 (Finset.mem_filter.mpr ⟨hm, h⟩)
          have hlm : l ≠ m := fun h => hlin (h ▸ hm)
          have hax : meetPt m hmoff ∈ l ∧ meetPt m hmoff ∈ m :=
            @HasPoints.mkPoint_ax P L _ _ l m hlm
          refine ⟨hax.1, ?_, m, hm, hax.2⟩
          intro hP
          have : meetPt m hmoff ∈ π₀.points.filter (· ∈ l) :=
            Finset.mem_filter.mpr ⟨hP, hax.1⟩
          rw [hp₀_eq, Finset.mem_singleton] at this
          exact hp₀_not_m (this ▸ hax.2)
      have hnf9 : nonFreeOnL.card = 9 := by
        rw [hbij_eq, Finset.card_image_of_injOn]
        · rw [Finset.card_attach, hoff_card]
        · intro ⟨m₁, hm₁⟩ _ ⟨m₂, hm₂⟩ _ hEq
          ext
          by_contra hmne
          have h1m := (Finset.mem_sdiff.mp hm₁).1
          have h2m := (Finset.mem_sdiff.mp hm₂).1
          have hlm₁ : l ≠ m₁ := fun h => hlin (h ▸ h1m)
          have hlm₂ : l ≠ m₂ := fun h => hlin (h ▸ h2m)
          have hax₁ : meetPt m₁ hm₁ ∈ l ∧ meetPt m₁ hm₁ ∈ m₁ :=
            @HasPoints.mkPoint_ax P L _ _ l m₁ hlm₁
          have hax₂ : meetPt m₂ hm₂ ∈ l ∧ meetPt m₂ hm₂ ∈ m₂ :=
            @HasPoints.mkPoint_ax P L _ _ l m₂ hlm₂
          have hEqP : meetPt m₁ hm₁ = meetPt m₂ hm₂ := hEq
          have hmk12 := π₀.lines_inter_in_points h1m h2m hmne
          have hax12 := @HasPoints.mkPoint_ax P L _ _ m₁ m₂ hmne
          rcases Nondegenerate.eq_or_eq hax₁.2 hax12.1 (hEqP.symm ▸ hax₂.2) hax12.2 with hpeq | hmm
          · have hpP : meetPt m₁ hm₁ ∈ π₀.points.filter (· ∈ l) :=
              Finset.mem_filter.mpr ⟨hpeq ▸ hmk12, hax₁.1⟩
            rw [hp₀_eq, Finset.mem_singleton] at hpP
            exact (Finset.mem_sdiff.mp hm₁).2 (Finset.mem_filter.mpr ⟨h1m, hpP ▸ hax₁.2⟩)
          · exact hmne hmm
      have hsumL := congrArg Finset.card hpartL
      rw [line_card_eq_of_order hord l, Finset.card_union_of_disjoint hdisjL, hnf9] at hsumL
      omega

/-- The induced Steiner system `S(2, 4, 40)` on the `40`-point subtype `{ x // x ∈ K }` of the
degree-`4` maximal arc `K = π₀.maximalArcFour`. -/
def secantSteinerSystem (π₀ : EmbeddedOrderThreeSubplane P L)
    (hord : ProjectivePlane.order P L = 12) :
    SteinerFourForty { x : P // x ∈ π₀.maximalArcFour } where
  card_points := by
    rw [Fintype.card_coe, π₀.card_maximalArcFour hord]
  blocks :=
    ((Finset.univ : Finset L).filter (fun l => (π₀.maximalArcFour.filter (· ∈ l)).card = 4)).image
      (fun l => Finset.univ.filter (fun x : { x : P // x ∈ π₀.maximalArcFour } => x.1 ∈ l))
  block_card := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨l, hl, rfl⟩
    rw [Finset.mem_filter] at hl
    have hbij : (Finset.univ.filter
        (fun x : { x : P // x ∈ π₀.maximalArcFour } => x.1 ∈ l)).image Subtype.val =
        π₀.maximalArcFour.filter (· ∈ l) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨_, hyK, hyl, hEq⟩ => hEq ▸ ⟨hyK, hyl⟩, fun ⟨hyK, hyl⟩ => ⟨y, hyK, hyl, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, hbij, hl.2]
  existsUnique_block := by
    intro x y hxy
    have hval_ne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    let l₀ : L := @HasLines.mkLine P L _ _ x.1 y.1 hval_ne
    have hax : x.1 ∈ l₀ ∧ y.1 ∈ l₀ := @HasLines.mkLine_ax P L _ _ x.1 y.1 hval_ne
    have hl₀_card : (π₀.maximalArcFour.filter (· ∈ l₀)).card = 4 := by
      rcases π₀.maximalArcFour_inter_card hord l₀ with h0 | h4
      · exfalso
        have : x.1 ∈ π₀.maximalArcFour.filter (· ∈ l₀) := Finset.mem_filter.mpr ⟨x.2, hax.1⟩
        have hpos := Finset.card_pos.mpr ⟨_, this⟩
        omega
      · exact h4
    let B₀ : Finset { x : P // x ∈ π₀.maximalArcFour } :=
      Finset.univ.filter (fun z => z.1 ∈ l₀)
    refine ⟨B₀, ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax.2⟩⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀_card⟩, rfl⟩
    · rintro B ⟨hB, hxB, hyB⟩
      rcases Finset.mem_image.mp hB with ⟨l, -, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxB hyB
      rcases Nondegenerate.eq_or_eq hxB hyB hax.1 hax.2 with hEq | hll
      · exact False.elim (hval_ne hEq)
      · subst hll; rfl

/-- Every embedded order-`3` subplane `π'` whose points lie inside `π₀.maximalArcFour` defines an
order-`3` subplane of `π₀.secantSteinerSystem hord`. -/
theorem embeddedSubplane_to_steinerSubplane (π₀ : EmbeddedOrderThreeSubplane P L)
    (hord : ProjectivePlane.order P L = 12)
    (π' : EmbeddedOrderThreeSubplane P L)
    (hsub : π'.points ⊆ π₀.maximalArcFour) :
    (π₀.secantSteinerSystem hord).IsOrderThreeSubplane
      (Finset.univ.filter (fun x : { x : P // x ∈ π₀.maximalArcFour } => x.1 ∈ π'.points)) := by
  refine ⟨?_, ?_⟩
  · have hbij : (Finset.univ.filter
        (fun x : { x : P // x ∈ π₀.maximalArcFour } => x.1 ∈ π'.points)).image Subtype.val =
        π'.points := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨_, _, hy, hEq⟩ => hEq ▸ hy, fun hy => ⟨y, hsub hy, hy, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, hbij, π'.card_points]
  · intro x y hx hy hxy B hB hxB hyB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    simp only [secantSteinerSystem, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hB
    rcases hB with ⟨l, hl4, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxB hyB
    have hval_ne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    obtain ⟨l', hl', hxl', hyl'⟩ := π'.mkLine_mem hx hy hval_ne
    have hll' : l = l' := by
      rcases Nondegenerate.eq_or_eq hxB hyB hxl' hyl' with hEq | hll
      · exact False.elim (hval_ne hEq)
      · exact hll
    subst hll'
    have hsub_l : π'.points.filter (· ∈ l) ⊆ π₀.maximalArcFour.filter (· ∈ l) := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hsub hz.1, hz.2⟩
    have hEq_l : π'.points.filter (· ∈ l) = π₀.maximalArcFour.filter (· ∈ l) :=
      Finset.eq_of_subset_of_card_le hsub_l (by rw [hl4, π'.card_line_inter hl'])
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have : z.1 ∈ π₀.maximalArcFour.filter (· ∈ l) := Finset.mem_filter.mpr ⟨z.2, hz⟩
    rw [← hEq_l, Finset.mem_filter] at this
    exact this.1

end EmbeddedOrderThreeSubplane

end OrderTwelvePlane

end TruthMines.ProjectivePlaneOrderTwelve
