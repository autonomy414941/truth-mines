import TruthMines.ProjectivePlaneOrderTwelve.Defs

/-!
# Dual-`5`-Arc Exclusion and Sharp Universal Bound `|S| ≤ 10` for Order-`3` Subplane Caps

In *Subplanes of order 3 and maximal arcs in projective planes of order 12*
(`https://hexagonmath.org/2611.00389`, Theorem A and Corollary 7.7, combining Theorem 7.6 and
Lemma 7.4), Tomar proved that in the `40`-point maximal `(40, 4)`-arc `K = π₀ ∪ F` of a
projective plane of order `12` relative to an order-`3` subplane `π₀`, every line of an order-`3`
subplane contained in `K` lies in at most two such subplanes, and deduced `|S| ≤ 14` from
`1 + 13 = 14`.

This module proves unconditionally for *every* Steiner system `D : SteinerFourForty V` (`S(2, 4, 40)`)
that any family `S` of order-`3` subplanes in which no block lies in three members satisfies
`|S| ≤ 10`:
1. **Dual-`5`-arc parity exclusion** (`exists_point_in_three_of_five_internalBlocks`): in any
   order-`3` subplane `U`, among any `5` distinct internal blocks at least three are concurrent.
2. **Uniform point-degree drop** (`pointDegree_le_four_of_six_le`): whenever `|S| ≥ 6`, no point of
   `V` can lie in `5` subplanes of `S`, so `pointDegree S x ≤ 4` for all `x ∈ V`.
3. **Unused-line covering bound** (`card_le_ten_of_twoBounded`): inside any `U ∈ S`, the
   `14 - |S|` unused internal blocks cover all `13` points of `U`, giving
   `13 ≤ 4 * (14 - |S|)` and hence `|S| ≤ 10`.
-/

set_option autoImplicit false

namespace TruthMines.ProjectivePlaneOrderTwelve

open scoped BigOperators

namespace SteinerFourForty

variable {V : Type*} [Fintype V] [DecidableEq V] (D : SteinerFourForty V)

/-- A family `S` of order-`3` subplanes of `D` is *two-bounded* if no block of `D` lies in three
distinct subplanes of `S` (the line-multiplicity conclusion of Tomar's Theorem A / Corollary 7.7 in
`https://hexagonmath.org/2611.00389`, derived from Theorem 7.6 and Lemma 7.4). -/
def IsTwoBoundedSubplaneFamily (S : Finset (Finset V)) : Prop :=
  (∀ ⦃U : Finset V⦄, U ∈ S → D.IsOrderThreeSubplane U) ∧
    ∀ ⦃B : Finset V⦄, B ∈ D.blocks → (S.filter (B ⊆ ·)).card ≤ 2

/-- Number of subplanes in `S` containing a point `x`. -/
def pointDegree (S : Finset (Finset V)) (x : V) : ℕ :=
  (S.filter (x ∈ ·)).card

/-- The internal blocks of `U` cut out by the other subplanes `W ∈ S.erase U`. -/
def sharedBlocks (S : Finset (Finset V)) (U : Finset V) : Finset (Finset V) :=
  (S.erase U).image (fun W => U ∩ W)

/-- The internal blocks of `U` that do not lie in any other subplane of `S`. -/
def unusedBlocks (S : Finset (Finset V)) (U : Finset V) : Finset (Finset V) :=
  D.internalBlocks U \ sharedBlocks S U

/-- Every shared intersection `U ∩ W` (`W ∈ S.erase U`) is an internal block of `U`. -/
theorem sharedBlocks_subset_internalBlocks {S : Finset (Finset V)}
    (hS : D.IsTwoBoundedSubplaneFamily S) {U : Finset V} (hU : U ∈ S) :
    sharedBlocks S U ⊆ D.internalBlocks U := by
  intro B hB
  rcases Finset.mem_image.mp hB with ⟨W, hW, rfl⟩
  rw [Finset.mem_erase] at hW
  exact Finset.mem_filter.mpr
    ⟨D.subplane_inter_mem_blocks (hS.1 hU) (hS.1 hW.2) (Ne.symm hW.1), Finset.inter_subset_left⟩

/-- In a two-bounded family `S`, distinct subplanes `W₁, W₂ ∈ S.erase U` cut out distinct blocks on
`U`. -/
theorem inter_injOn_erase {S : Finset (Finset V)} (hS : D.IsTwoBoundedSubplaneFamily S)
    {U : Finset V} (hU : U ∈ S) :
    Set.InjOn (fun W : Finset V => U ∩ W) (↑(S.erase U)) := by
  intro W₁ hW₁ W₂ hW₂ hEq
  simp only [Finset.mem_coe, Finset.mem_erase] at hW₁ hW₂
  by_contra hne
  have hB : U ∩ W₁ ∈ D.blocks :=
    D.subplane_inter_mem_blocks (hS.1 hU) (hS.1 hW₁.2) (Ne.symm hW₁.1)
  have hthree : ({U, W₁, W₂} : Finset (Finset V)) ⊆ S.filter ((U ∩ W₁) ⊆ ·) := by
    intro Z hZ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
    rw [Finset.mem_filter]
    rcases hZ with rfl | rfl | rfl
    · exact ⟨hU, Finset.inter_subset_left⟩
    · exact ⟨hW₁.2, Finset.inter_subset_right⟩
    · have hEq' : U ∩ W₁ = U ∩ Z := hEq
      exact ⟨hW₂.2, hEq'.trans_subset Finset.inter_subset_right⟩
  have hcard3 : ({U, W₁, W₂} : Finset (Finset V)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hW₁.1, Ne.symm hW₂.1⟩
  have hle2 := hS.2 hB
  have := Finset.card_le_card hthree
  omega

/-- For every `U ∈ S`, `sharedBlocks S U` has cardinality `S.card - 1`. -/
theorem card_sharedBlocks {S : Finset (Finset V)} (hS : D.IsTwoBoundedSubplaneFamily S)
    {U : Finset V} (hU : U ∈ S) :
    (sharedBlocks S U).card = S.card - 1 := by
  rw [sharedBlocks, Finset.card_image_of_injOn (D.inter_injOn_erase hS hU),
    Finset.card_erase_of_mem hU]

/-- Every two-bounded family `S` satisfies `S.card ≤ 14`, and `unusedBlocks S U` has cardinality
`14 - S.card` for every `U ∈ S`. -/
theorem card_unusedBlocks {S : Finset (Finset V)} (hS : D.IsTwoBoundedSubplaneFamily S)
    {U : Finset V} (hU : U ∈ S) :
    S.card ≤ 14 ∧ (D.unusedBlocks S U).card = 14 - S.card := by
  have hsub := D.sharedBlocks_subset_internalBlocks hS hU
  have hle := Finset.card_le_card hsub
  rw [D.card_sharedBlocks hS hU, D.card_internalBlocks (hS.1 hU)] at hle
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨U, hU⟩
  refine ⟨by omega, ?_⟩
  rw [unusedBlocks, Finset.card_sdiff_of_subset hsub, D.card_internalBlocks (hS.1 hU),
    D.card_sharedBlocks hS hU]
  omega

/-- For `U ∈ S` and `x ∈ U`, `pointDegree S x` equals `1` plus the number of shared blocks of `U`
passing through `x`. -/
theorem pointDegree_eq_one_add_shared {S : Finset (Finset V)}
    (hS : D.IsTwoBoundedSubplaneFamily S) {U : Finset V} (hU : U ∈ S)
    {x : V} (hx : x ∈ U) :
    pointDegree S x = 1 + ((sharedBlocks S U).filter (x ∈ ·)).card := by
  have hU_in : U ∈ S.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hU, hx⟩
  have herase : (S.filter (x ∈ ·)).erase U = (S.erase U).filter (x ∈ ·) := by
    ext W; simp [and_assoc]
  have himg : (sharedBlocks S U).filter (x ∈ ·) =
      ((S.erase U).filter (x ∈ ·)).image (fun W => U ∩ W) := by
    ext B
    simp only [sharedBlocks, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨W, hW, rfl⟩, hxUW⟩
      rw [Finset.mem_inter] at hxUW
      exact ⟨W, ⟨hW, hxUW.2⟩, rfl⟩
    · rintro ⟨W, ⟨hW, hxW⟩, rfl⟩
      exact ⟨⟨W, hW, rfl⟩, Finset.mem_inter.mpr ⟨hx, hxW⟩⟩
  have hinj : Set.InjOn (fun W : Finset V => U ∩ W) (↑((S.erase U).filter (x ∈ ·))) :=
    (D.inter_injOn_erase hS hU).mono (by intro W hW; exact (Finset.mem_filter.mp hW).1)
  rw [himg, Finset.card_image_of_injOn hinj, ← herase, Finset.card_erase_of_mem hU_in]
  unfold pointDegree
  have hpos : 1 ≤ (S.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨U, hU_in⟩
  omega

/-- Fundamental local complementary-degree identity: for `U ∈ S` and `x ∈ U`,
`pointDegree S x + #(unusedBlocks S U through x) = 5`. -/
theorem pointDegree_add_unused_through {S : Finset (Finset V)}
    (hS : D.IsTwoBoundedSubplaneFamily S) {U : Finset V} (hU : U ∈ S)
    {x : V} (hx : x ∈ U) :
    pointDegree S x + ((D.unusedBlocks S U).filter (x ∈ ·)).card = 5 := by
  have hsub : (sharedBlocks S U).filter (x ∈ ·) ⊆ (D.internalBlocks U).filter (x ∈ ·) := by
    intro B hB
    rw [Finset.mem_filter] at hB ⊢
    exact ⟨D.sharedBlocks_subset_internalBlocks hS hU hB.1, hB.2⟩
  have hsdiff : (D.unusedBlocks S U).filter (x ∈ ·) =
      (D.internalBlocks U).filter (x ∈ ·) \ (sharedBlocks S U).filter (x ∈ ·) := by
    ext B
    simp only [unusedBlocks, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hle := Finset.card_le_card hsub
  rw [D.card_internalBlocks_through (hS.1 hU) hx] at hle
  rw [D.pointDegree_eq_one_add_shared hS hU hx, hsdiff, Finset.card_sdiff_of_subset hsub,
    D.card_internalBlocks_through (hS.1 hU) hx]
  omega

/-- Every point of `V` lies in at most `5` subplanes of a two-bounded family `S`. -/
theorem pointDegree_le_five {S : Finset (Finset V)} (hS : D.IsTwoBoundedSubplaneFamily S)
    (x : V) : pointDegree S x ≤ 5 := by
  by_cases h0 : (S.filter (x ∈ ·)).Nonempty
  · obtain ⟨U, hU⟩ := h0
    rw [Finset.mem_filter] at hU
    have := D.pointDegree_add_unused_through hS hU.1 hU.2
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h0
    unfold pointDegree
    rw [h0]
    simp

/-- **Dual-`5`-Arc Exclusion in Order-`3` Subplanes:**
Among any `5` distinct internal blocks `M` of an order-`3` subplane `U`, at least three pass through
a common point of `U`. -/
theorem exists_point_in_three_of_five_internalBlocks {U : Finset V}
    (hU : D.IsOrderThreeSubplane U) {M : Finset (Finset V)}
    (hM_sub : M ⊆ D.internalBlocks U) (hM_card : M.card = 5) :
    ∃ y ∈ U, 3 ≤ (M.filter (y ∈ ·)).card := by
  by_contra hno
  have hle2 : ∀ y ∈ U, (M.filter (y ∈ ·)).card ≤ 2 := fun y hy =>
    Nat.le_of_lt_succ (Nat.lt_of_not_le (fun h3 => hno ⟨y, hy, h3⟩))
  let c : V → ℕ := fun y => (M.filter (y ∈ ·)).card
  -- 1. First moment: ∑_{y ∈ U} c(y) = 5 * 4 = 20
  have hsum1 : ∑ y ∈ U, c y = 20 := by
    have hswap : ∑ y ∈ U, c y = ∑ L ∈ M, L.card := by
      simp only [c, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun L hL => ?_)
      have hLU : L ⊆ U := (Finset.mem_filter.mp (hM_sub hL)).2
      rw [← Finset.card_filter]
      congr 1
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hLU h, h⟩⟩
    have hconst : ∀ L ∈ M, L.card = 4 := fun L hL =>
      D.block_card (Finset.mem_filter.mp (hM_sub hL)).1
    rw [hswap, Finset.sum_const_nat hconst, hM_card]
  -- 2. Ordered-pair moment: ∑_{y ∈ U} c(y) * (c(y) - 1) = 5 * 4 = 20
  have hsum2 : ∑ y ∈ U, c y * (c y - 1) = 20 := by
    have hpair_point : ∀ y ∈ U,
        c y * (c y - 1) = ∑ L₁ ∈ M, ((M.erase L₁).filter (fun L₂ => y ∈ L₁ ∧ y ∈ L₂)).card := by
      intro y _
      have hsplit : ∀ L₁ ∈ M,
          ((M.erase L₁).filter (fun L₂ => y ∈ L₁ ∧ y ∈ L₂)).card =
            if y ∈ L₁ then c y - 1 else 0 := by
        intro L₁ hL₁
        split_ifs with hy1
        · have heq : (M.erase L₁).filter (fun L₂ => y ∈ L₁ ∧ y ∈ L₂) =
              (M.filter (y ∈ ·)).erase L₁ := by
            ext L₂
            simp [hy1, and_comm, and_left_comm]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hL₁, hy1⟩)]
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro L₂ _ hf
          exact hy1 hf.1
      rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hpair_point, Finset.sum_comm]
    have hL1_const : ∀ L₁ ∈ M,
        ∑ y ∈ U, ((M.erase L₁).filter (fun L₂ => y ∈ L₁ ∧ y ∈ L₂)).card = 4 := by
      intro L₁ hL₁
      have hswap2 : ∑ y ∈ U, ((M.erase L₁).filter (fun L₂ => y ∈ L₁ ∧ y ∈ L₂)).card =
          ∑ L₂ ∈ M.erase L₁, (L₁ ∩ L₂).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun L₂ _ => ?_)
        have hL₁U : L₁ ⊆ U := (Finset.mem_filter.mp (hM_sub hL₁)).2
        rw [← Finset.card_filter]
        congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hL₁U h1, h1, h2⟩⟩
      have hL2_one : ∀ L₂ ∈ M.erase L₁, (L₁ ∩ L₂).card = 1 := by
        intro L₂ hL₂
        rw [Finset.mem_erase] at hL₂
        exact D.internalBlocks_inter_card_one hU (hM_sub hL₁) (hM_sub hL₂.2) (Ne.symm hL₂.1)
      rw [hswap2, Finset.sum_const_nat hL2_one, Finset.card_erase_of_mem hL₁, hM_card]
    rw [Finset.sum_congr rfl hL1_const, Finset.sum_const, hM_card, smul_eq_mul]
  -- 3. Since c(y) ≤ 2 implies c(y)*(c(y)-1) ≤ c(y) with equality iff c(y) ∈ {0, 2}, every c(y) is even!
  have hpt_le : ∀ y ∈ U, c y * (c y - 1) ≤ c y := by
    intro y hy
    have hcy : c y ≤ 2 := hle2 y hy
    match hk : c y with
    | 0 | 1 | 2 => simp
    | k + 3 => omega
  have hpt_eq : ∀ y ∈ U, c y * (c y - 1) = c y :=
    (Finset.sum_eq_sum_iff_of_le hpt_le).mp (hsum2.trans hsum1.symm)
  have heven : ∀ y ∈ U, 2 ∣ c y := by
    intro y hy
    have hcy : c y ≤ 2 := hle2 y hy
    have heq := hpt_eq y hy
    match hk : c y with
    | 0 => exact ⟨0, rfl⟩
    | 2 => exact ⟨1, rfl⟩
    | 1 => simp [hk] at heq
    | k + 3 => omega
  -- 4. Pick an internal block B₀ ∈ internalBlocks U \ M; ∑_{y ∈ B₀} c(y) = 5, contradicting 2 ∣ 5!
  have hex_B₀ : (D.internalBlocks U \ M).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hM_sub, D.card_internalBlocks hU, hM_card]
    omega
  obtain ⟨B₀, hB₀⟩ := hex_B₀
  rw [Finset.mem_sdiff] at hB₀
  have hB₀_sub : B₀ ⊆ U := (Finset.mem_filter.mp hB₀.1).2
  have hB₀_sum : ∑ y ∈ B₀, c y = 5 := by
    simp only [c, Finset.card_filter]
    rw [Finset.sum_comm]
    have h1each : ∀ L ∈ M, (∑ y ∈ B₀, if y ∈ L then 1 else 0) = 1 := by
      intro L hL
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
      exact D.internalBlocks_inter_card_one hU hB₀.1 (hM_sub hL) (fun hEq => hB₀.2 (hEq ▸ hL))
    rw [Finset.sum_congr rfl h1each, Finset.sum_const, hM_card, smul_eq_mul, mul_one]
  have hdvd_sum : 2 ∣ ∑ y ∈ B₀, c y :=
    Finset.dvd_sum (fun y hy => heven y (hB₀_sub hy))
  rw [hB₀_sum] at hdvd_sum
  omega

/-- **Point-Degree Drop Theorem:**
In any two-bounded order-`3` subplane family `S` with `6 ≤ S.card`, every point `x : V` lies in at
most `4` subplanes of `S`. -/
theorem pointDegree_le_four_of_six_le {S : Finset (Finset V)}
    (hS : D.IsTwoBoundedSubplaneFamily S) (h6 : 6 ≤ S.card) (x : V) :
    pointDegree S x ≤ 4 := by
  have hle5 := D.pointDegree_le_five hS x
  by_contra hgt4
  have h5 : pointDegree S x = 5 := by omega
  let Sx : Finset (Finset V) := S.filter (x ∈ ·)
  have hSx_card : Sx.card = 5 := h5
  have hSx_sub : Sx ⊆ S := Finset.filter_subset _ _
  have hex_U₆ : (S \ Sx).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSx_sub, hSx_card]
    omega
  obtain ⟨U₆, hU₆_sdiff⟩ := hex_U₆
  rw [Finset.mem_sdiff] at hU₆_sdiff
  have hU₆ : U₆ ∈ S := hU₆_sdiff.1
  have hx_not_U₆ : x ∉ U₆ := fun hx6 => hU₆_sdiff.2 (Finset.mem_filter.mpr ⟨hU₆, hx6⟩)
  have hSx_erase : Sx ⊆ S.erase U₆ := by
    intro W hW
    exact Finset.mem_erase.mpr ⟨fun hEq => hU₆_sdiff.2 (hEq ▸ hW), hSx_sub hW⟩
  let M : Finset (Finset V) := Sx.image (fun W => U₆ ∩ W)
  have hM_sub : M ⊆ D.internalBlocks U₆ :=
    (Finset.image_subset_image hSx_erase).trans (D.sharedBlocks_subset_internalBlocks hS hU₆)
  have hM_card : M.card = 5 := by
    rw [Finset.card_image_of_injOn ((D.inter_injOn_erase hS hU₆).mono hSx_erase), hSx_card]
  obtain ⟨y, hyU₆, hy3⟩ :=
    D.exists_point_in_three_of_five_internalBlocks (hS.1 hU₆) hM_sub hM_card
  have hxy : x ≠ y := fun hEq => hx_not_U₆ (hEq ▸ hyU₆)
  obtain ⟨B, ⟨hB_mem, hxB, hyB⟩, -⟩ := D.existsUnique_block hxy
  -- Every block in M.filter (y ∈ ·) comes from a distinct W ∈ Sx containing both x and y, hence B ⊆ W!
  have hsub_B : M.filter (y ∈ ·) ⊆ (S.filter (B ⊆ ·)).image (fun W => U₆ ∩ W) := by
    intro L hL
    rw [Finset.mem_filter] at hL
    rcases Finset.mem_image.mp hL.1 with ⟨W, hW_Sx, rfl⟩
    have hWf := Finset.mem_filter.mp hW_Sx
    have hyW : y ∈ W := (Finset.mem_inter.mp hL.2).2
    have hBW : B ⊆ W := (hS.1 hWf.1).2 hWf.2 hyW hxy hB_mem hxB hyB
    exact Finset.mem_image.mpr ⟨W, Finset.mem_filter.mpr ⟨hWf.1, hBW⟩, rfl⟩
  have h3le : 3 ≤ ((S.filter (B ⊆ ·)).image (fun W => U₆ ∩ W)).card :=
    hy3.trans (Finset.card_le_card hsub_B)
  have hle_img : ((S.filter (B ⊆ ·)).image (fun W => U₆ ∩ W)).card ≤ (S.filter (B ⊆ ·)).card :=
    Finset.card_image_le
  have hle2 := hS.2 hB_mem
  omega

/-- **Sharp Universal Subplane Cap Bound (`|S| ≤ 10`, sharpening the combinatorial step in Tomar
Theorem A / Corollary 7.7 from `14` to `10`):**
In any Steiner system `D : SteinerFourForty V`, every two-bounded family `S` of order-`3`
subplanes has cardinality at most `10`. -/
theorem card_le_ten_of_twoBounded {S : Finset (Finset V)}
    (hS : D.IsTwoBoundedSubplaneFamily S) : S.card ≤ 10 := by
  by_cases h6 : 6 ≤ S.card
  · have hpos : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨U, hU⟩ := hpos
    have ⟨hle14, hunused_card⟩ := D.card_unusedBlocks hS hU
    -- Every point x ∈ U has pointDegree S x ≤ 4, so at least 1 unused block of U contains x!
    have hcov : U ⊆ (D.unusedBlocks S U).biUnion id := by
      intro x hx
      have hdeg4 := D.pointDegree_le_four_of_six_le hS h6 x
      have hsum5 := D.pointDegree_add_unused_through hS hU hx
      have hpos_u : 0 < ((D.unusedBlocks S U).filter (x ∈ ·)).card := by omega
      obtain ⟨B, hB⟩ := Finset.card_pos.mp hpos_u
      rw [Finset.mem_filter] at hB
      exact Finset.mem_biUnion.mpr ⟨B, hB.1, hB.2⟩
    have h13_le : 13 ≤ ((D.unusedBlocks S U).biUnion id).card := by
      rw [← (hS.1 hU).1]
      exact Finset.card_le_card hcov
    have hbi_le : ((D.unusedBlocks S U).biUnion id).card ≤ 4 * (14 - S.card) := by
      calc ((D.unusedBlocks S U).biUnion id).card
          ≤ ∑ B ∈ D.unusedBlocks S U, B.card := Finset.card_biUnion_le
        _ = (D.unusedBlocks S U).card * 4 := by
            refine Finset.sum_const_nat (fun B hB => ?_)
            have hBin : B ∈ D.internalBlocks U := (Finset.mem_sdiff.mp hB).1
            exact D.block_card (Finset.mem_filter.mp hBin).1
        _ = 4 * (14 - S.card) := by rw [hunused_card, mul_comm]
    omega
  · omega

end SteinerFourForty

end TruthMines.ProjectivePlaneOrderTwelve
