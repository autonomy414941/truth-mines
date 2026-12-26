module

public import TruthMines.Results.ProjectivePlaneOrder12.DualArcCapBound

/-!
# Abstract Barlotti `9 → 10` Subplane Extension Theorem for `S(2, 4, 40)` Designs

In `PG(3, 3)`, Barlotti (1955) proved that every `9`-cap extends uniquely to an elliptic-quadric
`10`-cap (ovoid), dualizing to the fact that every family of `9` planes with no three on a line
extends to `10` such planes.

This module proves that **the exact same `9 → 10` extension theorem holds unconditionally in every
abstract Steiner system `D : Steiner4_40 V` (`S(2, 4, 40)`)**, without assuming Veblen–Young
or `PG(3, 3)` structure:
* `four_covering_internalBlocks_concurrent`: `4` internal blocks covering an order-`3` subplane `U`
  are concurrent at a unique point of `U` (multiplicity `4` at one point and `1` on the other `12`).
* `five_covering_internalBlocks_structure`: `5` internal blocks covering an order-`3` subplane `U`
  consist of the `4` internal blocks through a unique point `t ∈ U` together with one extra block
  `E ⊆ U.erase t` (multiplicity `4` at `t`, `2` on `E`, and `1` on the remaining `8` points).
* `subplanes_9_extend_to_10`: every two-bounded family `S` of `9` order-`3` subplanes of `D`
  leaves a unique uncovered point `z₀ ∈ V` and `12` degree-`3` points `T₁₂`, and
  `U₁₀ = insert z₀ T₁₂` is an order-`3` subplane of `D` not in `S` such that `insert U₁₀ S` is a
  two-bounded family of `10` order-`3` subplanes.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProjectivePlaneOrder12

open scoped BigOperators

namespace Steiner4_40

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Steiner4_40 V)

/-- First and ordered-pair moments of block-containment multiplicity on an order-`3` subplane `U`. -/
lemma internalBlock_family_moments {U : Finset V} (hU : D.IsOrder3Subplane U)
    {M : Finset (Finset V)} (hM_sub : M ⊆ D.internalBlocks U) :
    (∀ y ∈ U, (M.filter (y ∈ ·)).card ≤ 4) ∧
      (∑ y ∈ U, (M.filter (y ∈ ·)).card = 4 * M.card) ∧
      (∑ y ∈ U, (M.filter (y ∈ ·)).card * ((M.filter (y ∈ ·)).card - 1) =
        M.card * (M.card - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    have hsub : M.filter (y ∈ ·) ⊆ (D.internalBlocks U).filter (y ∈ ·) :=
      Finset.filter_subset_filter _ hM_sub
    exact (Finset.card_le_card hsub).trans (D.card_internalBlocks_through hU hy).le
  · simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hconst : ∀ L ∈ M, (∑ y ∈ U, if y ∈ L then 1 else 0) = 4 := by
      intro L hL
      have hLU := Finset.mem_filter.mp (hM_sub hL)
      rw [← Finset.card_filter]
      have heq : U.filter (· ∈ L) = L := by
        ext y; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hLU.2 h, h⟩⟩
      rw [heq, D.block_card hLU.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  · let u : V → ℕ := fun y => (M.filter (y ∈ ·)).card
    have hpair_point : ∀ y ∈ U,
        u y * (u y - 1) = ∑ L₁ ∈ M, ((M.erase L₁).filter (fun L₂ => y ∈ L₁ ∧ y ∈ L₂)).card := by
      intro y _
      have hsplit : ∀ L₁ ∈ M,
          ((M.erase L₁).filter (fun L₂ => y ∈ L₁ ∧ y ∈ L₂)).card =
            if y ∈ L₁ then u y - 1 else 0 := by
        intro L₁ hL₁
        split_ifs with hy1
        · have heq : (M.erase L₁).filter (fun L₂ => y ∈ L₁ ∧ y ∈ L₂) =
              (M.filter (y ∈ ·)).erase L₁ := by
            ext L₂; simp [hy1, and_comm, and_left_comm]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hL₁, hy1⟩)]
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro L₂ _ hf; exact hy1 hf.1
      rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hpair_point, Finset.sum_comm]
    have hL1_const : ∀ L₁ ∈ M,
        ∑ y ∈ U, ((M.erase L₁).filter (fun L₂ => y ∈ L₁ ∧ y ∈ L₂)).card = M.card - 1 := by
      intro L₁ hL₁
      have hswap2 : ∑ y ∈ U, ((M.erase L₁).filter (fun L₂ => y ∈ L₁ ∧ y ∈ L₂)).card =
          ∑ L₂ ∈ M.erase L₁, (L₁ ∩ L₂).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun L₂ _ => ?_)
        have hL₁U : L₁ ⊆ U := (Finset.mem_filter.mp (hM_sub hL₁)).2
        rw [← Finset.card_filter]
        congr 1; ext y
        simp only [Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hL₁U h1, h1, h2⟩⟩
      have hL2_one : ∀ L₂ ∈ M.erase L₁, (L₁ ∩ L₂).card = 1 := by
        intro L₂ hL₂
        rw [Finset.mem_erase] at hL₂
        exact D.internalBlocks_inter_card_one hU (hM_sub hL₁) (hM_sub hL₂.2) (Ne.symm hL₂.1)
      rw [hswap2, Finset.sum_const_nat hL2_one, Finset.card_erase_of_mem hL₁, mul_one]
    rw [Finset.sum_congr rfl hL1_const, Finset.sum_const, smul_eq_mul]

/-- Four internal blocks covering all `13` points of an order-`3` subplane `U` are concurrent at a
unique point `t ∈ U` (where multiplicity is `4`, and `1` at the remaining `12` points). -/
theorem four_covering_internalBlocks_concurrent {U : Finset V} (hU : D.IsOrder3Subplane U)
    {M : Finset (Finset V)} (hM_sub : M ⊆ D.internalBlocks U) (hM_card : M.card = 4)
    (hcov : ∀ y ∈ U, 1 ≤ (M.filter (y ∈ ·)).card) :
    ∃ t ∈ U, (M.filter (t ∈ ·)).card = 4 ∧
      ∀ y ∈ U, y ≠ t → (M.filter (y ∈ ·)).card = 1 := by
  obtain ⟨hle4, hsum1, hsum2⟩ := D.internalBlock_family_moments hU hM_sub
  rw [hM_card] at hsum1 hsum2
  let u : V → ℕ := fun y => (M.filter (y ∈ ·)).card
  have hpt_le : ∀ y ∈ U, u y * (u y - 1) + 4 ≤ 4 * u y := by
    intro y hy
    have h1 : 1 ≤ u y := hcov y hy
    have h4 : u y ≤ 4 := hle4 y hy
    match hk : u y with
    | 1 | 2 | 3 | 4 => simp
    | 0 => omega
    | k + 5 => omega
  have hsum_eq : ∑ y ∈ U, (u y * (u y - 1) + 4) = ∑ y ∈ U, 4 * u y := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hU.1, smul_eq_mul, ← Finset.mul_sum]
    change (∑ y ∈ U, (M.filter (y ∈ ·)).card * ((M.filter (y ∈ ·)).card - 1)) + 13 * 4 =
      4 * (∑ y ∈ U, (M.filter (y ∈ ·)).card)
    rw [hsum2, hsum1]
  have hpt_eq : ∀ y ∈ U, u y * (u y - 1) + 4 = 4 * u y :=
    (Finset.sum_eq_sum_iff_of_le hpt_le).mp hsum_eq
  have hor : ∀ y ∈ U, u y = 1 ∨ u y = 4 := by
    intro y hy
    have h1 : 1 ≤ u y := hcov y hy
    have h4 : u y ≤ 4 := hle4 y hy
    have he := hpt_eq y hy
    match hk : u y with
    | 1 => exact Or.inl rfl
    | 4 => exact Or.inr rfl
    | 2 | 3 => simp [hk] at he
    | 0 => omega
    | k + 5 => omega
  let U1 := U.filter (fun y => u y = 1)
  let U4 := U.filter (fun y => u y = 4)
  have hunion : U = U1 ∪ U4 := by
    ext y
    simp only [U1, U4, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hy => (hor y hy).elim (fun h => Or.inl ⟨hy, h⟩) (fun h => Or.inr ⟨hy, h⟩),
      fun h => h.elim (·.1) (·.1)⟩
  have hdisj : Disjoint U1 U4 := by
    rw [Finset.disjoint_left]
    intro y hy1 hy4
    simp only [U1, U4, Finset.mem_filter] at hy1 hy4
    omega
  have hcard13 : U1.card + U4.card = 13 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hunion, hU.1]
  have hsum16 : U1.card * 1 + U4.card * 4 = 16 := by
    have hs1 : ∑ y ∈ U1, u y = U1.card * 1 :=
      Finset.sum_const_nat (fun y hy => (Finset.mem_filter.mp hy).2)
    have hs4 : ∑ y ∈ U4, u y = U4.card * 4 :=
      Finset.sum_const_nat (fun y hy => (Finset.mem_filter.mp hy).2)
    have htot : ∑ y ∈ U, u y = ∑ y ∈ U1, u y + ∑ y ∈ U4, u y := by
      conv_lhs => rw [hunion]
      exact Finset.sum_union hdisj
    change ∑ y ∈ U, u y = 4 * 4 at hsum1
    omega
  have hU4_one : U4.card = 1 := by omega
  obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hU4_one
  have ht_mem : t ∈ U4 := by rw [ht_eq]; simp
  rw [Finset.mem_filter] at ht_mem
  refine ⟨t, ht_mem.1, ht_mem.2, ?_⟩
  intro y hy hyt
  rcases hor y hy with h1 | h4
  · exact h1
  · exfalso
    have : y ∈ U4 := Finset.mem_filter.mpr ⟨hy, h4⟩
    rw [ht_eq, Finset.mem_singleton] at this
    exact hyt this

/-- Five internal blocks covering all `13` points of an order-`3` subplane `U` consist of the `4`
internal blocks through a unique point `t ∈ U` together with one extra block `E ∈ M` avoiding `t`;
consequently `u(t) = 4`, `u(y) = 2` for `y ∈ E`, and `u(y) = 1` for `y ∈ U \ insert t E`. -/
theorem five_covering_internalBlocks_structure {U : Finset V} (hU : D.IsOrder3Subplane U)
    {M : Finset (Finset V)} (hM_sub : M ⊆ D.internalBlocks U) (hM_card : M.card = 5)
    (hcov : ∀ y ∈ U, 1 ≤ (M.filter (y ∈ ·)).card) :
    ∃ t ∈ U, ∃ E ∈ M, t ∉ E ∧
      (M.filter (t ∈ ·)).card = 4 ∧
      (∀ y ∈ E, (M.filter (y ∈ ·)).card = 2) ∧
      (∀ y ∈ U, y ≠ t → y ∉ E → (M.filter (y ∈ ·)).card = 1) := by
  obtain ⟨hle4, hsum1, hsum2⟩ := D.internalBlock_family_moments hU hM_sub
  rw [hM_card] at hsum1 hsum2
  let u : V → ℕ := fun y => (M.filter (y ∈ ·)).card
  -- Step 1: Rule out ∀ y ∈ U, u y ≤ 3 to find t ∈ U with u t = 4!
  have hex4 : ∃ t ∈ U, u t = 4 := by
    by_contra hno4
    have hle3 : ∀ y ∈ U, u y ≤ 3 := by
      intro y hy
      have h4 : u y ≤ 4 := hle4 y hy
      have hne4 : u y ≠ 4 := fun h => hno4 ⟨y, hy, h⟩
      omega
    -- Partition U into U1, U2, U3!
    let U1 := U.filter (fun y => u y = 1)
    let U2 := U.filter (fun y => u y = 2)
    let U3 := U.filter (fun y => u y = 3)
    have hpart_pt : ∀ y ∈ U, u y = 1 ∨ u y = 2 ∨ u y = 3 := by
      intro y hy
      have h1 : 1 ≤ u y := hcov y hy
      have h3 : u y ≤ 3 := hle3 y hy
      omega
    have hdisj12 : Disjoint U1 U2 := Finset.disjoint_filter.mpr (by intro _ _ h1 h2; omega)
    have hdisj12_3 : Disjoint (U1 ∪ U2) U3 := by
      rw [Finset.disjoint_left]
      intro y hy12 hy3
      simp only [U1, U2, U3, Finset.mem_union, Finset.mem_filter] at hy12 hy3
      rcases hy12 with h1 | h2 <;> omega
    have hunion : U = (U1 ∪ U2) ∪ U3 := by
      ext y
      simp only [U1, U2, U3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hy
        rcases hpart_pt y hy with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨hy, h1⟩)
        · exact Or.inl (Or.inr ⟨hy, h2⟩)
        · exact Or.inr ⟨hy, h3⟩
      · rintro ((⟨hy, -⟩ | ⟨hy, -⟩) | ⟨hy, -⟩) <;> exact hy
    have hc13 : U1.card + U2.card + U3.card = 13 := by
      have := congrArg Finset.card hunion
      rw [hU.1, Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12]
        at this
      omega
    have hs20 : U1.card * 1 + U2.card * 2 + U3.card * 3 = 20 := by
      have htot : ∑ y ∈ U, u y = ∑ y ∈ U1, u y + ∑ y ∈ U2, u y + ∑ y ∈ U3, u y := by
        conv_lhs => rw [hunion]
        rw [Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
      rw [Finset.sum_const_nat (fun y hy => (Finset.mem_filter.mp hy).2),
        Finset.sum_const_nat (fun y hy => (Finset.mem_filter.mp hy).2),
        Finset.sum_const_nat (fun y hy => (Finset.mem_filter.mp hy).2)] at htot
      have hs1' : ∑ y ∈ U, u y = 20 := hsum1
      have htot' : ∑ y ∈ U, u y = U1.card * 1 + U2.card * 2 + U3.card * 3 := by
        rw [htot]
      omega
    have hp20 : U1.card * 0 + U2.card * 2 + U3.card * 6 = 20 := by
      have htot : ∑ y ∈ U, u y * (u y - 1) =
          ∑ y ∈ U1, u y * (u y - 1) + ∑ y ∈ U2, u y * (u y - 1) + ∑ y ∈ U3, u y * (u y - 1) := by
        conv_lhs => rw [hunion]
        rw [Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
      have hf1 : ∀ y ∈ U1, u y * (u y - 1) = 0 := by
        intro y hy; rw [(Finset.mem_filter.mp hy).2]
      have hf2 : ∀ y ∈ U2, u y * (u y - 1) = 2 := by
        intro y hy; rw [(Finset.mem_filter.mp hy).2]
      have hf3 : ∀ y ∈ U3, u y * (u y - 1) = 6 := by
        intro y hy; rw [(Finset.mem_filter.mp hy).2]
      rw [Finset.sum_const_nat hf1, Finset.sum_const_nat hf2, Finset.sum_const_nat hf3] at htot
      have hs2' : ∑ y ∈ U, u y * (u y - 1) = 20 := hsum2
      have htot' : ∑ y ∈ U, u y * (u y - 1) = U1.card * 0 + U2.card * 2 + U3.card * 6 := by
        rw [htot]
      omega
    have hU3_three : U3.card = 3 := by omega
    -- Any two distinct points of U3 share a block of M (since 3 + 3 > 5)!
    have hpair_in_M : ∀ ⦃a b : V⦄, a ∈ U3 → b ∈ U3 → a ≠ b →
        ∃ L ∈ M, a ∈ L ∧ b ∈ L := by
      intro a b ha hb _
      have ha3 : (M.filter (a ∈ ·)).card = 3 := (Finset.mem_filter.mp ha).2
      have hb3 : (M.filter (b ∈ ·)).card = 3 := (Finset.mem_filter.mp hb).2
      have hcup : M.filter (a ∈ ·) ∪ M.filter (b ∈ ·) ⊆ M :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hle5 := (Finset.card_le_card hcup).trans hM_card.le
      have hiu := Finset.card_union_add_card_inter (M.filter (a ∈ ·)) (M.filter (b ∈ ·))
      have hint_pos : 0 < ((M.filter (a ∈ ·)) ∩ (M.filter (b ∈ ·))).card := by omega
      obtain ⟨L, hL⟩ := Finset.card_pos.mp hint_pos
      simp only [Finset.mem_inter, Finset.mem_filter] at hL
      exact ⟨L, hL.1.1, hL.1.2, hL.2.2⟩
    obtain ⟨p, q, r, hpq, hpr, hqr, hU3_eq⟩ := Finset.card_eq_three.mp hU3_three
    have hp3 : p ∈ U3 := by rw [hU3_eq]; simp
    have hq3 : q ∈ U3 := by rw [hU3_eq]; simp
    have hr3 : r ∈ U3 := by rw [hU3_eq]; simp
    obtain ⟨Lpq, hLpqM, hp_pq, hq_pq⟩ := hpair_in_M hp3 hq3 hpq
    by_cases hr_in_pq : r ∈ Lpq
    · -- Collinear case: p, q, r ∈ Lpq, so in M.erase Lpq (card 4) each needs 2 disjoint blocks -> 6 ≤ 4!
      let M' := M.erase Lpq
      have hM'_card : M'.card = 4 := by rw [Finset.card_erase_of_mem hLpqM, hM_card]
      let Mp := M'.filter (p ∈ ·)
      let Mq := M'.filter (q ∈ ·)
      let Mr := M'.filter (r ∈ ·)
      have hcMp : Mp.card = 2 := by
        have : Mp = (M.filter (p ∈ ·)).erase Lpq := by ext L; simp [M', Mp, and_comm, and_left_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hLpqM, hp_pq⟩),
          show (M.filter (p ∈ ·)).card = 3 from (Finset.mem_filter.mp hp3).2]
      have hcMq : Mq.card = 2 := by
        have : Mq = (M.filter (q ∈ ·)).erase Lpq := by ext L; simp [M', Mq, and_comm, and_left_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hLpqM, hq_pq⟩),
          show (M.filter (q ∈ ·)).card = 3 from (Finset.mem_filter.mp hq3).2]
      have hcMr : Mr.card = 2 := by
        have : Mr = (M.filter (r ∈ ·)).erase Lpq := by ext L; simp [M', Mr, and_comm, and_left_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hLpqM, hr_in_pq⟩),
          show (M.filter (r ∈ ·)).card = 3 from (Finset.mem_filter.mp hr3).2]
      have hdisj_pq : Disjoint Mp Mq := by
        rw [Finset.disjoint_left]
        intro L h1 h2
        simp only [Mp, Mq, M', Finset.mem_filter, Finset.mem_erase] at h1 h2
        obtain ⟨B, -, huniq⟩ := D.existsUnique_block hpq
        have e1 := huniq L ⟨(Finset.mem_filter.mp (hM_sub h1.1.2)).1, h1.2, h2.2⟩
        have e2 := huniq Lpq ⟨(Finset.mem_filter.mp (hM_sub hLpqM)).1, hp_pq, hq_pq⟩
        exact h1.1.1 (e1.trans e2.symm)
      have hdisj_pqr : Disjoint (Mp ∪ Mq) Mr := by
        rw [Finset.disjoint_left]
        intro L h12 h3
        simp only [Mp, Mq, Mr, M', Finset.mem_union, Finset.mem_filter, Finset.mem_erase] at h12 h3
        rcases h12 with h1 | h2
        · obtain ⟨B, -, huniq⟩ := D.existsUnique_block hpr
          have e1 := huniq L ⟨(Finset.mem_filter.mp (hM_sub h1.1.2)).1, h1.2, h3.2⟩
          have e2 := huniq Lpq ⟨(Finset.mem_filter.mp (hM_sub hLpqM)).1, hp_pq, hr_in_pq⟩
          exact h1.1.1 (e1.trans e2.symm)
        · obtain ⟨B, -, huniq⟩ := D.existsUnique_block hqr
          have e1 := huniq L ⟨(Finset.mem_filter.mp (hM_sub h2.1.2)).1, h2.2, h3.2⟩
          have e2 := huniq Lpq ⟨(Finset.mem_filter.mp (hM_sub hLpqM)).1, hq_pq, hr_in_pq⟩
          exact h2.1.1 (e1.trans e2.symm)
      have hsubM' : (Mp ∪ Mq) ∪ Mr ⊆ M' :=
        Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
      have hle4' := Finset.card_le_card hsubM'
      rw [Finset.card_union_of_disjoint hdisj_pqr, Finset.card_union_of_disjoint hdisj_pq,
        hcMp, hcMq, hcMr, hM'_card] at hle4'
      omega
    · -- Triangle case: Lpq, Lpr, Lqr are 3 distinct blocks in M, and in M \ {Lpq, Lpr, Lqr} (card 2)
      -- each of p, q, r needs 1 disjoint block -> 3 ≤ 2!
      obtain ⟨Lpr, hLprM, hp_pr, hr_pr⟩ := hpair_in_M hp3 hr3 hpr
      obtain ⟨Lqr, hLqrM, hq_qr, hr_qr⟩ := hpair_in_M hq3 hr3 hqr
      have hne_pq_pr : Lpq ≠ Lpr := fun h => hr_in_pq (h ▸ hr_pr)
      have hne_pq_qr : Lpq ≠ Lqr := fun h => hr_in_pq (h ▸ hr_qr)
      have hne_pr_qr : Lpr ≠ Lqr := by
        intro h
        have hq_pr : q ∈ Lpr := h ▸ hq_qr
        obtain ⟨B, -, huniq⟩ := D.existsUnique_block hpq
        have e1 := huniq Lpq ⟨(Finset.mem_filter.mp (hM_sub hLpqM)).1, hp_pq, hq_pq⟩
        have e2 := huniq Lpr ⟨(Finset.mem_filter.mp (hM_sub hLprM)).1, hp_pr, hq_pr⟩
        exact hne_pq_pr (e1.trans e2.symm)
      have hq_not_pr : q ∉ Lpr := by
        intro hq_pr
        obtain ⟨B, -, huniq⟩ := D.existsUnique_block hpq
        have e1 := huniq Lpq ⟨(Finset.mem_filter.mp (hM_sub hLpqM)).1, hp_pq, hq_pq⟩
        have e2 := huniq Lpr ⟨(Finset.mem_filter.mp (hM_sub hLprM)).1, hp_pr, hq_pr⟩
        exact hne_pq_pr (e1.trans e2.symm)
      have hp_not_qr : p ∉ Lqr := by
        intro hp_qr
        obtain ⟨B, -, huniq⟩ := D.existsUnique_block hpr
        have e1 := huniq Lpr ⟨(Finset.mem_filter.mp (hM_sub hLprM)).1, hp_pr, hr_pr⟩
        have e2 := huniq Lqr ⟨(Finset.mem_filter.mp (hM_sub hLqrM)).1, hp_qr, hr_qr⟩
        exact hne_pr_qr (e1.trans e2.symm)
      let tri : Finset (Finset V) := {Lpq, Lpr, Lqr}
      have htri_sub : tri ⊆ M := by
        intro L hL
        simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hL
        rcases hL with rfl | rfl | rfl <;> assumption
      have htri_card : tri.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne_pr_qr]
        simp [hne_pq_pr, hne_pq_qr]
      let Mrem := M \ tri
      have hMrem_card : Mrem.card = 2 := by
        rw [Finset.card_sdiff_of_subset htri_sub, hM_card, htri_card]
      -- Pick Lp, Lq, Lr ∈ Mrem containing p, q, r respectively!
      have hex_p : (Mrem.filter (p ∈ ·)).Nonempty := by
        have hsubp : (M.filter (p ∈ ·)) \ {Lpq, Lpr} ⊆ Mrem.filter (p ∈ ·) := by
          intro L hL
          simp only [Mrem, tri, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hL ⊢
          refine ⟨⟨hL.1.1, ?_⟩, hL.1.2⟩
          rintro (rfl | rfl | rfl)
          · exact hL.2 (Or.inl rfl)
          · exact hL.2 (Or.inr rfl)
          · exact hp_not_qr hL.1.2
        have hpair_sub : ({Lpq, Lpr} : Finset (Finset V)) ⊆ M.filter (p ∈ ·) := by
          intro L hL
          simp only [Finset.mem_insert, Finset.mem_singleton] at hL
          rcases hL with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hLpqM, hp_pq⟩
          · exact Finset.mem_filter.mpr ⟨hLprM, hp_pr⟩
        rw [← Finset.card_pos]
        have h1 : ((M.filter (p ∈ ·)) \ {Lpq, Lpr}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hpair_sub, show (M.filter (p ∈ ·)).card = 3 from (Finset.mem_filter.mp hp3).2,
            Finset.card_pair hne_pq_pr]
        have := Finset.card_le_card hsubp
        omega
      have hex_q : (Mrem.filter (q ∈ ·)).Nonempty := by
        have hsubq : (M.filter (q ∈ ·)) \ {Lpq, Lqr} ⊆ Mrem.filter (q ∈ ·) := by
          intro L hL
          simp only [Mrem, tri, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hL ⊢
          refine ⟨⟨hL.1.1, ?_⟩, hL.1.2⟩
          rintro (rfl | rfl | rfl)
          · exact hL.2 (Or.inl rfl)
          · exact hq_not_pr hL.1.2
          · exact hL.2 (Or.inr rfl)
        have hpair_sub : ({Lpq, Lqr} : Finset (Finset V)) ⊆ M.filter (q ∈ ·) := by
          intro L hL
          simp only [Finset.mem_insert, Finset.mem_singleton] at hL
          rcases hL with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hLpqM, hq_pq⟩
          · exact Finset.mem_filter.mpr ⟨hLqrM, hq_qr⟩
        rw [← Finset.card_pos]
        have h1 : ((M.filter (q ∈ ·)) \ {Lpq, Lqr}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hpair_sub, show (M.filter (q ∈ ·)).card = 3 from (Finset.mem_filter.mp hq3).2,
            Finset.card_pair hne_pq_qr]
        have := Finset.card_le_card hsubq
        omega
      have hex_r : (Mrem.filter (r ∈ ·)).Nonempty := by
        have hsubr : (M.filter (r ∈ ·)) \ {Lpr, Lqr} ⊆ Mrem.filter (r ∈ ·) := by
          intro L hL
          simp only [Mrem, tri, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hL ⊢
          refine ⟨⟨hL.1.1, ?_⟩, hL.1.2⟩
          rintro (rfl | rfl | rfl)
          · exact hr_in_pq hL.1.2
          · exact hL.2 (Or.inl rfl)
          · exact hL.2 (Or.inr rfl)
        have hpair_sub : ({Lpr, Lqr} : Finset (Finset V)) ⊆ M.filter (r ∈ ·) := by
          intro L hL
          simp only [Finset.mem_insert, Finset.mem_singleton] at hL
          rcases hL with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hLprM, hr_pr⟩
          · exact Finset.mem_filter.mpr ⟨hLqrM, hr_qr⟩
        rw [← Finset.card_pos]
        have h1 : ((M.filter (r ∈ ·)) \ {Lpr, Lqr}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hpair_sub, show (M.filter (r ∈ ·)).card = 3 from (Finset.mem_filter.mp hr3).2,
            Finset.card_pair hne_pr_qr]
        have := Finset.card_le_card hsubr
        omega
      obtain ⟨Lp, hLp⟩ := hex_p
      obtain ⟨Lq, hLq⟩ := hex_q
      obtain ⟨Lr, hLr⟩ := hex_r
      simp only [Mrem, tri, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton] at hLp hLq hLr
      have hne_Lp_Lq : Lp ≠ Lq := by
        intro hEq
        obtain ⟨B, -, huniq⟩ := D.existsUnique_block hpq
        have e1 := huniq Lp ⟨(Finset.mem_filter.mp (hM_sub hLp.1.1)).1, hLp.2, hEq ▸ hLq.2⟩
        have e2 := huniq Lpq ⟨(Finset.mem_filter.mp (hM_sub hLpqM)).1, hp_pq, hq_pq⟩
        exact hLp.1.2 (Or.inl (e1.trans e2.symm))
      have hne_Lp_Lr : Lp ≠ Lr := by
        intro hEq
        obtain ⟨B, -, huniq⟩ := D.existsUnique_block hpr
        have e1 := huniq Lp ⟨(Finset.mem_filter.mp (hM_sub hLp.1.1)).1, hLp.2, hEq ▸ hLr.2⟩
        have e2 := huniq Lpr ⟨(Finset.mem_filter.mp (hM_sub hLprM)).1, hp_pr, hr_pr⟩
        exact hLp.1.2 (Or.inr (Or.inl (e1.trans e2.symm)))
      have hne_Lq_Lr : Lq ≠ Lr := by
        intro hEq
        obtain ⟨B, -, huniq⟩ := D.existsUnique_block hqr
        have e1 := huniq Lq ⟨(Finset.mem_filter.mp (hM_sub hLq.1.1)).1, hLq.2, hEq ▸ hLr.2⟩
        have e2 := huniq Lqr ⟨(Finset.mem_filter.mp (hM_sub hLqrM)).1, hq_qr, hr_qr⟩
        exact hLq.1.2 (Or.inr (Or.inr (e1.trans e2.symm)))
      have h3_in_2 : ({Lp, Lq, Lr} : Finset (Finset V)) ⊆ Mrem := by
        intro L hL
        simp only [Finset.mem_insert, Finset.mem_singleton] at hL
        rcases hL with rfl | rfl | rfl
        · simp only [Mrem, tri, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; exact hLp.1
        · simp only [Mrem, tri, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; exact hLq.1
        · simp only [Mrem, tri, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; exact hLr.1
      have hc3 : ({Lp, Lq, Lr} : Finset (Finset V)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne_Lq_Lr]
        simp [hne_Lp_Lq, hne_Lp_Lr]
      have := Finset.card_le_card h3_in_2
      omega
  -- Step 2: From t ∈ U with u t = 4, decompose M into the 4 blocks through t plus 1 extra block E!
  obtain ⟨t, htU, hut4⟩ := hex4
  have hut4' : (M.filter (t ∈ ·)).card = 4 := hut4
  have hMt_eq : M.filter (t ∈ ·) = (D.internalBlocks U).filter (t ∈ ·) :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hM_sub)
      (by rw [D.card_internalBlocks_through hU htU, hut4'])
  have hdiff1 : (M \ (M.filter (t ∈ ·))).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hM_card, hut4']
  obtain ⟨E, hE_eq⟩ := Finset.card_eq_one.mp hdiff1
  have hE_sdiff : E ∈ M \ (M.filter (t ∈ ·)) := by rw [hE_eq]; simp
  rw [Finset.mem_sdiff] at hE_sdiff
  have hEM : E ∈ M := hE_sdiff.1
  have ht_not_E : t ∉ E := fun htE => hE_sdiff.2 (Finset.mem_filter.mpr ⟨hEM, htE⟩)
  have hM_decomp : M = insert E (M.filter (t ∈ ·)) := by
    ext L
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hL
      by_cases htL : t ∈ L
      · exact Or.inr ⟨hL, htL⟩
      · left
        have : L ∈ M \ (M.filter (t ∈ ·)) :=
          Finset.mem_sdiff.mpr ⟨hL, fun hf => htL (Finset.mem_filter.mp hf).2⟩
        rw [hE_eq, Finset.mem_singleton] at this
        exact this
    · rintro (rfl | ⟨hL, -⟩)
      · exact hEM
      · exact hL
  -- For any y ∈ U \ {t}, exactly 1 block of (D.internalBlocks U).filter (t ∈ ·) contains y!
  have hu_off_t : ∀ y ∈ U, y ≠ t →
      ((M.filter (t ∈ ·)).filter (y ∈ ·)).card = 1 := by
    intro y hy hyt
    rw [hMt_eq]
    obtain ⟨B₀, ⟨hB₀_mem, htB₀, hyB₀⟩, huniq⟩ := D.existsUnique_block (Ne.symm hyt)
    have hB₀_in : B₀ ∈ ((D.internalBlocks U).filter (t ∈ ·)).filter (y ∈ ·) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hB₀_mem, hU.2 htU hy (Ne.symm hyt) hB₀_mem htB₀ hyB₀⟩,
          htB₀⟩, hyB₀⟩
    rw [Finset.card_eq_one]
    refine ⟨B₀, ?_⟩
    ext B
    simp only [Finset.mem_singleton]
    constructor
    · intro hB
      simp only [internalBlocks, Finset.mem_filter] at hB
      exact huniq B ⟨hB.1.1.1, hB.1.2, hB.2⟩
    · rintro rfl; exact hB₀_in
  have hEU : E ⊆ U := (Finset.mem_filter.mp (hM_sub hEM)).2
  refine ⟨t, htU, E, hEM, ht_not_E, hut4, ?_, ?_⟩
  · intro y hyE
    have hyt : y ≠ t := fun h => ht_not_E (h ▸ hyE)
    have h1 := hu_off_t y (hEU hyE) hyt
    have hE_not_in : E ∉ (M.filter (t ∈ ·)).filter (y ∈ ·) := by
      simp [ht_not_E]
    have hfilt : M.filter (y ∈ ·) = insert E ((M.filter (t ∈ ·)).filter (y ∈ ·)) := by
      conv_lhs => rw [hM_decomp]
      simp [Finset.filter_insert, hyE]
    rw [hfilt, Finset.card_insert_of_notMem hE_not_in, h1]
  · intro y hyU hyt hy_not_E
    have h1 := hu_off_t y hyU hyt
    have hfilt : M.filter (y ∈ ·) = (M.filter (t ∈ ·)).filter (y ∈ ·) := by
      conv_lhs => rw [hM_decomp]
      simp [Finset.filter_insert, hy_not_E]
    rw [hfilt, h1]

/-- **Abstract Barlotti `9 → 10` Subplane Extension Theorem:**
In *any* Steiner system `D : Steiner4_40 V` (`S(2, 4, 40)`), every two-bounded family `S` of
`9` order-`3` subplanes extends inside `D` by a `10`-th order-`3` subplane `U₁₀ ∉ S` such
that `insert U₁₀ S` is a two-bounded family of `10` order-`3` subplanes. -/
theorem subplanes_9_extend_to_10 {S : Finset (Finset V)}
    (hS : D.IsTwoBoundedSubplaneFamily S) (hcard : S.card = 9) :
    ∃ U₁₀ : Finset V, U₁₀ ∉ S ∧ D.IsTwoBoundedSubplaneFamily (insert U₁₀ S) ∧
      (insert U₁₀ S).card = 10 := by
  have h6 : 6 ≤ S.card := by omega
  have hdeg_le4 : ∀ x : V, pointDegree S x ≤ 4 := D.pointDegree_le_four_of_six_le hS h6
  -- Local structure of every U ∈ S: 1 point of deg 1, 4 points of deg 3 forming an unused block E_U,
  -- and 8 points of deg 4 (0 points of deg 2)!
  have hlocal : ∀ U ∈ S,
      (U.filter (fun x => pointDegree S x = 1)).card = 1 ∧
      (U.filter (fun x => pointDegree S x = 2)).card = 0 ∧
      (U.filter (fun x => pointDegree S x = 3)) ∈ D.unusedBlocks S U ∧
      (U.filter (fun x => pointDegree S x = 3)).card = 4 ∧
      (U.filter (fun x => pointDegree S x = 4)).card = 8 := by
    intro U hU
    have ⟨_, hunused5⟩ := D.card_unusedBlocks hS hU
    rw [hcard] at hunused5
    have hM_sub : D.unusedBlocks S U ⊆ D.internalBlocks U := Finset.sdiff_subset
    have hcov : ∀ y ∈ U, 1 ≤ ((D.unusedBlocks S U).filter (y ∈ ·)).card := by
      intro y hy
      have hd := hdeg_le4 y
      have h5 := D.pointDegree_add_unused_through hS hU hy
      omega
    obtain ⟨t, htU, E, hEM, ht_not_E, hut4, huE2, huRest1⟩ :=
      D.five_covering_internalBlocks_structure (hS.1 hU) hM_sub hunused5 hcov
    have hEU : E ⊆ U := (Finset.mem_filter.mp (hM_sub hEM)).2
    have hEB : E ∈ D.blocks := (Finset.mem_filter.mp (hM_sub hEM)).1
    have hdeg_t : pointDegree S t = 1 := by
      have := D.pointDegree_add_unused_through hS hU htU; omega
    have hdeg_E : ∀ y ∈ E, pointDegree S y = 3 := by
      intro y hyE
      have h5 := D.pointDegree_add_unused_through hS hU (hEU hyE)
      have h2 := huE2 y hyE
      omega
    have hdeg_rest : ∀ y ∈ U, y ≠ t → y ∉ E → pointDegree S y = 4 := by
      intro y hy hyt hyE
      have h5 := D.pointDegree_add_unused_through hS hU hy
      have h1 := huRest1 y hy hyt hyE
      omega
    have hfilt1 : U.filter (fun x => pointDegree S x = 1) = {t} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hy, hd⟩ => ?_, fun h => h ▸ ⟨htU, hdeg_t⟩⟩
      by_contra hyt
      by_cases hyE : y ∈ E
      · have := hdeg_E y hyE; omega
      · have := hdeg_rest y hy hyt hyE; omega
    have hfilt2 : U.filter (fun x => pointDegree S x = 2) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hy
      by_cases hyt : y = t
      · subst hyt; omega
      · by_cases hyE : y ∈ E
        · have := hdeg_E y hyE; omega
        · have := hdeg_rest y hy hyt hyE; omega
    have hfilt3 : U.filter (fun x => pointDegree S x = 3) = E := by
      ext y
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hy, hd⟩ => ?_, fun hyE => ⟨hEU hyE, hdeg_E y hyE⟩⟩
      by_contra hyE
      by_cases hyt : y = t
      · subst hyt; omega
      · have := hdeg_rest y hy hyt hyE; omega
    have hfilt4 : U.filter (fun x => pointDegree S x = 4) = U \ insert t E := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or]
      refine ⟨fun ⟨hy, hd⟩ => ⟨hy, ?_, ?_⟩, fun ⟨hy, hyt, hyE⟩ => ⟨hy, hdeg_rest y hy hyt hyE⟩⟩
      · rintro rfl; omega
      · intro hyE; have := hdeg_E y hyE; omega
    have hsub_ins : insert t E ⊆ U := Finset.insert_subset_iff.mpr ⟨htU, hEU⟩
    have hc_ins : (insert t E).card = 5 := by
      rw [Finset.card_insert_of_notMem ht_not_E, D.block_card hEB]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hfilt1]; rfl
    · rw [hfilt2]; rfl
    · rw [hfilt3]; exact hEM
    · rw [hfilt3]; exact D.block_card hEB
    · rw [hfilt4, Finset.card_sdiff_of_subset hsub_ins, (hS.1 hU).1, hc_ins]
  -- Global degree-stratum cardinalities via double counting!
  have hstratum_eq : ∀ k : ℕ,
      k * (Finset.univ.filter (fun x : V => pointDegree S x = k)).card =
        ∑ U ∈ S, (U.filter (fun x => pointDegree S x = k)).card := by
    intro k
    have hlhs : k * (Finset.univ.filter (fun x : V => pointDegree S x = k)).card =
        ∑ x ∈ Finset.univ.filter (fun x : V => pointDegree S x = k), pointDegree S x := by
      rw [Finset.sum_const_nat (fun x hx => (Finset.mem_filter.mp hx).2), mul_comm]
    rw [hlhs]
    trans (∑ x ∈ Finset.univ.filter (fun x : V => pointDegree S x = k),
        ∑ U ∈ S, if x ∈ U then 1 else 0)
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      unfold pointDegree
      rw [Finset.card_filter]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun U _ => ?_)
      rw [Finset.sum_filter]
      rw [Finset.card_filter]
      trans (∑ x : V, if x ∈ U then (if pointDegree S x = k then 1 else 0) else 0)
      · refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hk : pointDegree S x = k <;> by_cases hx : x ∈ U <;> simp [hk, hx]
      · rw [← Finset.sum_filter, Finset.filter_univ_mem]
  let V0 := Finset.univ.filter (fun x : V => pointDegree S x = 0)
  let V1 := Finset.univ.filter (fun x : V => pointDegree S x = 1)
  let V2 := Finset.univ.filter (fun x : V => pointDegree S x = 2)
  let V3 := Finset.univ.filter (fun x : V => pointDegree S x = 3)
  let V4 := Finset.univ.filter (fun x : V => pointDegree S x = 4)
  have hc1 : V1.card = 9 := by
    have h : 1 * V1.card = ∑ U ∈ S, (U.filter (fun x => pointDegree S x = 1)).card :=
      hstratum_eq 1
    rw [Finset.sum_const_nat (fun U hU => (hlocal U hU).1), hcard] at h
    omega
  have hc2 : V2.card = 0 := by
    have h : 2 * V2.card = ∑ U ∈ S, (U.filter (fun x => pointDegree S x = 2)).card :=
      hstratum_eq 2
    rw [Finset.sum_const_nat (fun U hU => (hlocal U hU).2.1), hcard] at h
    omega
  have hc3 : V3.card = 12 := by
    have h : 3 * V3.card = ∑ U ∈ S, (U.filter (fun x => pointDegree S x = 3)).card :=
      hstratum_eq 3
    rw [Finset.sum_const_nat (fun U hU => (hlocal U hU).2.2.2.1), hcard] at h
    omega
  have hc4 : V4.card = 18 := by
    have h : 4 * V4.card = ∑ U ∈ S, (U.filter (fun x => pointDegree S x = 4)).card :=
      hstratum_eq 4
    rw [Finset.sum_const_nat (fun U hU => (hlocal U hU).2.2.2.2), hcard] at h
    omega
  have hc0 : V0.card = 1 := by
    have hsum40 : ∑ k ∈ Finset.range 5,
        (Finset.univ.filter (fun x : V => pointDegree S x = k)).card = 40 := by
      have hbi : (Finset.range 5).biUnion
          (fun k => Finset.univ.filter (fun x : V => pointDegree S x = k)) = Finset.univ := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact ⟨pointDegree S x, by have := hdeg_le4 x; omega, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range 5))
          (fun k : ℕ => Finset.univ.filter (fun x : V => pointDegree S x = k)) := by
        intro a _ b _ hne
        change Disjoint _ _
        exact Finset.disjoint_filter.mpr (fun _ _ ha hb => hne (ha.symm.trans hb))
      rw [← Finset.card_biUnion hdisj, hbi, Finset.card_univ, D.card_points]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum40
    change V0.card + V1.card + V2.card + V3.card + V4.card = 40 at hsum40
    omega
  obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hc0
  have hz₀_deg : pointDegree S z₀ = 0 := by
    have : z₀ ∈ V0 := by rw [hz₀_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hz₀_not_mem : ∀ U ∈ S, z₀ ∉ U := by
    intro U hU hzU
    have hpos : 0 < pointDegree S z₀ := Finset.card_pos.mpr ⟨U, Finset.mem_filter.mpr ⟨hU, hzU⟩⟩
    omega
  let U₁₀ : Finset V := insert z₀ V3
  have hz₀_not_V3 : z₀ ∉ V3 := by
    intro h
    have := (Finset.mem_filter.mp h).2
    omega
  have hU₁₀_card : U₁₀.card = 13 := by
    rw [Finset.card_insert_of_notMem hz₀_not_V3, hc3]
  -- Every block B through z₀ has ∑_{w ∈ B.erase z₀} pointDegree S w = 9!
  have hB_z₀_le9 : ∀ B ∈ D.blocksThrough z₀, ∑ w ∈ B.erase z₀, pointDegree S w ≤ 9 := by
    intro B hB
    rw [blocksThrough, Finset.mem_filter] at hB
    have hswap : ∑ w ∈ B.erase z₀, pointDegree S w = ∑ U ∈ S, ((B.erase z₀) ∩ U).card := by
      simp only [pointDegree, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun U _ => ?_)
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    rw [hswap]
    have hle1 : ∀ U ∈ S, ((B.erase z₀) ∩ U).card ≤ 1 := by
      intro U hU
      by_contra hgt
      rw [Nat.not_le] at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
      simp only [Finset.mem_inter, Finset.mem_erase] at ha hb
      have hBU : B ⊆ U := (hS.1 hU).2 ha.2 hb.2 hab hB.1 ha.1.2 hb.1.2
      exact hz₀_not_mem U hU (hBU hB.2)
    calc ∑ U ∈ S, ((B.erase z₀) ∩ U).card
        ≤ ∑ _U ∈ S, 1 := Finset.sum_le_sum hle1
      _ = S.card := by simp
      _ = 9 := hcard
  have hB_z₀_sum117 : ∑ B ∈ D.blocksThrough z₀, ∑ w ∈ B.erase z₀, pointDegree S w = 117 := by
    have hunion : (D.blocksThrough z₀).biUnion (fun B => B.erase z₀) = Finset.univ.erase z₀ := by
      ext y
      simp only [Finset.mem_biUnion, blocksThrough, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨_, -, hy, -⟩
        exact hy
      · intro hy
        obtain ⟨B, ⟨hB, h1, h2⟩, -⟩ := D.existsUnique_block (Ne.symm hy)
        exact ⟨B, ⟨hB, h1⟩, hy, h2⟩
    have hdisj : Set.PairwiseDisjoint (↑(D.blocksThrough z₀)) (fun B : Finset V => B.erase z₀) := by
      intro B₁ hB₁ B₂ hB₂ hne
      simp only [Finset.mem_coe, blocksThrough, Finset.mem_filter] at hB₁ hB₂
      change Disjoint (B₁.erase z₀) (B₂.erase z₀)
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rw [Finset.mem_erase] at hy₁ hy₂
      obtain ⟨B, -, huniq⟩ := D.existsUnique_block (Ne.symm hy₁.1)
      exact hne ((huniq B₁ ⟨hB₁.1, hB₁.2, hy₁.2⟩).trans (huniq B₂ ⟨hB₂.1, hB₂.2, hy₂.2⟩).symm)
    rw [← Finset.sum_biUnion hdisj, hunion]
    have htot117 : ∑ x : V, pointDegree S x = 117 := by
      simp only [pointDegree, Finset.card_filter]
      rw [Finset.sum_comm]
      have h13 : ∀ U ∈ S, (∑ x : V, if x ∈ U then 1 else 0) = 13 := by
        intro U hU
        rw [← Finset.card_filter, Finset.filter_univ_mem, (hS.1 hU).1]
      rw [Finset.sum_congr rfl h13, Finset.sum_const, hcard, smul_eq_mul]
    have hadd := Finset.add_sum_erase Finset.univ (fun x => pointDegree S x) (Finset.mem_univ z₀)
    omega
  have hB_z₀_eq9 : ∀ B ∈ D.blocksThrough z₀, ∑ w ∈ B.erase z₀, pointDegree S w = 9 := by
    have hrhs : ∑ _B ∈ D.blocksThrough z₀, 9 = 117 := by
      rw [Finset.sum_const, D.card_blocksThrough z₀, smul_eq_mul]
    exact (Finset.sum_eq_sum_iff_of_le hB_z₀_le9).mp (hB_z₀_sum117.trans hrhs.symm)
  -- Every point w ≠ z₀ has pointDegree S w ∈ {1, 3, 4}!
  have hdeg_134 : ∀ w : V, w ≠ z₀ →
      pointDegree S w = 1 ∨ pointDegree S w = 3 ∨ pointDegree S w = 4 := by
    intro w hw
    have h4 := hdeg_le4 w
    have hne0 : pointDegree S w ≠ 0 := by
      intro h0
      have : w ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      rw [hz₀_eq, Finset.mem_singleton] at this
      exact hw this
    have hne2 : pointDegree S w ≠ 2 := by
      intro h2
      have : w ∈ V2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      have hpos := Finset.card_pos.mpr ⟨w, this⟩
      omega
    omega
  -- Consequently, any block B through z₀ containing a point of V3 lies ENTIRELY in U₁₀!
  have hB_z₀_V3_sub : ∀ B ∈ D.blocksThrough z₀, (B ∩ V3).Nonempty → B ⊆ U₁₀ := by
    intro B hB ⟨y, hyBV3⟩
    rw [Finset.mem_inter] at hyBV3
    have hy_deg3 : pointDegree S y = 3 := (Finset.mem_filter.mp hyBV3.2).2
    have hyz₀ : y ≠ z₀ := fun h => hz₀_not_V3 (h ▸ hyBV3.2)
    have hy_er : y ∈ B.erase z₀ := Finset.mem_erase.mpr ⟨hyz₀, hyBV3.1⟩
    have hBer_card : (B.erase z₀).card = 3 := by
      rw [blocksThrough, Finset.mem_filter] at hB
      rw [Finset.card_erase_of_mem hB.2, D.block_card hB.1]
    have hrem2 : ((B.erase z₀).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem hy_er, hBer_card]
    obtain ⟨w₁, w₂, hwne, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
    have hw₁_er : w₁ ∈ B.erase z₀ := Finset.mem_of_mem_erase (by rw [hrem_eq]; simp)
    have hw₂_er : w₂ ∈ B.erase z₀ := Finset.mem_of_mem_erase (by rw [hrem_eq]; simp)
    have hsum9 := hB_z₀_eq9 B hB
    rw [← Finset.add_sum_erase _ _ hy_er, hrem_eq, Finset.sum_pair hwne, hy_deg3] at hsum9
    have hd1 := hdeg_134 w₁ (Finset.mem_erase.mp hw₁_er).1
    have hd2 := hdeg_134 w₂ (Finset.mem_erase.mp hw₂_er).1
    have hboth3 : pointDegree S w₁ = 3 ∧ pointDegree S w₂ = 3 := by
      rcases hd1 with h1 | h1 | h1 <;> rcases hd2 with h2 | h2 | h2 <;> omega
    intro z hzB
    by_cases hzz : z = z₀
    · exact hzz ▸ Finset.mem_insert_self _ _
    · by_cases hzy : z = y
      · exact hzy ▸ Finset.mem_insert_of_mem hyBV3.2
      · have hz_rem : z ∈ (B.erase z₀).erase y :=
          Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzz, hzB⟩⟩
        rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at hz_rem
        rcases hz_rem with rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth3.1⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth3.2⟩)
  -- Collect the 4 blocks through z₀ inside U₁₀ and the 9 extra unused blocks E_U = U ∩ V3!
  let blocksZ : Finset (Finset V) := (D.blocksThrough z₀).filter (· ⊆ U₁₀)
  have hblocksZ_card : blocksZ.card = 4 := by
    have hunionZ : blocksZ.biUnion (fun B => B.erase z₀) = V3 := by
      ext y
      simp only [blocksZ, Finset.mem_biUnion, Finset.mem_filter, blocksThrough, Finset.mem_erase]
      constructor
      · rintro ⟨B, ⟨⟨-, -⟩, hBU₁₀⟩, hyz₀, hyB⟩
        rcases Finset.mem_insert.mp (hBU₁₀ hyB) with rfl | hyV3
        · exact False.elim (hyz₀ rfl)
        · exact hyV3
      · intro hyV3
        have hyz₀ : y ≠ z₀ := fun h => hz₀_not_V3 (h ▸ hyV3)
        obtain ⟨B, ⟨hB, hzB, hyB⟩, -⟩ := D.existsUnique_block (Ne.symm hyz₀)
        have hBin : B ∈ D.blocksThrough z₀ := Finset.mem_filter.mpr ⟨hB, hzB⟩
        exact ⟨B, ⟨⟨hB, hzB⟩, hB_z₀_V3_sub B hBin ⟨y, Finset.mem_inter.mpr ⟨hyB, hyV3⟩⟩⟩,
          hyz₀, hyB⟩
    have hdisjZ : Set.PairwiseDisjoint (↑blocksZ) (fun B : Finset V => B.erase z₀) := by
      intro B₁ hB₁ B₂ hB₂ hne
      simp only [Finset.mem_coe, blocksZ, blocksThrough, Finset.mem_filter] at hB₁ hB₂
      change Disjoint (B₁.erase z₀) (B₂.erase z₀)
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rw [Finset.mem_erase] at hy₁ hy₂
      obtain ⟨B, -, huniq⟩ := D.existsUnique_block (Ne.symm hy₁.1)
      exact hne ((huniq B₁ ⟨hB₁.1.1, hB₁.1.2, hy₁.2⟩).trans
        (huniq B₂ ⟨hB₂.1.1, hB₂.1.2, hy₂.2⟩).symm)
    have hcard_u : (blocksZ.biUnion (fun B => B.erase z₀)).card = 3 * blocksZ.card := by
      rw [Finset.card_biUnion hdisjZ]
      have h3 : ∀ B ∈ blocksZ, (B.erase z₀).card = 3 := by
        intro B hB
        simp only [blocksZ, blocksThrough, Finset.mem_filter] at hB
        rw [Finset.card_erase_of_mem hB.1.2, D.block_card hB.1.1]
      rw [Finset.sum_const_nat h3, mul_comm]
    rw [hunionZ, hc3] at hcard_u
    omega
  let blocksE : Finset (Finset V) := S.image (fun U => U.filter (fun x => pointDegree S x = 3))
  have hinjE : Set.InjOn (fun U : Finset V => U.filter (fun x => pointDegree S x = 3)) (↑S) := by
    intro U₁ hU₁ U₂ hU₂ hEq
    by_contra hne
    have hE₁ : U₁.filter (fun x => pointDegree S x = 3) ∈ D.unusedBlocks S U₁ :=
      (hlocal U₁ hU₁).2.2.1
    rw [unusedBlocks, Finset.mem_sdiff] at hE₁
    apply hE₁.2
    refine Finset.mem_image.mpr ⟨U₂, Finset.mem_erase.mpr ⟨Ne.symm hne, hU₂⟩, ?_⟩
    have hsub : U₁.filter (fun x => pointDegree S x = 3) ⊆ U₁ ∩ U₂ := by
      intro x hx
      refine Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).1, ?_⟩
      have hEq' : U₁.filter (fun x => pointDegree S x = 3) = U₂.filter (fun x => pointDegree S x = 3) := hEq
      have hx2 : x ∈ U₂.filter (fun x => pointDegree S x = 3) := hEq' ▸ hx
      exact (Finset.mem_filter.mp hx2).1
    have h12_mem : U₁ ∩ U₂ ∈ D.blocks := D.subplane_inter_mem_blocks (hS.1 hU₁) (hS.1 hU₂) hne
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [D.block_card h12_mem, (hlocal U₁ hU₁).2.2.2.1])).symm
  have hblocksE_card : blocksE.card = 9 := by
    rw [Finset.card_image_of_injOn hinjE, hcard]
  have hdisjZE : Disjoint blocksZ blocksE := by
    rw [Finset.disjoint_left]
    intro B hBZ hBE
    simp only [blocksZ, blocksThrough, Finset.mem_filter] at hBZ
    rcases Finset.mem_image.mp hBE with ⟨U, hU, rfl⟩
    exact hz₀_not_mem U hU (Finset.mem_filter.mp hBZ.1.2).1
  have hZE_sub : blocksZ ∪ blocksE ⊆ D.internalBlocks U₁₀ := by
    intro B hB
    rw [Finset.mem_union] at hB
    rcases hB with hBZ | hBE
    · simp only [blocksZ, blocksThrough, internalBlocks, Finset.mem_filter] at hBZ ⊢
      exact ⟨hBZ.1.1, hBZ.2⟩
    · rcases Finset.mem_image.mp hBE with ⟨U, hU, rfl⟩
      have hEU_unused := (hlocal U hU).2.2.1
      have hEU_block : U.filter (fun x => pointDegree S x = 3) ∈ D.blocks :=
        (Finset.mem_filter.mp (Finset.sdiff_subset hEU_unused)).1
      refine Finset.mem_filter.mpr ⟨hEU_block, ?_⟩
      intro x hx
      exact Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
  -- Double-count ordered distinct pairs in U₁₀ (13 * 12 = 156) covered by blocksZ ∪ blocksE (13 * 12 = 156)!
  have hU₁₀_subplane : D.IsOrder3Subplane U₁₀ := by
    refine ⟨hU₁₀_card, ?_⟩
    intro x y hx hy hxy B hB hxB hyB
    let ordPairs : Finset (V × V) := (U₁₀ ×ˢ U₁₀).filter (fun p => p.1 ≠ p.2)
    have hord_card : ordPairs.card = 156 := by
      have hunion_p : U₁₀.biUnion (fun a => (U₁₀.erase a).image (fun b => (a, b))) = ordPairs := by
        ext ⟨a, b⟩
        simp only [ordPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
          Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
        constructor
        · rintro ⟨a', ha', b', ⟨hb'a', hb'⟩, rfl, rfl⟩
          exact ⟨⟨ha', hb'⟩, Ne.symm hb'a'⟩
        · rintro ⟨⟨ha, hb⟩, hab⟩
          exact ⟨a, ha, b, ⟨Ne.symm hab, hb⟩, rfl, rfl⟩
      have hdisj_p : Set.PairwiseDisjoint (↑U₁₀)
          (fun a : V => (U₁₀.erase a).image (fun b => (a, b))) := by
        intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨u, v⟩ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, -, hEq1⟩
        rcases Finset.mem_image.mp h2 with ⟨_, -, hEq2⟩
        exact hne ((congrArg Prod.fst hEq1).trans (congrArg Prod.fst hEq2).symm)
      rw [← hunion_p, Finset.card_biUnion hdisj_p]
      have h12 : ∀ a ∈ U₁₀, ((U₁₀.erase a).image (fun b => (a, b))).card = 12 := by
        intro a ha
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.injEq _ _ _ _).mp h |>.2),
          Finset.card_erase_of_mem ha, hU₁₀_card]
      rw [Finset.sum_const_nat h12, hU₁₀_card]
    let blockPairs : Finset V → Finset (V × V) :=
      fun L => (L ×ˢ L).filter (fun p => p.1 ≠ p.2)
    have hdisj_bp : Set.PairwiseDisjoint (↑(blocksZ ∪ blocksE)) blockPairs := by
      intro L₁ hL₁ L₂ hL₂ hne
      change Disjoint (blockPairs L₁) (blockPairs L₂)
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [blockPairs, Finset.mem_filter, Finset.mem_product] at h1 h2
      have h1B : L₁ ∈ D.blocks := (Finset.mem_filter.mp (hZE_sub hL₁)).1
      have h2B : L₂ ∈ D.blocks := (Finset.mem_filter.mp (hZE_sub hL₂)).1
      obtain ⟨B₀, -, huniq⟩ := D.existsUnique_block h1.2
      exact hne ((huniq L₁ ⟨h1B, h1.1.1, h1.1.2⟩).trans (huniq L₂ ⟨h2B, h2.1.1, h2.1.2⟩).symm)
    have hbp_sub : (blocksZ ∪ blocksE).biUnion blockPairs ⊆ ordPairs := by
      intro ⟨a, b⟩ hab
      rcases Finset.mem_biUnion.mp hab with ⟨L, hL, habL⟩
      simp only [blockPairs, ordPairs, Finset.mem_filter, Finset.mem_product] at habL ⊢
      have hLU : L ⊆ U₁₀ := (Finset.mem_filter.mp (hZE_sub hL)).2
      exact ⟨⟨hLU habL.1.1, hLU habL.1.2⟩, habL.2⟩
    have hbp_card : ((blocksZ ∪ blocksE).biUnion blockPairs).card = 156 := by
      rw [Finset.card_biUnion hdisj_bp]
      have h12 : ∀ L ∈ blocksZ ∪ blocksE, (blockPairs L).card = 12 := by
        intro L hL
        have hLB : L ∈ D.blocks := (Finset.mem_filter.mp (hZE_sub hL)).1
        have hL4 : L.card = 4 := D.block_card hLB
        have hsplit : L ×ˢ L = (blockPairs L) ∪ L.image (fun a => (a, a)) := by
          ext ⟨a, b⟩
          simp only [blockPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
            Finset.mem_image]
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab]; intro _ hba; exact False.elim (hab hba.symm)
        have hdisj_d : Disjoint (blockPairs L) (L.image (fun a => (a, a))) := by
          rw [Finset.disjoint_left]
          intro ⟨a, b⟩ h1 h2
          simp only [blockPairs, Finset.mem_filter, Finset.mem_image] at h1 h2
          rcases h2 with ⟨c, -, hc⟩
          exact h1.2 ((congrArg Prod.fst hc).symm.trans (congrArg Prod.snd hc))
        have hc_prod := congrArg Finset.card hsplit
        rw [Finset.card_product, Finset.card_union_of_disjoint hdisj_d,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.injEq _ _ _ _).mp h |>.1),
          hL4] at hc_prod
        omega
      rw [Finset.sum_const_nat h12, Finset.card_union_of_disjoint hdisjZE,
        hblocksZ_card, hblocksE_card]
    have hbp_eq : (blocksZ ∪ blocksE).biUnion blockPairs = ordPairs :=
      Finset.eq_of_subset_of_card_le hbp_sub (by rw [hbp_card, hord_card])
    have hxy_in : (x, y) ∈ (blocksZ ∪ blocksE).biUnion blockPairs := by
      rw [hbp_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
    rcases Finset.mem_biUnion.mp hxy_in with ⟨L, hL, hxyL⟩
    simp only [blockPairs, Finset.mem_filter, Finset.mem_product] at hxyL
    have hLU := Finset.mem_filter.mp (hZE_sub hL)
    obtain ⟨B₀, -, huniq⟩ := D.existsUnique_block hxy
    have hBL : B = L := (huniq B ⟨hB, hxB, hyB⟩).trans (huniq L ⟨hLU.1, hxyL.1.1, hxyL.1.2⟩).symm
    exact hBL ▸ hLU.2
  have hU₁₀_not_S : U₁₀ ∉ S := fun h => hz₀_not_mem U₁₀ h (Finset.mem_insert_self _ _)
  refine ⟨U₁₀, hU₁₀_not_S, ⟨?_, ?_⟩, ?_⟩
  · intro W hW
    rcases Finset.mem_insert.mp hW with rfl | hWS
    · exact hU₁₀_subplane
    · exact hS.1 hWS
  · intro B hB
    rw [Finset.filter_insert]
    split_ifs with hBU₁₀
    · -- Any W ∈ S with B ⊆ W satisfies B ⊆ U₁₀ ∩ W = W.filter (deg = 3) ∈ unusedBlocks S W,
      -- so W is the UNIQUE member of S containing B!
      suffices hle1 : (S.filter (B ⊆ ·)).card ≤ 1 by
        rw [Finset.card_insert_of_notMem (fun hf => hU₁₀_not_S (Finset.mem_filter.mp hf).1)]
        omega
      by_contra hgt1
      rw [Nat.not_le] at hgt1
      obtain ⟨W₁, hW₁, W₂, hW₂, hWne⟩ := Finset.one_lt_card.mp hgt1
      simp only [Finset.mem_filter] at hW₁ hW₂
      have hsubE : B ⊆ W₁.filter (fun x => pointDegree S x = 3) := by
        intro x hxB
        refine Finset.mem_filter.mpr ⟨hW₁.2 hxB, ?_⟩
        rcases Finset.mem_insert.mp (hBU₁₀ hxB) with rfl | hxV3
        · exact False.elim (hz₀_not_mem W₁ hW₁.1 (hW₁.2 hxB))
        · exact (Finset.mem_filter.mp hxV3).2
      have hBE₁ : B = W₁.filter (fun x => pointDegree S x = 3) :=
        Finset.eq_of_subset_of_card_le hsubE (by rw [(hlocal W₁ hW₁.1).2.2.2.1, D.block_card hB])
      have hB_unused : B ∈ D.unusedBlocks S W₁ := hBE₁ ▸ (hlocal W₁ hW₁.1).2.2.1
      rw [unusedBlocks, Finset.mem_sdiff] at hB_unused
      apply hB_unused.2
      refine Finset.mem_image.mpr ⟨W₂, Finset.mem_erase.mpr ⟨Ne.symm hWne, hW₂.1⟩, ?_⟩
      have hB12 : B ⊆ W₁ ∩ W₂ := Finset.subset_inter hW₁.2 hW₂.2
      have h12_mem := D.subplane_inter_mem_blocks (hS.1 hW₁.1) (hS.1 hW₂.1) hWne
      exact (Finset.eq_of_subset_of_card_le hB12 (by rw [D.block_card h12_mem, D.block_card hB])).symm
    · exact hS.2 hB
  · rw [Finset.card_insert_of_notMem hU₁₀_not_S, hcard]

end Steiner4_40

end TruthMines.Results.ProjectivePlaneOrder12
