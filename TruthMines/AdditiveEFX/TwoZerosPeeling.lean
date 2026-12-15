/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.FrozenCoalitionReduction
public import TruthMines.AdditiveEFX.TwoZerosScarceSubfav

/-!
# `m₀ = 2` Sub-Favorite Peeling Dichotomy, Lifted Frozen Coalitions, and Buyer-Optimal Splits

This module provides three load-bearing building blocks for closing unbounded sub-favorite
multiplicities `(m 1, m 2)` in four-agent three-type complete `EFX₀` existence:

1. **`m₀ = 2` Sub-Favorite Peeling & Low-Surplus Dichotomy
   (`exists_typeCount_efx0_two_zeros_or_low_surplus`)**:
   Peeling `p` rounds of sub-favorite goods (`f i ∈ {1, 2}`) down to a scarce-subfavorite base
   `r = (2, m 1 - p * |A|, m 2 - p * |B|)` with `r 1 ≤ 1 ∨ r 2 ≤ 1` and solving `r` via
   `exists_typeCount_efx0_two_zeros_min_subfav_le_one` (`∀ j, y j 0 ≤ 1`) either lifts directly to
   a complete `IsTypeCountEFX0 w` allocation of `m`, or certifies `1 ≤ p` and an agent `iStar`
   satisfying `r₁ * w iStar 1 + r₂ * w iStar 2 + max (w iStar 1) (w iStar 2) < 2 * w iStar 0`.
2. **General-`n` Direct Lifted Frozen-Singleton Extension
   (`isTypeCountEFX0_lifted_frozen_coalition`)**:
   Lifting `extendWithFrozenSingletons F 0 xA` directly by `q` sub-favorite rounds preserves
   `EFX₀` unconditionally within `F` and within `ι \ F`, reducing full `IsTypeCountEFX0 w` solely
   to active-to-frozen catch-up (when `1 ≤ q`) and frozen-to-active non-envy (capturing the
   `+ q * (w s (f s) - w s (f a))` heterogeneous sub-favorite bonus).
3. **Closed-Form Buyer-Optimal Two-Agent Two-Type `EFX₀` Splits
   (`isTypeCountEFX0_two_agent_equitable_hetero`, `isTypeCountEFX0_two_agent_gft_hetero`,
   `isTypeCountEFX0_two_agent_buyer_opt_homo`)**:
   Buyer-optimal two-agent `EFX₀` allocations of `(0, M₁, M₂)` that minimize the maximum bundle
   value seen by frozen type-`0` holders.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section TwoZerosPeeling

/-- **`m 0 = 2` Sub-Favorite Peeling & Low-Surplus Dichotomy Theorem**:
For four agents (`Fin 4`) with strict positive valuations `w`, `max_worst ≤ 2`, `m 0 = 2 < |N₀|`,
and any peeling depth `p : ℕ` satisfying `p * |A| ≤ m 1`, `p * |B| ≤ m 2`, and
`(m 1 - p * |A| ≤ 1 ∨ m 2 - p * |B| ≤ 1)`, either a complete `IsTypeCountEFX0 w` allocation of `m`
exists, or `1 ≤ p` and there exists `iStar : Fin 4` with
`((m 1 - p * |A| : ℕ) : ℤ) * w iStar 1 + ((m 2 - p * |B| : ℕ) : ℤ) * w iStar 2 +
  max (w iStar 1) (w iStar 2) < 2 * w iStar 0`. -/
theorem exists_typeCount_efx0_two_zeros_or_low_surplus
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 2)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (p : ℕ)
    (hp1 : p * (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card ≤ m 1)
    (hp2 : p * (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)).card ≤ m 2)
    (hrem : m 1 - p * (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card ≤ 1 ∨
            m 2 - p * (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)).card ≤ 1) :
    (∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x) ∨
    (1 ≤ p ∧ ∃ iStar : Fin 4,
      ((m 1 - p * (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card : ℕ) : ℤ) * w iStar 1 +
      ((m 2 - p * (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)).card : ℕ) : ℤ) * w iStar 2 +
      max (w iStar 1) (w iStar 2) < 2 * w iStar 0) := by
  let A : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)
  let B : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)
  by_cases hp0 : p = 0
  · subst hp0
    simp only [zero_mul, Nat.sub_zero] at hrem
    rcases exists_typeCount_efx0_two_zeros_min_subfav_le_one hpos hstrict hmw hm0 hm0_lt hrem with
      ⟨x, hx_alloc, hx_efx, _⟩
    exact Or.inl ⟨x, hx_alloc, hx_efx⟩
  have hp_pos : 1 ≤ p := by omega
  let mR : Fin 3 → ℕ := fun k =>
    if k = 0 then 2 else if k = 1 then m 1 - p * A.card else m 2 - p * B.card
  rcases exists_typeCount_efx0_two_zeros_min_subfav_le_one hpos hstrict hmw (m := mR) rfl
    (by simpa [mR, hm0] using hm0_lt) (by simpa [mR, A, B] using hrem) with
    ⟨y, hy_alloc, hy_efx, hy_le1⟩
  let f : Fin 4 → Fin 3 := fun i => if w i 2 < w i 1 then 1 else 2
  let S12 : Set (Fin 3) := {k : Fin 3 | k = 1 ∨ k = 2}
  have hfS : ∀ j : Fin 4, f j ∈ S12 := by
    intro j; dsimp only [f, S12]; split_ifs <;> simp
  have hfavS : ∀ i : Fin 4, ∀ k ∈ S12, w i k ≤ w i (f i) := by
    intro i k hk
    dsimp only [f]
    rcases hk with rfl | rfl
    · split_ifs with h <;> [exact le_refl _; exact le_of_not_gt h]
    · split_ifs with h <;> [exact le_of_lt h; exact le_refl _]
  have hw_f : ∀ i : Fin 4, w i (f i) = max (w i 1) (w i 2) := by
    intro i; dsimp only [f]
    split_ifs with h
    · exact (max_eq_left (le_of_lt h)).symm
    · exact (max_eq_right (le_of_not_gt h)).symm
  have hf_card1 : (Finset.univ.filter (fun i : Fin 4 => f i = 1)).card = A.card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, A]
    by_cases h : w i 2 < w i 1 <;> simp [h]
  have hf_card2 : (Finset.univ.filter (fun i : Fin 4 => f i = 2)).card = B.card := by
    congr 1; ext i
    have hne : w i 1 ≠ w i 2 := hstrict i (by decide : (1 : Fin 3) ≠ 2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, B]
    by_cases h : w i 2 < w i 1
    · simp [h, not_lt_of_gt h]
    · have hlt : w i 1 < w i 2 := lt_of_le_of_ne (le_of_not_gt h) hne
      simp [h, hlt]
  have hf_card0 : (Finset.univ.filter (fun i : Fin 4 => f i = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; dsimp only [f]; split_ifs <;> decide
  by_cases hcatch : ∀ i j : Fin 4, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2)
  · refine Or.inl ⟨fun i k => y i k + if k = f i then p else 0, ?_, ?_⟩
    · have ha := isTypeCountAlloc_add_subfavRound_mul hy_alloc f p
      intro k
      fin_cases k
      · have hk := ha 0
        simpa [mR, hf_card0, hm0] using hk
      · have hk := ha 1
        dsimp only [mR] at hk
        simp only [(by decide : (1 : Fin 3) ≠ 0), ↓reduceIte, hf_card1] at hk
        exact hk.trans (Nat.sub_add_cancel hp1)
      · have hk := ha 2
        dsimp only [mR] at hk
        simp only [(by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte,
          hf_card2] at hk
        exact hk.trans (Nat.sub_add_cancel hp2)
    · refine isTypeCountEFX0_add_subfavRound_mul hfS hfavS hy_efx p (fun _ i j => ?_)
      rw [hw_f i]
      exact hcatch i j
  · push Not at hcatch
    rcases hcatch with ⟨iStar, s₀, hfail⟩
    refine Or.inr ⟨hp_pos, iStar, ?_⟩
    have hmax_pos : 0 < max (w iStar 1) (w iStar 2) := lt_max_of_lt_left (hpos iStar 1)
    have hmax_ge1 : w iStar 1 ≤ max (w iStar 1) (w iStar 2) := le_max_left _ _
    have hmax_ge2 : w iStar 2 ≤ max (w iStar 1) (w iStar 2) := le_max_right _ _
    have hw_nn : ∀ k : Fin 3, 0 ≤ w iStar k := fun k => le_of_lt (hpos iStar k)
    -- `s₀` cannot hold any item of type `1` or `2`, otherwise `hy_efx iStar s₀ k` contradicts `hfail`:
    have hys₀_1 : y s₀ 1 = 0 := by
      by_contra hne
      have h1 : 1 ≤ y s₀ 1 := by omega
      linarith [hy_efx iStar s₀ 1 h1]
    have hys₀_2 : y s₀ 2 = 0 := by
      by_contra hne
      have h1 : 1 ≤ y s₀ 2 := by omega
      linarith [hy_efx iStar s₀ 2 h1]
    have hys₀_0 : y s₀ 0 = 1 := by
      have hle := hy_le1 s₀
      by_contra hne
      have h0 : y s₀ 0 = 0 := by omega
      have hval0 : typeVal (w iStar) (y s₀) = 0 := by
        rw [typeVal_fin3, h0, hys₀_1, hys₀_2]; simp
      have hval_nn := typeVal_nonneg hw_nn (y iStar)
      linarith
    have hval_s₀ : typeVal (w iStar) (y s₀) = w iStar 0 := by
      rw [typeVal_fin3, hys₀_0, hys₀_1, hys₀_2]; simp
    have hiStar_lt : typeVal (w iStar) (y iStar) + max (w iStar 1) (w iStar 2) < w iStar 0 := by
      linarith
    have hyi_0 : y iStar 0 = 0 := by
      by_contra hne
      have h1 : 1 ≤ y iStar 0 := by omega
      have hge : w iStar 0 ≤ typeVal (w iStar) (y iStar) := by
        rw [typeVal_fin3]
        have h1z : (1 : ℤ) ≤ (y iStar 0 : ℤ) := by exact_mod_cast h1
        have hm1 : (0 : ℤ) ≤ (y iStar 1 : ℤ) * w iStar 1 :=
          mul_nonneg (Nat.cast_nonneg _) (hw_nn 1)
        have hm2 : (0 : ℤ) ≤ (y iStar 2 : ℤ) * w iStar 2 :=
          mul_nonneg (Nat.cast_nonneg _) (hw_nn 2)
        nlinarith [hpos iStar 0]
      linarith
    -- Every agent `j` with `y j 0 = 1` must also satisfy `y j 1 = 0 ∧ y j 2 = 0`:
    have hpure_zero : ∀ j : Fin 4, y j 0 = 1 → y j 1 = 0 ∧ y j 2 = 0 := by
      intro j hj0
      constructor
      · by_contra h1ne
        have h1 : 1 ≤ y j 1 := by omega
        have hefx := hy_efx iStar j 1 h1
        have hge : w iStar 0 + w iStar 1 ≤ typeVal (w iStar) (y j) := by
          rw [typeVal_fin3, hj0]
          simp only [Nat.cast_one, one_mul]
          have h1z : (1 : ℤ) ≤ (y j 1 : ℤ) := by exact_mod_cast h1
          have hm2 : (0 : ℤ) ≤ (y j 2 : ℤ) * w iStar 2 :=
            mul_nonneg (Nat.cast_nonneg _) (hw_nn 2)
          nlinarith [hpos iStar 1]
        linarith
      · by_contra h2ne
        have h2 : 1 ≤ y j 2 := by omega
        have hefx := hy_efx iStar j 2 h2
        have hge : w iStar 0 + w iStar 2 ≤ typeVal (w iStar) (y j) := by
          rw [typeVal_fin3, hj0]
          simp only [Nat.cast_one, one_mul]
          have h2z : (1 : ℤ) ≤ (y j 2 : ℤ) := by exact_mod_cast h2
          have hm1 : (0 : ℤ) ≤ (y j 1 : ℤ) * w iStar 1 :=
            mul_nonneg (Nat.cast_nonneg _) (hw_nn 1)
          nlinarith [hpos iStar 2]
        linarith
    -- Every agent `j` with `y j 0 = 0` satisfies `typeVal (w iStar) (y j) < w iStar 0`:
    have hno0_lt : ∀ j : Fin 4, y j 0 = 0 → typeVal (w iStar) (y j) < w iStar 0 := by
      intro j hj0
      by_cases hj1 : 1 ≤ y j 1
      · linarith [hy_efx iStar j 1 hj1]
      · by_cases hj2 : 1 ≤ y j 2
        · linarith [hy_efx iStar j 2 hj2]
        · have h10 : y j 1 = 0 := by omega
          have h20 : y j 2 = 0 := by omega
          have hv0 : typeVal (w iStar) (y j) = 0 := by
            rw [typeVal_fin3, hj0, h10, h20]; simp
          linarith [hpos iStar 0]
    -- Sum `typeVal (w iStar) (y j)` over `j : Fin 4`:
    have htot_sum : (∑ j : Fin 4, typeVal (w iStar) (y j)) =
        2 * w iStar 0 +
          ((m 1 - p * A.card : ℕ) : ℤ) * w iStar 1 +
          ((m 2 - p * B.card : ℕ) : ℤ) * w iStar 2 := by
      have hexp : ∀ j : Fin 4,
          typeVal (w iStar) (y j) =
            (y j 0 : ℤ) * w iStar 0 + (y j 1 : ℤ) * w iStar 1 + (y j 2 : ℤ) * w iStar 2 :=
        fun j => typeVal_fin3 (w iStar) (y j)
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h0 : (∑ j : Fin 4, (y j 0 : ℤ)) = 2 := by
        have := hy_alloc 0; dsimp only [mR] at this; exact_mod_cast this
      have h1 : (∑ j : Fin 4, (y j 1 : ℤ)) = ((m 1 - p * A.card : ℕ) : ℤ) := by
        have := hy_alloc 1; dsimp only [mR] at this; exact_mod_cast this
      have h2 : (∑ j : Fin 4, (y j 2 : ℤ)) = ((m 2 - p * B.card : ℕ) : ℤ) := by
        have := hy_alloc 2; dsimp only [mR] at this; exact_mod_cast this
      rw [h0, h1, h2]
    -- Also `∑ j : Fin 4, y j 0 = 2` with `y j 0 ∈ {0, 1}` and `y iStar 0 = 0`, `y s₀ 0 = 1`:
    -- Find the unique other agent `u₂ ≠ iStar` with `y u₂ 0 = 0`!
    let Z : Finset (Fin 4) := Finset.univ.filter (fun j : Fin 4 => y j 0 = 0)
    let O : Finset (Fin 4) := Finset.univ.filter (fun j : Fin 4 => y j 0 = 1)
    have hZO_part : ∀ j : Fin 4, j ∈ O ↔ j ∉ Z := by
      intro j
      have hle := hy_le1 j
      simp only [Z, O, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hO_card : O.card = 2 := by
      have hsum0 : (∑ j : Fin 4, y j 0) = 2 := by
        have := hy_alloc 0; simpa [mR] using this
      have hEq : (∑ j : Fin 4, y j 0) = O.card := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j => y j 0 = 1)]
        have h1 : (∑ j ∈ O, y j 0) = O.card := by
          have hc : ∀ j ∈ O, y j 0 = 1 := fun j hj => (Finset.mem_filter.mp hj).2
          rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
        have h2 : (∑ j ∈ Finset.univ.filter (fun j => ¬y j 0 = 1), y j 0) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hnot : y j 0 ≠ 1 := (Finset.mem_filter.mp hj).2
          have hle := hy_le1 j
          omega
        change (∑ j ∈ O, y j 0) + _ = O.card
        omega
      omega
    have hZ_card : Z.card = 2 := by
      have hEq : Z = Finset.univ \ O := by
        ext j; have := hy_le1 j; simp only [Z, O, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_univ, true_and]; omega
      rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ O)]
      simp [hO_card]
    have hiStar_Z : iStar ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ iStar, hyi_0⟩
    have hZ_er : (Z.erase iStar).card = 1 := by rw [Finset.card_erase_of_mem hiStar_Z, hZ_card]
    rcases Finset.card_eq_one.mp hZ_er with ⟨u₂, hu₂_eq⟩
    have hu₂_mem : u₂ ∈ Z.erase iStar := by rw [hu₂_eq]; simp
    have hu₂_ne : u₂ ≠ iStar := (Finset.mem_erase.mp hu₂_mem).1
    have hu₂_Z : u₂ ∈ Z := (Finset.mem_erase.mp hu₂_mem).2
    have hyu₂_0 : y u₂ 0 = 0 := (Finset.mem_filter.mp hu₂_Z).2
    have hZ_pair : Z = {iStar, u₂} := by
      ext j
      constructor
      · intro hj
        by_cases hji : j = iStar
        · subst j; simp
        · have : j ∈ Z.erase iStar := Finset.mem_erase.mpr ⟨hji, hj⟩
          rw [hu₂_eq] at this
          simp [Finset.mem_singleton.mp this]
      · intro hj
        rcases Finset.mem_insert.mp hj with rfl | hj2
        · exact hiStar_Z
        · rw [Finset.mem_singleton.mp hj2]; exact hu₂_Z
    have hsum_split : (∑ j : Fin 4, typeVal (w iStar) (y j)) =
        (∑ j ∈ Z, typeVal (w iStar) (y j)) + (∑ j ∈ O, typeVal (w iStar) (y j)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j => y j 0 = 0)]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; have := hy_le1 j; simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hsum_Z : (∑ j ∈ Z, typeVal (w iStar) (y j)) =
        typeVal (w iStar) (y iStar) + typeVal (w iStar) (y u₂) := by
      rw [hZ_pair, Finset.sum_pair hu₂_ne.symm]
    have hsum_O : (∑ j ∈ O, typeVal (w iStar) (y j)) = 2 * w iStar 0 := by
      have hc : ∀ j ∈ O, typeVal (w iStar) (y j) = w iStar 0 := by
        intro j hj
        have hj0 : y j 0 = 1 := (Finset.mem_filter.mp hj).2
        rcases hpure_zero j hj0 with ⟨hj1, hj2⟩
        rw [typeVal_fin3, hj0, hj1, hj2]; simp
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hO_card]
      ring
    have hu₂_lt : typeVal (w iStar) (y u₂) < w iStar 0 := hno0_lt u₂ hyu₂_0
    dsimp only [A, B] at htot_sum
    linarith

/-- Direct `q`-lifted frozen-singleton extension on `Fin 3`: every agent `s ∈ F` receives
`e_0 + q • e_{f s}` and every active agent `a ∉ F` receives `xA ⟨a, ha⟩ + q • e_{f a}`. -/
def liftedFrozenAlloc {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (f : ι → Fin 3) (q : ℕ)
    (xA : {i : ι // i ∉ F} → Fin 3 → ℕ) : ι → Fin 3 → ℕ :=
  fun i k => extendWithFrozenSingletons F 0 xA i k + if k = f i then q else 0

/-- Column-sum conservation for `liftedFrozenAlloc`. -/
theorem isTypeCountAlloc_liftedFrozenAlloc
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Finset ι} {f : ι → Fin 3} {q : ℕ} {m : Fin 3 → ℕ}
    (hF_card : F.card = m 0)
    (hf_ne0 : ∀ i : ι, f i ≠ 0)
    (hq1 : q * (Finset.univ.filter (fun i : ι => f i = 1)).card ≤ m 1)
    (hq2 : q * (Finset.univ.filter (fun i : ι => f i = 2)).card ≤ m 2)
    {xA : {i : ι // i ∉ F} → Fin 3 → ℕ}
    (hxA_alloc : IsTypeCountAlloc
      (fun k : Fin 3 =>
        if k = 0 then 0
        else if k = 1 then m 1 - q * (Finset.univ.filter (fun i : ι => f i = 1)).card
        else m 2 - q * (Finset.univ.filter (fun i : ι => f i = 2)).card) xA) :
    IsTypeCountAlloc m (liftedFrozenAlloc F f q xA) := by
  let mBase : Fin 3 → ℕ := fun k =>
    if k = 0 then m 0
    else if k = 1 then m 1 - q * (Finset.univ.filter (fun i : ι => f i = 1)).card
    else m 2 - q * (Finset.univ.filter (fun i : ι => f i = 2)).card
  have hext_alloc : IsTypeCountAlloc mBase (extendWithFrozenSingletons F 0 xA) := by
    refine isTypeCountAlloc_extendWithFrozenSingletons (m := mBase)
      (by simp [mBase, hF_card]) ?_
    intro k
    have hk := hxA_alloc k
    fin_cases k
    · simpa [mBase, hF_card] using hk
    · dsimp only [mBase] at hk ⊢; exact hk
    · dsimp only [mBase] at hk ⊢; exact hk
  have hl := isTypeCountAlloc_add_subfavRound_mul hext_alloc f q
  intro k
  have hk := hl k
  fin_cases k
  · have h0 : (Finset.univ.filter (fun i : ι => f i = 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; exact hf_ne0 i
    simpa [liftedFrozenAlloc, mBase, h0] using hk
  · dsimp only [mBase] at hk
    exact hk.trans (Nat.sub_add_cancel hq1)
  · dsimp only [mBase] at hk
    exact hk.trans (Nat.sub_add_cancel hq2)

/-- **General-`n` Direct Lifted Frozen-Singleton `EFX₀` Theorem**:
If `xA` is a two-type `IsTypeCountEFX0` allocation on `{i : ι // i ∉ F}` (`∀ a, xA a 0 = 0`) and
`f : ι → Fin 3` selects each agent's sub-favorite in `{1, 2}`, then `liftedFrozenAlloc F f q xA`
satisfies `IsTypeCountEFX0 w` across all of `ι` whenever:
1. (Active-to-Frozen Catch-Up, needed only when `1 ≤ q`):
   `1 ≤ q → ∀ a : {i : ι // i ∉ F}, ∀ s ∈ F, w a.1 0 + (q - 1) * w a.1 (f s) ≤ typeVal (w a.1) (xA a) + q * w a.1 (f a.1)`,
2. (Frozen-to-Active Non-Envy):
   `∀ s ∈ F, ∀ a : {i : ι // i ∉ F}, ∀ k : Fin 3, (1 ≤ xA a k ∨ (1 ≤ q ∧ k = f a.1)) → typeVal (w s) (xA a) + q * w s (f a.1) - w s k ≤ w s 0 + q * w s (f s)`. -/
theorem isTypeCountEFX0_lifted_frozen_coalition
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    {F : Finset ι} {f : ι → Fin 3} {q : ℕ}
    (hf12 : ∀ i : ι, f i = 1 ∨ f i = 2)
    (hfav : ∀ i : ι, ∀ k : Fin 3, (k = 1 ∨ k = 2) → w i k ≤ w i (f i))
    {xA : {i : ι // i ∉ F} → Fin 3 → ℕ}
    (hxA_zero : ∀ a : {i : ι // i ∉ F}, xA a 0 = 0)
    (hxA_efx : IsTypeCountEFX0 (fun a : {i : ι // i ∉ F} => w a.1) xA)
    (hcatch : 1 ≤ q → ∀ (a : {i : ι // i ∉ F}), ∀ s ∈ F,
      w a.1 0 + ((q - 1 : ℕ) : ℤ) * w a.1 (f s) ≤
        typeVal (w a.1) (xA a) + (q : ℤ) * w a.1 (f a.1))
    (hfroz : ∀ s ∈ F, ∀ (a : {i : ι // i ∉ F}), ∀ k : Fin 3,
      (1 ≤ xA a k ∨ (1 ≤ q ∧ k = f a.1)) →
      typeVal (w s) (xA a) + (q : ℤ) * w s (f a.1) - w s k ≤
        w s 0 + (q : ℤ) * w s (f s)) :
    IsTypeCountEFX0 w (liftedFrozenAlloc F f q xA) := by
  let x := liftedFrozenAlloc F f q xA
  have hf_ne0 : ∀ i : ι, f i ≠ 0 := by
    intro i; rcases hf12 i with h | h <;> simp [h]
  have hw_f_le : ∀ i j : ι, w i (f j) ≤ w i (f i) := fun i j => hfav i (f j) (hf12 j)
  have hx_val_F : ∀ (u s : ι), s ∈ F →
      typeVal (w u) (x s) = w u 0 + (q : ℤ) * w u (f s) := by
    intro u s hs
    have hEq : x s = fun k => (if k = 0 then 1 else 0) + (if k = f s then q else 0) := by
      funext k; simp [x, liftedFrozenAlloc, extendWithFrozenSingletons, hs]
    rw [hEq, typeVal_add]
    unfold typeVal
    simp
  have hx_val_notF : ∀ (u i : ι) (hi : i ∉ F),
      typeVal (w u) (x i) = typeVal (w u) (xA ⟨i, hi⟩) + (q : ℤ) * w u (f i) := by
    intro u i hi
    have hEq : x i = fun k => xA ⟨i, hi⟩ k + (if k = f i then q else 0) := by
      funext k; simp [x, liftedFrozenAlloc, extendWithFrozenSingletons, hi]
    rw [hEq, typeVal_add]
    congr 1
    unfold typeVal
    simp
  intro i j k hxk
  by_cases hjF : j ∈ F
  · -- `j ∈ F`: `x j = e_0 + q • e_{f j}`
    have hxj_def : x j k = (if k = 0 then 1 else 0) + (if k = f j then q else 0) := by
      simp [x, liftedFrozenAlloc, extendWithFrozenSingletons, hjF]
    by_cases hk0 : k = 0
    · subst hk0
      change typeVal (w i) (x j) - w i 0 ≤ typeVal (w i) (x i)
      rw [hx_val_F i j hjF]
      have hmul : (q : ℤ) * w i (f j) ≤ (q : ℤ) * w i (f i) :=
        mul_le_mul_of_nonneg_left (hw_f_le i j) (Nat.cast_nonneg q)
      by_cases hiF : i ∈ F
      · rw [hx_val_F i i hiF]; linarith [hw i 0]
      · rw [hx_val_notF i i hiF]; linarith [typeVal_nonneg (hw i) (xA ⟨i, hiF⟩)]
    · have hkf : k = f j ∧ 1 ≤ q := by
        change 1 ≤ x j k at hxk
        rw [hxj_def] at hxk
        simp only [hk0, ↓reduceIte, zero_add] at hxk
        by_cases h : k = f j
        · exact ⟨h, by simpa [h] using hxk⟩
        · simp [h] at hxk
      rcases hkf with ⟨rfl, hq1⟩
      change typeVal (w i) (x j) - w i (f j) ≤ typeVal (w i) (x i)
      rw [hx_val_F i j hjF]
      have hq_sub : (q : ℤ) * w i (f j) - w i (f j) = ((q - 1 : ℕ) : ℤ) * w i (f j) := by
        have : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
        rw [this, sub_mul, one_mul]
      by_cases hiF : i ∈ F
      · rw [hx_val_F i i hiF]
        have hm1 : ((q - 1 : ℕ) : ℤ) * w i (f j) ≤ ((q - 1 : ℕ) : ℤ) * w i (f i) :=
          mul_le_mul_of_nonneg_left (hw_f_le i j) (Nat.cast_nonneg _)
        have hm2 : ((q - 1 : ℕ) : ℤ) * w i (f i) ≤ (q : ℤ) * w i (f i) :=
          mul_le_mul_of_nonneg_right (by omega) (hw i (f i))
        linarith
      · rw [hx_val_notF i i hiF]
        have hc := hcatch hq1 ⟨i, hiF⟩ j hjF
        linarith
  · -- `j ∉ F`: active agent `b = ⟨j, hjF⟩`
    let b : {l : ι // l ∉ F} := ⟨j, hjF⟩
    have hxj_def : x j k = xA b k + (if k = f j then q else 0) := by
      simp [x, b, liftedFrozenAlloc, extendWithFrozenSingletons, hjF]
    have hor : 1 ≤ xA b k ∨ (1 ≤ q ∧ k = f j) := by
      change 1 ≤ x j k at hxk
      rw [hxj_def] at hxk
      by_cases h1 : 1 ≤ xA b k
      · exact Or.inl h1
      · right
        have h0 : xA b k = 0 := by omega
        rw [h0, zero_add] at hxk
        by_cases hkf : k = f j
        · exact ⟨by simpa [hkf] using hxk, hkf⟩
        · simp [hkf] at hxk
    change typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i)
    rw [hx_val_notF i j hjF]
    by_cases hiF : i ∈ F
    · rw [hx_val_F i i hiF]
      exact hfroz i hiF b k hor
    · rw [hx_val_notF i i hiF]
      let a : {l : ι // l ∉ F} := ⟨i, hiF⟩
      have hmul_q : (q : ℤ) * w i (f j) ≤ (q : ℤ) * w i (f i) :=
        mul_le_mul_of_nonneg_left (hw_f_le i j) (Nat.cast_nonneg q)
      rcases hor with hxAk | ⟨hq1, rfl⟩
      · have he := hxA_efx a b k hxAk
        dsimp only [a, b] at he ⊢
        linarith
      · -- `1 ≤ q` and `k = f j`: check whether `xA b` has any item at all!
        have hq_sub : (q : ℤ) * w i (f j) - w i (f j) = ((q - 1 : ℕ) : ℤ) * w i (f j) := by
          have : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
          rw [this, sub_mul, one_mul]
        have hq_split : (q : ℤ) * w i (f i) = w i (f i) + ((q - 1 : ℕ) : ℤ) * w i (f i) := by
          have : (q : ℤ) = 1 + ((q - 1 : ℕ) : ℤ) := by omega
          nth_rw 1 [this]
          rw [add_mul, one_mul]
        have hm_sub : ((q - 1 : ℕ) : ℤ) * w i (f j) ≤ ((q - 1 : ℕ) : ℤ) * w i (f i) :=
          mul_le_mul_of_nonneg_left (hw_f_le i j) (Nat.cast_nonneg _)
        by_cases hb1 : 1 ≤ xA b 1
        · have he1 := hxA_efx a b 1 hb1
          have hw1_le : w i 1 ≤ w i (f i) := hfav i 1 (Or.inl rfl)
          dsimp only [a, b] at he1 ⊢
          linarith
        · by_cases hb2 : 1 ≤ xA b 2
          · have he2 := hxA_efx a b 2 hb2
            have hw2_le : w i 2 ≤ w i (f i) := hfav i 2 (Or.inr rfl)
            dsimp only [a, b] at he2 ⊢
            linarith
          · have h0 := hxA_zero b
            have h10 : xA b 1 = 0 := by omega
            have h20 : xA b 2 = 0 := by omega
            have hv0 : typeVal (w i) (xA b) = 0 := by
              rw [typeVal_fin3, h0, h10, h20]; simp
            have hv_a_nn := typeVal_nonneg (hw i) (xA a)
            have hwf_nn := hw i (f i)
            dsimp only [a, b] at hv0 hv_a_nn ⊢
            linarith

/-- Two-agent bundle constructor on any two-element type `α` covered by `u₀ ≠ u₁`. -/
def twoAgentPairAlloc {α : Type*} [DecidableEq α]
    (u₀ : α) (b₀ b₁ : Fin 3 → ℕ) : α → Fin 3 → ℕ :=
  fun a => if a = u₀ then b₀ else b₁

/-- Column-sum conservation for `twoAgentPairAlloc` over any two-element type `α`. -/
theorem isTypeCountAlloc_twoAgentPairAlloc
    {α : Type*} [Fintype α] [DecidableEq α]
    {u₀ u₁ : α} (hne : u₀ ≠ u₁) (hcov : ∀ a : α, a = u₀ ∨ a = u₁)
    {b₀ b₁ : Fin 3 → ℕ} {M₁ M₂ : ℕ}
    (hz₀ : b₀ 0 = 0) (hz₁ : b₁ 0 = 0)
    (h1 : b₀ 1 + b₁ 1 = M₁) (h2 : b₀ 2 + b₁ 2 = M₂) :
    IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 0 else if k = 1 then M₁ else M₂)
      (twoAgentPairAlloc u₀ b₀ b₁) := by
  have huniv : (Finset.univ : Finset α) = {u₀, u₁} := by
    ext a; simp [hcov a]
  intro k
  change (∑ a ∈ (Finset.univ : Finset α), twoAgentPairAlloc u₀ b₀ b₁ a k) = _
  rw [huniv, Finset.sum_pair hne]
  simp only [twoAgentPairAlloc, ↓reduceIte, hne.symm]
  fin_cases k <;> simp [hz₀, hz₁, h1, h2]

/-- **Equitable Heterogeneous Two-Agent Two-Type `EFX₀` Split**:
For two agents `u_A ≠ u_B` covering `α` with `w u_A 2 ≤ w u_A 1` and `w u_B 1 ≤ w u_B 2`,
assigning `(0, M₁ - M₁ / 2, M₂ / 2)` to `u_A` and `(0, M₁ / 2, M₂ - M₂ / 2)` to `u_B` satisfies
`IsTypeCountEFX0` unconditionally for all `(M₁, M₂) ∈ ℕ²`. -/
theorem isTypeCountEFX0_two_agent_equitable_hetero
    {α : Type*} [DecidableEq α]
    {w : α → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    {u_A u_B : α} (hne : u_A ≠ u_B) (hcov : ∀ a : α, a = u_A ∨ a = u_B)
    (hu_A : w u_A 2 ≤ w u_A 1) (hu_B : w u_B 1 ≤ w u_B 2)
    (M₁ M₂ : ℕ) :
    let b_A : Fin 3 → ℕ := fun k =>
      if k = 0 then 0 else if k = 1 then M₁ - M₁ / 2 else M₂ / 2
    let b_B : Fin 3 → ℕ := fun k =>
      if k = 0 then 0 else if k = 1 then M₁ / 2 else M₂ - M₂ / 2
    IsTypeCountEFX0 w (twoAgentPairAlloc u_A b_A b_B) := by
  intro b_A b_B a₁ a₂ k hxk
  have hval_A : ∀ u : α,
      typeVal (w u) b_A = ((M₁ - M₁ / 2 : ℕ) : ℤ) * w u 1 + ((M₂ / 2 : ℕ) : ℤ) * w u 2 := by
    intro u; rw [typeVal_fin3]; simp [b_A]
  have hval_B : ∀ u : α,
      typeVal (w u) b_B = ((M₁ / 2 : ℕ) : ℤ) * w u 1 + ((M₂ - M₂ / 2 : ℕ) : ℤ) * w u 2 := by
    intro u; rw [typeVal_fin3]; simp [b_B]
  rcases hcov a₁ with h1 | h1 <;> rcases hcov a₂ with h2 | h2
  · rw [h1, h2]; simp only [twoAgentPairAlloc, ↓reduceIte]; linarith [hw u_A k]
  · -- `u_A` looking at `u_B`:
    rw [h2] at hxk; rw [h1, h2]
    simp only [twoAgentPairAlloc, ↓reduceIte, hne.symm] at hxk ⊢
    rw [hval_B u_A, hval_A u_A]
    have hm1_ge : ((M₁ / 2 : ℕ) : ℤ) ≤ ((M₁ - M₁ / 2 : ℕ) : ℤ) := by omega
    have hm2_le : ((M₂ - M₂ / 2 : ℕ) : ℤ) ≤ ((M₂ / 2 : ℕ) : ℤ) + 1 := by omega
    fin_cases k <;> dsimp only at hxk ⊢ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
    · simp [b_B] at hxk
    · have h2_diff : ((M₂ - M₂ / 2 : ℕ) : ℤ) - ((M₂ / 2 : ℕ) : ℤ) ≤ 1 := by omega
      nlinarith [hw u_A 1, hw u_A 2]
    · nlinarith [hw u_A 1, hw u_A 2]
  · -- `u_B` looking at `u_A`:
    rw [h2] at hxk; rw [h1, h2]
    simp only [twoAgentPairAlloc, ↓reduceIte, hne.symm] at hxk ⊢
    rw [hval_A u_B, hval_B u_B]
    have hm2_ge : ((M₂ / 2 : ℕ) : ℤ) ≤ ((M₂ - M₂ / 2 : ℕ) : ℤ) := by omega
    have hm1_le : ((M₁ - M₁ / 2 : ℕ) : ℤ) ≤ ((M₁ / 2 : ℕ) : ℤ) + 1 := by omega
    fin_cases k <;> dsimp only at hxk ⊢ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
    · simp [b_A] at hxk
    · nlinarith [hw u_B 1, hw u_B 2]
    · nlinarith [hw u_B 1, hw u_B 2]
  · rw [h1, h2]; simp only [twoAgentPairAlloc, hne.symm, ↓reduceIte]; linarith [hw u_B k]

/-- **Gains-From-Trade Heterogeneous Two-Agent Two-Type `EFX₀` Split (`1 ≤ M₁ ≤ M₂`)**:
For two agents `u_A ≠ u_B` covering `α` with `w u_A 2 ≤ w u_A 1`, `w u_B 1 ≤ w u_B 2`, `0 < w u_B 2`,
and `1 ≤ M₁ ≤ M₂`, setting `t_B := (((M₁ - 1 : ℕ) : ℤ) * w u_B 1 / w u_B 2 + 1).toNat` (`t_B ≤ M₁`)
and `r_A := (M₂ - t_B) / 2`, assigning `(0, M₁, r_A)` to `u_A` and `(0, 0, M₂ - r_A)` to `u_B`
satisfies `r_A + (M₂ - r_A) = M₂` and `IsTypeCountEFX0 w`. -/
theorem isTypeCountEFX0_two_agent_gft_hetero
    {α : Type*} [DecidableEq α]
    {w : α → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    {u_A u_B : α} (hne : u_A ≠ u_B) (hcov : ∀ a : α, a = u_A ∨ a = u_B)
    (hu_A : w u_A 2 ≤ w u_A 1) (hu_B : w u_B 1 ≤ w u_B 2) (hwB2_pos : 0 < w u_B 2)
    {M₁ M₂ : ℕ} (hM₁_pos : 1 ≤ M₁) (hM₁₂ : M₁ ≤ M₂) :
    let t_B : ℕ := (((M₁ - 1 : ℕ) : ℤ) * w u_B 1 / w u_B 2 + 1).toNat
    let r_A : ℕ := (M₂ - t_B) / 2
    let b_A : Fin 3 → ℕ := fun k =>
      if k = 0 then 0 else if k = 1 then M₁ else r_A
    let b_B : Fin 3 → ℕ := fun k =>
      if k = 0 then 0 else if k = 1 then 0 else M₂ - r_A
    r_A ≤ M₂ ∧ IsTypeCountEFX0 w (twoAgentPairAlloc u_A b_A b_B) := by
  intro t_B r_A b_A b_B
  have hnum_nn : 0 ≤ ((M₁ - 1 : ℕ) : ℤ) * w u_B 1 :=
    mul_nonneg (Nat.cast_nonneg _) (hw u_B 1)
  have hdiv_nn : 0 ≤ ((M₁ - 1 : ℕ) : ℤ) * w u_B 1 / w u_B 2 :=
    Int.ediv_nonneg hnum_nn (le_of_lt hwB2_pos)
  have ht_B_z : (t_B : ℤ) = ((M₁ - 1 : ℕ) : ℤ) * w u_B 1 / w u_B 2 + 1 :=
    Int.toNat_of_nonneg (by linarith)
  have hdiv_le : ((M₁ - 1 : ℕ) : ℤ) * w u_B 1 / w u_B 2 ≤ ((M₁ - 1 : ℕ) : ℤ) := by
    have hmul_le : ((M₁ - 1 : ℕ) : ℤ) * w u_B 1 ≤ ((M₁ - 1 : ℕ) : ℤ) * w u_B 2 :=
      mul_le_mul_of_nonneg_left hu_B (Nat.cast_nonneg _)
    have h1 := Int.ediv_le_ediv hwB2_pos hmul_le
    rwa [Int.mul_ediv_cancel _ (ne_of_gt hwB2_pos)] at h1
  have ht_B_le_M₁ : t_B ≤ M₁ := by
    have : (t_B : ℤ) ≤ (M₁ : ℤ) := by omega
    exact_mod_cast this
  have ht_B_le_M₂ : t_B ≤ M₂ := le_trans ht_B_le_M₁ hM₁₂
  have hr_A_le : r_A ≤ M₂ := by dsimp only [r_A]; omega
  -- Key Euclidean division strict bound: `((M₁ - 1) : ℤ) * w u_B 1 < (t_B : ℤ) * w u_B 2`
  have ht_B_gt : ((M₁ - 1 : ℕ) : ℤ) * w u_B 1 < (t_B : ℤ) * w u_B 2 := by
    have hmod_eq := Int.mul_ediv_add_emod (((M₁ - 1 : ℕ) : ℤ) * w u_B 1) (w u_B 2)
    have hmod_lt := Int.emod_lt_of_pos (((M₁ - 1 : ℕ) : ℤ) * w u_B 1) hwB2_pos
    rw [ht_B_z, add_mul, one_mul]
    nlinarith
  have hdiff_bounds : t_B ≤ M₂ - 2 * r_A ∧ M₂ - 2 * r_A ≤ t_B + 1 := by
    dsimp only [r_A]; omega
  refine ⟨hr_A_le, ?_⟩
  have hval_A : ∀ u : α, typeVal (w u) b_A = (M₁ : ℤ) * w u 1 + (r_A : ℤ) * w u 2 := by
    intro u; rw [typeVal_fin3]; simp [b_A]
  have hval_B : ∀ u : α, typeVal (w u) b_B = ((M₂ - r_A : ℕ) : ℤ) * w u 2 := by
    intro u; rw [typeVal_fin3]; simp [b_B]
  intro a₁ a₂ k hxk
  rcases hcov a₁ with h1 | h1 <;> rcases hcov a₂ with h2 | h2
  · rw [h1, h2]; simp only [twoAgentPairAlloc, ↓reduceIte]; linarith [hw u_A k]
  · -- `u_A` looking at `u_B`: `b_B` only holds type `2`!
    rw [h2] at hxk; rw [h1, h2]
    simp only [twoAgentPairAlloc, ↓reduceIte, hne.symm] at hxk ⊢
    rw [hval_B u_A, hval_A u_A]
    fin_cases k <;> dsimp only at hxk ⊢ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
    · simp [b_B] at hxk
    · simp [b_B] at hxk
    · have hcnt : ((M₂ - r_A : ℕ) : ℤ) - 1 ≤ (M₁ : ℤ) + (r_A : ℤ) := by omega
      have hmul := mul_le_mul_of_nonneg_right hcnt (hw u_A 2)
      have hM1_mul : (M₁ : ℤ) * w u_A 2 ≤ (M₁ : ℤ) * w u_A 1 :=
        mul_le_mul_of_nonneg_left hu_A (Nat.cast_nonneg _)
      linarith
  · -- `u_B` looking at `u_A`:
    rw [h2] at hxk; rw [h1, h2]
    simp only [twoAgentPairAlloc, ↓reduceIte, hne.symm] at hxk ⊢
    rw [hval_A u_B, hval_B u_B]
    have ht_le_diff : (t_B : ℤ) ≤ ((M₂ - r_A : ℕ) : ℤ) - (r_A : ℤ) := by omega
    have hmul_t := mul_le_mul_of_nonneg_right ht_le_diff (le_of_lt hwB2_pos)
    have hM1_sub : (M₁ : ℤ) * w u_B 1 - w u_B 1 = ((M₁ - 1 : ℕ) : ℤ) * w u_B 1 := by
      have : ((M₁ - 1 : ℕ) : ℤ) = (M₁ : ℤ) - 1 := by omega
      rw [this, sub_mul, one_mul]
    fin_cases k <;> dsimp only at hxk ⊢ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
    · simp [b_A] at hxk
    · linarith
    · linarith
  · rw [h1, h2]; simp only [twoAgentPairAlloc, hne.symm, ↓reduceIte]; linarith [hw u_B k]

/-- **Buyer-Optimal Homogeneous Two-Agent Two-Type `EFX₀` Split**:
For two agents `u_hi ≠ u_lo` covering `α` with `w u_hi 2 ≤ w u_hi 1` and `0 < w u_lo 2` ordered by
`w u_lo 1 * w u_hi 2 ≤ w u_hi 1 * w u_lo 2`, let `k_hi := M₁ - M₁ / 2`, `k_lo := M₁ / 2`,
`t_lo := (((k_hi - k_lo : ℕ) : ℤ) * w u_lo 1 / w u_lo 2).toNat`, and
`r_hi := (M₂ - min M₂ t_lo) / 2`. Assigning `(0, k_hi, r_hi)` to `u_hi` and
`(0, k_lo, M₂ - r_hi)` to `u_lo` satisfies `r_hi ≤ M₂` and `IsTypeCountEFX0 w` across all
`(M₁, M₂) ∈ ℕ²`. -/
theorem isTypeCountEFX0_two_agent_buyer_opt_homo
    {α : Type*} [DecidableEq α]
    {w : α → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    {u_hi u_lo : α} (hne : u_hi ≠ u_lo) (hcov : ∀ a : α, a = u_hi ∨ a = u_lo)
    (hu_hi : w u_hi 2 ≤ w u_hi 1) (hw_lo2_pos : 0 < w u_lo 2)
    (hratio : w u_lo 1 * w u_hi 2 ≤ w u_hi 1 * w u_lo 2)
    (M₁ M₂ : ℕ) :
    let k_hi : ℕ := M₁ - M₁ / 2
    let k_lo : ℕ := M₁ / 2
    let t_lo : ℕ := (((k_hi - k_lo : ℕ) : ℤ) * w u_lo 1 / w u_lo 2).toNat
    let r_hi : ℕ := (M₂ - min M₂ t_lo) / 2
    let b_hi : Fin 3 → ℕ := fun k =>
      if k = 0 then 0 else if k = 1 then k_hi else r_hi
    let b_lo : Fin 3 → ℕ := fun k =>
      if k = 0 then 0 else if k = 1 then k_lo else M₂ - r_hi
    r_hi ≤ M₂ ∧ IsTypeCountEFX0 w (twoAgentPairAlloc u_hi b_hi b_lo) := by
  intro k_hi k_lo t_lo r_hi b_hi b_lo
  have hgap_le1 : k_hi - k_lo ≤ 1 := by dsimp only [k_hi, k_lo]; omega
  have hk_le : k_lo ≤ k_hi := by dsimp only [k_hi, k_lo]; omega
  have hr_hi_le : r_hi ≤ M₂ := by dsimp only [r_hi]; omega
  have hnum_nn : 0 ≤ ((k_hi - k_lo : ℕ) : ℤ) * w u_lo 1 :=
    mul_nonneg (Nat.cast_nonneg _) (hw u_lo 1)
  have hdiv_nn : 0 ≤ ((k_hi - k_lo : ℕ) : ℤ) * w u_lo 1 / w u_lo 2 :=
    Int.ediv_nonneg hnum_nn (le_of_lt hw_lo2_pos)
  have ht_lo_z : (t_lo : ℤ) = ((k_hi - k_lo : ℕ) : ℤ) * w u_lo 1 / w u_lo 2 :=
    Int.toNat_of_nonneg hdiv_nn
  -- `(t_lo : ℤ) * w u_lo 2 ≤ (k_hi - k_lo) * w u_lo 1 < (t_lo + 1) * w u_lo 2`:
  have ht_lo_mul_le : (t_lo : ℤ) * w u_lo 2 ≤ ((k_hi - k_lo : ℕ) : ℤ) * w u_lo 1 := by
    have hmod_eq := Int.mul_ediv_add_emod (((k_hi - k_lo : ℕ) : ℤ) * w u_lo 1) (w u_lo 2)
    have hmod_nn := Int.emod_nonneg (((k_hi - k_lo : ℕ) : ℤ) * w u_lo 1) (ne_of_gt hw_lo2_pos)
    rw [ht_lo_z]
    nlinarith
  have ht_lo_mul_gt : ((k_hi - k_lo : ℕ) : ℤ) * w u_lo 1 < ((t_lo : ℤ) + 1) * w u_lo 2 := by
    have hmod_eq := Int.mul_ediv_add_emod (((k_hi - k_lo : ℕ) : ℤ) * w u_lo 1) (w u_lo 2)
    have hmod_lt := Int.emod_lt_of_pos (((k_hi - k_lo : ℕ) : ℤ) * w u_lo 1) hw_lo2_pos
    rw [ht_lo_z, add_mul, one_mul]
    nlinarith
  -- Transfer `(t_lo : ℤ) * w u_hi 2 ≤ (k_hi - k_lo) * w u_hi 1` via `hratio`:
  have ht_hi_mul_le : (t_lo : ℤ) * w u_hi 2 ≤ ((k_hi - k_lo : ℕ) : ℤ) * w u_hi 1 := by
    have h1 : (t_lo : ℤ) * w u_hi 2 * w u_lo 2 ≤ ((k_hi - k_lo : ℕ) : ℤ) * w u_hi 1 * w u_lo 2 := by
      have hm1 : (t_lo : ℤ) * w u_lo 2 * w u_hi 2 ≤
          ((k_hi - k_lo : ℕ) : ℤ) * w u_lo 1 * w u_hi 2 :=
        mul_le_mul_of_nonneg_right ht_lo_mul_le (hw u_hi 2)
      have hm2 : ((k_hi - k_lo : ℕ) : ℤ) * (w u_lo 1 * w u_hi 2) ≤
          ((k_hi - k_lo : ℕ) : ℤ) * (w u_hi 1 * w u_lo 2) :=
        mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
      nlinarith
    exact le_of_mul_le_mul_right h1 hw_lo2_pos
  have hdiff_lo : min M₂ t_lo ≤ M₂ - 2 * r_hi := by dsimp only [r_hi]; omega
  have hdiff_hi : M₂ - 2 * r_hi ≤ min M₂ t_lo + 1 := by dsimp only [r_hi]; omega
  refine ⟨hr_hi_le, ?_⟩
  have hval_hi : ∀ u : α, typeVal (w u) b_hi = (k_hi : ℤ) * w u 1 + (r_hi : ℤ) * w u 2 := by
    intro u; rw [typeVal_fin3]; simp [b_hi]
  have hval_lo : ∀ u : α,
      typeVal (w u) b_lo = (k_lo : ℤ) * w u 1 + ((M₂ - r_hi : ℕ) : ℤ) * w u 2 := by
    intro u; rw [typeVal_fin3]; simp [b_lo]
  have hgap_z : ((k_hi - k_lo : ℕ) : ℤ) = (k_hi : ℤ) - (k_lo : ℤ) := by omega
  intro a₁ a₂ k hxk
  rcases hcov a₁ with h1 | h1 <;> rcases hcov a₂ with h2 | h2
  · rw [h1, h2]; simp only [twoAgentPairAlloc, ↓reduceIte]; linarith [hw u_hi k]
  · -- `u_hi` looking at `u_lo`:
    rw [h2] at hxk; rw [h1, h2]
    simp only [twoAgentPairAlloc, ↓reduceIte, hne.symm] at hxk ⊢
    rw [hval_lo u_hi, hval_hi u_hi]
    have hcnt2 : ((M₂ - r_hi : ℕ) : ℤ) - (r_hi : ℤ) - 1 ≤ (t_lo : ℤ) := by omega
    fin_cases k <;> dsimp only at hxk ⊢ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
    · simp [b_lo] at hxk
    · by_cases hm2_pos : 1 ≤ M₂ - r_hi
      · have hm := mul_le_mul_of_nonneg_right hcnt2 (hw u_hi 2)
        rw [hgap_z] at ht_hi_mul_le
        nlinarith [hu_hi]
      · have h0 : M₂ - r_hi = 0 := by omega
        rw [h0, Nat.cast_zero, zero_mul]
        have hkle_z : (k_lo : ℤ) ≤ (k_hi : ℤ) := by exact_mod_cast hk_le
        have hm1 := mul_le_mul_of_nonneg_right hkle_z (hw u_hi 1)
        have hm2 : (0 : ℤ) ≤ (r_hi : ℤ) * w u_hi 2 :=
          mul_nonneg (Nat.cast_nonneg _) (hw u_hi 2)
        linarith [hw u_hi 1]
    · have hm := mul_le_mul_of_nonneg_right hcnt2 (hw u_hi 2)
      rw [hgap_z] at ht_hi_mul_le
      nlinarith
  · -- `u_lo` looking at `u_hi`:
    rw [h2] at hxk; rw [h1, h2]
    simp only [twoAgentPairAlloc, ↓reduceIte, hne.symm] at hxk ⊢
    rw [hval_hi u_lo, hval_lo u_lo]
    fin_cases k <;> dsimp only at hxk ⊢ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
    · simp [b_hi] at hxk
    · have hk1 : (k_hi : ℤ) - 1 ≤ (k_lo : ℤ) := by omega
      have hr1 : (r_hi : ℤ) ≤ ((M₂ - r_hi : ℕ) : ℤ) := by omega
      have hm1 := mul_le_mul_of_nonneg_right hk1 (hw u_lo 1)
      have hm2 := mul_le_mul_of_nonneg_right hr1 (hw u_lo 2)
      linarith
    · have hr1 : 1 ≤ r_hi := by simpa [b_hi] using hxk
      have ht_le_M₂ : t_lo ≤ M₂ := by dsimp only [r_hi] at hr1; omega
      have ht_le_diff : (t_lo : ℤ) ≤ ((M₂ - r_hi : ℕ) : ℤ) - (r_hi : ℤ) := by omega
      have hm := mul_le_mul_of_nonneg_right ht_le_diff (le_of_lt hw_lo2_pos)
      rw [hgap_z] at ht_lo_mul_gt
      linarith
  · rw [h1, h2]; simp only [twoAgentPairAlloc, hne.symm, ↓reduceIte]; linarith [hw u_lo k]

end TwoZerosPeeling

end TruthMines.AdditiveEFX
