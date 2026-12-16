/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.SubfavSymmetryWaterfill

/-!
# Unconditional Complete `EFX₀` Existence for Four Agents and Three Types at `m₀ = 1`

Proves `exists_typeCount_efx0_one_zero`: **unconditional complete `IsTypeCountEFX0` existence for
four agents (`Fin 4`) and three good types (`Fin 3`) across all multiplicity pairs
`(m 1, m 2) ∈ ℕ²` whenever `m 0 = 1 < |N₀|` and `max_worst ≤ 2`**.

By `one_zero_reduces_to_sorted_m1_le_m2`, it suffices to solve canonically `β`-sorted
(`β 3 ≤ β 2 ≤ β 1 ≤ β 0`), unfreezable, low-surplus instances `(1, M₁, M₂)` with `3 ≤ M₁ ≤ M₂`
and `1 ≤ |A| ≤ 3`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section OneZeroComplete

private lemma beta_sorted_ab_structure
    {w : Fin 4 → Fin 3 → ℤ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hA1 : 1 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card)
    (hA3 : (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card ≤ 3)
    (hβ32 : w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2))
    (hβ21 : w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) ≤
      w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2))
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2)) :
    let D : ℤ := ∏ l : Fin 4, w l 2
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    let A : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)
    let B : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)
    (0 < D) ∧ (∀ i : Fin 4, 0 < σ i) ∧ (∀ i : Fin 4, w i 2 * σ i = D) ∧
    (∀ i : Fin 4, w i 2 < w i 1 ↔ D < β i) ∧
    (∀ i : Fin 4, w i 1 < w i 2 ↔ β i < D) ∧
    (A.card + B.card = 4) ∧
    ((A.card = 3 ∧ w 0 2 < w 0 1 ∧ w 1 2 < w 1 1 ∧ w 2 2 < w 2 1 ∧ w 3 1 < w 3 2) ∨
     (A.card = 2 ∧ w 0 2 < w 0 1 ∧ w 1 2 < w 1 1 ∧ w 2 1 < w 2 2 ∧ w 3 1 < w 3 2) ∨
     (A.card = 1 ∧ w 0 2 < w 0 1 ∧ w 1 1 < w 1 2 ∧ w 2 1 < w 2 2 ∧ w 3 1 < w 3 2)) := by
  intro D σ β A B
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  have hA_iff : ∀ i : Fin 4, w i 2 < w i 1 ↔ D < β i := by
    intro i; rw [← hσD i]
    exact ⟨fun h => mul_lt_mul_of_pos_right h (hσ_pos i),
           fun h => lt_of_mul_lt_mul_right h (le_of_lt (hσ_pos i))⟩
  have hB_iff : ∀ i : Fin 4, w i 1 < w i 2 ↔ β i < D := by
    intro i; rw [← hσD i]
    exact ⟨fun h => mul_lt_mul_of_pos_right h (hσ_pos i),
           fun h => lt_of_mul_lt_mul_right h (le_of_lt (hσ_pos i))⟩
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro i hiA hiB
    linarith [(Finset.mem_filter.mp hiA).2, (Finset.mem_filter.mp hiB).2]
  have hAB_union : A ∪ B = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_filter, true_and, A, B]
    rcases lt_or_gt_of_ne (hstrict i (by decide : (1 : Fin 3) ≠ 2)) with h12 | h21
    · exact Or.inr h12
    · exact Or.inl h21
  have hAB_sum : A.card + B.card = 4 := by
    have hc := Finset.card_union_of_disjoint hAB_disj
    rw [hAB_union] at hc; simpa using hc.symm
  have h0A : w 0 2 < w 0 1 := by
    by_contra hle
    have h0B : w 0 1 < w 0 2 :=
      lt_of_le_of_ne (not_lt.mp hle) (hstrict 0 (by decide : (1 : Fin 3) ≠ 2))
    have h0lt : β 0 < D := (hB_iff 0).mp h0B
    have hemp : A = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _
      rw [hA_iff]; push Not
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith [hβ32, hβ21, hβ10, h0lt]
    change 1 ≤ A.card at hA1
    rw [hemp] at hA1; simp at hA1
  have h3B : w 3 1 < w 3 2 := by
    by_contra hle
    have h3A : w 3 2 < w 3 1 :=
      lt_of_le_of_ne (not_lt.mp hle) (hstrict 3 (by decide : (2 : Fin 3) ≠ 1))
    have h3gt : D < β 3 := (hA_iff 3).mp h3A
    have huniv : A = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]; intro i
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hA_iff i).mpr ?_⟩
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith [hβ32, hβ21, hβ10, h3gt]
    change A.card ≤ 3 at hA3
    rw [huniv] at hA3; simp at hA3
  refine ⟨hD_pos, hσ_pos, hσD, hA_iff, hB_iff, hAB_sum, ?_⟩
  by_cases h1A : w 1 2 < w 1 1
  · by_cases h2A : w 2 2 < w 2 1
    · have hA_eq : A = {0, 1, 2} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, A]
        fin_cases i <;> simp [h0A, h1A, h2A, not_lt.mpr (le_of_lt h3B)]
      exact Or.inl ⟨by rw [hA_eq]; decide, h0A, h1A, h2A, h3B⟩
    · have h2B : w 2 1 < w 2 2 :=
        lt_of_le_of_ne (not_lt.mp h2A) (hstrict 2 (by decide : (1 : Fin 3) ≠ 2))
      have hA_eq : A = {0, 1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, A]
        fin_cases i <;> simp [h0A, h1A, not_lt.mpr (le_of_lt h2B), not_lt.mpr (le_of_lt h3B)]
      exact Or.inr (Or.inl ⟨by rw [hA_eq]; decide, h0A, h1A, h2B, h3B⟩)
  · have h1B : w 1 1 < w 1 2 :=
      lt_of_le_of_ne (not_lt.mp h1A) (hstrict 1 (by decide : (1 : Fin 3) ≠ 2))
    have h1lt : β 1 < D := (hB_iff 1).mp h1B
    have h2B : w 2 1 < w 2 2 := (hB_iff 2).mpr (by change β 2 ≤ β 1 at hβ21; linarith)
    have hA_eq : A = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, A]
      fin_cases i <;> simp [h0A, not_lt.mpr (le_of_lt h1B), not_lt.mpr (le_of_lt h2B),
        not_lt.mpr (le_of_lt h3B)]
    exact Or.inr (Or.inr ⟨by rw [hA_eq]; decide, h0A, h1B, h2B, h3B⟩)

/-- Helper for 4-agent `b = 2` seller-optimal alpha-priority water-filling on any base vector
`y₀ = [(1, d₀, 0), (0, d₁, 0), (0, d₂, 0), (0, d₃, 0)]` with `d₀ + d₁ + d₂ + d₃ = M₁`:
returns `(π, P, c, x)` with `IsTypeCountAlloc (1, M₁, M₂) x`, `x = y + c • e₂`, `s₀ = π.symm 0`,
and the exact `hefx_mk` verification wrapper. -/
private theorem exists_b2_alpha_prio_base
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (M₁ M₂ : ℕ) (d₀ d₁ d₂ d₃ : ℕ) (hd_sum : d₀ + d₁ + d₂ + d₃ = M₁) :
    let D : ℤ := ∏ l : Fin 4, w l 2
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
      if r = 0 then (if k = 0 then 1 else if k = 1 then d₀ else 0)
      else if r = 1 then (if k = 1 then d₁ else 0)
      else if r = 2 then (if k = 1 then d₂ else 0)
      else (if k = 1 then d₃ else 0)
    ∃ (π : Equiv.Perm (Fin 4)) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      let y : Fin 4 → Fin 3 → ℕ := fun i => y₀ (π i)
      let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 2 then c i else 0
      let s₀ : Fin 4 := π.symm 0
      (IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x) ∧
      (∑ i : Fin 4, c i = M₂) ∧
      (y s₀ = fun k => if k = 0 then 1 else if k = 1 then d₀ else 0) ∧
      (∀ i : Fin 4, i ≠ s₀ → y i 0 = 0 ∧ y i 2 = 0) ∧
      (∀ i j : Fin 4, i ≠ s₀ → j ≠ s₀ → β j < β i → y j 1 ≤ y i 1) ∧
      (∀ τ : Equiv.Perm (Fin 4),
        (∑ i : Fin 4, typeVal (w i) (y (τ i)) * σ i) ≤ ∑ i : Fin 4, typeVal (w i) (y i) * σ i) ∧
      (∀ i j : Fin 4, typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i) ∧
      (∀ i : Fin 4, P i ≤ typeVal (w i) (y i) * σ i) ∧
      (∀ j : Fin 4, ∃ j₀ : Fin 4, typeVal (w j₀) (y j) * σ j₀ ≤ P j) ∧
      (∀ i : Fin 4, ∃ ys : List (Fin 4), ys.Nodup ∧ i ∉ ys ∧
        (∀ u ∈ ys, ¬(∀ l : Fin 4, typeVal (w l) (y u) * σ l = 0)) ∧
        sellerOptWalkCost (fun r l => typeVal (w r) (y l) * σ r) ys i ≤ P i) ∧
      (∀ i j : Fin 4, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : Fin 4,
        ((w i 1 < w i 2 ∧ w j 1 < w j 2) ∨ (w i 2 ≤ w i 1 ∧ w j 2 ≤ w j 1)) →
        α j < α i → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : Fin 4, 1 ≤ c j → typeVal (w i) (x j) - w i 2 ≤ typeVal (w i) (x i)) ∧
      ((∀ i j : Fin 4, ∀ k : Fin 3,
          (c j = 0 → 1 ≤ y j k → typeVal (w i) (y j) - w i k ≤ typeVal (w i) (x i)) ∧
          (1 ≤ c j → k ≠ 2 → 1 ≤ y j k →
            w i 2 ≤ w i k ∨
            (typeVal (w i) (y j) - w i k) * σ i + D ≤
              P j + (typeVal (w i) (y i) * σ i - P i) ∨
            typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i))) →
        IsTypeCountEFX0 w x) := by
  intro D σ α β y₀
  rcases exists_seller_optimal_waterfill_alpha_prio (w := w) 0 1 (b := 2)
    (fun i => hpos i 0) (fun i => hpos i 2) y₀ M₂ with
    ⟨π, P, c, hc_sum, hx_alloc, hv_max, hwal, hsurp, hres, hwalk_nz, hc_water, hc_prio, hc_alpha,
      hnum_efx, hefx_mk⟩
  have hzero : ∀ i : Fin 4, i ≠ π.symm 0 → y₀ (π i) 0 = 0 ∧ y₀ (π i) 2 = 0 := by
    intro i hi
    have hπi : π i ≠ 0 := fun h => hi (π.injective (by simpa using h))
    have hcases : π i = 1 ∨ π i = 2 ∨ π i = 3 := by omega
    rcases hcases with h1 | h2 | h3
    · constructor <;> simp [y₀, h1]
    · constructor <;> simp [y₀, h2]
    · constructor <;> simp [y₀, h3]
  refine ⟨π, P, c, ?_, hc_sum, ?_, hzero, ?_, hv_max, hwal, hsurp, hres, hwalk_nz, hc_water,
    hc_prio, hc_alpha, hnum_efx, hefx_mk⟩
  · intro k
    have hk := hx_alloc k
    change (∑ i : Fin 4, (y₀ (π i) k + if k = 2 then c i else 0)) = _ at hk
    rw [hk]
    fin_cases k <;> rw [Fin.sum_univ_four] <;> simp [y₀, hd_sum]
  · simp [y₀]
  · intro i j hi hj hβ_lt
    have hyi : ∀ l : Fin 4, typeVal (w l) (y₀ (π i)) * σ l = (y₀ (π i) 1 : ℤ) * β l := by
      intro l; rw [typeVal_fin3, (hzero i hi).1, (hzero i hi).2]; simp [β]; ring
    have hyj : ∀ l : Fin 4, typeVal (w l) (y₀ (π j)) * σ l = (y₀ (π j) 1 : ℤ) * β l := by
      intro l; rw [typeVal_fin3, (hzero j hj).1, (hzero j hj).2]; simp [β]; ring
    have hswap := hv_max (Equiv.swap i j)
    by_cases hij : i = j
    · subst hij; exact le_refl _
    · have hsum_diff :
          typeVal (w i) (y₀ (π j)) * σ i + typeVal (w j) (y₀ (π i)) * σ j ≤
          typeVal (w i) (y₀ (π i)) * σ i + typeVal (w j) (y₀ (π j)) * σ j := by
        have h1 := hswap
        have hsum_eq : ∀ f : Fin 4 → ℤ,
            ∑ l : Fin 4, f l = f i + f j + ∑ l ∈ ((Finset.univ : Finset (Fin 4)).erase i).erase j, f l := by
          intro f
          rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)]
          have hj_mem : j ∈ (Finset.univ : Finset (Fin 4)).erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ f hj_mem]; ring
        rw [hsum_eq (fun l => typeVal (w l) (y₀ (π (Equiv.swap i j l))) * σ l),
            hsum_eq (fun l => typeVal (w l) (y₀ (π l)) * σ l)] at h1
        have hrest :
            ∑ l ∈ ((Finset.univ : Finset (Fin 4)).erase i).erase j,
              typeVal (w l) (y₀ (π (Equiv.swap i j l))) * σ l =
            ∑ l ∈ ((Finset.univ : Finset (Fin 4)).erase i).erase j,
              typeVal (w l) (y₀ (π l)) * σ l := by
          refine Finset.sum_congr rfl (fun l hl => ?_)
          have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
          simp [Equiv.swap_apply_of_ne_of_ne hli hlj]
        rw [hrest] at h1
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
        linarith
      rw [hyj i, hyi j, hyi i, hyj j] at hsum_diff
      have hprod : 0 ≤ ((y₀ (π i) 1 : ℤ) - (y₀ (π j) 1 : ℤ)) * (β i - β j) := by linarith
      by_contra hlt; push Not at hlt
      have hneg : ((y₀ (π i) 1 : ℤ) - (y₀ (π j) 1 : ℤ)) * (β i - β j) < 0 :=
        mul_neg_of_neg_of_pos (by omega) (by linarith)
      linarith

/-- Reduction of `IsTypeCountEFX0` for `0`-overlap `b = 2` alpha-priority water-filling (`d₀ = 0`):
automatically discharges `k = 2`, `k = 0` when `c s₀ = 0`, `k = 1` when `c j = 0` and `i ≠ s₀`
(provided `y j 1 - 1 ≤ y i 1`), and `k = 1` when `1 ≤ c j` and `w i 2 ≤ w i 1`. -/
private lemma isTypeCountEFX0_of_b2_0ov
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {y : Fin 4 → Fin 3 → ℕ} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (s₀ : Fin 4)
    (hys0 : y s₀ = fun k => if k = 0 then 1 else 0)
    (hy_other : ∀ i : Fin 4, i ≠ s₀ → y i 0 = 0 ∧ y i 2 = 0)
    (hsurp : ∀ i : Fin 4,
      P i ≤ typeVal (w i) (y i) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2))
    (hefx_mk : (∀ i j : Fin 4, ∀ k : Fin 3,
      (c j = 0 → 1 ≤ y j k → typeVal (w i) (y j) - w i k ≤
        typeVal (w i) (fun r => y i r + if r = 2 then c i else 0)) ∧
      (1 ≤ c j → k ≠ 2 → 1 ≤ y j k →
        w i 2 ≤ w i k ∨
        (typeVal (w i) (y j) - w i k) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) +
          (∏ l : Fin 4, w l 2) ≤
          P j + (typeVal (w i) (y i) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) - P i) ∨
        typeVal (w i) (fun r => y j r + if r = 2 then c j else 0) - w i k ≤
          typeVal (w i) (fun r => y i r + if r = 2 then c i else 0))) →
      IsTypeCountEFX0 w (fun i k => y i k + if k = 2 then c i else 0))
    (hk0_pos : ∀ i : Fin 4, 1 ≤ c s₀ → w i 0 < w i 2 →
      (∏ l : Fin 4, w l 2) ≤ P s₀ ∨
      (c s₀ : ℤ) * w i 2 ≤ typeVal (w i) (y i) + (c i : ℤ) * w i 2)
    (hk1_cj0_s0 : ∀ j : Fin 4, j ≠ s₀ → c j = 0 → 1 ≤ y j 1 →
      ((y j 1 - 1 : ℕ) : ℤ) * w s₀ 1 ≤ w s₀ 0 + (c s₀ : ℤ) * w s₀ 2)
    (hk1_cj0_other : ∀ i j : Fin 4, i ≠ s₀ → j ≠ s₀ → c j = 0 → 1 ≤ y j 1 →
      ((y j 1 - 1 : ℕ) : ℤ) * w i 1 ≤ (y i 1 : ℤ) * w i 1 + (c i : ℤ) * w i 2)
    (hk1_cjpos_B : ∀ i j : Fin 4, j ≠ s₀ → 1 ≤ c j → 1 ≤ y j 1 → w i 1 < w i 2 →
      ((y j 1 - 1 : ℕ) : ℤ) * w i 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) +
          (∏ l : Fin 4, w l 2) ≤
        P j + (typeVal (w i) (y i) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) - P i) ∨
      ((y j 1 - 1 : ℕ) : ℤ) * w i 1 + (c j : ℤ) * w i 2 ≤
        typeVal (w i) (y i) + (c i : ℤ) * w i 2) :
    IsTypeCountEFX0 w (fun i k => y i k + if k = 2 then c i else 0) := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 2 then c i else 0
  have hx_val : ∀ i l : Fin 4,
      typeVal (w i) (x l) = typeVal (w i) (y l) + (c l : ℤ) * w i 2 := by
    intro i l; change typeVal (w i) (fun r => y l r + if r = 2 then c l else 0) = _
    rw [typeVal_add]; congr 1; unfold typeVal; simp
  refine hefx_mk (fun i j k => ?_)
  constructor
  · intro hcj0 hyjk
    by_cases hjs0 : j = s₀
    · rw [hjs0] at hyjk ⊢
      have hk0 : k = 0 := by by_contra hne; simp [hys0, hne] at hyjk
      subst hk0
      have h0 : typeVal (w i) (y s₀) - w i 0 = 0 := by
        rw [typeVal_fin3, hys0]; simp
      rw [h0]
      exact typeVal_nonneg (hw_nn i) (x i)
    · have hk1 : k = 1 := by
        fin_cases k
        · exfalso; have := (hy_other j hjs0).1; dsimp at hyjk; omega
        · rfl
        · exfalso; have := (hy_other j hjs0).2; dsimp at hyjk; omega
      subst hk1
      have hyj_val : typeVal (w i) (y j) - w i 1 = ((y j 1 - 1 : ℕ) : ℤ) * w i 1 := by
        rw [typeVal_fin3, (hy_other j hjs0).1, (hy_other j hjs0).2]
        have hcast : ((y j 1 - 1 : ℕ) : ℤ) = (y j 1 : ℤ) - 1 := by omega
        rw [hcast]; ring
      rw [hyj_val, hx_val i i]
      by_cases his0 : i = s₀
      · rw [his0]
        have hys0_val : typeVal (w s₀) (y s₀) = w s₀ 0 := by
          rw [typeVal_fin3, hys0]; simp
        rw [hys0_val]
        exact hk1_cj0_s0 j hjs0 hcj0 hyjk
      · have hyi_val : typeVal (w i) (y i) = (y i 1 : ℤ) * w i 1 := by
          rw [typeVal_fin3, (hy_other i his0).1, (hy_other i his0).2]; simp
        rw [hyi_val]
        exact hk1_cj0_other i j his0 hjs0 hcj0 hyjk
  · intro hcj hkb hyjk
    by_cases hjs0 : j = s₀
    · rw [hjs0] at hcj hyjk ⊢
      have hk0 : k = 0 := by by_contra hne; simp [hys0, hne] at hyjk
      subst hk0
      by_cases hwi : w i 2 ≤ w i 0
      · exact Or.inl hwi
      · push Not at hwi
        rcases hk0_pos i hcj hwi with hD | hdir
        · right; left
          have h0 : (typeVal (w i) (y s₀) - w i 0) *
              (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) = 0 := by
            rw [typeVal_fin3, hys0]; simp
          rw [h0, zero_add]
          linarith [hsurp i]
        · right; right
          rw [hx_val i s₀, hx_val i i]
          have h0 : typeVal (w i) (y s₀) - w i 0 = 0 := by
            rw [typeVal_fin3, hys0]; simp
          linarith
    · have hk1 : k = 1 := by
        fin_cases k
        · exfalso; have := (hy_other j hjs0).1; dsimp at hyjk; omega
        · rfl
        · exact False.elim (hkb rfl)
      subst hk1
      by_cases hwi : w i 2 ≤ w i 1
      · exact Or.inl hwi
      · push Not at hwi
        have hyj_val : typeVal (w i) (y j) - w i 1 = ((y j 1 - 1 : ℕ) : ℤ) * w i 1 := by
          rw [typeVal_fin3, (hy_other j hjs0).1, (hy_other j hjs0).2]
          have hcast : ((y j 1 - 1 : ℕ) : ℤ) = (y j 1 : ℤ) - 1 := by omega
          rw [hcast]; ring
        rcases hk1_cjpos_B i j hjs0 hcj hyjk hwi with hP | hdir
        · right; left; rwa [hyj_val]
        · right; right; rw [hx_val i j, hx_val i i]; linarith

/-- **Three-Agent Frozen `b = 2` Balanced (`eq3`) `EFX₀` Closure**:
Given `s_fr : Fin 4` and `u : Fin 3 → Fin 4` covering `Fin 4 \ {s_fr}` in nonincreasing
`β₃`-order, with `d 2 ≤ d 1 ≤ d 0 ≤ d 2 + 1` (`d 0 + d 1 + d 2 = M₁`) and at most `u 2`
preferring type `2` over type `1` (`∀ r, w (u r) 1 < w (u r) 2 → r = 2`), `exists_froz3_b2_waterfill`
produces an `IsTypeCountEFX0` allocation of `(1, M₁, M₂)` whenever `s_fr` does not envy `u`. -/
private theorem isTypeCountEFX0_of_froz3_eq3
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (M₁ M₂ : ℕ)
    (s_fr : Fin 4) (u : Fin 3 → Fin 4)
    (hu_inj : Function.Injective u)
    (hu_ne : ∀ r : Fin 3, u r ≠ s_fr)
    {d : Fin 3 → ℕ}
    (hd_ord : d 2 ≤ d 1 ∧ d 1 ≤ d 0)
    (hd_diff : d 0 ≤ d 2 + 1)
    (hd_sum : d 0 + d 1 + d 2 = M₁)
    (hu_AB : ∀ r : Fin 3, w (u r) 1 < w (u r) 2 → r = 2)
    (hβ_ord :
      w (u 2) 1 * (∏ r ∈ (Finset.univ : Finset (Fin 3)).erase 2, w (u r) 2) ≤
        w (u 1) 1 * (∏ r ∈ (Finset.univ : Finset (Fin 3)).erase 1, w (u r) 2) ∧
      w (u 1) 1 * (∏ r ∈ (Finset.univ : Finset (Fin 3)).erase 1, w (u r) 2) ≤
        w (u 0) 1 * (∏ r ∈ (Finset.univ : Finset (Fin 3)).erase 0, w (u r) 2))
    (hsfr_ok : ∀ (c₃ : Fin 3 → ℕ),
      (∑ r : Fin 3, c₃ r = M₂) →
      (∀ r₁ r₂ : Fin 3, 1 ≤ c₃ r₂ →
        (let w₃ : Fin 3 → Fin 3 → ℤ := fun r k => w (u r) k
         let D₃ : ℤ := ∏ r : Fin 3, w₃ r 2
         let σ₃ : Fin 3 → ℤ := fun r => ∏ l ∈ (Finset.univ : Finset (Fin 3)).erase r, w₃ l 2
         let β₃ : Fin 3 → ℤ := fun r => w₃ r 1 * σ₃ r
         let P₃ : Fin 3 → ℤ := fun r =>
           if r = 2 then (d 2 : ℤ) * β₃ 2
           else if r = 1 then (d 2 : ℤ) * β₃ 2 + ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1
           else (d 2 : ℤ) * β₃ 2 + ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1 + ((d 0 : ℤ) - (d 1 : ℤ)) * β₃ 0
         P₃ r₂ + ((c₃ r₂ - 1 : ℕ) : ℤ) * D₃ ≤ P₃ r₁ + (c₃ r₁ : ℤ) * D₃)) →
      ∀ r : Fin 3,
        (1 ≤ d r → ((d r - 1 : ℕ) : ℤ) * w s_fr 1 + (c₃ r : ℤ) * w s_fr 2 ≤ w s_fr 0) ∧
        (1 ≤ c₃ r → (d r : ℤ) * w s_fr 1 + ((c₃ r - 1 : ℕ) : ℤ) * w s_fr 2 ≤ w s_fr 0)) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  rcases exists_froz3_b2_waterfill hpos M₁ M₂ s_fr u hu_inj hu_ne hd_ord hd_sum hβ_ord with
    ⟨c₃, hc₃_sum, hc₃_water, hc₃_prio, _, hnum₃, x, hx_alloc, hx_sfr, hx_u⟩
  let w₃ : Fin 3 → Fin 3 → ℤ := fun r k => w (u r) k
  let D₃ : ℤ := ∏ r : Fin 3, w₃ r 2
  let σ₃ : Fin 3 → ℤ := fun r => ∏ l ∈ (Finset.univ : Finset (Fin 3)).erase r, w₃ l 2
  let β₃ : Fin 3 → ℤ := fun r => w₃ r 1 * σ₃ r
  let P₃ : Fin 3 → ℤ := fun r =>
    if r = 2 then (d 2 : ℤ) * β₃ 2
    else if r = 1 then (d 2 : ℤ) * β₃ 2 + ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1
    else (d 2 : ℤ) * β₃ 2 + ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1 + ((d 0 : ℤ) - (d 1 : ℤ)) * β₃ 0
  have hD₃_pos : 0 < D₃ :=
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun r _ => hpos (u r) 2)
  have hσ₃_pos : ∀ r : Fin 3, 0 < σ₃ r := fun r =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos (u l) 2)
  have hβ₃_pos : ∀ r : Fin 3, 0 < β₃ r := fun r => mul_pos (hpos (u r) 1) (hσ₃_pos r)
  have hP₃_2_le : ∀ r : Fin 3, P₃ 2 ≤ P₃ r := by
    intro r
    have hd21 : (d 2 : ℤ) ≤ (d 1 : ℤ) := by exact_mod_cast hd_ord.1
    have hd10 : (d 1 : ℤ) ≤ (d 0 : ℤ) := by exact_mod_cast hd_ord.2
    fin_cases r <;> dsimp [P₃]
    · nlinarith [hβ₃_pos 1, hβ₃_pos 0]
    · nlinarith [hβ₃_pos 1]
    · exact le_refl _
  have hsfr_env := hsfr_ok c₃ hc₃_sum hc₃_water
  have hcov : ∀ i : Fin 4, i = s_fr ∨ ∃ r : Fin 3, u r = i := by
    let imgU : Finset (Fin 4) := Finset.univ.image u
    have himg_card : imgU.card = 3 := by
      rw [Finset.card_image_of_injective _ hu_inj]; simp
    have hs_not : s_fr ∉ imgU := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨r, _, hEq⟩; exact hu_ne r hEq
    have huniv_eq : insert s_fr imgU = (Finset.univ : Finset (Fin 4)) := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem hs_not, himg_card]; rfl
    intro i
    have hi : i ∈ insert s_fr imgU := huniv_eq.symm ▸ Finset.mem_univ i
    rcases Finset.mem_insert.mp hi with rfl | him
    · exact Or.inl rfl
    · rcases Finset.mem_image.mp him with ⟨r, _, hEq⟩; exact Or.inr ⟨r, hEq⟩
  have hval_sfr : ∀ i : Fin 4, typeVal (w i) (x s_fr) = w i 0 := by
    intro i; rw [typeVal_fin3]; simp [hx_sfr]
  have hval_u : ∀ i : Fin 4, ∀ r : Fin 3,
      typeVal (w i) (x (u r)) = (d r : ℤ) * w i 1 + (c₃ r : ℤ) * w i 2 := by
    intro i r; rw [typeVal_fin3]; simp [hx_u]
  refine ⟨x, hx_alloc, ?_⟩
  intro i j k hxk
  rcases hcov i with rfl | ⟨r₁, rfl⟩ <;> rcases hcov j with rfl | ⟨r₂, rfl⟩
  · -- `s_fr` vs `s_fr`:
    fin_cases k
    · rw [hval_sfr]; have : w j ⟨0, by decide⟩ = w j 0 := rfl; linarith [hpos j 0]
    · exfalso; simp [hx_sfr] at hxk
    · exfalso; simp [hx_sfr] at hxk
  · -- `s_fr` vs `u r₂`:
    rw [hval_sfr, hval_u]
    fin_cases k
    · exfalso; simp [hx_u] at hxk
    · have hd_pos : 1 ≤ d r₂ := by simpa [hx_u] using hxk
      have hcast : ((d r₂ - 1 : ℕ) : ℤ) = (d r₂ : ℤ) - 1 := by omega
      have hle := (hsfr_env r₂).1 hd_pos
      rw [hcast] at hle
      have h1 : w i ⟨1, by decide⟩ = w i 1 := rfl
      linarith
    · have hc_pos : 1 ≤ c₃ r₂ := by simpa [hx_u] using hxk
      have hcast : ((c₃ r₂ - 1 : ℕ) : ℤ) = (c₃ r₂ : ℤ) - 1 := by omega
      have hle := (hsfr_env r₂).2 hc_pos
      rw [hcast] at hle
      have h2 : w i ⟨2, by decide⟩ = w i 2 := rfl
      linarith
  · -- `u r₁` vs `s_fr`:
    have hk0 : k = 0 := by by_contra hne; simp [hx_sfr, hne] at hxk
    subst hk0
    rw [hval_sfr]
    linarith [typeVal_nonneg (hw_nn (u r₁)) (x (u r₁))]
  · -- `u r₁` vs `u r₂`:
    rw [hval_u, hval_u]
    fin_cases k
    · exfalso; simp [hx_u] at hxk
    · have hd_pos : 1 ≤ d r₂ := by simpa [hx_u] using hxk
      have hd_step : (d r₂ : ℤ) - 1 ≤ (d r₁ : ℤ) := by
        have h1 : d r₂ ≤ d 0 := by fin_cases r₂ <;> [exact le_refl _; exact hd_ord.2; exact hd_ord.1.trans hd_ord.2]
        have h2 : d 2 ≤ d r₁ := by fin_cases r₁ <;> [exact hd_ord.1.trans hd_ord.2; exact hd_ord.1; exact le_refl _]
        omega
      by_cases hc0 : c₃ r₂ = 0
      · rw [hc0]; simp only [Nat.cast_zero, zero_mul, add_zero]
        have hm1 : ((d r₂ : ℤ) - 1) * w₃ r₁ 1 ≤ (d r₁ : ℤ) * w₃ r₁ 1 :=
          mul_le_mul_of_nonneg_right hd_step (le_of_lt (hpos (u r₁) 1))
        have hc1_nn : 0 ≤ (c₃ r₁ : ℤ) * w₃ r₁ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos (u r₁) 2))
        change ((d r₂ : ℤ) * w₃ r₁ 1) - w₃ r₁ 1 ≤ (d r₁ : ℤ) * w₃ r₁ 1 + (c₃ r₁ : ℤ) * w₃ r₁ 2
        linarith
      · have hc_pos : 1 ≤ c₃ r₂ := by omega
        by_cases hA : w₃ r₁ 2 ≤ w₃ r₁ 1
        · have hn := hnum₃ r₁ r₂ hc_pos
          change ((d r₂ : ℤ) * w₃ r₁ 1 + (c₃ r₂ : ℤ) * w₃ r₁ 2) - w₃ r₁ 1 ≤
            (d r₁ : ℤ) * w₃ r₁ 1 + (c₃ r₁ : ℤ) * w₃ r₁ 2
          linarith
        · push Not at hA
          have hr1_2 : r₁ = 2 := hu_AB r₁ hA
          subst hr1_2
          have hc_le : c₃ r₂ ≤ c₃ 2 := by
            by_cases hr2 : r₂ = 2
            · subst hr2; exact le_refl _
            · have hr2_A : w₃ r₂ 2 ≤ w₃ r₂ 1 := by
                by_contra hlt; push Not at hlt; exact hr2 (hu_AB r₂ hlt)
              have hprio := hc₃_prio 2 r₂ hA hr2_A hc_pos
              have hgap : P₃ 2 - P₃ r₂ ≤ 0 * D₃ := by linarith [hP₃_2_le r₂]
              have hle := waterfill_count_le_of_strict hD₃_pos hprio hc_pos hgap
              omega
          have hm1 : ((d r₂ : ℤ) - 1) * w₃ 2 1 ≤ (d 2 : ℤ) * w₃ 2 1 :=
            mul_le_mul_of_nonneg_right hd_step (le_of_lt (hpos (u 2) 1))
          have hm2 : (c₃ r₂ : ℤ) * w₃ 2 2 ≤ (c₃ 2 : ℤ) * w₃ 2 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hc_le) (le_of_lt (hpos (u 2) 2))
          change ((d r₂ : ℤ) * w₃ 2 1 + (c₃ r₂ : ℤ) * w₃ 2 2) - w₃ 2 1 ≤
            (d 2 : ℤ) * w₃ 2 1 + (c₃ 2 : ℤ) * w₃ 2 2
          linarith
    · have hc_pos : 1 ≤ c₃ r₂ := by simpa [hx_u] using hxk
      exact hnum₃ r₁ r₂ hc_pos

/-- Walrasian triangle-inequality lower bound on `sellerOptWalkCost`: any price vector `P`
satisfying individual rationality (`P i ≤ v i i`) and Walrasian incentive compatibility
(`v i j - P j ≤ v i i - P i`) is bounded above by `sellerOptWalkCost v xs i` for every walk `xs`. -/
private lemma le_sellerOptWalkCost_of_walrasian {ι : Type*}
    {v : ι → ι → ℤ} {P : ι → ℤ}
    (hsurp : ∀ i : ι, P i ≤ v i i)
    (hwal : ∀ i j : ι, v i j - P j ≤ v i i - P i) :
    ∀ (xs : List ι) (i : ι), P i ≤ sellerOptWalkCost v xs i
  | [], i => by simpa [sellerOptWalkCost] using hsurp i
  | j :: rest, i => by
      have ih := le_sellerOptWalkCost_of_walrasian hsurp hwal rest j
      have hw := hwal i j
      simp only [sellerOptWalkCost]
      linarith

/-- Price-floor specialization of `isTypeCountEFX0_of_b2_0ov`: whenever `D ≤ P s₀` (on `1 ≤ c s₀`)
and `(y j 1 : ℤ) * D ≤ P j` for every `j ≠ s₀` with `1 ≤ c j` and `1 ≤ y j 1`, full
`IsTypeCountEFX0` of a `0`-overlap `b = 2` water-filling allocation reduces solely to the `c j = 0`
obligations `hk1_cj0_s0` and `hk1_cj0_other`. -/
private lemma isTypeCountEFX0_of_b2_0ov_price_floor
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {y : Fin 4 → Fin 3 → ℕ} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (s₀ : Fin 4)
    (hys0 : y s₀ = fun k => if k = 0 then 1 else 0)
    (hy_other : ∀ i : Fin 4, i ≠ s₀ → y i 0 = 0 ∧ y i 2 = 0)
    (hsurp : ∀ i : Fin 4,
      P i ≤ typeVal (w i) (y i) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2))
    (hefx_mk : (∀ i j : Fin 4, ∀ k : Fin 3,
      (c j = 0 → 1 ≤ y j k → typeVal (w i) (y j) - w i k ≤
        typeVal (w i) (fun r => y i r + if r = 2 then c i else 0)) ∧
      (1 ≤ c j → k ≠ 2 → 1 ≤ y j k →
        w i 2 ≤ w i k ∨
        (typeVal (w i) (y j) - w i k) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) +
          (∏ l : Fin 4, w l 2) ≤
          P j + (typeVal (w i) (y i) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) - P i) ∨
        typeVal (w i) (fun r => y j r + if r = 2 then c j else 0) - w i k ≤
          typeVal (w i) (fun r => y i r + if r = 2 then c i else 0))) →
      IsTypeCountEFX0 w (fun i k => y i k + if k = 2 then c i else 0))
    (hPs0_floor : 1 ≤ c s₀ → (∃ i : Fin 4, w i 0 < w i 2) → (∏ l : Fin 4, w l 2) ≤ P s₀)
    (hPj_floor : ∀ j : Fin 4, j ≠ s₀ → 1 ≤ c j → 1 ≤ y j 1 →
      (y j 1 : ℤ) * (∏ l : Fin 4, w l 2) ≤ P j)
    (hk1_cj0_s0 : ∀ j : Fin 4, j ≠ s₀ → c j = 0 → 1 ≤ y j 1 →
      ((y j 1 - 1 : ℕ) : ℤ) * w s₀ 1 ≤ w s₀ 0 + (c s₀ : ℤ) * w s₀ 2)
    (hk1_cj0_other : ∀ i j : Fin 4, i ≠ s₀ → j ≠ s₀ → c j = 0 → 1 ≤ y j 1 →
      ((y j 1 - 1 : ℕ) : ℤ) * w i 1 ≤ (y i 1 : ℤ) * w i 1 + (c i : ℤ) * w i 2) :
    IsTypeCountEFX0 w (fun i k => y i k + if k = 2 then c i else 0) := by
  refine isTypeCountEFX0_of_b2_0ov hpos s₀ hys0 hy_other hsurp hefx_mk
    (fun i hcs0 hwi => Or.inl (hPs0_floor hcs0 ⟨i, hwi⟩))
    hk1_cj0_s0 hk1_cj0_other (fun i j hjs0 hcj hyj1 hwi => Or.inl ?_)
  let D : ℤ := ∏ l : Fin 4, w l 2
  let σ : Fin 4 → ℤ := fun a => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a, w l 2
  have hσ_pos : 0 < σ i :=
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hσD : w i 2 * σ i = D :=
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  have hβ_lt : w i 1 * σ i < D := by
    rw [← hσD]; exact mul_lt_mul_of_pos_right hwi hσ_pos
  have hmul : ((y j 1 - 1 : ℕ) : ℤ) * (w i 1 * σ i) ≤ ((y j 1 - 1 : ℕ) : ℤ) * D :=
    mul_le_mul_of_nonneg_left (le_of_lt hβ_lt) (Nat.cast_nonneg _)
  have hcast : ((y j 1 - 1 : ℕ) : ℤ) * D + D = (y j 1 : ℤ) * D := by
    have : ((y j 1 - 1 : ℕ) : ℤ) = (y j 1 : ℤ) - 1 := by omega
    rw [this]; ring
  have hPj := hPj_floor j hjs0 hcj hyj1
  have hsi := hsurp i
  change ((y j 1 - 1 : ℕ) : ℤ) * w i 1 * σ i + D ≤
    P j + (typeVal (w i) (y i) * σ i - P i)
  linarith

/-- Symmetric `1 ↔ 2` good-type swap transfer for `(1, M₁, M₂)`: an `IsTypeCountEFX0` allocation
of `(1, M₂, M₁)` under the `1 ↔ 2`-swapped profile `w' i k = w i (if k = 0 then 0 else if k = 1 then 2 else 1)`
transfers immediately to an `IsTypeCountEFX0 w` allocation of `(1, M₁, M₂)`. -/
private lemma exists_one_zero_of_swap12
    {w : Fin 4 → Fin 3 → ℤ} {M₁ M₂ : ℕ}
    (hsw : ∃ y : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₂ else M₁) y ∧
      IsTypeCountEFX0
        (fun i k => w i (if k = 0 then 0 else if k = 1 then 2 else 1)) y) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x := by
  rcases hsw with ⟨y, hy_alloc, hy_efx⟩
  let sw : Fin 3 → Fin 3 := fun k => if k = 0 then 0 else if k = 1 then 2 else 1
  have hsw_inv : ∀ k : Fin 3, sw (sw k) = k := by intro k; fin_cases k <;> rfl
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i (sw k)
  have hval : ∀ i j : Fin 4,
      typeVal (w i) (x j) = typeVal (fun k => w i (sw k)) (y j) := by
    intro i j; rw [typeVal_fin3, typeVal_fin3]; dsimp [x, sw]; ring
  refine ⟨x, ?_, ?_⟩
  · intro k
    have hk := hy_alloc (sw k)
    fin_cases k <;> simpa [x, sw] using hk
  · intro i j k hxk
    rw [hval i j, hval i i]
    have h : typeVal (fun r => w i (sw r)) (y j) - w i (sw (sw k)) ≤
        typeVal (fun r => w i (sw r)) (y i) := hy_efx i j (sw k) hxk
    rwa [hsw_inv k] at h

/-- **Three-Agent Frozen `b = 2` Two-Slot (`d 2 = 0`) `EFX₀` Closure**:
Given `s_fr : Fin 4` and `u : Fin 3 → Fin 4` covering `Fin 4 \ {s_fr}` in nonincreasing
`β₃`-order with `d 2 = 0`, `d 1 ≤ d 0`, `d 0 + d 1 = M₁`, and `u 0, u 1 ∈ A`
(`w (u 0) 2 ≤ w (u 0) 1`, `w (u 1) 2 ≤ w (u 1) 1`), `exists_froz3_b2_waterfill` yields an
`IsTypeCountEFX0` allocation of `(1, M₁, M₂)` whenever `s_fr` does not envy `u` and, in case
`c₃ 0 = 0`, neither `u 1` nor `u 2` envies `u 0`'s `(0, d 0, 0)` bundle. -/
private theorem isTypeCountEFX0_of_froz3_two_slot
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (M₁ M₂ : ℕ)
    (s_fr : Fin 4) (u : Fin 3 → Fin 4)
    (hu_inj : Function.Injective u)
    (hu_ne : ∀ r : Fin 3, u r ≠ s_fr)
    {d₀ d₁ : ℕ}
    (hd_le : d₁ ≤ d₀)
    (hd_sum : d₀ + d₁ = M₁)
    (hu0_A : w (u 0) 2 < w (u 0) 1)
    (hu1_A : w (u 1) 2 < w (u 1) 1)
    (hβ_ord :
      w (u 2) 1 * (∏ r ∈ (Finset.univ : Finset (Fin 3)).erase 2, w (u r) 2) ≤
        w (u 1) 1 * (∏ r ∈ (Finset.univ : Finset (Fin 3)).erase 1, w (u r) 2) ∧
      w (u 1) 1 * (∏ r ∈ (Finset.univ : Finset (Fin 3)).erase 1, w (u r) 2) ≤
        w (u 0) 1 * (∏ r ∈ (Finset.univ : Finset (Fin 3)).erase 0, w (u r) 2))
    (hsfr_and_c0 : ∀ (c₃ : Fin 3 → ℕ),
      (∑ r : Fin 3, c₃ r = M₂) →
      (∀ r₁ r₂ : Fin 3, 1 ≤ c₃ r₂ →
        (let w₃ : Fin 3 → Fin 3 → ℤ := fun r k => w (u r) k
         let D₃ : ℤ := ∏ r : Fin 3, w₃ r 2
         let σ₃ : Fin 3 → ℤ := fun r => ∏ l ∈ (Finset.univ : Finset (Fin 3)).erase r, w₃ l 2
         let β₃ : Fin 3 → ℤ := fun r => w₃ r 1 * σ₃ r
         let P₃ : Fin 3 → ℤ := fun r =>
           if r = 2 then 0
           else if r = 1 then (d₁ : ℤ) * β₃ 1
           else (d₁ : ℤ) * β₃ 1 + ((d₀ : ℤ) - (d₁ : ℤ)) * β₃ 0
         P₃ r₂ + ((c₃ r₂ - 1 : ℕ) : ℤ) * D₃ ≤ P₃ r₁ + (c₃ r₁ : ℤ) * D₃)) →
      (∀ r : Fin 3,
        (1 ≤ (if r = 0 then d₀ else if r = 1 then d₁ else 0) →
          (((if r = 0 then d₀ else if r = 1 then d₁ else 0) - 1 : ℕ) : ℤ) * w s_fr 1 +
            (c₃ r : ℤ) * w s_fr 2 ≤ w s_fr 0) ∧
        (1 ≤ c₃ r →
          ((if r = 0 then d₀ else if r = 1 then d₁ else 0 : ℕ) : ℤ) * w s_fr 1 +
            ((c₃ r - 1 : ℕ) : ℤ) * w s_fr 2 ≤ w s_fr 0)) ∧
      (c₃ 0 = 0 → 1 ≤ d₀ →
        ((d₀ - 1 : ℕ) : ℤ) * w (u 1) 1 ≤ (d₁ : ℤ) * w (u 1) 1 + (c₃ 1 : ℤ) * w (u 1) 2 ∧
        ((d₀ - 1 : ℕ) : ℤ) * w (u 2) 1 ≤ (c₃ 2 : ℤ) * w (u 2) 2) ∧
      (c₃ 1 = 0 → 1 ≤ d₁ →
        ((d₁ - 1 : ℕ) : ℤ) * w (u 2) 1 ≤ (c₃ 2 : ℤ) * w (u 2) 2)) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let d : Fin 3 → ℕ := fun r => if r = 0 then d₀ else if r = 1 then d₁ else 0
  have hd_ord : d 2 ≤ d 1 ∧ d 1 ≤ d 0 := ⟨by simp [d], by simpa [d] using hd_le⟩
  have hd_sum3 : d 0 + d 1 + d 2 = M₁ := by simpa [d] using hd_sum
  rcases exists_froz3_b2_waterfill hpos M₁ M₂ s_fr u hu_inj hu_ne hd_ord hd_sum3 hβ_ord with
    ⟨c₃, hc₃_sum, hc₃_water, _, _, hnum₃, x, hx_alloc, hx_sfr, hx_u⟩
  let w₃ : Fin 3 → Fin 3 → ℤ := fun r k => w (u r) k
  let D₃ : ℤ := ∏ r : Fin 3, w₃ r 2
  let σ₃ : Fin 3 → ℤ := fun r => ∏ l ∈ (Finset.univ : Finset (Fin 3)).erase r, w₃ l 2
  let β₃ : Fin 3 → ℤ := fun r => w₃ r 1 * σ₃ r
  let P₃ : Fin 3 → ℤ := fun r =>
    if r = 2 then (d 2 : ℤ) * β₃ 2
    else if r = 1 then (d 2 : ℤ) * β₃ 2 + ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1
    else (d 2 : ℤ) * β₃ 2 + ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1 + ((d 0 : ℤ) - (d 1 : ℤ)) * β₃ 0
  have hD₃_pos : 0 < D₃ :=
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun r _ => hpos (u r) 2)
  have hσ₃_pos : ∀ r : Fin 3, 0 < σ₃ r := fun r =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos (u l) 2)
  have hσ₃D : ∀ r : Fin 3, w₃ r 2 * σ₃ r = D₃ := fun r =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 3)) (fun l => w₃ l 2) (Finset.mem_univ r)
  have hβ1_gt : D₃ < β₃ 1 := by
    rw [← hσ₃D 1]; exact mul_lt_mul_of_pos_right hu1_A (hσ₃_pos 1)
  have hβ0_gt : D₃ < β₃ 0 := by
    rw [← hσ₃D 0]; exact mul_lt_mul_of_pos_right hu0_A (hσ₃_pos 0)
  have hc₃_water' : ∀ r₁ r₂ : Fin 3, 1 ≤ c₃ r₂ →
      (if r₂ = 2 then 0
       else if r₂ = 1 then (d₁ : ℤ) * β₃ 1
       else (d₁ : ℤ) * β₃ 1 + ((d₀ : ℤ) - (d₁ : ℤ)) * β₃ 0) +
        ((c₃ r₂ - 1 : ℕ) : ℤ) * D₃ ≤
      (if r₁ = 2 then 0
       else if r₁ = 1 then (d₁ : ℤ) * β₃ 1
       else (d₁ : ℤ) * β₃ 1 + ((d₀ : ℤ) - (d₁ : ℤ)) * β₃ 0) +
        (c₃ r₁ : ℤ) * D₃ := by
    intro r₁ r₂ hc₂
    have hw_step := hc₃_water r₁ r₂ hc₂
    have hPeq : ∀ r : Fin 3, P₃ r =
        (if r = 2 then 0
         else if r = 1 then (d₁ : ℤ) * β₃ 1
         else (d₁ : ℤ) * β₃ 1 + ((d₀ : ℤ) - (d₁ : ℤ)) * β₃ 0) := by
      intro r; fin_cases r <;> simp [P₃, d]
    change P₃ r₂ + ((c₃ r₂ - 1 : ℕ) : ℤ) * D₃ ≤ P₃ r₁ + (c₃ r₁ : ℤ) * D₃ at hw_step
    rwa [hPeq r₂, hPeq r₁] at hw_step
  rcases hsfr_and_c0 c₃ hc₃_sum hc₃_water' with ⟨hsfr_env, hc0_env, hc1_env⟩
  have hcov : ∀ i : Fin 4, i = s_fr ∨ ∃ r : Fin 3, u r = i := by
    let imgU : Finset (Fin 4) := Finset.univ.image u
    have himg_card : imgU.card = 3 := by
      rw [Finset.card_image_of_injective _ hu_inj]; simp
    have hs_not : s_fr ∉ imgU := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨r, _, hEq⟩; exact hu_ne r hEq
    have huniv_eq : insert s_fr imgU = (Finset.univ : Finset (Fin 4)) := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem hs_not, himg_card]; rfl
    intro i
    have hi : i ∈ insert s_fr imgU := huniv_eq.symm ▸ Finset.mem_univ i
    rcases Finset.mem_insert.mp hi with rfl | him
    · exact Or.inl rfl
    · rcases Finset.mem_image.mp him with ⟨r, _, hEq⟩; exact Or.inr ⟨r, hEq⟩
  have hval_sfr : ∀ i : Fin 4, typeVal (w i) (x s_fr) = w i 0 := by
    intro i; rw [typeVal_fin3]; simp [hx_sfr]
  have hval_u : ∀ i : Fin 4, ∀ r : Fin 3,
      typeVal (w i) (x (u r)) = (d r : ℤ) * w i 1 + (c₃ r : ℤ) * w i 2 := by
    intro i r; rw [typeVal_fin3]; simp [hx_u]
  refine ⟨x, hx_alloc, ?_⟩
  intro i j k hxk
  rcases hcov i with rfl | ⟨r₁, rfl⟩ <;> rcases hcov j with rfl | ⟨r₂, rfl⟩
  · fin_cases k
    · rw [hval_sfr]; have : w j ⟨0, by decide⟩ = w j 0 := rfl; linarith [hpos j 0]
    · exfalso; simp [hx_sfr] at hxk
    · exfalso; simp [hx_sfr] at hxk
  · rw [hval_sfr, hval_u]
    fin_cases k
    · exfalso; simp [hx_u] at hxk
    · have hd_pos : 1 ≤ d r₂ := by simpa [hx_u] using hxk
      have hcast : ((d r₂ - 1 : ℕ) : ℤ) = (d r₂ : ℤ) - 1 := by omega
      have hle := (hsfr_env r₂).1 hd_pos
      dsimp [d] at hcast hle ⊢
      rw [hcast] at hle
      have h1 : w i ⟨1, by decide⟩ = w i 1 := rfl
      linarith
    · have hc_pos : 1 ≤ c₃ r₂ := by simpa [hx_u] using hxk
      have hcast : ((c₃ r₂ - 1 : ℕ) : ℤ) = (c₃ r₂ : ℤ) - 1 := by omega
      have hle := (hsfr_env r₂).2 hc_pos
      dsimp [d] at hle ⊢
      rw [hcast] at hle
      have h2 : w i ⟨2, by decide⟩ = w i 2 := rfl
      linarith
  · have hk0 : k = 0 := by by_contra hne; simp [hx_sfr, hne] at hxk
    subst hk0
    rw [hval_sfr]
    linarith [typeVal_nonneg (hw_nn (u r₁)) (x (u r₁))]
  · rw [hval_u, hval_u]
    fin_cases k
    · exfalso; simp [hx_u] at hxk
    · have hd_pos : 1 ≤ d r₂ := by simpa [hx_u] using hxk
      have hr₂_ne2 : r₂ ≠ 2 := by intro h; subst h; simp [d] at hd_pos
      have hw1_eq : w (u r₁) ⟨1, by decide⟩ = w (u r₁) 1 := rfl
      rw [hw1_eq]
      have hr₁_cases : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 := by fin_cases r₁ <;> simp
      by_cases hc0 : c₃ r₂ = 0
      · rw [hc0]; simp only [Nat.cast_zero, zero_mul, add_zero]
        have hr₂_cases : r₂ = 0 ∨ r₂ = 1 := by fin_cases r₂ <;> simp at hr₂_ne2 ⊢
        rcases hr₂_cases with rfl | rfl
        · have hd0_pos : 1 ≤ d₀ := by simpa [d] using hd_pos
          have hcast : ((d₀ - 1 : ℕ) : ℤ) = (d₀ : ℤ) - 1 := by omega
          rcases hr₁_cases with rfl | rfl | rfl
          · dsimp [d]
            linarith [hpos (u 0) 1, mul_nonneg (Nat.cast_nonneg (c₃ 0)) (le_of_lt (hpos (u 0) 2))]
          · have hle := (hc0_env hc0 hd0_pos).1
            rw [hcast] at hle; dsimp [d]; linarith
          · have hle := (hc0_env hc0 hd0_pos).2
            rw [hcast] at hle; dsimp [d]; linarith
        · have hd1_pos : 1 ≤ d₁ := by simpa [d] using hd_pos
          have hcast : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
          rcases hr₁_cases with rfl | rfl | rfl
          · have hm : ((d₁ : ℤ) - 1) * w (u 0) 1 ≤ (d₀ : ℤ) * w (u 0) 1 :=
              mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos (u 0) 1))
            have hnn : 0 ≤ (c₃ 0 : ℤ) * w (u 0) 2 :=
              mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos (u 0) 2))
            dsimp [d]; linarith
          · dsimp [d]
            linarith [hpos (u 1) 1, mul_nonneg (Nat.cast_nonneg (c₃ 1)) (le_of_lt (hpos (u 1) 2))]
          · have hle := hc1_env hc0 hd1_pos
            rw [hcast] at hle; dsimp [d]; linarith
      · have hc_pos : 1 ≤ c₃ r₂ := by omega
        rcases hr₁_cases with rfl | rfl | rfl
        · have hn := hnum₃ 0 r₂ hc_pos
          dsimp [w₃] at hn; linarith [hu0_A]
        · have hn := hnum₃ 1 r₂ hc_pos
          dsimp [w₃] at hn; linarith [hu1_A]
        · -- `u 2` vs `u r₂` when `1 ≤ c₃ r₂`:
          by_cases hu2_A : w (u 2) 2 ≤ w (u 2) 1
          · have hn := hnum₃ 2 r₂ hc_pos
            dsimp [w₃] at hn; linarith
          · push Not at hu2_A
            have hβ2_lt : β₃ 2 < D₃ := by
              rw [← hσ₃D 2]; exact mul_lt_mul_of_pos_right hu2_A (hσ₃_pos 2)
            have hws := hc₃_water' 2 r₂ hc_pos
            simp only [↓reduceIte, zero_add] at hws
            have hr₂_cases : r₂ = 0 ∨ r₂ = 1 := by fin_cases r₂ <;> simp at hr₂_ne2 ⊢
            have hP_ge : (d r₂ : ℤ) * D₃ ≤
                (if r₂ = 2 then 0
                 else if r₂ = 1 then (d₁ : ℤ) * β₃ 1
                 else (d₁ : ℤ) * β₃ 1 + ((d₀ : ℤ) - (d₁ : ℤ)) * β₃ 0) := by
              rcases hr₂_cases with rfl | rfl
              · have h02 : (0 : Fin 3) ≠ 2 := by decide
                have h01 : (0 : Fin 3) ≠ 1 := by decide
                simp only [h02, h01, ↓reduceIte, d]
                have hd10 : (0 : ℤ) ≤ (d₀ : ℤ) - (d₁ : ℤ) := by omega
                nlinarith [hβ1_gt, hβ0_gt]
              · have h12 : (1 : Fin 3) ≠ 2 := by decide
                have h10 : (1 : Fin 3) ≠ 0 := by decide
                simp only [h12, h10, ↓reduceIte, d]
                nlinarith [hβ1_gt]
            have hmul : (((d r₂ : ℤ) * w₃ 2 1 + (c₃ r₂ : ℤ) * w₃ 2 2) - w₃ 2 1) * σ₃ 2 ≤
                ((d 2 : ℤ) * w₃ 2 1 + (c₃ 2 : ℤ) * w₃ 2 2) * σ₃ 2 := by
              have hcast_c : ((c₃ r₂ - 1 : ℕ) : ℤ) * D₃ = (c₃ r₂ : ℤ) * D₃ - D₃ := by
                have : ((c₃ r₂ - 1 : ℕ) : ℤ) = (c₃ r₂ : ℤ) - 1 := by omega
                rw [this]; ring
              have hdm1 : 0 ≤ (d r₂ : ℤ) - 1 := by omega
              have hβ_le : ((d r₂ : ℤ) - 1) * β₃ 2 + D₃ ≤ (d r₂ : ℤ) * D₃ := by
                nlinarith [hβ2_lt]
              have hd2_0 : d 2 = 0 := rfl
              rw [hd2_0]; simp only [Nat.cast_zero, zero_mul, zero_add]
              calc (((d r₂ : ℤ) * w₃ 2 1 + (c₃ r₂ : ℤ) * w₃ 2 2) - w₃ 2 1) * σ₃ 2
                  = ((d r₂ : ℤ) - 1) * β₃ 2 + (c₃ r₂ : ℤ) * (w₃ 2 2 * σ₃ 2) := by
                    dsimp [β₃]; ring
                _ = ((d r₂ : ℤ) - 1) * β₃ 2 + (c₃ r₂ : ℤ) * D₃ := by rw [hσ₃D 2]
                _ ≤ (d r₂ : ℤ) * D₃ + ((c₃ r₂ - 1 : ℕ) : ℤ) * D₃ := by linarith [hcast_c, hβ_le]
                _ ≤ (c₃ 2 : ℤ) * D₃ := by linarith [hP_ge, hws]
                _ = ((c₃ 2 : ℤ) * w₃ 2 2) * σ₃ 2 := by rw [mul_assoc, hσ₃D 2]
            have hres := le_of_mul_le_mul_right hmul (hσ₃_pos 2)
            dsimp [w₃] at hres; exact hres
    · have hc_pos : 1 ≤ c₃ r₂ := by simpa [hx_u] using hxk
      exact hnum₃ r₁ r₂ hc_pos

end OneZeroComplete

end TruthMines.AdditiveEFX
