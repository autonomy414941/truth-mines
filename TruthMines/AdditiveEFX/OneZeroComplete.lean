/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.SubfavSymmetryWaterfill
public import TruthMines.AdditiveEFX.OneZeroSkewed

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

/-- **Four-Agent `b = 2` Concentrated Endpoint (`sing = (M₁, 0, 0)`) `EFX₀` Dichotomy on `|A| = 2`**:
On a `β`-sorted `|A| = 2` profile (`A = {0, 1}`, `B = {2, 3}`) with `1 < |N₀|` and `1 ≤ M₁`,
running `exists_b2_alpha_prio_base` on `y₀ = [(1, 0, 0), (0, M₁, 0), (0, 0, 0), (0, 0, 0)]`
automatically satisfies `D < P s₀` and `M₁ * D < P u₁` (with `u₁ ∈ {0, 1}`), so either the
resulting allocation `x` is already `IsTypeCountEFX0 w`, or `c u₁ = 0` and some agent `i ≠ u₁`
strictly envies `(0, M₁ - 1, 0)`. -/
private theorem b2_sing_efx0_or_cj0_obs
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    {M₁ : ℕ} (hM₁ : 1 ≤ M₁) (M₂ : ℕ) :
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (∃ (s₀ u₁ u₂ u₃ : Fin 4) (c : Fin 4 → ℕ),
      s₀ ≠ u₁ ∧ s₀ ≠ u₂ ∧ s₀ ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      (u₁ = 0 ∨ u₁ = 1) ∧
      (∑ i : Fin 4, c i = M₂) ∧
      c u₁ = 0 ∧
      c s₀ ≤ c u₂ ∧ c s₀ ≤ c u₃ ∧
      (c u₂ ≤ c u₃ + 1 ∧ c u₃ ≤ c u₂ + 1) ∧
      (∃ i : Fin 4, i ≠ u₁ ∧
        (if i = s₀ then w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 else (c i : ℤ) * w i 2) <
          ((M₁ - 1 : ℕ) : ℤ) * w i 1)) := by
  let D : ℤ := ∏ l : Fin 4, w l 2
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let β : Fin 4 → ℤ := fun i => w i 1 * σ i
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  have hβ0 : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1 : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  have hβ2 : β 2 < D := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2B (hσ_pos 2)
  have hβ3 : β 3 < D := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3B (hσ_pos 3)
  rcases exists_b2_alpha_prio_base hpos M₁ M₂ 0 M₁ 0 0 (by omega) with
    ⟨π, P, c, hx_alloc, hc_sum, hys0, hy_other, hy_ord, hv_max, hwal, hsurp, hres, hwalk_nz,
      hc_water, _, _, _, hefx_mk⟩
  let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
    if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
    else if r = 1 then (if k = 1 then M₁ else 0)
    else if r = 2 then (if k = 1 then 0 else 0)
    else (if k = 1 then 0 else 0)
  let y : Fin 4 → Fin 3 → ℕ := fun i => y₀ (π i)
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 2 then c i else 0
  let s₀ : Fin 4 := π.symm 0
  let u₁ : Fin 4 := π.symm 1
  let u₂ : Fin 4 := π.symm 2
  let u₃ : Fin 4 := π.symm 3
  have hs01 : s₀ ≠ u₁ := fun h => absurd (π.symm.injective h) (by decide)
  have hs02 : s₀ ≠ u₂ := fun h => absurd (π.symm.injective h) (by decide)
  have hs03 : s₀ ≠ u₃ := fun h => absurd (π.symm.injective h) (by decide)
  have hu12 : u₁ ≠ u₂ := fun h => absurd (π.symm.injective h) (by decide)
  have hu13 : u₁ ≠ u₃ := fun h => absurd (π.symm.injective h) (by decide)
  have hu23 : u₂ ≠ u₃ := fun h => absurd (π.symm.injective h) (by decide)
  have hfin4 : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := fun r => by
    fin_cases r <;> simp
  have hcov : ∀ i : Fin 4, i = s₀ ∨ i = u₁ ∨ i = u₂ ∨ i = u₃ := by
    intro i
    rcases hfin4 (π i) with h | h | h | h
    · exact Or.inl (by dsimp [s₀]; rw [← h, Equiv.symm_apply_apply])
    · exact Or.inr (Or.inl (by dsimp [u₁]; rw [← h, Equiv.symm_apply_apply]))
    · exact Or.inr (Or.inr (Or.inl (by dsimp [u₂]; rw [← h, Equiv.symm_apply_apply])))
    · exact Or.inr (Or.inr (Or.inr (by dsimp [u₃]; rw [← h, Equiv.symm_apply_apply])))
  have hy_s0 : y s₀ = fun k => if k = 0 then 1 else 0 := by
    ext k; fin_cases k <;> simp [y, y₀, s₀]
  have hy_u1 : y u₁ = fun k => if k = 1 then M₁ else 0 := by
    ext k; fin_cases k <;> simp [y, y₀, u₁]
  have hy_u2 : y u₂ = fun _ => 0 := by
    ext k; fin_cases k <;> simp [y, y₀, u₂]
  have hy_u3 : y u₃ = fun _ => 0 := by
    ext k; fin_cases k <;> simp [y, y₀, u₃]
  have hv_s0 : ∀ r : Fin 4, typeVal (w r) (y s₀) * σ r = α r := by
    intro r; rw [typeVal_fin3, hy_s0]; simp [α]
  have hv_u1 : ∀ r : Fin 4, typeVal (w r) (y u₁) * σ r = (M₁ : ℤ) * β r := by
    intro r; rw [typeVal_fin3, hy_u1]; simp [β]; ring
  have hv_u2 : ∀ r : Fin 4, typeVal (w r) (y u₂) * σ r = 0 := by
    intro r; rw [typeVal_fin3, hy_u2]; simp
  have hv_u3 : ∀ r : Fin 4, typeVal (w r) (y u₃) * σ r = 0 := by
    intro r; rw [typeVal_fin3, hy_u3]; simp
  have hu1_A : u₁ = 0 ∨ u₁ = 1 := by
    by_contra hnot
    have hu1_B : u₁ = 2 ∨ u₁ = 3 := by
      rcases hfin4 u₁ with h | h | h | h
      · exact False.elim (hnot (Or.inl h))
      · exact False.elim (hnot (Or.inr h))
      · exact Or.inl h
      · exact Or.inr h
    have hβu1_lt : β u₁ < D := by rcases hu1_B with h | h <;> rw [h] <;> assumption
    have hex_a : ∃ a : Fin 4, (a = 0 ∨ a = 1) ∧ a ≠ s₀ := by
      by_cases h0 : (0 : Fin 4) = s₀
      · exact ⟨1, Or.inr rfl, fun h1 => absurd (h0.trans h1.symm) (by decide)⟩
      · exact ⟨0, Or.inl rfl, h0⟩
    rcases hex_a with ⟨a, ha_A, ha_s0⟩
    have hβa_gt : D < β a := by rcases ha_A with ha | ha <;> rw [ha] <;> assumption
    have ha_ne_u1 : a ≠ u₁ := by
      rcases ha_A with ha | ha <;> rcases hu1_B with hu | hu <;> rw [ha, hu] <;> decide
    have ha_u23 : a = u₂ ∨ a = u₃ := by
      rcases hcov a with h | h | h | h
      · exact False.elim (ha_s0 h)
      · exact False.elim (ha_ne_u1 h)
      · exact Or.inl h
      · exact Or.inr h
    have hya0 : y a 1 = 0 := by rcases ha_u23 with h | h <;> rw [h] <;> [simp [hy_u2]; simp [hy_u3]]
    have hord := hy_ord a u₁ ha_s0 (Ne.symm hs01) (by linarith)
    change y u₁ 1 ≤ y a 1 at hord
    rw [hy_u1, hya0] at hord; simp at hord; omega
  -- Helper extracting 2-agent or 3-cycle welfare inequalities from `hv_max`:
  have hsum4 : ∀ f : Fin 4 → ℤ,
      ∑ i : Fin 4, f i = f s₀ + f u₁ + f u₂ + f u₃ := by
    intro f
    have hbij : Finset.univ.image (fun r : Fin 4 => π.symm r) = Finset.univ := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨π i, Equiv.symm_apply_apply π i⟩
    rw [← hbij, Finset.sum_image (fun _ _ _ _ h => π.symm.injective h), Fin.sum_univ_four]
  have hwelf_top : ∀ τ : Equiv.Perm (Fin 4),
      typeVal (w s₀) (y (τ s₀)) * σ s₀ + typeVal (w u₁) (y (τ u₁)) * σ u₁ +
        typeVal (w u₂) (y (τ u₂)) * σ u₂ + typeVal (w u₃) (y (τ u₃)) * σ u₃ ≤
      α s₀ + (M₁ : ℤ) * β u₁ := by
    intro τ
    have hm := hv_max τ
    rw [hsum4 (fun i => typeVal (w i) (y (τ i)) * σ i),
        hsum4 (fun i => typeVal (w i) (y i) * σ i),
        hv_s0 s₀, hv_u1 u₁, hv_u2 u₂, hv_u3 u₃] at hm
    linarith
  have hw_swap_s0_u1 : α u₁ + (M₁ : ℤ) * β s₀ ≤ α s₀ + (M₁ : ℤ) * β u₁ := by
    have h := hwelf_top (Equiv.swap s₀ u₁)
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hs02) (Ne.symm hu12),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hs03) (Ne.symm hu13),
      hv_u1 s₀, hv_s0 u₁, hv_u2 u₂, hv_u3 u₃] at h
    linarith
  have hw_u23 : ∀ r : Fin 4, r ≠ s₀ → r ≠ u₁ →
      (∀ l : Fin 4, typeVal (w l) (y r) * σ l = 0) →
      α r ≤ α s₀ ∧
      α r + (M₁ : ℤ) * β s₀ ≤ α s₀ + (M₁ : ℤ) * β u₁ ∧
      (M₁ : ℤ) * β r ≤ (M₁ : ℤ) * β u₁ ∧
      α u₁ + (M₁ : ℤ) * β r ≤ α s₀ + (M₁ : ℤ) * β u₁ := by
    intro r hrs0 hru1 hvr0
    have hex_w : ∃ q : Fin 4, q ≠ s₀ ∧ q ≠ u₁ ∧ q ≠ r ∧
        (∀ l : Fin 4, typeVal (w l) (y q) * σ l = 0) ∧
        (∀ f : Fin 4 → ℤ, f s₀ + f u₁ + f u₂ + f u₃ = f s₀ + f u₁ + f r + f q) := by
      rcases hcov r with rfl | rfl | rfl | rfl
      · exact False.elim (hrs0 rfl)
      · exact False.elim (hru1 rfl)
      · exact ⟨u₃, Ne.symm hs03, Ne.symm hu13, Ne.symm hu23, hv_u3, fun _ => rfl⟩
      · exact ⟨u₂, Ne.symm hs02, Ne.symm hu12, hu23, hv_u2, fun _ => by ring⟩
    rcases hex_w with ⟨q, hqs0, hqu1, hqr, hvq0, hperm4⟩
    have htop : ∀ τ : Equiv.Perm (Fin 4),
        typeVal (w s₀) (y (τ s₀)) * σ s₀ + typeVal (w u₁) (y (τ u₁)) * σ u₁ +
          typeVal (w r) (y (τ r)) * σ r + typeVal (w q) (y (τ q)) * σ q ≤
        α s₀ + (M₁ : ℤ) * β u₁ := by
      intro τ
      have h := hwelf_top τ
      rwa [hperm4 (fun i => typeVal (w i) (y (τ i)) * σ i)] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := htop (Equiv.swap s₀ r)
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hs01) (Ne.symm hru1),
        Equiv.swap_apply_of_ne_of_ne hqs0 hqr,
        hvr0 s₀, hv_u1 u₁, hv_s0 r, hvq0 q] at h
      linarith
    · let τ : Equiv.Perm (Fin 4) := (Equiv.swap s₀ u₁).trans (Equiv.swap s₀ r)
      have h := htop τ
      have h1 : τ s₀ = u₁ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs01) (Ne.symm hru1)]
      have h2 : τ u₁ = r := by simp [τ]
      have h3 : τ r = s₀ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne hrs0 hru1]
      have h4 : τ q = q := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne hqs0 hqu1, Equiv.swap_apply_of_ne_of_ne hqs0 hqr]
      rw [h1, h2, h3, h4, hv_u1 s₀, hvr0 u₁, hv_s0 r, hvq0 q] at h
      linarith
    · have h := htop (Equiv.swap u₁ r)
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hs01 (Ne.symm hrs0),
        Equiv.swap_apply_of_ne_of_ne hqu1 hqr,
        hv_s0 s₀, hvr0 u₁, hv_u1 r, hvq0 q] at h
      linarith
    · let τ : Equiv.Perm (Fin 4) := (Equiv.swap s₀ r).trans (Equiv.swap s₀ u₁)
      have h := htop τ
      have h1 : τ s₀ = r := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne hrs0 hru1]
      have h2 : τ u₁ = s₀ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs01) (Ne.symm hru1)]
      have h3 : τ r = u₁ := by simp [τ]
      have h4 : τ q = q := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne hqs0 hqr, Equiv.swap_apply_of_ne_of_ne hqs0 hqu1]
      rw [h1, h2, h3, h4, hvr0 s₀, hv_s0 u₁, hv_u1 r, hvq0 q] at h
      linarith
  -- Construct Walrasian price lower-bound witness `Pstar ≤ P`:
  let ps0 : ℤ := min (α s₀) ((M₁ : ℤ) * β u₁ + α s₀ - (M₁ : ℤ) * β s₀)
  let pu1 : ℤ := min ((M₁ : ℤ) * β u₁) (ps0 + (M₁ : ℤ) * β u₁ - α u₁)
  let Pstar : Fin 4 → ℤ := fun i =>
    if i = s₀ then ps0 else if i = u₁ then pu1 else 0
  have hPstar_s0 : Pstar s₀ = ps0 := by simp [Pstar]
  have hPstar_u1 : Pstar u₁ = pu1 := by simp [Pstar, Ne.symm hs01]
  have hPstar_u2 : Pstar u₂ = 0 := by simp [Pstar, Ne.symm hs02, Ne.symm hu12]
  have hPstar_u3 : Pstar u₃ = 0 := by simp [Pstar, Ne.symm hs03, Ne.symm hu13]
  have hps0_le1 : ps0 ≤ α s₀ := min_le_left _ _
  have hps0_le2 : ps0 ≤ (M₁ : ℤ) * β u₁ + α s₀ - (M₁ : ℤ) * β s₀ := min_le_right _ _
  have hpu1_le1 : pu1 ≤ (M₁ : ℤ) * β u₁ := min_le_left _ _
  have hpu1_le2 : pu1 ≤ ps0 + (M₁ : ℤ) * β u₁ - α u₁ := min_le_right _ _
  have hsurp_star : ∀ i : Fin 4, Pstar i ≤ typeVal (w i) (y i) * σ i := by
    intro i
    rcases hcov i with rfl | rfl | rfl | rfl
    · rw [hPstar_s0, hv_s0]; exact hps0_le1
    · rw [hPstar_u1, hv_u1]; exact hpu1_le1
    · rw [hPstar_u2, hv_u2]
    · rw [hPstar_u3, hv_u3]
  have hwal_star : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i - Pstar j ≤ typeVal (w i) (y i) * σ i - Pstar i := by
    intro i j
    rcases hcov i with rfl | rfl | rfl | rfl <;> rcases hcov j with rfl | rfl | rfl | rfl
    · exact le_refl _
    · rw [hPstar_s0, hPstar_u1, hv_s0, hv_u1]
      rcases le_total ((M₁ : ℤ) * β u₁) (ps0 + (M₁ : ℤ) * β u₁ - α u₁) with hle | hle
      · have heq : pu1 = (M₁ : ℤ) * β u₁ := min_eq_left hle
        linarith [hps0_le2]
      · have heq : pu1 = ps0 + (M₁ : ℤ) * β u₁ - α u₁ := min_eq_right hle
        linarith [hw_swap_s0_u1]
    · rw [hPstar_s0, hPstar_u2, hv_s0, hv_u2]; linarith [hps0_le1]
    · rw [hPstar_s0, hPstar_u3, hv_s0, hv_u3]; linarith [hps0_le1]
    · rw [hPstar_u1, hPstar_s0, hv_u1, hv_s0]; linarith [hpu1_le2]
    · exact le_refl _
    · rw [hPstar_u1, hPstar_u2, hv_u1, hv_u2]; linarith [hpu1_le1]
    · rw [hPstar_u1, hPstar_u3, hv_u1, hv_u3]; linarith [hpu1_le1]
    · rw [hPstar_u2, hPstar_s0, hv_u2, hv_s0]
      have hw2 := hw_u23 u₂ (Ne.symm hs02) (Ne.symm hu12) hv_u2
      have hm : α u₂ ≤ ps0 := le_min hw2.1 (by linarith [hw2.2.1])
      linarith
    · rw [hPstar_u2, hPstar_u1, hv_u2, hv_u1]
      have hw2 := hw_u23 u₂ (Ne.symm hs02) (Ne.symm hu12) hv_u2
      have hm1 : α u₂ ≤ ps0 := le_min hw2.1 (by linarith [hw2.2.1])
      have hm2 : (M₁ : ℤ) * β u₂ ≤ ps0 + (M₁ : ℤ) * β u₁ - α u₁ := by
        rcases le_total (α s₀) ((M₁ : ℤ) * β u₁ + α s₀ - (M₁ : ℤ) * β s₀) with hle | hle
        · have heq : ps0 = α s₀ := min_eq_left hle
          linarith [hw2.2.2.2]
        · have heq : ps0 = (M₁ : ℤ) * β u₁ + α s₀ - (M₁ : ℤ) * β s₀ := min_eq_right hle
          linarith [hw_swap_s0_u1, hw2.2.2.1]
      have hm : (M₁ : ℤ) * β u₂ ≤ pu1 := le_min hw2.2.2.1 hm2
      linarith
    · exact le_refl _
    · rw [hPstar_u2, hPstar_u3, hv_u2, hv_u3]
    · rw [hPstar_u3, hPstar_s0, hv_u3, hv_s0]
      have hw3 := hw_u23 u₃ (Ne.symm hs03) (Ne.symm hu13) hv_u3
      have hm : α u₃ ≤ ps0 := le_min hw3.1 (by linarith [hw3.2.1])
      linarith
    · rw [hPstar_u3, hPstar_u1, hv_u3, hv_u1]
      have hw3 := hw_u23 u₃ (Ne.symm hs03) (Ne.symm hu13) hv_u3
      have hm2 : (M₁ : ℤ) * β u₃ ≤ ps0 + (M₁ : ℤ) * β u₁ - α u₁ := by
        rcases le_total (α s₀) ((M₁ : ℤ) * β u₁ + α s₀ - (M₁ : ℤ) * β s₀) with hle | hle
        · have heq : ps0 = α s₀ := min_eq_left hle
          linarith [hw3.2.2.2]
        · have heq : ps0 = (M₁ : ℤ) * β u₁ + α s₀ - (M₁ : ℤ) * β s₀ := min_eq_right hle
          linarith [hw_swap_s0_u1, hw3.2.2.1]
      have hm : (M₁ : ℤ) * β u₃ ≤ pu1 := le_min hw3.2.2.1 hm2
      linarith
    · rw [hPstar_u3, hPstar_u2, hv_u3, hv_u2]
    · exact le_refl _
  have hPstar_le_P : ∀ i : Fin 4, Pstar i ≤ P i := by
    intro i
    rcases hwalk_nz i with ⟨ys, _, _, _, hcost⟩
    exact (le_sellerOptWalkCost_of_walrasian hsurp_star hwal_star ys i).trans hcost
  -- Prove `D < P s₀` and `(M₁ : ℤ) * D < P u₁`:
  let N₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
  have hN₀_card : 1 < N₀.card := hN₀
  have hα_gt_of_N₀ : ∀ z ∈ N₀, D < α z := by
    intro z hz
    have hz2 : w z 2 < w z 0 := (Finset.mem_filter.mp hz).2.2
    rw [← hσD z]; exact mul_lt_mul_of_pos_right hz2 (hσ_pos z)
  have hPs0_gt : D < P s₀ := by
    suffices h : D < ps0 by linarith [hPstar_le_P s₀, hPstar_s0]
    by_cases hex_u23 : ∃ z ∈ N₀, z = u₂ ∨ z = u₃
    · rcases hex_u23 with ⟨z, hzN, hzu | hzu⟩
      · rw [hzu] at hzN
        have hw2 := hw_u23 u₂ (Ne.symm hs02) (Ne.symm hu12) hv_u2
        exact lt_of_lt_of_le (hα_gt_of_N₀ u₂ hzN) (le_min hw2.1 (by linarith [hw2.2.1]))
      · rw [hzu] at hzN
        have hw3 := hw_u23 u₃ (Ne.symm hs03) (Ne.symm hu13) hv_u3
        exact lt_of_lt_of_le (hα_gt_of_N₀ u₃ hzN) (le_min hw3.1 (by linarith [hw3.2.1]))
    · have hsub : N₀ ⊆ {s₀, u₁} := by
        intro z hz
        rcases hcov z with h | h | h | h
        · rw [h]; simp
        · rw [h]; simp
        · exact False.elim (hex_u23 ⟨z, hz, Or.inl h⟩)
        · exact False.elim (hex_u23 ⟨z, hz, Or.inr h⟩)
      have hcard_pair : ({s₀, u₁} : Finset (Fin 4)).card = 2 := Finset.card_pair hs01
      have hN_eq : N₀ = {s₀, u₁} := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hs0_N : s₀ ∈ N₀ := by rw [hN_eq]; simp
      have hu1_N : u₁ ∈ N₀ := by rw [hN_eq]; simp
      exact lt_min (hα_gt_of_N₀ s₀ hs0_N)
        (lt_of_lt_of_le (hα_gt_of_N₀ u₁ hu1_N) (by linarith [hw_swap_s0_u1]))
  have hPu1_gt : (M₁ : ℤ) * D < P u₁ := by
    suffices h : (M₁ : ℤ) * D < pu1 by linarith [hPstar_le_P u₁, hPstar_u1]
    have hM1_pos : (0 : ℤ) < (M₁ : ℤ) := by omega
    have hβu1_gt : D < β u₁ := by rcases hu1_A with h | h <;> rw [h] <;> assumption
    by_cases hs0_A : s₀ = 0 ∨ s₀ = 1
    · have hβs0_gt : D < β s₀ := by rcases hs0_A with h | h <;> rw [h] <;> assumption
      refine lt_min (mul_lt_mul_of_pos_left hβu1_gt hM1_pos) ?_
      rcases le_total (α s₀) ((M₁ : ℤ) * β u₁ + α s₀ - (M₁ : ℤ) * β s₀) with hle | hle
      · have heq : ps0 = α s₀ := min_eq_left hle
        have h1 : (M₁ : ℤ) * D < (M₁ : ℤ) * β s₀ := mul_lt_mul_of_pos_left hβs0_gt hM1_pos
        linarith [hw_swap_s0_u1]
      · have heq : ps0 = (M₁ : ℤ) * β u₁ + α s₀ - (M₁ : ℤ) * β s₀ := min_eq_right hle
        have h1 : (M₁ : ℤ) * D < (M₁ : ℤ) * β u₁ := mul_lt_mul_of_pos_left hβu1_gt hM1_pos
        linarith [hw_swap_s0_u1]
    · -- `s₀ ∉ {0, 1}` and `u₁ ∈ {0, 1}`, so the other agent `a ∈ {0, 1} \ {u₁}` lies in `{u₂, u₃}`!
      obtain ⟨a, ha_def⟩ : ∃ a : Fin 4, a = if u₁ = 0 then 1 else 0 := ⟨_, rfl⟩
      have ha_A : a = 0 ∨ a = 1 := by rw [ha_def]; split_ifs <;> simp
      have ha_ne_u1 : a ≠ u₁ := by
        rcases hu1_A with h | h <;> simp [ha_def, h]
      have ha_ne_s0 : a ≠ s₀ := by
        intro h; exact hs0_A (h ▸ ha_A)
      have ha_u23 : a = u₂ ∨ a = u₃ := by
        rcases hcov a with h | h | h | h
        · exact False.elim (ha_ne_s0 h)
        · exact False.elim (ha_ne_u1 h)
        · exact Or.inl h
        · exact Or.inr h
      have hβa_gt : D < β a := by rcases ha_A with h | h <;> rw [h] <;> assumption
      have hPa_le : (M₁ : ℤ) * β a ≤ pu1 := by
        rcases ha_u23 with ha | ha <;> rw [ha]
        · have hw2 := hw_u23 u₂ (Ne.symm hs02) (Ne.symm hu12) hv_u2
          refine le_min hw2.2.2.1 ?_
          rcases le_total (α s₀) ((M₁ : ℤ) * β u₁ + α s₀ - (M₁ : ℤ) * β s₀) with hle | hle
          · have heq : ps0 = α s₀ := min_eq_left hle; linarith [hw2.2.2.2]
          · have heq : ps0 = (M₁ : ℤ) * β u₁ + α s₀ - (M₁ : ℤ) * β s₀ := min_eq_right hle
            linarith [hw_swap_s0_u1, hw2.2.2.1]
        · have hw3 := hw_u23 u₃ (Ne.symm hs03) (Ne.symm hu13) hv_u3
          refine le_min hw3.2.2.1 ?_
          rcases le_total (α s₀) ((M₁ : ℤ) * β u₁ + α s₀ - (M₁ : ℤ) * β s₀) with hle | hle
          · have heq : ps0 = α s₀ := min_eq_left hle; linarith [hw3.2.2.2]
          · have heq : ps0 = (M₁ : ℤ) * β u₁ + α s₀ - (M₁ : ℤ) * β s₀ := min_eq_right hle
            linarith [hw_swap_s0_u1, hw3.2.2.1]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hβa_gt hM1_pos) hPa_le
  have hPu2_0 : P u₂ = 0 := by
    have h1 := hPstar_le_P u₂; rw [hPstar_u2] at h1
    have h2 := hsurp u₂; rw [hv_u2] at h2; linarith
  have hPu3_0 : P u₃ = 0 := by
    have h1 := hPstar_le_P u₃; rw [hPstar_u3] at h1
    have h2 := hsurp u₃; rw [hv_u3] at h2; linarith
  -- Either `1 ≤ c u₁` (automatically `EFX₀`!), or `c u₁ = 0` and we check if anyone envies `u₁`:
  by_cases hcu1_pos : 1 ≤ c u₁
  · left
    refine ⟨x, hx_alloc, isTypeCountEFX0_of_b2_0ov_price_floor hpos s₀ hy_s0 hy_other hsurp hefx_mk
      (fun _ _ => le_of_lt hPs0_gt) (fun j hjs0 _ hyj1 => ?_)
      (fun j hjs0 hcj0 hyj1 => ?_) (fun i j _ hjs0 hcj0 hyj1 => ?_)⟩
    · rcases hcov j with hj | hj | hj | hj
      · exact False.elim (hjs0 hj)
      · rw [hj, hy_u1]; simp only [↓reduceIte]; exact le_of_lt hPu1_gt
      · exfalso; rw [hj] at hyj1; simp [hy_u2] at hyj1
      · exfalso; rw [hj] at hyj1; simp [hy_u3] at hyj1
    · exfalso
      rcases hcov j with hj | hj | hj | hj
      · exact hjs0 hj
      · rw [hj] at hcj0; omega
      · rw [hj] at hyj1; simp [hy_u2] at hyj1
      · rw [hj] at hyj1; simp [hy_u3] at hyj1
    · exfalso
      rcases hcov j with hj | hj | hj | hj
      · exact hjs0 hj
      · rw [hj] at hcj0; omega
      · rw [hj] at hyj1; simp [hy_u2] at hyj1
      · rw [hj] at hyj1; simp [hy_u3] at hyj1
  · have hcu1_0 : c u₁ = 0 := by omega
    by_cases henv : ∃ i : Fin 4, i ≠ u₁ ∧
        (if i = s₀ then w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 else (c i : ℤ) * w i 2) <
          ((M₁ - 1 : ℕ) : ℤ) * w i 1
    · right
      have hcs0_u2 : c s₀ ≤ c u₂ := by
        by_cases h0 : c s₀ = 0
        · omega
        · have hw := hc_water u₂ s₀ (by omega)
          rw [hPu2_0, zero_add] at hw
          have hcast : ((c s₀ - 1 : ℕ) : ℤ) = (c s₀ : ℤ) - 1 := by omega
          rw [hcast] at hw
          have hlt : ((c s₀ : ℤ) - 1) * D < (c u₂ : ℤ) * D := by linarith [hD_pos, hPs0_gt]
          have : (c s₀ : ℤ) - 1 < (c u₂ : ℤ) := lt_of_mul_lt_mul_right hlt (le_of_lt hD_pos)
          omega
      have hcs0_u3 : c s₀ ≤ c u₃ := by
        by_cases h0 : c s₀ = 0
        · omega
        · have hw := hc_water u₃ s₀ (by omega)
          rw [hPu3_0, zero_add] at hw
          have hcast : ((c s₀ - 1 : ℕ) : ℤ) = (c s₀ : ℤ) - 1 := by omega
          rw [hcast] at hw
          have hlt : ((c s₀ : ℤ) - 1) * D < (c u₃ : ℤ) * D := by linarith [hD_pos, hPs0_gt]
          have : (c s₀ : ℤ) - 1 < (c u₃ : ℤ) := lt_of_mul_lt_mul_right hlt (le_of_lt hD_pos)
          omega
      have hcu23 : c u₂ ≤ c u₃ + 1 ∧ c u₃ ≤ c u₂ + 1 := by
        constructor
        · by_cases h0 : c u₂ = 0
          · omega
          · have hw := hc_water u₃ u₂ (by omega)
            rw [hPu2_0, hPu3_0, zero_add, zero_add] at hw
            have hcast : ((c u₂ - 1 : ℕ) : ℤ) = (c u₂ : ℤ) - 1 := by omega
            rw [hcast] at hw
            have : (c u₂ : ℤ) - 1 ≤ (c u₃ : ℤ) := le_of_mul_le_mul_right hw hD_pos
            omega
        · by_cases h0 : c u₃ = 0
          · omega
          · have hw := hc_water u₂ u₃ (by omega)
            rw [hPu2_0, hPu3_0, zero_add, zero_add] at hw
            have hcast : ((c u₃ - 1 : ℕ) : ℤ) = (c u₃ : ℤ) - 1 := by omega
            rw [hcast] at hw
            have : (c u₃ : ℤ) - 1 ≤ (c u₂ : ℤ) := le_of_mul_le_mul_right hw hD_pos
            omega
      exact ⟨s₀, u₁, u₂, u₃, c, hs01, hs02, hs03, hu12, hu13, hu23, hu1_A, hc_sum, hcu1_0,
        hcs0_u2, hcs0_u3, hcu23, henv⟩
    · left
      push Not at henv
      refine ⟨x, hx_alloc, isTypeCountEFX0_of_b2_0ov_price_floor hpos s₀ hy_s0 hy_other hsurp hefx_mk
        (fun _ _ => le_of_lt hPs0_gt) (fun j hjs0 hcj hyj1 => ?_)
        (fun j hjs0 _ hyj1 => ?_) (fun i j his0 hjs0 _ hyj1 => ?_)⟩
      · exfalso
        rcases hcov j with hj | hj | hj | hj
        · exact hjs0 hj
        · rw [hj] at hcj; omega
        · rw [hj] at hyj1; simp [hy_u2] at hyj1
        · rw [hj] at hyj1; simp [hy_u3] at hyj1
      · have hju1 : j = u₁ := by
          rcases hcov j with hj | hj | hj | hj
          · exact False.elim (hjs0 hj)
          · exact hj
          · exfalso; rw [hj] at hyj1; simp [hy_u2] at hyj1
          · exfalso; rw [hj] at hyj1; simp [hy_u3] at hyj1
        rw [hju1]
        have hle := henv s₀ hs01
        simp only [↓reduceIte] at hle
        rw [hy_u1]; simpa using hle
      · have hju1 : j = u₁ := by
          rcases hcov j with hj | hj | hj | hj
          · exact False.elim (hjs0 hj)
          · exact hj
          · exfalso; rw [hj] at hyj1; simp [hy_u2] at hyj1
          · exfalso; rw [hj] at hyj1; simp [hy_u3] at hyj1
        rw [hju1]
        by_cases hiu1 : i = u₁
        · rw [hiu1, hy_u1]; simp only [↓reduceIte]
          have hm : ((M₁ - 1 : ℕ) : ℤ) * w u₁ 1 ≤ (M₁ : ℤ) * w u₁ 1 :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos u₁ 1))
          have hnn : 0 ≤ (c u₁ : ℤ) * w u₁ 2 :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u₁ 2))
          linarith
        · have hle := henv i hiu1
          simp only [his0, ↓reduceIte] at hle
          have hyi0 : y i 1 = 0 := by
            rcases hcov i with hi | hi | hi | hi
            · exact False.elim (his0 hi)
            · exact False.elim (hiu1 hi)
            · rw [hi]; simp [hy_u2]
            · rw [hi]; simp [hy_u3]
          rw [hy_u1, hyi0]; simp only [↓reduceIte, Nat.cast_zero, zero_mul, zero_add]
          exact hle

/-- **Equal-Bundle Walrasian Price Equality and Water-Filling Balance**:
In any Walrasian water-filling state (`hwal`, `hc_water`, `0 < D`), any two agents `i, j : Fin 4`
receiving identical base bundles (`y i = y j`) have equal prices (`P i = P j`) and type-`2`
water-filling counts differing by at most `1` (`c i ≤ c j + 1 ∧ c j ≤ c i + 1`). -/
private lemma walrasian_price_eq_and_waterfill_balanced_of_bundle_eq
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {y : Fin 4 → Fin 3 → ℕ} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hwal : ∀ a b : Fin 4,
      typeVal (w a) (y b) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a, w l 2) - P b ≤
        typeVal (w a) (y a) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a, w l 2) - P a)
    (hc_water : ∀ a b : Fin 4, 1 ≤ c b →
      P b + ((c b - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 2) ≤
        P a + (c a : ℤ) * (∏ l : Fin 4, w l 2))
    {i j : Fin 4} (hy_eq : y i = y j) :
    P i = P j ∧ c i ≤ c j + 1 ∧ c j ≤ c i + 1 := by
  let D : ℤ := ∏ l : Fin 4, w l 2
  have hD_pos : 0 < D :=
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hP_eq : P i = P j := by
    have h1 := hwal i j
    have h2 := hwal j i
    rw [hy_eq] at h1 h2
    linarith
  refine ⟨hP_eq, ?_, ?_⟩
  · by_cases hci : c i = 0
    · omega
    · have hw := hc_water j i (by omega)
      change P i + ((c i - 1 : ℕ) : ℤ) * D ≤ P j + (c j : ℤ) * D at hw
      rw [hP_eq] at hw
      have hle : ((c i - 1 : ℕ) : ℤ) * D ≤ (c j : ℤ) * D := by linarith
      have : ((c i - 1 : ℕ) : ℤ) ≤ (c j : ℤ) := le_of_mul_le_mul_right hle hD_pos
      omega
  · by_cases hcj : c j = 0
    · omega
    · have hw := hc_water i j (by omega)
      change P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw
      rw [hP_eq] at hw
      have hle : ((c j - 1 : ℕ) : ℤ) * D ≤ (c i : ℤ) * D := by linarith
      have : ((c j - 1 : ℕ) : ℤ) ≤ (c i : ℤ) := le_of_mul_le_mul_right hle hD_pos
      omega

/-- **Four-Agent `b = 2` Two-Slot `(d₁, d₂, 0)` `s₀ ∈ B` Exact Price & `EFX₀` Dichotomy on `|A| = 2`**:
On a `|A| = 2` profile (`A = {0, 1}`, `B = {2, 3}`) with `1 < |N₀|` and `1 ≤ d₂ ≤ d₁`
(`d₁ + d₂ = M₁`), running `exists_b2_alpha_prio_base` on `y₀ = [(1, 0, 0), (0, d₁, 0), (0, d₂, 0), (0, 0, 0)]`
either selects `s₀ ∈ {0, 1}`, or selects `s₀ ∈ {2, 3}` with `{u₁, u₂} = {0, 1}`, `u₃ ∈ {2, 3}`,
`P s₀ = α s₀`, `P u₃ = 0`, and satisfies one of:
1. `x` is already `IsTypeCountEFX0 w`;
2. the closed-form `u₂` price floor fails:
   `α s₀ + d₂ * β u₂ - α u₂ < d₂ * D ∨ α s₀ + d₁ * β u₁ - α u₁ - (d₁ - d₂) * β u₂ < d₂ * D`;
3. `c u₁ = 0` and some agent `i ≠ u₁` strictly envies `(0, d₁ - 1, 0)`; or
4. `c u₂ = 0` and some agent `i ≠ u₂` strictly envies `(0, d₂ - 1, 0)`. -/
private theorem b2_two_slot_s0B_dichotomy
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    {M₁ d₁ d₂ : ℕ} (hd₂_pos : 1 ≤ d₂) (hd_ord : d₂ ≤ d₁) (hd_sum : d₁ + d₂ = M₁) (M₂ : ℕ) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (∃ (s₀ u₁ u₂ u₃ : Fin 4),
      s₀ ≠ u₁ ∧ s₀ ≠ u₂ ∧ s₀ ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      ((s₀ = 0 ∨ s₀ = 1) ∨
       ((s₀ = 2 ∨ s₀ = 3) ∧
        ((u₁ = 0 ∧ u₂ = 1) ∨ (u₁ = 1 ∧ u₂ = 0)) ∧
        (u₃ = 2 ∨ u₃ = 3) ∧
        ((w s₀ 0 * σ s₀ + (d₂ : ℤ) * (w u₂ 1 * σ u₂) - w u₂ 0 * σ u₂ < (d₂ : ℤ) * D ∨
          w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w u₁ 1 * σ u₁) - w u₁ 0 * σ u₁ -
            ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂) < (d₂ : ℤ) * D) ∨
         (∃ c : Fin 4 → ℕ, (∑ i : Fin 4, c i = M₂) ∧
           ((c u₁ = 0 ∧ ∃ i : Fin 4, i ≠ u₁ ∧
              (if i = s₀ then w s₀ 0 + (c s₀ : ℤ) * w s₀ 2
               else (if i = u₂ then (d₂ : ℤ) * w u₂ 1 else 0) + (c i : ℤ) * w i 2) <
                ((d₁ - 1 : ℕ) : ℤ) * w i 1) ∨
            (c u₂ = 0 ∧ ∃ i : Fin 4, i ≠ u₂ ∧
              (if i = s₀ then w s₀ 0 + (c s₀ : ℤ) * w s₀ 2
               else (if i = u₁ then (d₁ : ℤ) * w u₁ 1 else 0) + (c i : ℤ) * w i 2) <
                ((d₂ - 1 : ℕ) : ℤ) * w i 1))))))) := by
  intro σ D
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let β : Fin 4 → ℤ := fun i => w i 1 * σ i
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  have hβ0 : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1 : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  have hβ2 : β 2 < D := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2B (hσ_pos 2)
  have hβ3 : β 3 < D := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3B (hσ_pos 3)
  rcases exists_b2_alpha_prio_base hpos M₁ M₂ 0 d₁ d₂ 0 (by omega) with
    ⟨π, P, c, hx_alloc, hc_sum, _, hy_other, hy_ord, hv_max, _, hsurp, _, hwalk_nz,
      hc_water, _, _, _, hefx_mk⟩
  let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
    if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
    else if r = 1 then (if k = 1 then d₁ else 0)
    else if r = 2 then (if k = 1 then d₂ else 0)
    else (if k = 1 then 0 else 0)
  let y : Fin 4 → Fin 3 → ℕ := fun i => y₀ (π i)
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 2 then c i else 0
  obtain ⟨s₀, hs₀⟩ : ∃ s : Fin 4, s = π.symm 0 := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁⟩ : ∃ s : Fin 4, s = π.symm 1 := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂⟩ : ∃ s : Fin 4, s = π.symm 2 := ⟨_, rfl⟩
  obtain ⟨u₃, hu₃⟩ : ∃ s : Fin 4, s = π.symm 3 := ⟨_, rfl⟩
  have hs01 : s₀ ≠ u₁ := by rw [hs₀, hu₁]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hs02 : s₀ ≠ u₂ := by rw [hs₀, hu₂]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hs03 : s₀ ≠ u₃ := by rw [hs₀, hu₃]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hu12 : u₁ ≠ u₂ := by rw [hu₁, hu₂]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hu13 : u₁ ≠ u₃ := by rw [hu₁, hu₃]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hu23 : u₂ ≠ u₃ := by rw [hu₂, hu₃]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hfin4 : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := fun r => by fin_cases r <;> simp
  have hcov : ∀ i : Fin 4, i = s₀ ∨ i = u₁ ∨ i = u₂ ∨ i = u₃ := by
    intro i
    rcases hfin4 (π i) with h | h | h | h
    · exact Or.inl (by rw [hs₀, ← h, Equiv.symm_apply_apply])
    · exact Or.inr (Or.inl (by rw [hu₁, ← h, Equiv.symm_apply_apply]))
    · exact Or.inr (Or.inr (Or.inl (by rw [hu₂, ← h, Equiv.symm_apply_apply])))
    · exact Or.inr (Or.inr (Or.inr (by rw [hu₃, ← h, Equiv.symm_apply_apply])))
  by_cases hs0_A : s₀ = 0 ∨ s₀ = 1
  · exact Or.inr ⟨s₀, u₁, u₂, u₃, hs01, hs02, hs03, hu12, hu13, hu23, Or.inl hs0_A⟩
  have hs0_B : s₀ = 2 ∨ s₀ = 3 := by
    rcases hfin4 s₀ with h | h | h | h
    · exact False.elim (hs0_A (Or.inl h))
    · exact False.elim (hs0_A (Or.inr h))
    · exact Or.inl h
    · exact Or.inr h
  have hy_s0 : y s₀ = fun k => if k = 0 then 1 else 0 := by
    ext k; rw [hs₀]; fin_cases k <;> simp [y, y₀]
  have hy_u1 : y u₁ = fun k => if k = 1 then d₁ else 0 := by
    ext k; rw [hu₁]; fin_cases k <;> simp [y, y₀]
  have hy_u2 : y u₂ = fun k => if k = 1 then d₂ else 0 := by
    ext k; rw [hu₂]; fin_cases k <;> simp [y, y₀]
  have hy_u3 : y u₃ = fun _ => 0 := by
    ext k; rw [hu₃]; fin_cases k <;> simp [y, y₀]
  have hv_s0 : ∀ r : Fin 4, typeVal (w r) (y s₀) * σ r = α r := by
    intro r; rw [typeVal_fin3, hy_s0]; simp [α]
  have hv_u1 : ∀ r : Fin 4, typeVal (w r) (y u₁) * σ r = (d₁ : ℤ) * β r := by
    intro r; rw [typeVal_fin3, hy_u1]; simp [β]; ring
  have hv_u2 : ∀ r : Fin 4, typeVal (w r) (y u₂) * σ r = (d₂ : ℤ) * β r := by
    intro r; rw [typeVal_fin3, hy_u2]; simp [β]; ring
  have hv_u3 : ∀ r : Fin 4, typeVal (w r) (y u₃) * σ r = 0 := by
    intro r; rw [typeVal_fin3, hy_u3]; simp
  have hy_other' : ∀ i : Fin 4, i ≠ s₀ → y i 0 = 0 ∧ y i 2 = 0 := by
    intro i hi; rw [hs₀] at hi; exact hy_other i hi
  have hu3_B : u₃ = 2 ∨ u₃ = 3 := by
    by_contra hnot
    have hu3_A : u₃ = 0 ∨ u₃ = 1 := by
      rcases hfin4 u₃ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hnot (Or.inl h))
      · exact False.elim (hnot (Or.inr h))
    have hβu3_gt : D < β u₃ := by rcases hu3_A with rfl | rfl <;> assumption
    obtain ⟨b, hb_B, hb_ne_s0⟩ : ∃ b : Fin 4, (b = 2 ∨ b = 3) ∧ b ≠ s₀ := by
      rcases hs0_B with rfl | rfl
      · exact ⟨3, Or.inr rfl, by decide⟩
      · exact ⟨2, Or.inl rfl, by decide⟩
    have hβb_lt : β b < D := by rcases hb_B with rfl | rfl <;> assumption
    have hb_ne_u3 : b ≠ u₃ := by
      rcases hb_B with rfl | rfl <;> rcases hu3_A with rfl | rfl <;> decide
    have hyb_pos : 1 ≤ y b 1 := by
      rcases hcov b with rfl | rfl | rfl | rfl
      · exact False.elim (hb_ne_s0 rfl)
      · rw [hy_u1]; simp; omega
      · rw [hy_u2]; simp; omega
      · exact False.elim (hb_ne_u3 rfl)
    have hord := hy_ord u₃ b (hs₀ ▸ Ne.symm hs03) (hs₀ ▸ hb_ne_s0) (by linarith)
    change y b 1 ≤ y u₃ 1 at hord
    simp [hy_u3] at hord; omega
  have hu12_A : (u₁ = 0 ∧ u₂ = 1) ∨ (u₁ = 1 ∧ u₂ = 0) := by
    have h0_ne_s0 : (0 : Fin 4) ≠ s₀ := by rcases hs0_B with rfl | rfl <;> decide
    have h0_ne_u3 : (0 : Fin 4) ≠ u₃ := by rcases hu3_B with rfl | rfl <;> decide
    have h1_ne_s0 : (1 : Fin 4) ≠ s₀ := by rcases hs0_B with rfl | rfl <;> decide
    have h1_ne_u3 : (1 : Fin 4) ≠ u₃ := by rcases hu3_B with rfl | rfl <;> decide
    have h0_12 : (0 : Fin 4) = u₁ ∨ (0 : Fin 4) = u₂ := by
      rcases hcov 0 with h | h | h | h
      · exact False.elim (h0_ne_s0 h)
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (h0_ne_u3 h)
    have h1_12 : (1 : Fin 4) = u₁ ∨ (1 : Fin 4) = u₂ := by
      rcases hcov 1 with h | h | h | h
      · exact False.elim (h1_ne_s0 h)
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (h1_ne_u3 h)
    rcases h0_12 with h0 | h0 <;> rcases h1_12 with h1 | h1
    · exact False.elim (absurd (h0.trans h1.symm) (by decide))
    · exact Or.inl ⟨h0.symm, h1.symm⟩
    · exact Or.inr ⟨h1.symm, h0.symm⟩
    · exact False.elim (absurd (h0.trans h1.symm) (by decide))
  have hβs0_lt : β s₀ < D := by rcases hs0_B with rfl | rfl <;> assumption
  have hβu3_lt : β u₃ < D := by rcases hu3_B with rfl | rfl <;> assumption
  have hβu1_gt : D < β u₁ := by rcases hu12_A with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hβu2_gt : D < β u₂ := by rcases hu12_A with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hdiff_β : ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁ := by
    by_cases hEq : d₁ = d₂
    · rw [hEq]; simp
    · have hlt : d₂ < d₁ := lt_of_le_of_ne hd_ord (Ne.symm hEq)
      have hβ21 : β u₂ ≤ β u₁ := by
        by_contra hgt; push Not at hgt
        have hord := hy_ord u₂ u₁ (hs₀ ▸ Ne.symm hs02) (hs₀ ▸ Ne.symm hs01) hgt
        change y u₁ 1 ≤ y u₂ 1 at hord
        rw [hy_u1, hy_u2] at hord; simp at hord; omega
      exact mul_le_mul_of_nonneg_left hβ21 (by omega)
  -- Welfare inequalities via `π.trans (ρ.trans π.symm)`:
  have hsum4 : ∀ f : Fin 4 → ℤ,
      ∑ i : Fin 4, f i = f s₀ + f u₁ + f u₂ + f u₃ := by
    intro f
    have hbij : Finset.univ.image (fun r : Fin 4 => π.symm r) = Finset.univ := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨π i, Equiv.symm_apply_apply π i⟩
    rw [← hbij, Finset.sum_image (fun _ _ _ _ h => π.symm.injective h), Fin.sum_univ_four,
      ← hs₀, ← hu₁, ← hu₂, ← hu₃]
  have hw_perm : ∀ ρ : Equiv.Perm (Fin 4),
      typeVal (w s₀) (y (π.symm (ρ 0))) * σ s₀ +
        typeVal (w u₁) (y (π.symm (ρ 1))) * σ u₁ +
        typeVal (w u₂) (y (π.symm (ρ 2))) * σ u₂ +
        typeVal (w u₃) (y (π.symm (ρ 3))) * σ u₃ ≤
      α s₀ + (d₁ : ℤ) * β u₁ + (d₂ : ℤ) * β u₂ := by
    intro ρ
    let τ : Equiv.Perm (Fin 4) := π.trans (ρ.trans π.symm)
    have hm := hv_max τ
    rw [hsum4 (fun i => typeVal (w i) (y (τ i)) * σ i),
        hsum4 (fun i => typeVal (w i) (y i) * σ i),
        hv_s0 s₀, hv_u1 u₁, hv_u2 u₂, hv_u3 u₃] at hm
    have h0 : τ s₀ = π.symm (ρ 0) := by simp [τ, hs₀]
    have h1 : τ u₁ = π.symm (ρ 1) := by simp [τ, hu₁]
    have h2 : τ u₂ = π.symm (ρ 2) := by simp [τ, hu₂]
    have h3 : τ u₃ = π.symm (ρ 3) := by simp [τ, hu₃]
    rw [h0, h1, h2, h3] at hm; linarith
  have hw_s0_u1 : α u₁ + (d₁ : ℤ) * β s₀ ≤ α s₀ + (d₁ : ℤ) * β u₁ := by
    have h := hw_perm (Equiv.swap 0 1)
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide,
      show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide,
      ← hs₀, ← hu₁, ← hu₂, ← hu₃, hv_u1 s₀, hv_s0 u₁, hv_u2 u₂, hv_u3 u₃] at h
    linarith
  have hw_s0_u2 : α u₂ + (d₂ : ℤ) * β s₀ ≤ α s₀ + (d₂ : ℤ) * β u₂ := by
    have h := hw_perm (Equiv.swap 0 2)
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 4) 2 1 = 1 by decide,
      show Equiv.swap (0 : Fin 4) 2 3 = 3 by decide,
      ← hs₀, ← hu₁, ← hu₂, ← hu₃, hv_u2 s₀, hv_u1 u₁, hv_s0 u₂, hv_u3 u₃] at h
    linarith
  have hw_s0_u3 : α u₃ ≤ α s₀ := by
    have h := hw_perm (Equiv.swap 0 3)
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 4) 3 1 = 1 by decide,
      show Equiv.swap (0 : Fin 4) 3 2 = 2 by decide,
      ← hs₀, ← hu₁, ← hu₂, ← hu₃, hv_u3 s₀, hv_u1 u₁, hv_u2 u₂, hv_s0 u₃] at h
    linarith
  have hw_cyc_s0_u2_u1 :
      α u₁ + (d₂ : ℤ) * β s₀ + ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ ≤ α s₀ + (d₁ : ℤ) * β u₁ := by
    let ρ : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
    have h := hw_perm ρ
    have h0 : ρ 0 = 2 := by decide
    have h1 : ρ 1 = 0 := by decide
    have h2 : ρ 2 = 1 := by decide
    have h3 : ρ 3 = 3 := by decide
    rw [h0, h1, h2, h3, ← hs₀, ← hu₁, ← hu₂, ← hu₃,
      hv_u2 s₀, hv_s0 u₁, hv_u1 u₂, hv_u3 u₃] at h
    linarith
  have hw_cyc_s0_u3_u2 : α u₂ + (d₂ : ℤ) * β u₃ ≤ α s₀ + (d₂ : ℤ) * β u₂ := by
    let ρ : Equiv.Perm (Fin 4) := (Equiv.swap 0 3).trans (Equiv.swap 0 2)
    have h := hw_perm ρ
    have h0 : ρ 0 = 3 := by decide
    have h1 : ρ 1 = 1 := by decide
    have h2 : ρ 2 = 0 := by decide
    have h3 : ρ 3 = 2 := by decide
    rw [h0, h1, h2, h3, ← hs₀, ← hu₁, ← hu₂, ← hu₃,
      hv_u3 s₀, hv_u1 u₁, hv_s0 u₂, hv_u2 u₃] at h
    linarith
  have hw_cyc_s0_u3_u1 : α u₁ + (d₁ : ℤ) * β u₃ ≤ α s₀ + (d₁ : ℤ) * β u₁ := by
    let ρ : Equiv.Perm (Fin 4) := (Equiv.swap 0 3).trans (Equiv.swap 0 1)
    have h := hw_perm ρ
    have h0 : ρ 0 = 3 := by decide
    have h1 : ρ 1 = 0 := by decide
    have h2 : ρ 2 = 2 := by decide
    have h3 : ρ 3 = 1 := by decide
    rw [h0, h1, h2, h3, ← hs₀, ← hu₁, ← hu₂, ← hu₃,
      hv_u3 s₀, hv_s0 u₁, hv_u2 u₂, hv_u1 u₃] at h
    linarith
  have hw_4cyc :
      α u₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ + (d₂ : ℤ) * β u₃ ≤ α s₀ + (d₁ : ℤ) * β u₁ := by
    let ρ : Equiv.Perm (Fin 4) :=
      ((Equiv.swap 0 3).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 1)
    have h := hw_perm ρ
    have h0 : ρ 0 = 3 := by decide
    have h1 : ρ 1 = 0 := by decide
    have h2 : ρ 2 = 1 := by decide
    have h3 : ρ 3 = 2 := by decide
    rw [h0, h1, h2, h3, ← hs₀, ← hu₁, ← hu₂, ← hu₃,
      hv_u3 s₀, hv_s0 u₁, hv_u1 u₂, hv_u2 u₃] at h
    linarith
  -- Construct unified Walrasian price lower-bound witness `Pstar ≤ P`:
  let ps0 : ℤ := α s₀
  let pu2 : ℤ :=
    min (min ((d₂ : ℤ) * β u₂) ((d₂ : ℤ) * β u₁))
      (min (ps0 + (d₂ : ℤ) * β u₂ - α u₂)
        (ps0 + (d₁ : ℤ) * β u₁ - α u₁ - ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂))
  let pu1 : ℤ :=
    min ((d₁ : ℤ) * β u₁)
      (min (ps0 + (d₁ : ℤ) * β u₁ - α u₁) (pu2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁))
  let Pstar : Fin 4 → ℤ := fun i =>
    if i = s₀ then ps0 else if i = u₁ then pu1 else if i = u₂ then pu2 else 0
  have hPstar_s0 : Pstar s₀ = ps0 := by simp [Pstar]
  have hPstar_u1 : Pstar u₁ = pu1 := by simp [Pstar, Ne.symm hs01]
  have hPstar_u2 : Pstar u₂ = pu2 := by simp [Pstar, Ne.symm hs02, Ne.symm hu12]
  have hPstar_u3 : Pstar u₃ = 0 := by simp [Pstar, Ne.symm hs03, Ne.symm hu13, Ne.symm hu23]
  have hpu2_1 : pu2 ≤ (d₂ : ℤ) * β u₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hpu2_2 : pu2 ≤ (d₂ : ℤ) * β u₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hpu2_3 : pu2 ≤ ps0 + (d₂ : ℤ) * β u₂ - α u₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hpu2_4 : pu2 ≤ ps0 + (d₁ : ℤ) * β u₁ - α u₁ - ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hpu1_1 : pu1 ≤ (d₁ : ℤ) * β u₁ := min_le_left _ _
  have hpu1_2 : pu1 ≤ ps0 + (d₁ : ℤ) * β u₁ - α u₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hpu1_3 : pu1 ≤ pu2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hs0_u2_le : (d₂ : ℤ) * β s₀ ≤ pu2 := by
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · dsimp [ps0]; linarith [hw_s0_u2]
    · dsimp [ps0]; linarith [hw_cyc_s0_u2_u1]
  have hs0_u1_le : (d₁ : ℤ) * β s₀ ≤ pu1 := by
    refine le_min ?_ (le_min ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · dsimp [ps0]; linarith [hw_s0_u1]
    · have hstep : ((d₁ : ℤ) - (d₂ : ℤ)) * β s₀ ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁ :=
        mul_le_mul_of_nonneg_left (by linarith) (by omega)
      linarith [hs0_u2_le, hstep]
  have hu3_u2_le : (d₂ : ℤ) * β u₃ ≤ pu2 := by
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · dsimp [ps0]; linarith [hw_cyc_s0_u3_u2]
    · dsimp [ps0]; linarith [hw_4cyc]
  have hu3_u1_le : (d₁ : ℤ) * β u₃ ≤ pu1 := by
    refine le_min ?_ (le_min ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · dsimp [ps0]; linarith [hw_cyc_s0_u3_u1]
    · have hstep : ((d₁ : ℤ) - (d₂ : ℤ)) * β u₃ ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁ :=
        mul_le_mul_of_nonneg_left (by linarith) (by omega)
      linarith [hu3_u2_le, hstep]
  have hu2_u1_le : pu2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ ≤ pu1 := by
    refine le_min ?_ (le_min ?_ ?_)
    · linarith [hpu2_2, hdiff_β]
    · linarith [hpu2_4]
    · linarith [hdiff_β]
  have hsurp_star : ∀ i : Fin 4, Pstar i ≤ typeVal (w i) (y i) * σ i := by
    intro i
    rcases hcov i with rfl | rfl | rfl | rfl
    · rw [hPstar_s0, hv_s0]
    · rw [hPstar_u1, hv_u1]; exact hpu1_1
    · rw [hPstar_u2, hv_u2]; exact hpu2_1
    · rw [hPstar_u3, hv_u3]
  have hwal_star : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i - Pstar j ≤ typeVal (w i) (y i) * σ i - Pstar i := by
    intro i j
    rcases hcov i with rfl | rfl | rfl | rfl <;> rcases hcov j with rfl | rfl | rfl | rfl
    · exact le_refl _
    · rw [hPstar_s0, hPstar_u1, hv_s0, hv_u1]; dsimp [ps0]; linarith [hs0_u1_le]
    · rw [hPstar_s0, hPstar_u2, hv_s0, hv_u2]; dsimp [ps0]; linarith [hs0_u2_le]
    · rw [hPstar_s0, hPstar_u3, hv_s0, hv_u3]; dsimp [ps0]; linarith
    · rw [hPstar_u1, hPstar_s0, hv_u1, hv_s0]; linarith [hpu1_2]
    · exact le_refl _
    · rw [hPstar_u1, hPstar_u2, hv_u1, hv_u2]; linarith [hpu1_3]
    · rw [hPstar_u1, hPstar_u3, hv_u1, hv_u3]; linarith [hpu1_1]
    · rw [hPstar_u2, hPstar_s0, hv_u2, hv_s0]; linarith [hpu2_3]
    · rw [hPstar_u2, hPstar_u1, hv_u2, hv_u1]; linarith [hu2_u1_le]
    · exact le_refl _
    · rw [hPstar_u2, hPstar_u3, hv_u2, hv_u3]; linarith [hpu2_1]
    · rw [hPstar_u3, hPstar_s0, hv_u3, hv_s0]; dsimp [ps0]; linarith [hw_s0_u3]
    · rw [hPstar_u3, hPstar_u1, hv_u3, hv_u1]; linarith [hu3_u1_le]
    · rw [hPstar_u3, hPstar_u2, hv_u3, hv_u2]; linarith [hu3_u2_le]
    · exact le_refl _
  have hPstar_le_P : ∀ i : Fin 4, Pstar i ≤ P i := by
    intro i
    rcases hwalk_nz i with ⟨ys, _, _, _, hcost⟩
    exact (le_sellerOptWalkCost_of_walrasian hsurp_star hwal_star ys i).trans hcost
  have hPs0_eq : P s₀ = α s₀ := by
    have h1 := hPstar_le_P s₀; rw [hPstar_s0] at h1
    have h2 := hsurp s₀; rw [hv_s0] at h2; dsimp [ps0] at h1; linarith
  have hPu3_0 : P u₃ = 0 := by
    have h1 := hPstar_le_P u₃; rw [hPstar_u3] at h1
    have h2 := hsurp u₃; rw [hv_u3] at h2; linarith
  -- Check if the two non-automatic `pu2` price-floor branches hold:
  by_cases hpf_fail :
      α s₀ + (d₂ : ℤ) * β u₂ - α u₂ < (d₂ : ℤ) * D ∨
      α s₀ + (d₁ : ℤ) * β u₁ - α u₁ - ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ < (d₂ : ℤ) * D
  · exact Or.inr ⟨s₀, u₁, u₂, u₃, hs01, hs02, hs03, hu12, hu13, hu23,
      Or.inr ⟨hs0_B, hu12_A, hu3_B, Or.inl hpf_fail⟩⟩
  push Not at hpf_fail
  have hPu2_floor : (d₂ : ℤ) * D ≤ P u₂ := by
    suffices h : (d₂ : ℤ) * D ≤ pu2 by linarith [hPstar_le_P u₂, hPstar_u2]
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (le_of_lt hβu2_gt) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (le_of_lt hβu1_gt) (Nat.cast_nonneg _)
    · dsimp [ps0]; exact hpf_fail.1
    · dsimp [ps0]; exact hpf_fail.2
  have hpu2_floor_raw : (d₂ : ℤ) * D ≤ pu2 := by
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (le_of_lt hβu2_gt) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (le_of_lt hβu1_gt) (Nat.cast_nonneg _)
    · dsimp [ps0]; exact hpf_fail.1
    · dsimp [ps0]; exact hpf_fail.2
  have hPu1_floor : (d₁ : ℤ) * D ≤ P u₁ := by
    suffices h : (d₁ : ℤ) * D ≤ pu1 by linarith [hPstar_le_P u₁, hPstar_u1]
    have hdiff_D : ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ :=
      mul_le_mul_of_nonneg_left (le_of_lt hβu2_gt) (by omega)
    have hdiff_D1 : ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁ :=
      mul_le_mul_of_nonneg_left (le_of_lt hβu1_gt) (by omega)
    refine le_min ?_ (le_min ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (le_of_lt hβu1_gt) (Nat.cast_nonneg _)
    · dsimp [ps0]; linarith [hpf_fail.2, hdiff_D]
    · linarith [hpu2_floor_raw, hdiff_D1]
  -- Check `c u₁ = 0` or `c u₂ = 0` envy obstructions:
  by_cases hobs1 : c u₁ = 0 ∧ ∃ i : Fin 4, i ≠ u₁ ∧
      (if i = s₀ then w s₀ 0 + (c s₀ : ℤ) * w s₀ 2
       else (if i = u₂ then (d₂ : ℤ) * w u₂ 1 else 0) + (c i : ℤ) * w i 2) <
        ((d₁ - 1 : ℕ) : ℤ) * w i 1
  · exact Or.inr ⟨s₀, u₁, u₂, u₃, hs01, hs02, hs03, hu12, hu13, hu23,
      Or.inr ⟨hs0_B, hu12_A, hu3_B, Or.inr ⟨c, hc_sum, Or.inl hobs1⟩⟩⟩
  by_cases hobs2 : c u₂ = 0 ∧ ∃ i : Fin 4, i ≠ u₂ ∧
      (if i = s₀ then w s₀ 0 + (c s₀ : ℤ) * w s₀ 2
       else (if i = u₁ then (d₁ : ℤ) * w u₁ 1 else 0) + (c i : ℤ) * w i 2) <
        ((d₂ - 1 : ℕ) : ℤ) * w i 1
  · exact Or.inr ⟨s₀, u₁, u₂, u₃, hs01, hs02, hs03, hu12, hu13, hu23,
      Or.inr ⟨hs0_B, hu12_A, hu3_B, Or.inr ⟨c, hc_sum, Or.inr hobs2⟩⟩⟩
  -- Otherwise `x` is unconditionally `IsTypeCountEFX0 w`!
  left
  refine ⟨x, hx_alloc, isTypeCountEFX0_of_b2_0ov hpos s₀ hy_s0 hy_other' hsurp hefx_mk
    (fun i hcs0 hwi02 => ?_) (fun j hjs0 hcj0 hyj1 => ?_)
    (fun i j his0 hjs0 hcj0 hyj1 => ?_) (fun i j hjs0 hcj hyj1 hwi12 => ?_)⟩
  · -- `k = 0`, `1 ≤ c s₀`, `w i 0 < w i 2`:
    by_cases hPs0_ge : D ≤ P s₀
    · exact Or.inl hPs0_ge
    · push Not at hPs0_ge
      right
      rcases hcov i with hi | hi | hi | hi
      · rw [hi, typeVal_fin3, hy_s0]; simp; linarith [hpos s₀ 0]
      · exfalso
        rw [hi] at hwi02
        let N₀ : Finset (Fin 4) :=
          Finset.univ.filter (fun l : Fin 4 => w l 1 < w l 0 ∧ w l 2 < w l 0)
        have hs0_not : s₀ ∉ N₀ := by
          intro hm; have h20 := (Finset.mem_filter.mp hm).2.2
          have : D < α s₀ := by rw [← hσD s₀]; exact mul_lt_mul_of_pos_right h20 (hσ_pos s₀)
          linarith [hPs0_eq]
        have hu3_not : u₃ ∉ N₀ := by
          intro hm; have h20 := (Finset.mem_filter.mp hm).2.2
          have : D < α u₃ := by rw [← hσD u₃]; exact mul_lt_mul_of_pos_right h20 (hσ_pos u₃)
          linarith [hPs0_eq, hw_s0_u3]
        have hu1_not : u₁ ∉ N₀ := by
          intro hm; linarith [(Finset.mem_filter.mp hm).2.2]
        have hsub : N₀ ⊆ {u₂} := by
          intro z hz
          rcases hcov z with hz' | hz' | hz' | hz'
          · rw [hz'] at hz; exact False.elim (hs0_not hz)
          · rw [hz'] at hz; exact False.elim (hu1_not hz)
          · rw [hz']; simp
          · rw [hz'] at hz; exact False.elim (hu3_not hz)
        have hle1 : N₀.card ≤ ({u₂} : Finset (Fin 4)).card := Finset.card_le_card hsub
        change 1 < N₀.card at hN₀
        simp at hle1; omega
      · exfalso
        rw [hi] at hwi02
        let N₀ : Finset (Fin 4) :=
          Finset.univ.filter (fun l : Fin 4 => w l 1 < w l 0 ∧ w l 2 < w l 0)
        have hs0_not : s₀ ∉ N₀ := by
          intro hm; have h20 := (Finset.mem_filter.mp hm).2.2
          have : D < α s₀ := by rw [← hσD s₀]; exact mul_lt_mul_of_pos_right h20 (hσ_pos s₀)
          linarith [hPs0_eq]
        have hu3_not : u₃ ∉ N₀ := by
          intro hm; have h20 := (Finset.mem_filter.mp hm).2.2
          have : D < α u₃ := by rw [← hσD u₃]; exact mul_lt_mul_of_pos_right h20 (hσ_pos u₃)
          linarith [hPs0_eq, hw_s0_u3]
        have hu2_not : u₂ ∉ N₀ := by
          intro hm; linarith [(Finset.mem_filter.mp hm).2.2]
        have hsub : N₀ ⊆ {u₁} := by
          intro z hz
          rcases hcov z with hz' | hz' | hz' | hz'
          · rw [hz'] at hz; exact False.elim (hs0_not hz)
          · rw [hz']; simp
          · rw [hz'] at hz; exact False.elim (hu2_not hz)
          · rw [hz'] at hz; exact False.elim (hu3_not hz)
        have hle1 : N₀.card ≤ ({u₁} : Finset (Fin 4)).card := Finset.card_le_card hsub
        change 1 < N₀.card at hN₀
        simp at hle1; omega
      · rw [hi]
        have hw_step := hc_water u₃ s₀ hcs0
        rw [hPu3_0, hPs0_eq, zero_add] at hw_step
        have hα_pos : 0 < α s₀ := mul_pos (hpos s₀ 0) (hσ_pos s₀)
        have hcast : ((c s₀ - 1 : ℕ) : ℤ) = (c s₀ : ℤ) - 1 := by omega
        rw [hcast] at hw_step
        have hlt : ((c s₀ : ℤ) - 1) * D < (c u₃ : ℤ) * D := by linarith
        have hlt' : (c s₀ : ℤ) - 1 < (c u₃ : ℤ) := lt_of_mul_lt_mul_right hlt (le_of_lt hD_pos)
        have hcs0_le : (c s₀ : ℤ) ≤ (c u₃ : ℤ) := by omega
        rw [typeVal_fin3, hy_u3]; simp
        exact mul_le_mul_of_nonneg_right hcs0_le (le_of_lt (hpos u₃ 2))
  · -- `k = 1`, `c j = 0`, `i = s₀`:
    rcases hcov j with hj | hj | hj | hj
    · exact False.elim (hjs0 hj)
    · by_contra hgt; push Not at hgt
      rw [hj, hy_u1] at hgt; rw [hj] at hcj0; simp only [↓reduceIte] at hgt
      exact hobs1 ⟨hcj0, s₀, hs01, by simpa using hgt⟩
    · by_contra hgt; push Not at hgt
      rw [hj, hy_u2] at hgt; rw [hj] at hcj0; simp only [↓reduceIte] at hgt
      exact hobs2 ⟨hcj0, s₀, hs02, by simpa using hgt⟩
    · exfalso; rw [hj] at hyj1; simp [hy_u3] at hyj1
  · -- `k = 1`, `c j = 0`, `i ≠ s₀`:
    rcases hcov j with hj | hj | hj | hj
    · exact False.elim (hjs0 hj)
    · rw [hj] at hcj0 ⊢
      by_cases hi : i = u₁
      · rw [hi, hy_u1]; simp only [↓reduceIte]
        have hm : ((d₁ - 1 : ℕ) : ℤ) * w u₁ 1 ≤ (d₁ : ℤ) * w u₁ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos u₁ 1))
        have hnn : 0 ≤ (c u₁ : ℤ) * w u₁ 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u₁ 2))
        linarith
      · by_contra hgt; push Not at hgt
        rw [hy_u1] at hgt; simp only [↓reduceIte] at hgt
        refine hobs1 ⟨hcj0, i, hi, ?_⟩
        simp only [his0, ↓reduceIte]
        rcases hcov i with hi' | hi' | hi' | hi'
        · exact False.elim (his0 hi')
        · exact False.elim (hi hi')
        · rw [hi'] at hgt ⊢; rw [hy_u2] at hgt; simpa using hgt
        · rw [hi'] at hgt ⊢; rw [hy_u3] at hgt; simpa [Ne.symm hu23] using hgt
    · rw [hj] at hcj0 ⊢
      by_cases hi : i = u₂
      · rw [hi, hy_u2]; simp only [↓reduceIte]
        have hm : ((d₂ - 1 : ℕ) : ℤ) * w u₂ 1 ≤ (d₂ : ℤ) * w u₂ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos u₂ 1))
        have hnn : 0 ≤ (c u₂ : ℤ) * w u₂ 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u₂ 2))
        linarith
      · by_contra hgt; push Not at hgt
        rw [hy_u2] at hgt; simp only [↓reduceIte] at hgt
        refine hobs2 ⟨hcj0, i, hi, ?_⟩
        simp only [his0, ↓reduceIte]
        rcases hcov i with hi' | hi' | hi' | hi'
        · exact False.elim (his0 hi')
        · rw [hi'] at hgt ⊢; rw [hy_u1] at hgt; simpa using hgt
        · exact False.elim (hi hi')
        · rw [hi'] at hgt ⊢; rw [hy_u3] at hgt; simpa [Ne.symm hu13] using hgt
    · exfalso; rw [hj] at hyj1; simp [hy_u3] at hyj1
  · -- `k = 1`, `1 ≤ c j`, `w i 1 < w i 2`: price floor `(y j 1 : ℤ) * D ≤ P j` discharges `Or.inl`!
    left
    have hβ_lt : w i 1 * σ i < D := by
      rw [← hσD i]; exact mul_lt_mul_of_pos_right hwi12 (hσ_pos i)
    have hmul : ((y j 1 - 1 : ℕ) : ℤ) * (w i 1 * σ i) ≤ ((y j 1 - 1 : ℕ) : ℤ) * D :=
      mul_le_mul_of_nonneg_left (le_of_lt hβ_lt) (Nat.cast_nonneg _)
    have hcast : ((y j 1 - 1 : ℕ) : ℤ) * D + D = (y j 1 : ℤ) * D := by
      have : ((y j 1 - 1 : ℕ) : ℤ) = (y j 1 : ℤ) - 1 := by omega
      rw [this]; ring
    have hPj : (y j 1 : ℤ) * D ≤ P j := by
      rcases hcov j with hj | hj | hj | hj
      · exact False.elim (hjs0 hj)
      · rw [hj, hy_u1]; simpa using hPu1_floor
      · rw [hj, hy_u2]; simpa using hPu2_floor
      · exfalso; rw [hj] at hyj1; simp [hy_u3] at hyj1
    have hsi := hsurp i
    change ((y j 1 - 1 : ℕ) : ℤ) * w i 1 * σ i + D ≤
      P j + (typeVal (w i) (y i) * σ i - P i)
    linarith

end OneZeroComplete

end TruthMines.AdditiveEFX
