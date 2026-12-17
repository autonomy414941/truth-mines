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

lemma beta_sorted_ab_structure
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
lemma exists_one_zero_of_swap12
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
theorem b2_sing_efx0_or_cj0_obs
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

/-- Helper bounding `(b, a₁, a₂)` welfare strictly below `α s₀ + d₁ * β a' + d₂ * D` whenever
`s₀ ∈ {0, 1}` maximizes two-slot `(d₁, d₂, 0)` base welfare on a `|A| = 2` profile. -/
private lemma two_slot_s0A_welfare_lt
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    {d₁ d₂ : ℕ} (hd₂_pos : 1 ≤ d₂) (hd_ord : d₂ ≤ d₁)
    {π : Equiv.Perm (Fin 4)}
    (hv_max : ∀ τ : Equiv.Perm (Fin 4),
      ∑ i : Fin 4,
        typeVal (w i)
          ((fun r k =>
            if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
            else if r = 1 then (if k = 1 then d₁ else 0)
            else if r = 2 then (if k = 1 then d₂ else 0)
            else (if k = 1 then 0 else 0)) (π (τ i))) *
          (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) ≤
      ∑ i : Fin 4,
        typeVal (w i)
          ((fun r k =>
            if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
            else if r = 1 then (if k = 1 then d₁ else 0)
            else if r = 2 then (if k = 1 then d₂ else 0)
            else (if k = 1 then 0 else 0)) (π i)) *
          (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2))
    {s₀ : Fin 4} (hs₀ : s₀ = π.symm 0) (hs0_A : s₀ = 0 ∨ s₀ = 1)
    {b a₁ a₂ : Fin 4} (hb : b = 2 ∨ b = 3)
    (ha : (a₁ = 0 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₂ = 0)) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    w b 0 * σ b + (d₁ : ℤ) * (w a₁ 1 * σ a₁) + (d₂ : ℤ) * (w a₂ 1 * σ a₂) <
      w s₀ 0 * σ s₀ +
        (d₁ : ℤ) * (w (if s₀ = 0 then 1 else 0) 1 * σ (if s₀ = 0 then 1 else 0)) +
        (d₂ : ℤ) * D := by
  intro σ D
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let β : Fin 4 → ℤ := fun i => w i 1 * σ i
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  have hβ0 : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1 : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  have hβ2 : β 2 < D := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2B (hσ_pos 2)
  have hβ3 : β 3 < D := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3B (hσ_pos 3)
  let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
    if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
    else if r = 1 then (if k = 1 then d₁ else 0)
    else if r = 2 then (if k = 1 then d₂ else 0)
    else (if k = 1 then 0 else 0)
  let y : Fin 4 → Fin 3 → ℕ := fun i => y₀ (π i)
  obtain ⟨u₁, hu₁⟩ : ∃ s : Fin 4, s = π.symm 1 := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂⟩ : ∃ s : Fin 4, s = π.symm 2 := ⟨_, rfl⟩
  obtain ⟨u₃, hu₃⟩ : ∃ s : Fin 4, s = π.symm 3 := ⟨_, rfl⟩
  have hs01 : s₀ ≠ u₁ := by rw [hs₀, hu₁]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hs02 : s₀ ≠ u₂ := by rw [hs₀, hu₂]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hu12 : u₁ ≠ u₂ := by rw [hu₁, hu₂]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hv_s0 : ∀ r : Fin 4, typeVal (w r) (y s₀) * σ r = α r := by
    intro r; rw [typeVal_fin3]; simp [y, y₀, hs₀, α]
  have hv_u1 : ∀ r : Fin 4, typeVal (w r) (y u₁) * σ r = (d₁ : ℤ) * β r := by
    intro r; rw [typeVal_fin3]; simp [y, y₀, hu₁, β]; ring
  have hv_u2 : ∀ r : Fin 4, typeVal (w r) (y u₂) * σ r = (d₂ : ℤ) * β r := by
    intro r; rw [typeVal_fin3]; simp [y, y₀, hu₂, β]; ring
  have hv_u3 : ∀ r : Fin 4, typeVal (w r) (y u₃) * σ r = 0 := by
    intro r; rw [typeVal_fin3]; simp [y, y₀, hu₃]
  have hsum4 : ∀ f : Fin 4 → ℤ, ∑ i : Fin 4, f i = f s₀ + f u₁ + f u₂ + f u₃ := by
    intro f
    have hbij : Finset.univ.image (fun r : Fin 4 => π.symm r) = Finset.univ := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨π i, Equiv.symm_apply_apply π i⟩
    rw [← hbij, Finset.sum_image (fun _ _ _ _ h => π.symm.injective h), Fin.sum_univ_four,
      ← hs₀, ← hu₁, ← hu₂, ← hu₃]
  let b' : Fin 4 := if b = 2 then 3 else 2
  let g : Fin 4 → Fin 4 := fun r =>
    if r = 0 then b else if r = 1 then a₁ else if r = 2 then a₂ else b'
  have hg_inj : Function.Injective g := by
    rcases hb with rfl | rfl <;> rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (intro x₁ x₂ hEq; fin_cases x₁ <;> fin_cases x₂ <;> simp [g, b'] at hEq <;> rfl)
  let γ : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  let τ : Equiv.Perm (Fin 4) := γ.symm.trans π.symm
  have hτb : τ b = s₀ := by
    have h0 : γ 0 = b := rfl
    rw [← h0]; simp [τ, hs₀]
  have hτ1 : τ a₁ = u₁ := by
    have h1 : γ 1 = a₁ := rfl
    rw [← h1]; simp [τ, hu₁]
  have hτ2 : τ a₂ = u₂ := by
    have h2 : γ 2 = a₂ := rfl
    rw [← h2]; simp [τ, hu₂]
  have hτb' : τ b' = u₃ := by
    have h3 : γ 3 = b' := rfl
    rw [← h3]; simp [τ, hu₃]
  have hsum_g : ∀ f : Fin 4 → ℤ, ∑ i : Fin 4, f i = f b + f a₁ + f a₂ + f b' := by
    intro f
    have hbij : Finset.univ.image γ = Finset.univ := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨γ.symm i, γ.apply_symm_apply i⟩
    rw [← hbij, Finset.sum_image (fun _ _ _ _ h => γ.injective h), Fin.sum_univ_four]
    rfl
  have hm : ∑ i : Fin 4, typeVal (w i) (y (τ i)) * σ i ≤ ∑ i : Fin 4, typeVal (w i) (y i) * σ i :=
    hv_max τ
  rw [hsum_g (fun i => typeVal (w i) (y (τ i)) * σ i),
      hsum4 (fun i => typeVal (w i) (y i) * σ i),
      hτb, hτ1, hτ2, hτb',
      hv_s0 b, hv_u1 a₁, hv_u2 a₂, hv_u3 b',
      hv_s0 s₀, hv_u1 u₁, hv_u2 u₂, hv_u3 u₃] at hm
  let a' : Fin 4 := if s₀ = 0 then 1 else 0
  have ha'_A : a' = 0 ∨ a' = 1 := by dsimp [a']; split_ifs <;> simp
  have hβa'_gt : D < β a' := by rcases ha'_A with h | h <;> rw [h] <;> assumption
  have hu_le : ∀ u : Fin 4, u ≠ s₀ → u = a' ∨ β u < D := by
    intro u hu
    have hfin4 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by fin_cases u <;> simp
    rcases hfin4 with h | h | h | h
    · rcases hs0_A with hs | hs
      · exact False.elim (hu (h.trans hs.symm))
      · left; dsimp [a']; rw [hs]; simp [h]
    · rcases hs0_A with hs | hs
      · left; dsimp [a']; rw [hs]; simp [h]
      · exact False.elim (hu (h.trans hs.symm))
    · right; rw [h]; exact hβ2
    · right; rw [h]; exact hβ3
  have hd₂_pos_z : (0 : ℤ) < (d₂ : ℤ) := by omega
  have hup_strict : (d₁ : ℤ) * β u₁ + (d₂ : ℤ) * β u₂ < (d₁ : ℤ) * β a' + (d₂ : ℤ) * D := by
    rcases hu_le u₂ (Ne.symm hs02) with hu2_eq | hu2_lt
    · have hu1_ne_a' : u₁ ≠ a' := fun h => hu12 (h.trans hu2_eq.symm)
      rcases hu_le u₁ (Ne.symm hs01) with hu1_eq | hu1_lt
      · exact False.elim (hu1_ne_a' hu1_eq)
      · rw [hu2_eq]
        have h1 : ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁ ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β a' :=
          mul_le_mul_of_nonneg_left (by linarith) (by omega)
        have h2 : (d₂ : ℤ) * β u₁ < (d₂ : ℤ) * D := mul_lt_mul_of_pos_left hu1_lt hd₂_pos_z
        linarith
    · have hu1_β_le : β u₁ ≤ β a' := by
        rcases hu_le u₁ (Ne.symm hs01) with hu1_eq | hu1_lt
        · rw [hu1_eq]
        · linarith
      have h1 : (d₁ : ℤ) * β u₁ ≤ (d₁ : ℤ) * β a' :=
        mul_le_mul_of_nonneg_left hu1_β_le (Nat.cast_nonneg _)
      have h2 : (d₂ : ℤ) * β u₂ < (d₂ : ℤ) * D := mul_lt_mul_of_pos_left hu2_lt hd₂_pos_z
      linarith
  change α b + (d₁ : ℤ) * β a₁ + (d₂ : ℤ) * β a₂ < α s₀ + (d₁ : ℤ) * β a' + (d₂ : ℤ) * D
  linarith

/-- Supply-cap bounds under `c u₁ = 0` or `c u₂ = 0` envy on a two-slot `(d₁, d₂, 0)` `s₀ ∈ B`
water-filling state (`P s₀ = α s₀`, `P u₃ = 0`, `d₂ * D ≤ P u₂ ≤ P u₁`):
1. if `c u₁ = 0`, someone envies `(0, d₁ - 1, 0)`, and `d₁ ≤ d₂ + 1`, then `M₂ + 1 ≤ M₁`;
2. if `c u₂ = 0` and someone envies `(0, d₂ - 1, 0)`, then `M₂ + 2 ≤ 2 * d₂`. -/
private lemma two_slot_s0B_c_zero_bounds
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ M₂ d₁ d₂ : ℕ} (hd_ord : d₂ ≤ d₁) (hd_sum : d₁ + d₂ = M₁)
    {s₀ u₁ u₂ u₃ : Fin 4}
    (hs01 : s₀ ≠ u₁) (hs02 : s₀ ≠ u₂) (hs03 : s₀ ≠ u₃)
    (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (hcov : ∀ i : Fin 4, i = s₀ ∨ i = u₁ ∨ i = u₂ ∨ i = u₃)
    (hβs0_lt : w s₀ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2) < ∏ l : Fin 4, w l 2)
    (hβu3_lt : w u₃ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase u₃, w l 2) < ∏ l : Fin 4, w l 2)
    {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hc_sum4 : c s₀ + c u₁ + c u₂ + c u₃ = M₂)
    (hc_water : ∀ a b : Fin 4, 1 ≤ c b →
      P b + ((c b - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 2) ≤ P a + (c a : ℤ) * (∏ l : Fin 4, w l 2))
    (hPs0_eq : P s₀ = w s₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2))
    (hPu3_0 : P u₃ = 0)
    (hPu2_floor : (d₂ : ℤ) * (∏ l : Fin 4, w l 2) ≤ P u₂)
    (hPu2_le_Pu1 : P u₂ ≤ P u₁) :
    ((c u₁ = 0 ∧ ∃ i : Fin 4, i ≠ u₁ ∧
        (if i = s₀ then w s₀ 0 + (c s₀ : ℤ) * w s₀ 2
         else (if i = u₂ then (d₂ : ℤ) * w u₂ 1 else 0) + (c i : ℤ) * w i 2) <
          ((d₁ - 1 : ℕ) : ℤ) * w i 1) →
      d₁ ≤ d₂ + 1 → M₂ + 1 ≤ M₁) ∧
    ((c u₂ = 0 ∧ ∃ i : Fin 4, i ≠ u₂ ∧
        (if i = s₀ then w s₀ 0 + (c s₀ : ℤ) * w s₀ 2
         else (if i = u₁ then (d₁ : ℤ) * w u₁ 1 else 0) + (c i : ℤ) * w i 2) <
          ((d₂ - 1 : ℕ) : ℤ) * w i 1) →
      M₂ + 2 ≤ 2 * d₂) := by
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
  have hB_env_bound : ∀ d : ℕ,
      ((w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d - 1 : ℕ) : ℤ) * w s₀ 1) ∨
       ((c u₃ : ℤ) * w u₃ 2 < ((d - 1 : ℕ) : ℤ) * w u₃ 1)) →
      2 ≤ d ∧ c s₀ + 2 ≤ d ∧ c u₃ + 1 ≤ d := by
    intro d hdisj
    have hαs0_pos : 0 < α s₀ := mul_pos (hpos s₀ 0) (hσ_pos s₀)
    rcases hdisj with hs | hu
    · have hd_ge2 : 2 ≤ d := by
        by_contra hlt; have hd1_0 : d - 1 = 0 := by omega
        rw [hd1_0] at hs; simp at hs
        linarith [hpos s₀ 0, mul_nonneg (Nat.cast_nonneg (c s₀)) (le_of_lt (hpos s₀ 2))]
      have hdm1_pos : (0 : ℤ) < ((d - 1 : ℕ) : ℤ) := by omega
      have hmul := mul_lt_mul_of_pos_right hs (hσ_pos s₀)
      have h1 : α s₀ + (c s₀ : ℤ) * D < ((d - 1 : ℕ) : ℤ) * β s₀ := by
        calc α s₀ + (c s₀ : ℤ) * D
            = (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2) * σ s₀ := by
                dsimp [α]; rw [add_mul, mul_assoc, hσD s₀]
          _ < (((d - 1 : ℕ) : ℤ) * w s₀ 1) * σ s₀ := hmul
          _ = ((d - 1 : ℕ) : ℤ) * β s₀ := by dsimp [β]; ring
      have h2 : ((d - 1 : ℕ) : ℤ) * β s₀ < ((d - 1 : ℕ) : ℤ) * D :=
        mul_lt_mul_of_pos_left hβs0_lt hdm1_pos
      have hcs0_lt : (c s₀ : ℤ) * D < ((d - 1 : ℕ) : ℤ) * D := by linarith
      have hcs0_le : (c s₀ : ℤ) < ((d - 1 : ℕ) : ℤ) :=
        lt_of_mul_lt_mul_right hcs0_lt (le_of_lt hD_pos)
      have hcu3_le : c u₃ + 1 ≤ d := by
        by_cases h0 : c u₃ = 0
        · omega
        · have hw := hc_water s₀ u₃ (by omega)
          change P u₃ + ((c u₃ - 1 : ℕ) : ℤ) * D ≤ P s₀ + (c s₀ : ℤ) * D at hw
          rw [hPu3_0, hPs0_eq, zero_add] at hw
          change ((c u₃ - 1 : ℕ) : ℤ) * D ≤ α s₀ + (c s₀ : ℤ) * D at hw
          have hlt' : ((c u₃ - 1 : ℕ) : ℤ) * D < ((d - 1 : ℕ) : ℤ) * D := by linarith
          have : ((c u₃ - 1 : ℕ) : ℤ) < ((d - 1 : ℕ) : ℤ) :=
            lt_of_mul_lt_mul_right hlt' (le_of_lt hD_pos)
          omega
      exact ⟨hd_ge2, by omega, hcu3_le⟩
    · have hd_ge2 : 2 ≤ d := by
        by_contra hlt; have hd1_0 : d - 1 = 0 := by omega
        rw [hd1_0] at hu; simp at hu
        linarith [mul_nonneg (Nat.cast_nonneg (c u₃)) (le_of_lt (hpos u₃ 2))]
      have hdm1_pos : (0 : ℤ) < ((d - 1 : ℕ) : ℤ) := by omega
      have hmul := mul_lt_mul_of_pos_right hu (hσ_pos u₃)
      have h1 : (c u₃ : ℤ) * D < ((d - 1 : ℕ) : ℤ) * β u₃ := by
        calc (c u₃ : ℤ) * D = ((c u₃ : ℤ) * w u₃ 2) * σ u₃ := by rw [mul_assoc, hσD u₃]
          _ < (((d - 1 : ℕ) : ℤ) * w u₃ 1) * σ u₃ := hmul
          _ = ((d - 1 : ℕ) : ℤ) * β u₃ := by dsimp [β]; ring
      have h2 : ((d - 1 : ℕ) : ℤ) * β u₃ < ((d - 1 : ℕ) : ℤ) * D :=
        mul_lt_mul_of_pos_left hβu3_lt hdm1_pos
      have hcu3_lt : (c u₃ : ℤ) < ((d - 1 : ℕ) : ℤ) :=
        lt_of_mul_lt_mul_right (by linarith) (le_of_lt hD_pos)
      have hcs0_le : c s₀ ≤ c u₃ := by
        by_cases h0 : c s₀ = 0
        · omega
        · have hw := hc_water u₃ s₀ (by omega)
          change P s₀ + ((c s₀ - 1 : ℕ) : ℤ) * D ≤ P u₃ + (c u₃ : ℤ) * D at hw
          rw [hPu3_0, hPs0_eq, zero_add] at hw
          change α s₀ + ((c s₀ - 1 : ℕ) : ℤ) * D ≤ (c u₃ : ℤ) * D at hw
          have hlt' : ((c s₀ - 1 : ℕ) : ℤ) * D < (c u₃ : ℤ) * D := by linarith
          have : ((c s₀ - 1 : ℕ) : ℤ) < (c u₃ : ℤ) :=
            lt_of_mul_lt_mul_right hlt' (le_of_lt hD_pos)
          omega
      exact ⟨hd_ge2, by omega, by omega⟩
  constructor
  · rintro ⟨hcu1_0, i, hiu1, henv⟩ hd_pair
    have hi_B : (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1) ∨
        ((c u₃ : ℤ) * w u₃ 2 < ((d₁ - 1 : ℕ) : ℤ) * w u₃ 1) := by
      rcases hcov i with hi | hi | hi | hi
      · rw [hi] at henv; simp only [↓reduceIte] at henv; exact Or.inl henv
      · exact False.elim (hiu1 hi)
      · exfalso; rw [hi] at henv
        simp only [Ne.symm hs02, ↓reduceIte] at henv
        have hm : ((d₁ - 1 : ℕ) : ℤ) * w u₂ 1 ≤ (d₂ : ℤ) * w u₂ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos u₂ 1))
        have hnn : 0 ≤ (c u₂ : ℤ) * w u₂ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u₂ 2))
        linarith
      · rw [hi] at henv
        simp only [Ne.symm hs03, Ne.symm hu23, ↓reduceIte, zero_add] at henv
        exact Or.inr henv
    rcases hB_env_bound d₁ hi_B with ⟨_, hcs0_bd, hcu3_bd⟩
    have hcu2_bd : c u₂ ≤ 1 := by
      by_cases h0 : c u₂ = 0
      · omega
      · have hw := hc_water u₃ u₂ (by omega)
        change P u₂ + ((c u₂ - 1 : ℕ) : ℤ) * D ≤ P u₃ + (c u₃ : ℤ) * D at hw
        rw [hPu3_0, zero_add] at hw
        have hd_le : (c u₃ : ℤ) * D ≤ (d₂ : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        have hfl : (d₂ : ℤ) * D ≤ P u₂ := hPu2_floor
        have hle0 : ((c u₂ - 1 : ℕ) : ℤ) * D ≤ 0 * D := by linarith
        have : ((c u₂ - 1 : ℕ) : ℤ) ≤ 0 := le_of_mul_le_mul_right hle0 hD_pos
        omega
    omega
  · rintro ⟨hcu2_0, i, hiu2, henv⟩
    have hi_B : (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₂ - 1 : ℕ) : ℤ) * w s₀ 1) ∨
        ((c u₃ : ℤ) * w u₃ 2 < ((d₂ - 1 : ℕ) : ℤ) * w u₃ 1) := by
      rcases hcov i with hi | hi | hi | hi
      · rw [hi] at henv; simp only [↓reduceIte] at henv; exact Or.inl henv
      · exfalso; rw [hi] at henv
        simp only [Ne.symm hs01, ↓reduceIte] at henv
        have hm : ((d₂ - 1 : ℕ) : ℤ) * w u₁ 1 ≤ (d₁ : ℤ) * w u₁ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos u₁ 1))
        have hnn : 0 ≤ (c u₁ : ℤ) * w u₁ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u₁ 2))
        linarith
      · exact False.elim (hiu2 hi)
      · rw [hi] at henv
        simp only [Ne.symm hs03, Ne.symm hu13, ↓reduceIte, zero_add] at henv
        exact Or.inr henv
    rcases hB_env_bound d₂ hi_B with ⟨_, hcs0_bd, hcu3_bd⟩
    have hcu1_bd : c u₁ ≤ 1 := by
      by_cases h0 : c u₁ = 0
      · omega
      · have hw := hc_water u₂ u₁ (by omega)
        change P u₁ + ((c u₁ - 1 : ℕ) : ℤ) * D ≤ P u₂ + (c u₂ : ℤ) * D at hw
        rw [hcu2_0] at hw; simp only [Nat.cast_zero, zero_mul, add_zero] at hw
        have hle0 : ((c u₁ - 1 : ℕ) : ℤ) * D ≤ 0 * D := by linarith
        have : ((c u₁ - 1 : ℕ) : ℤ) ≤ 0 := le_of_mul_le_mul_right hle0 hD_pos
        omega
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
private theorem b2_two_slot_s0B_of_witness
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    {M₁ d₁ d₂ : ℕ} (hd₂_pos : 1 ≤ d₂) (hd_ord : d₂ ≤ d₁) (hd_sum : d₁ + d₂ = M₁) (M₂ : ℕ)
    (π : Equiv.Perm (Fin 4)) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ)
    (hc_sum : ∑ i : Fin 4, c i = M₂)
    (hy_other :
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      ∀ i : Fin 4, i ≠ π.symm 0 → y₀ (π i) 0 = 0 ∧ y₀ (π i) 2 = 0)
    (hy_ord :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      ∀ i j : Fin 4, i ≠ π.symm 0 → j ≠ π.symm 0 →
        w j 1 * σ j < w i 1 * σ i → y₀ (π j) 1 ≤ y₀ (π i) 1)
    (hv_max :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      ∀ τ : Equiv.Perm (Fin 4),
        (∑ i : Fin 4, typeVal (w i) (y₀ (π (τ i))) * σ i) ≤
          ∑ i : Fin 4, typeVal (w i) (y₀ (π i)) * σ i)
    (hwal :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      ∀ i j : Fin 4, typeVal (w i) (y₀ (π j)) * σ i - P j ≤ typeVal (w i) (y₀ (π i)) * σ i - P i)
    (hsurp :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      ∀ i : Fin 4, P i ≤ typeVal (w i) (y₀ (π i)) * σ i)
    (hwalk_nz :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      ∀ i : Fin 4, ∃ ys : List (Fin 4), ys.Nodup ∧ i ∉ ys ∧
        (∀ u ∈ ys, ¬(∀ l : Fin 4, typeVal (w l) (y₀ (π u)) * σ l = 0)) ∧
        sellerOptWalkCost (fun r l => typeVal (w r) (y₀ (π l)) * σ r) ys i ≤ P i)
    (hc_water :
      let D : ℤ := ∏ l : Fin 4, w l 2
      ∀ i j : Fin 4, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D)
    (hefx_mk :
      let D : ℤ := ∏ l : Fin 4, w l 2
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      (∀ i j : Fin 4, ∀ k : Fin 3,
          (c j = 0 → 1 ≤ y₀ (π j) k →
            typeVal (w i) (y₀ (π j)) - w i k ≤
              typeVal (w i) (fun r => y₀ (π i) r + if r = 2 then c i else 0)) ∧
          (1 ≤ c j → k ≠ 2 → 1 ≤ y₀ (π j) k →
            w i 2 ≤ w i k ∨
            (typeVal (w i) (y₀ (π j)) - w i k) * σ i + D ≤
              P j + (typeVal (w i) (y₀ (π i)) * σ i - P i) ∨
            typeVal (w i) (fun r => y₀ (π j) r + if r = 2 then c j else 0) - w i k ≤
              typeVal (w i) (fun r => y₀ (π i) r + if r = 2 then c i else 0))) →
        IsTypeCountEFX0 w (fun i k => y₀ (π i) k + if k = 2 then c i else 0)) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
      if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
      else if r = 1 then (if k = 1 then d₁ else 0)
      else if r = 2 then (if k = 1 then d₂ else 0)
      else (if k = 1 then 0 else 0)
    IsTypeCountEFX0 w (fun i k => y₀ (π i) k + if k = 2 then c i else 0) ∨
    (∃ (s₀ u₁ u₂ u₃ : Fin 4),
      s₀ = π.symm 0 ∧
      s₀ ≠ u₁ ∧ s₀ ≠ u₂ ∧ s₀ ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      (((s₀ = 0 ∨ s₀ = 1) ∧
        ∀ (b a₁ a₂ : Fin 4), (b = 2 ∨ b = 3) → ((a₁ = 0 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₂ = 0)) →
          w b 0 * σ b + (d₁ : ℤ) * (w a₁ 1 * σ a₁) + (d₂ : ℤ) * (w a₂ 1 * σ a₂) <
            w s₀ 0 * σ s₀ +
              (d₁ : ℤ) * (w (if s₀ = 0 then 1 else 0) 1 * σ (if s₀ = 0 then 1 else 0)) +
              (d₂ : ℤ) * D) ∨
       ((s₀ = 2 ∨ s₀ = 3) ∧
        ((u₁ = 0 ∧ u₂ = 1) ∨ (u₁ = 1 ∧ u₂ = 0)) ∧
        (u₃ = 2 ∨ u₃ = 3) ∧
        w u₃ 0 * σ u₃ ≤ w s₀ 0 * σ s₀ ∧
        ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂) ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₁ 1 * σ u₁) ∧
        ((w s₀ 0 * σ s₀ + (d₂ : ℤ) * (w u₂ 1 * σ u₂) - w u₂ 0 * σ u₂ < (d₂ : ℤ) * D ∨
          w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w u₁ 1 * σ u₁) - w u₁ 0 * σ u₁ -
            ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂) < (d₂ : ℤ) * D) ∨
         (∃ c' : Fin 4 → ℕ, (∑ i : Fin 4, c' i = M₂) ∧
           (((d₁ ≤ d₂ + 1 → M₂ + 1 ≤ M₁) ∧ c' u₁ = 0 ∧ ∃ i : Fin 4, i ≠ u₁ ∧
              (if i = s₀ then w s₀ 0 + (c' s₀ : ℤ) * w s₀ 2
               else (if i = u₂ then (d₂ : ℤ) * w u₂ 1 else 0) + (c' i : ℤ) * w i 2) <
                ((d₁ - 1 : ℕ) : ℤ) * w i 1) ∨
            (M₂ + 2 ≤ 2 * d₂ ∧ c' u₂ = 0 ∧ ∃ i : Fin 4, i ≠ u₂ ∧
              (if i = s₀ then w s₀ 0 + (c' s₀ : ℤ) * w s₀ 2
               else (if i = u₁ then (d₁ : ℤ) * w u₁ 1 else 0) + (c' i : ℤ) * w i 2) <
                ((d₂ - 1 : ℕ) : ℤ) * w i 1))))))) := by
  intro σ D y₀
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
  have hsum4 : ∀ f : Fin 4 → ℤ,
      ∑ i : Fin 4, f i = f s₀ + f u₁ + f u₂ + f u₃ := by
    intro f
    have hbij : Finset.univ.image (fun r : Fin 4 => π.symm r) = Finset.univ := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨π i, Equiv.symm_apply_apply π i⟩
    rw [← hbij, Finset.sum_image (fun _ _ _ _ h => π.symm.injective h), Fin.sum_univ_four,
      ← hs₀, ← hu₁, ← hu₂, ← hu₃]
  by_cases hs0_A : s₀ = 0 ∨ s₀ = 1
  · exact Or.inr ⟨s₀, u₁, u₂, u₃, hs₀, hs01, hs02, hs03, hu12, hu13, hu23,
      Or.inl ⟨hs0_A, fun b a₁ a₂ hb ha =>
        two_slot_s0A_welfare_lt hpos h0A h1A h2B h3B hd₂_pos hd_ord hv_max hs₀ hs0_A hb ha⟩⟩
  have hs0_B : s₀ = 2 ∨ s₀ = 3 := by
    rcases hfin4 s₀ with h | h | h | h
    · exact False.elim (hs0_A (Or.inl h))
    · exact False.elim (hs0_A (Or.inr h))
    · exact Or.inl h
    · exact Or.inr h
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
  · exact Or.inr ⟨s₀, u₁, u₂, u₃, hs₀, hs01, hs02, hs03, hu12, hu13, hu23,
      Or.inr ⟨hs0_B, hu12_A, hu3_B, hw_s0_u3, hdiff_β, Or.inl hpf_fail⟩⟩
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
  have hc_sum4 : c s₀ + c u₁ + c u₂ + c u₃ = M₂ := by
    have h := hsum4 (fun i => (c i : ℤ))
    have hcz : (∑ i : Fin 4, (c i : ℤ)) = (M₂ : ℤ) := by exact_mod_cast hc_sum
    rw [hcz] at h; omega
  have hPu2_le_Pu1 : P u₂ ≤ P u₁ := by
    have hw12 := hwal u₂ u₁
    change typeVal (w u₂) (y u₁) * σ u₂ - P u₁ ≤ typeVal (w u₂) (y u₂) * σ u₂ - P u₂ at hw12
    rw [hv_u1 u₂, hv_u2 u₂] at hw12
    have hstep : 0 ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ :=
      mul_nonneg (by omega) (le_of_lt (lt_trans hD_pos hβu2_gt))
    linarith
  have hcz_bds := two_slot_s0B_c_zero_bounds hpos hd_ord hd_sum hs01 hs02 hs03 hu13 hu23 hcov
    hβs0_lt hβu3_lt hc_sum4 hc_water hPs0_eq hPu3_0 hPu2_floor hPu2_le_Pu1
  -- Check `c u₁ = 0` or `c u₂ = 0` envy obstructions:
  by_cases hobs1 : c u₁ = 0 ∧ ∃ i : Fin 4, i ≠ u₁ ∧
      (if i = s₀ then w s₀ 0 + (c s₀ : ℤ) * w s₀ 2
       else (if i = u₂ then (d₂ : ℤ) * w u₂ 1 else 0) + (c i : ℤ) * w i 2) <
        ((d₁ - 1 : ℕ) : ℤ) * w i 1
  · exact Or.inr ⟨s₀, u₁, u₂, u₃, hs₀, hs01, hs02, hs03, hu12, hu13, hu23,
      Or.inr ⟨hs0_B, hu12_A, hu3_B, hw_s0_u3, hdiff_β,
        Or.inr ⟨c, hc_sum, Or.inl ⟨hcz_bds.1 hobs1, hobs1.1, hobs1.2⟩⟩⟩⟩
  by_cases hobs2 : c u₂ = 0 ∧ ∃ i : Fin 4, i ≠ u₂ ∧
      (if i = s₀ then w s₀ 0 + (c s₀ : ℤ) * w s₀ 2
       else (if i = u₁ then (d₁ : ℤ) * w u₁ 1 else 0) + (c i : ℤ) * w i 2) <
        ((d₂ - 1 : ℕ) : ℤ) * w i 1
  · exact Or.inr ⟨s₀, u₁, u₂, u₃, hs₀, hs01, hs02, hs03, hu12, hu13, hu23,
      Or.inr ⟨hs0_B, hu12_A, hu3_B, hw_s0_u3, hdiff_β,
        Or.inr ⟨c, hc_sum, Or.inr ⟨hcz_bds.2 hobs2, hobs2.1, hobs2.2⟩⟩⟩⟩
  -- Otherwise `x` is unconditionally `IsTypeCountEFX0 w`!
  left
  refine isTypeCountEFX0_of_b2_0ov (y := y) hpos s₀ hy_s0 hy_other' hsurp hefx_mk
    (fun i hcs0 hwi02 => ?_) (fun j hjs0 hcj0 hyj1 => ?_)
    (fun i j his0 hjs0 hcj0 hyj1 => ?_) (fun i j hjs0 hcj hyj1 hwi12 => ?_)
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

theorem b2_two_slot_s0B_dichotomy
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
      (((s₀ = 0 ∨ s₀ = 1) ∧
        ∀ (b a₁ a₂ : Fin 4), (b = 2 ∨ b = 3) → ((a₁ = 0 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₂ = 0)) →
          w b 0 * σ b + (d₁ : ℤ) * (w a₁ 1 * σ a₁) + (d₂ : ℤ) * (w a₂ 1 * σ a₂) <
            w s₀ 0 * σ s₀ +
              (d₁ : ℤ) * (w (if s₀ = 0 then 1 else 0) 1 * σ (if s₀ = 0 then 1 else 0)) +
              (d₂ : ℤ) * D) ∨
       ((s₀ = 2 ∨ s₀ = 3) ∧
        ((u₁ = 0 ∧ u₂ = 1) ∨ (u₁ = 1 ∧ u₂ = 0)) ∧
        (u₃ = 2 ∨ u₃ = 3) ∧
        w u₃ 0 * σ u₃ ≤ w s₀ 0 * σ s₀ ∧
        ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂) ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₁ 1 * σ u₁) ∧
        ((w s₀ 0 * σ s₀ + (d₂ : ℤ) * (w u₂ 1 * σ u₂) - w u₂ 0 * σ u₂ < (d₂ : ℤ) * D ∨
          w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w u₁ 1 * σ u₁) - w u₁ 0 * σ u₁ -
            ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂) < (d₂ : ℤ) * D) ∨
         (∃ c : Fin 4 → ℕ, (∑ i : Fin 4, c i = M₂) ∧
           (((d₁ ≤ d₂ + 1 → M₂ + 1 ≤ M₁) ∧ c u₁ = 0 ∧ ∃ i : Fin 4, i ≠ u₁ ∧
              (if i = s₀ then w s₀ 0 + (c s₀ : ℤ) * w s₀ 2
               else (if i = u₂ then (d₂ : ℤ) * w u₂ 1 else 0) + (c i : ℤ) * w i 2) <
                ((d₁ - 1 : ℕ) : ℤ) * w i 1) ∨
            (M₂ + 2 ≤ 2 * d₂ ∧ c u₂ = 0 ∧ ∃ i : Fin 4, i ≠ u₂ ∧
              (if i = s₀ then w s₀ 0 + (c s₀ : ℤ) * w s₀ 2
               else (if i = u₁ then (d₁ : ℤ) * w u₁ 1 else 0) + (c i : ℤ) * w i 2) <
                ((d₂ - 1 : ℕ) : ℤ) * w i 1))))))) := by
  intro σ D
  rcases exists_b2_alpha_prio_base hpos M₁ M₂ 0 d₁ d₂ 0 (by omega) with
    ⟨π, P, c, hx_alloc, hc_sum, _, hy_other, hy_ord, hv_max, hwal, hsurp, _, hwalk_nz,
      hc_water, _, _, _, hefx_mk⟩
  rcases b2_two_slot_s0B_of_witness hpos h0A h1A h2B h3B hN₀ hd₂_pos hd_ord hd_sum M₂
    π P c hc_sum hy_other hy_ord hv_max hwal hsurp hwalk_nz hc_water hefx_mk with
    hefx | ⟨s₀, u₁, u₂, u₃, _, hs01, hs02, hs03, hu12, hu13, hu23, hrest⟩
  · exact Or.inl ⟨_, hx_alloc, hefx⟩
  · exact Or.inr ⟨s₀, u₁, u₂, u₃, hs01, hs02, hs03, hu12, hu13, hu23, hrest⟩

/-- **Four-Agent `b = 2` Balanced-Pair (`pair(M₁) = (⌈M₁/2⌉, ⌊M₁/2⌋, 0)`) `EFX₀` or `A`-Dominance**:
Whenever `2 ≤ M₁ ≤ M₂` on a `β`-sorted `|A| = 2` profile (`A = {0, 1}`, `B = {2, 3}`, `β 1 ≤ β 0`)
with `1 < |N₀|`, either `pair(M₁)` on `b = 2` produces an `IsTypeCountEFX0 w` allocation, or there
exists an agent `aStar ∈ {0, 1}` whose `α`-weight strictly dominates both `B`-agents by at least
`⌊M₁/2⌋ * (β aStar - D)` (implying in particular `w aStar 2 < w aStar 1 < w aStar 0`, i.e. `aStar ∈ N₀`). -/
theorem b2_pair_efx0_or_alpha_A_gt
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    {M₁ M₂ : ℕ} (hM₁ : 2 ≤ M₁) (hM : M₁ ≤ M₂) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (∃ aStar : Fin 4, (aStar = 0 ∨ aStar = 1) ∧
      w aStar 1 < w aStar 0 ∧ w aStar 2 < w aStar 0 ∧
      ∀ b : Fin 4, (b = 2 ∨ b = 3) →
        ((M₁ / 2 : ℕ) : ℤ) * (w aStar 1 * σ aStar - D) + w b 0 * σ b < w aStar 0 * σ aStar) := by
  intro σ D
  let d₁ : ℕ := (M₁ + 1) / 2
  let d₂ : ℕ := M₁ / 2
  have hd₂_pos : 1 ≤ d₂ := by omega
  have hd_ord : d₂ ≤ d₁ := by omega
  have hd_sum : d₁ + d₂ = M₁ := by omega
  have hd_pair : d₁ ≤ d₂ + 1 := by omega
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  have hN0_of_dom : ∀ aStar : Fin 4, (aStar = 0 ∨ aStar = 1) →
      (∀ b : Fin 4, (b = 2 ∨ b = 3) →
        (d₂ : ℤ) * (w aStar 1 * σ aStar - D) + w b 0 * σ b < w aStar 0 * σ aStar) →
      w aStar 1 < w aStar 0 ∧ w aStar 2 < w aStar 0 := by
    intro aStar ha hdom
    have hw21 : w aStar 2 < w aStar 1 := by rcases ha with rfl | rfl <;> assumption
    have hβ_gt : D < w aStar 1 * σ aStar := by
      rw [← hσD aStar]; exact mul_lt_mul_of_pos_right hw21 (hσ_pos aStar)
    let N₀ : Finset (Fin 4) :=
      Finset.univ.filter (fun l : Fin 4 => w l 1 < w l 0 ∧ w l 2 < w l 0)
    by_cases hex_B : ∃ b ∈ ({2, 3} : Finset (Fin 4)), b ∈ N₀
    · rcases hex_B with ⟨b, hb_mem, hb_N⟩
      have hb_23 : b = 2 ∨ b = 3 := by simpa using hb_mem
      have hb_20 : w b 2 < w b 0 := (Finset.mem_filter.mp hb_N).2.2
      have hαb_gt : D < w b 0 * σ b := by
        rw [← hσD b]; exact mul_lt_mul_of_pos_right hb_20 (hσ_pos b)
      have hdb := hdom b hb_23
      have hm1 : 1 * (w aStar 1 * σ aStar - D) ≤ (d₂ : ℤ) * (w aStar 1 * σ aStar - D) :=
        mul_le_mul_of_nonneg_right (by omega) (by linarith)
      have hβ_lt_α : w aStar 1 * σ aStar < w aStar 0 * σ aStar := by linarith
      have hw10 : w aStar 1 < w aStar 0 :=
        lt_of_mul_lt_mul_right hβ_lt_α (le_of_lt (hσ_pos aStar))
      exact ⟨hw10, hw21.trans hw10⟩
    · have hsub : N₀ ⊆ {0, 1} := by
        intro z hz
        have hfin : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by fin_cases z <;> simp
        rcases hfin with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact False.elim (hex_B ⟨2, by simp, hz⟩)
        · exact False.elim (hex_B ⟨3, by simp, hz⟩)
      have hcard_01 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
      change 1 < N₀.card at hN₀
      have hN_eq : N₀ = {0, 1} := Finset.eq_of_subset_of_card_le hsub (by omega)
      have ha_N : aStar ∈ N₀ := by rw [hN_eq]; rcases ha with rfl | rfl <;> simp
      exact (Finset.mem_filter.mp ha_N).2
  rcases b2_two_slot_s0B_dichotomy hpos h0A h1A h2B h3B hN₀ hd₂_pos hd_ord hd_sum M₂ with
    hefx | ⟨s₀, u₁, u₂, u₃, hs01, hs02, hs03, hu12, hu13, hu23, hcases⟩
  · exact Or.inl hefx
  · right
    rcases hcases with ⟨hs0_A, hw_lt⟩ | ⟨hs0_B, hu12_A, hu3_B, hw_u3_s0, hdiff_β, hsub⟩
    · refine ⟨s₀, hs0_A, ?_⟩
      have hdom : ∀ b : Fin 4, (b = 2 ∨ b = 3) →
          (d₂ : ℤ) * (w s₀ 1 * σ s₀ - D) + w b 0 * σ b < w s₀ 0 * σ s₀ := by
        intro b hb
        have h := hw_lt b 0 1 hb (Or.inl ⟨rfl, rfl⟩)
        rcases hs0_A with rfl | rfl
        · simp only [↓reduceIte] at h
          have hstep : 0 ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * (w 0 1 * σ 0 - w 1 1 * σ 1) :=
            mul_nonneg (by omega) (by dsimp [σ]; linarith [hβ10])
          linarith
        · have h10_ne : (1 : Fin 4) ≠ 0 := by decide
          simp only [h10_ne, ↓reduceIte] at h
          linarith
      exact ⟨(hN0_of_dom s₀ hs0_A hdom).1, (hN0_of_dom s₀ hs0_A hdom).2, hdom⟩
    · have hb_le_s0 : ∀ b : Fin 4, (b = 2 ∨ b = 3) → w b 0 * σ b ≤ w s₀ 0 * σ s₀ := by
        intro b hb
        have hb_eq : b = s₀ ∨ b = u₃ := by
          rcases hb with rfl | rfl <;> rcases hs0_B with hs | hs <;> rcases hu3_B with hu | hu
          · exact Or.inl hs.symm
          · exact Or.inl hs.symm
          · exact Or.inr hu.symm
          · exfalso; exact hs03 (hs.trans hu.symm)
          · exfalso; exact hs03 (hs.trans hu.symm)
          · exact Or.inr hu.symm
          · exact Or.inl hs.symm
          · exact Or.inl hs.symm
        rcases hb_eq with rfl | rfl
        · exact le_refl _
        · exact hw_u3_s0
      rcases hsub with (hpf2 | hpf1) | ⟨c, _, ⟨himp, _, _⟩ | ⟨himp2, _, _⟩⟩
      · have hu2_A : u₂ = 0 ∨ u₂ = 1 := by
          rcases hu12_A with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]
        have hdom : ∀ b : Fin 4, (b = 2 ∨ b = 3) →
            (d₂ : ℤ) * (w u₂ 1 * σ u₂ - D) + w b 0 * σ b < w u₂ 0 * σ u₂ := by
          intro b hb; linarith [hb_le_s0 b hb, hpf2]
        exact ⟨u₂, hu2_A, (hN0_of_dom u₂ hu2_A hdom).1, (hN0_of_dom u₂ hu2_A hdom).2, hdom⟩
      · have hu1_A : u₁ = 0 ∨ u₁ = 1 := by
          rcases hu12_A with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
        have hdom : ∀ b : Fin 4, (b = 2 ∨ b = 3) →
            (d₂ : ℤ) * (w u₁ 1 * σ u₁ - D) + w b 0 * σ b < w u₁ 0 * σ u₁ := by
          intro b hb
          have h := hb_le_s0 b hb
          linarith [hpf1, hdiff_β]
        exact ⟨u₁, hu1_A, (hN0_of_dom u₁ hu1_A hdom).1, (hN0_of_dom u₁ hu1_A hdom).2, hdom⟩
      · exfalso; have := himp hd_pair; omega
      · exfalso; omega

/-- Opaque integer helper for `B`-agent (`u 1` or `u 2`) non-envy against `u 0 ∈ A` when `1 ≤ c₀`
in `froz3_bal_s0A_dichotomy`, avoiding `Finset.prod` unfolding in `linarith`. -/
private theorem froz3_bal_B_vs_A_le
    {D₃ β₀ β₁ : ℤ} (d₀ d₁ d₂ c₀ c₁ c₂ : ℕ)
    {w1_1 w1_2 w2_1 w2_2 : ℤ}
    (hD₃ : 0 < D₃) (hβ₀ : D₃ < β₀) (hβ₁ : 0 < β₁)
    (hd_ord : d₂ ≤ d₁ ∧ d₁ ≤ d₀) (hd_tail : d₁ ≤ d₂ + 1)
    (hc₀_pos : 1 ≤ c₀)
    (hw1_pos1 : 0 < w1_1) (hw1_pos2 : 0 < w1_2) (hw1_B : w1_1 < w1_2)
    (hw2_pos1 : 0 < w2_1) (hw2_pos2 : 0 < w2_2) (hw2_B : w2_1 < w2_2)
    (hprio1 : ((d₀ : ℤ) - (d₁ : ℤ)) * β₀ + ((c₀ - 1 : ℕ) : ℤ) * D₃ + 1 ≤ (c₁ : ℤ) * D₃)
    (hprio2 : ((d₁ : ℤ) - (d₂ : ℤ)) * β₁ + ((d₀ : ℤ) - (d₁ : ℤ)) * β₀ +
      ((c₀ - 1 : ℕ) : ℤ) * D₃ + 1 ≤ (c₂ : ℤ) * D₃) :
    ((d₀ : ℤ) * w1_1 + (c₀ : ℤ) * w1_2 - w1_1 ≤ (d₁ : ℤ) * w1_1 + (c₁ : ℤ) * w1_2) ∧
    ((d₀ : ℤ) * w2_1 + (c₀ : ℤ) * w2_2 - w2_1 ≤ (d₂ : ℤ) * w2_1 + (c₂ : ℤ) * w2_2) := by
  have hc0_cast : ((c₀ - 1 : ℕ) : ℤ) = (c₀ : ℤ) - 1 := by omega
  have hmul0 : ((d₀ : ℤ) - (d₁ : ℤ)) * D₃ ≤ ((d₀ : ℤ) - (d₁ : ℤ)) * β₀ :=
    mul_le_mul_of_nonneg_left (le_of_lt hβ₀) (by omega)
  constructor
  · have hlt : ((d₀ : ℤ) - (d₁ : ℤ) + ((c₀ - 1 : ℕ) : ℤ)) * D₃ < (c₁ : ℤ) * D₃ := by
      have : ((d₀ : ℤ) - (d₁ : ℤ) + ((c₀ - 1 : ℕ) : ℤ)) * D₃ =
          ((d₀ : ℤ) - (d₁ : ℤ)) * D₃ + ((c₀ - 1 : ℕ) : ℤ) * D₃ := by ring
      linarith
    have hlt' : (d₀ : ℤ) - (d₁ : ℤ) + ((c₀ - 1 : ℕ) : ℤ) < (c₁ : ℤ) :=
      lt_of_mul_lt_mul_right hlt (le_of_lt hD₃)
    have hc_gap : (d₀ : ℤ) - (d₁ : ℤ) + (c₀ : ℤ) ≤ (c₁ : ℤ) := by omega
    by_cases hEq : d₀ = d₁
    · rw [hEq] at hc_gap ⊢
      have hm1 : ((d₁ : ℤ) - 1) * w1_1 ≤ (d₁ : ℤ) * w1_1 :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hw1_pos1)
      have hm2 : (c₀ : ℤ) * w1_2 ≤ (c₁ : ℤ) * w1_2 :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hw1_pos2)
      linarith
    · have hm1 : ((d₀ : ℤ) - 1 - (d₁ : ℤ)) * w1_1 ≤ ((d₀ : ℤ) - 1 - (d₁ : ℤ)) * w1_2 :=
        mul_le_mul_of_nonneg_left (le_of_lt hw1_B) (by omega)
      have hm2 : ((d₀ : ℤ) - (d₁ : ℤ) + (c₀ : ℤ)) * w1_2 ≤ (c₁ : ℤ) * w1_2 :=
        mul_le_mul_of_nonneg_right hc_gap (le_of_lt hw1_pos2)
      linarith
  · by_cases hodd_d : d₁ = d₂ + 1
    · have h12 : ((d₁ : ℤ) - (d₂ : ℤ)) * β₁ = β₁ := by rw [hodd_d]; push_cast; ring
      have hlt : ((d₀ : ℤ) - (d₁ : ℤ) + ((c₀ - 1 : ℕ) : ℤ)) * D₃ < (c₂ : ℤ) * D₃ := by
        have : ((d₀ : ℤ) - (d₁ : ℤ) + ((c₀ - 1 : ℕ) : ℤ)) * D₃ =
            ((d₀ : ℤ) - (d₁ : ℤ)) * D₃ + ((c₀ - 1 : ℕ) : ℤ) * D₃ := by ring
        linarith
      have hlt' : (d₀ : ℤ) - (d₁ : ℤ) + ((c₀ - 1 : ℕ) : ℤ) < (c₂ : ℤ) :=
        lt_of_mul_lt_mul_right hlt (le_of_lt hD₃)
      have hc_gap : (d₀ : ℤ) - 1 - (d₂ : ℤ) + (c₀ : ℤ) ≤ (c₂ : ℤ) := by omega
      have hm1 : ((d₀ : ℤ) - 1 - (d₂ : ℤ)) * w2_1 ≤ ((d₀ : ℤ) - 1 - (d₂ : ℤ)) * w2_2 :=
        mul_le_mul_of_nonneg_left (le_of_lt hw2_B) (by omega)
      have hm2 : ((d₀ : ℤ) - 1 - (d₂ : ℤ) + (c₀ : ℤ)) * w2_2 ≤ (c₂ : ℤ) * w2_2 :=
        mul_le_mul_of_nonneg_right hc_gap (le_of_lt hw2_pos2)
      linarith
    · have hd12_eq : d₁ = d₂ := by omega
      have h12 : ((d₁ : ℤ) - (d₂ : ℤ)) * β₁ = 0 := by rw [hd12_eq]; ring
      have hlt : ((d₀ : ℤ) - (d₂ : ℤ) + ((c₀ - 1 : ℕ) : ℤ)) * D₃ < (c₂ : ℤ) * D₃ := by
        rw [← hd12_eq]
        have : ((d₀ : ℤ) - (d₁ : ℤ) + ((c₀ - 1 : ℕ) : ℤ)) * D₃ =
            ((d₀ : ℤ) - (d₁ : ℤ)) * D₃ + ((c₀ - 1 : ℕ) : ℤ) * D₃ := by ring
        linarith
      have hlt' : (d₀ : ℤ) - (d₂ : ℤ) + ((c₀ - 1 : ℕ) : ℤ) < (c₂ : ℤ) :=
        lt_of_mul_lt_mul_right hlt (le_of_lt hD₃)
      have hc_gap : (d₀ : ℤ) - (d₂ : ℤ) + (c₀ : ℤ) ≤ (c₂ : ℤ) := by omega
      by_cases hEq0 : d₀ = d₂
      · rw [hEq0] at hc_gap ⊢
        have hm1 : ((d₂ : ℤ) - 1) * w2_1 ≤ (d₂ : ℤ) * w2_1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hw2_pos1)
        have hm2 : (c₀ : ℤ) * w2_2 ≤ (c₂ : ℤ) * w2_2 :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hw2_pos2)
        linarith
      · have hm1 : ((d₀ : ℤ) - 1 - (d₂ : ℤ)) * w2_1 ≤ ((d₀ : ℤ) - 1 - (d₂ : ℤ)) * w2_2 :=
          mul_le_mul_of_nonneg_left (le_of_lt hw2_B) (by omega)
        have hm2 : ((d₀ : ℤ) - (d₂ : ℤ) + (c₀ : ℤ)) * w2_2 ≤ (c₂ : ℤ) * w2_2 :=
          mul_le_mul_of_nonneg_right hc_gap (le_of_lt hw2_pos2)
        linarith

/-- **Three-Agent Frozen `b = 2` Balanced-Tail (`F_bal`, `s_fr ∈ A`) `EFX₀` Dichotomy on `|A| = 2`**:
Given `s_fr : Fin 4` and injective `u : Fin 3 → Fin 4` covering `Fin 4 \ {s_fr}` with `u 0 ∈ A`
(`w (u 0) 2 < w (u 0) 1`) and `u 1, u 2 ∈ B` (`w (u r) 1 < w (u r) 2` for `r ∈ {1, 2}`), in
nonincreasing `β₃`-order (`β₃ 2 ≤ β₃ 1 ≤ β₃ 0`), for any `d : Fin 3 → ℕ` with `d 2 ≤ d 1 ≤ d 0`,
`d 1 ≤ d 2 + 1`, and `d 0 + d 1 + d 2 = M₁`, running `exists_froz3_b2_waterfill` produces an
allocation `x` such that either `x` is already `IsTypeCountEFX0 w`, or the resulting water-filling
counts `c₃ : Fin 3 → ℕ` (`c₃ 0 + c₃ 1 + c₃ 2 = M₂`, `|c₃ 1 - c₃ 2| ≤ 1`) satisfy one of:
1. `s_fr` strictly envies `u r` after dropping a good;
2. `c₃ 0 = 0` and `u 1` or `u 2` strictly envies `(0, d 0 - 1, 0)`; or
3. `c₃ 1 + c₃ 2` is odd (`(c₃ 1 + c₃ 2) % 2 = 1`, with `1 ≤ d 1`, and if `d 1 = d 2 + 1` then
   `1 ≤ d 2`, `c₃ 2 = c₃ 1 + 1`, and `2 * w (u 1) 1 < w (u 1) 2`). -/
private theorem froz3_bal_s0A_dichotomy
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (M₁ M₂ : ℕ)
    (s_fr : Fin 4) (u : Fin 3 → Fin 4)
    (hu_inj : Function.Injective u)
    (hu_ne : ∀ r : Fin 3, u r ≠ s_fr)
    (hu0_A : w (u 0) 2 < w (u 0) 1)
    (hu1_B : w (u 1) 1 < w (u 1) 2)
    (hu2_B : w (u 2) 1 < w (u 2) 2)
    {d : Fin 3 → ℕ}
    (hd_ord : d 2 ≤ d 1 ∧ d 1 ≤ d 0)
    (hd_tail : d 1 ≤ d 2 + 1)
    (hd_sum : d 0 + d 1 + d 2 = M₁)
    (hβ21 :
      w (u 2) 1 * (∏ r ∈ (Finset.univ : Finset (Fin 3)).erase 2, w (u r) 2) ≤
        w (u 1) 1 * (∏ r ∈ (Finset.univ : Finset (Fin 3)).erase 1, w (u r) 2)) :
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (∃ c₃ : Fin 3 → ℕ,
      c₃ 0 + c₃ 1 + c₃ 2 = M₂ ∧
      c₃ 1 ≤ c₃ 2 + 1 ∧ c₃ 2 ≤ c₃ 1 + 1 ∧
      (∀ r₁ r₂ : Fin 3, 1 ≤ c₃ r₂ →
        (let w₃ : Fin 3 → Fin 3 → ℤ := fun r k => w (u r) k
         let D₃ : ℤ := ∏ r : Fin 3, w₃ r 2
         let σ₃ : Fin 3 → ℤ := fun r => ∏ l ∈ (Finset.univ : Finset (Fin 3)).erase r, w₃ l 2
         let β₃ : Fin 3 → ℤ := fun r => w₃ r 1 * σ₃ r
         let P₃ : Fin 3 → ℤ := fun r =>
           if r = 2 then (d 2 : ℤ) * β₃ 2
           else if r = 1 then (d 2 : ℤ) * β₃ 2 + ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1
           else (d 2 : ℤ) * β₃ 2 + ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1 + ((d 0 : ℤ) - (d 1 : ℤ)) * β₃ 0
         P₃ r₂ + ((c₃ r₂ - 1 : ℕ) : ℤ) * D₃ ≤ P₃ r₁ + (c₃ r₁ : ℤ) * D₃)) ∧
      ((∃ r : Fin 3,
          (1 ≤ d r ∧ w s_fr 0 < ((d r - 1 : ℕ) : ℤ) * w s_fr 1 + (c₃ r : ℤ) * w s_fr 2) ∨
          (1 ≤ c₃ r ∧ w s_fr 0 < (d r : ℤ) * w s_fr 1 + ((c₃ r - 1 : ℕ) : ℤ) * w s_fr 2)) ∨
       (c₃ 0 = 0 ∧ 1 ≤ d 0 ∧
          (((d 1 : ℤ) * w (u 1) 1 + (c₃ 1 : ℤ) * w (u 1) 2 < ((d 0 - 1 : ℕ) : ℤ) * w (u 1) 1) ∨
           ((d 2 : ℤ) * w (u 2) 1 + (c₃ 2 : ℤ) * w (u 2) 2 < ((d 0 - 1 : ℕ) : ℤ) * w (u 2) 1))) ∨
       ((c₃ 1 + c₃ 2) % 2 = 1 ∧ 1 ≤ d 1 ∧
          (d 1 = d 2 + 1 → 1 ≤ d 2 ∧ c₃ 2 = c₃ 1 + 1 ∧ 2 * w (u 1) 1 < w (u 1) 2)))) := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let w₃ : Fin 3 → Fin 3 → ℤ := fun r k => w (u r) k
  let D₃ : ℤ := ∏ r : Fin 3, w₃ r 2
  let σ₃ : Fin 3 → ℤ := fun r => ∏ l ∈ (Finset.univ : Finset (Fin 3)).erase r, w₃ l 2
  let β₃ : Fin 3 → ℤ := fun r => w₃ r 1 * σ₃ r
  have hD₃_pos : 0 < D₃ :=
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun r _ => hpos (u r) 2)
  have hσ₃_pos : ∀ r : Fin 3, 0 < σ₃ r := fun r =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos (u l) 2)
  have hσ₃D : ∀ r : Fin 3, w₃ r 2 * σ₃ r = D₃ := fun r =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 3)) (fun l => w₃ l 2) (Finset.mem_univ r)
  have hβ₃0_gt : D₃ < β₃ 0 := by
    rw [← hσ₃D 0]; exact mul_lt_mul_of_pos_right hu0_A (hσ₃_pos 0)
  have hβ₃1_lt : β₃ 1 < D₃ := by
    rw [← hσ₃D 1]; exact mul_lt_mul_of_pos_right hu1_B (hσ₃_pos 1)
  have hβ₃1_pos : 0 < β₃ 1 := mul_pos (hpos (u 1) 1) (hσ₃_pos 1)
  have hβ_ord : β₃ 2 ≤ β₃ 1 ∧ β₃ 1 ≤ β₃ 0 := ⟨hβ21, le_of_lt (hβ₃1_lt.trans hβ₃0_gt)⟩
  rcases exists_froz3_b2_waterfill hpos M₁ M₂ s_fr u hu_inj hu_ne hd_ord hd_sum hβ_ord with
    ⟨c₃, hc₃_sum, hc₃_water, hc₃_prio, _, hnum₃, x, hx_alloc, hx_sfr, hx_u⟩
  let P₃ : Fin 3 → ℤ := fun r =>
    if r = 2 then (d 2 : ℤ) * β₃ 2
    else if r = 1 then (d 2 : ℤ) * β₃ 2 + ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1
    else (d 2 : ℤ) * β₃ 2 + ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1 + ((d 0 : ℤ) - (d 1 : ℤ)) * β₃ 0
  have hc₃_sum3 : c₃ 0 + c₃ 1 + c₃ 2 = M₂ := by
    rw [← hc₃_sum, Fin.sum_univ_three]
  have hP₃_2 : P₃ 2 = (d 2 : ℤ) * β₃ 2 := rfl
  have hP₃_1 : P₃ 1 = (d 2 : ℤ) * β₃ 2 + ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1 := rfl
  have hP₃_0 : P₃ 0 = (d 2 : ℤ) * β₃ 2 + ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1 +
      ((d 0 : ℤ) - (d 1 : ℤ)) * β₃ 0 := rfl
  have hc1_le_c2_succ : c₃ 1 ≤ c₃ 2 + 1 := by
    by_cases h0 : c₃ 1 = 0
    · omega
    · have hw := hc₃_water 2 1 (by omega)
      change P₃ 1 + ((c₃ 1 - 1 : ℕ) : ℤ) * D₃ ≤ P₃ 2 + (c₃ 2 : ℤ) * D₃ at hw
      have hP21 : P₃ 2 ≤ P₃ 1 := by
        rw [hP₃_2, hP₃_1]
        have : 0 ≤ ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1 := mul_nonneg (by omega) (le_of_lt hβ₃1_pos)
        linarith
      have hle : ((c₃ 1 - 1 : ℕ) : ℤ) * D₃ ≤ (c₃ 2 : ℤ) * D₃ := by linarith
      have : ((c₃ 1 - 1 : ℕ) : ℤ) ≤ (c₃ 2 : ℤ) := le_of_mul_le_mul_right hle hD₃_pos
      omega
  have hc2_le_c1_succ : c₃ 2 ≤ c₃ 1 + 1 := by
    by_cases h0 : c₃ 2 = 0
    · omega
    · have hw := hc₃_water 1 2 (by omega)
      change P₃ 2 + ((c₃ 2 - 1 : ℕ) : ℤ) * D₃ ≤ P₃ 1 + (c₃ 1 : ℤ) * D₃ at hw
      have hP12_lt : P₃ 1 - P₃ 2 < D₃ := by
        rw [hP₃_1, hP₃_2]
        have hle1 : ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1 ≤ 1 * β₃ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hβ₃1_pos)
        linarith
      have hlt : ((c₃ 2 - 1 : ℕ) : ℤ) * D₃ < ((c₃ 1 : ℤ) + 1) * D₃ := by linarith
      have : ((c₃ 2 - 1 : ℕ) : ℤ) < (c₃ 1 : ℤ) + 1 :=
        lt_of_mul_lt_mul_right hlt (le_of_lt hD₃_pos)
      omega
  have hc1_le_c2_of_odd_tail : d 1 = d 2 + 1 → c₃ 1 ≤ c₃ 2 := by
    intro hodd
    by_cases h0 : c₃ 1 = 0
    · omega
    · have hw := hc₃_water 2 1 (by omega)
      change P₃ 1 + ((c₃ 1 - 1 : ℕ) : ℤ) * D₃ ≤ P₃ 2 + (c₃ 2 : ℤ) * D₃ at hw
      have hP12 : P₃ 1 - P₃ 2 = β₃ 1 := by rw [hP₃_1, hP₃_2, hodd]; push_cast; ring
      have hlt : ((c₃ 1 - 1 : ℕ) : ℤ) * D₃ < (c₃ 2 : ℤ) * D₃ := by linarith
      have : ((c₃ 1 - 1 : ℕ) : ℤ) < (c₃ 2 : ℤ) :=
        lt_of_mul_lt_mul_right hlt (le_of_lt hD₃_pos)
      omega
  -- Check the three potential obstruction conditions:
  by_cases hobs_sfr : ∃ r : Fin 3,
      (1 ≤ d r ∧ w s_fr 0 < ((d r - 1 : ℕ) : ℤ) * w s_fr 1 + (c₃ r : ℤ) * w s_fr 2) ∨
      (1 ≤ c₃ r ∧ w s_fr 0 < (d r : ℤ) * w s_fr 1 + ((c₃ r - 1 : ℕ) : ℤ) * w s_fr 2)
  · exact Or.inr ⟨c₃, hc₃_sum3, hc1_le_c2_succ, hc2_le_c1_succ, hc₃_water, Or.inl hobs_sfr⟩
  by_cases hobs_c0 : c₃ 0 = 0 ∧ 1 ≤ d 0 ∧
      (((d 1 : ℤ) * w (u 1) 1 + (c₃ 1 : ℤ) * w (u 1) 2 < ((d 0 - 1 : ℕ) : ℤ) * w (u 1) 1) ∨
       ((d 2 : ℤ) * w (u 2) 1 + (c₃ 2 : ℤ) * w (u 2) 2 < ((d 0 - 1 : ℕ) : ℤ) * w (u 2) 1))
  · exact Or.inr ⟨c₃, hc₃_sum3, hc1_le_c2_succ, hc2_le_c1_succ, hc₃_water,
      Or.inr (Or.inl hobs_c0)⟩
  by_cases hobs_par : (c₃ 1 + c₃ 2) % 2 = 1 ∧ 1 ≤ d 1 ∧
      (d 1 = d 2 + 1 → 1 ≤ d 2 ∧ c₃ 2 = c₃ 1 + 1 ∧ 2 * w (u 1) 1 < w (u 1) 2)
  · exact Or.inr ⟨c₃, hc₃_sum3, hc1_le_c2_succ, hc2_le_c1_succ, hc₃_water,
      Or.inr (Or.inr hobs_par)⟩
  -- Otherwise `x` is `IsTypeCountEFX0 w`!
  left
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
      have hle : ((d r₂ - 1 : ℕ) : ℤ) * w i 1 + (c₃ r₂ : ℤ) * w i 2 ≤ w i 0 := by
        by_contra hgt; push Not at hgt
        exact hobs_sfr ⟨r₂, Or.inl ⟨hd_pos, hgt⟩⟩
      have hcast : ((d r₂ - 1 : ℕ) : ℤ) = (d r₂ : ℤ) - 1 := by omega
      rw [hcast] at hle
      have h1 : w i ⟨1, by decide⟩ = w i 1 := rfl
      linarith
    · have hc_pos : 1 ≤ c₃ r₂ := by simpa [hx_u] using hxk
      have hle : (d r₂ : ℤ) * w i 1 + ((c₃ r₂ - 1 : ℕ) : ℤ) * w i 2 ≤ w i 0 := by
        by_contra hgt; push Not at hgt
        exact hobs_sfr ⟨r₂, Or.inr ⟨hc_pos, hgt⟩⟩
      have hcast : ((c₃ r₂ - 1 : ℕ) : ℤ) = (c₃ r₂ : ℤ) - 1 := by omega
      rw [hcast] at hle
      have h2 : w i ⟨2, by decide⟩ = w i 2 := rfl
      linarith
  · have hk0 : k = 0 := by by_contra hne; simp [hx_sfr, hne] at hxk
    subst hk0; rw [hval_sfr]
    linarith [typeVal_nonneg (hw_nn (u r₁)) (x (u r₁))]
  · rw [hval_u, hval_u]
    fin_cases k
    · exfalso; simp [hx_u] at hxk
    · have hd_pos : 1 ≤ d r₂ := by simpa [hx_u] using hxk
      have hw1_eq : w (u r₁) ⟨1, by decide⟩ = w (u r₁) 1 := rfl
      rw [hw1_eq]
      have hr₁_cases : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 := by fin_cases r₁ <;> simp
      have hr₂_cases : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 := by fin_cases r₂ <;> simp
      rcases hr₁_cases with rfl | rfl | rfl
      · -- `u 0 ∈ A` vs `u r₂`:
        by_cases hc0 : c₃ r₂ = 0
        · rw [hc0]; simp only [Nat.cast_zero, zero_mul, add_zero]
          have hdr2_le : d r₂ ≤ d 0 := by
            rcases hr₂_cases with rfl | rfl | rfl
            · exact le_refl _
            · exact hd_ord.2
            · exact hd_ord.1.trans hd_ord.2
          have hm : ((d r₂ : ℤ) - 1) * w (u 0) 1 ≤ (d 0 : ℤ) * w (u 0) 1 :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos (u 0) 1))
          have hnn : 0 ≤ (c₃ 0 : ℤ) * w (u 0) 2 :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos (u 0) 2))
          linarith
        · have hn := hnum₃ 0 r₂ (by omega)
          dsimp [w₃] at hn; linarith [hu0_A]
      · -- `u 1 ∈ B` vs `u r₂`:
        rcases hr₂_cases with rfl | rfl | rfl
        · -- `u 1` vs `u 0`:
          by_cases hc0 : c₃ 0 = 0
          · rw [hc0]; simp only [Nat.cast_zero, zero_mul, add_zero]
            have hle : ((d 0 - 1 : ℕ) : ℤ) * w (u 1) 1 ≤
                (d 1 : ℤ) * w (u 1) 1 + (c₃ 1 : ℤ) * w (u 1) 2 := by
              by_contra hgt; push Not at hgt
              exact hobs_c0 ⟨hc0, hd_pos, Or.inl hgt⟩
            have hcast : ((d 0 - 1 : ℕ) : ℤ) = (d 0 : ℤ) - 1 := by omega
            rw [hcast] at hle; linarith
          · have hprio1 := hc₃_prio 1 0 hu1_B (le_of_lt hu0_A) (by omega)
            have hprio2 := hc₃_prio 2 0 hu2_B (le_of_lt hu0_A) (by omega)
            change P₃ 0 + ((c₃ 0 - 1 : ℕ) : ℤ) * D₃ + 1 ≤ P₃ 1 + (c₃ 1 : ℤ) * D₃ at hprio1
            change P₃ 0 + ((c₃ 0 - 1 : ℕ) : ℤ) * D₃ + 1 ≤ P₃ 2 + (c₃ 2 : ℤ) * D₃ at hprio2
            exact (froz3_bal_B_vs_A_le (d 0) (d 1) (d 2) (c₃ 0) (c₃ 1) (c₃ 2)
              hD₃_pos hβ₃0_gt hβ₃1_pos hd_ord hd_tail (by omega)
              (hpos (u 1) 1) (hpos (u 1) 2) hu1_B (hpos (u 2) 1) (hpos (u 2) 2) hu2_B
              (by rw [hP₃_0, hP₃_1] at hprio1; linarith)
              (by rw [hP₃_0, hP₃_2] at hprio2; linarith)).1
        · -- `u 1` vs `u 1`:
          linarith [hpos (u 1) 1]
        · -- `u 1` vs `u 2`:
          by_cases hc_le : c₃ 2 ≤ c₃ 1
          · have hm1 : ((d 2 : ℤ) - 1) * w (u 1) 1 ≤ (d 1 : ℤ) * w (u 1) 1 :=
              mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos (u 1) 1))
            have hm2 : (c₃ 2 : ℤ) * w (u 1) 2 ≤ (c₃ 1 : ℤ) * w (u 1) 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hc_le) (le_of_lt (hpos (u 1) 2))
            linarith
          · have hc2_eq : c₃ 2 = c₃ 1 + 1 := by omega
            have hpar : (c₃ 1 + c₃ 2) % 2 = 1 := by omega
            have hd1_pos : 1 ≤ d 1 := le_trans hd_pos hd_ord.1
            by_cases hodd_d : d 1 = d 2 + 1
            · have hw_2le : w (u 1) 2 ≤ 2 * w (u 1) 1 := by
                by_contra hgt; push Not at hgt
                exact hobs_par ⟨hpar, hd1_pos, fun _ => ⟨hd_pos, hc2_eq, hgt⟩⟩
              rw [hodd_d, hc2_eq]; push_cast; linarith
            · have hd_eq : d 1 = d 2 := by omega
              exfalso; exact hobs_par ⟨hpar, hd1_pos, fun h => False.elim (hodd_d h)⟩
      · -- `u 2 ∈ B` vs `u r₂`:
        rcases hr₂_cases with rfl | rfl | rfl
        · -- `u 2` vs `u 0`:
          by_cases hc0 : c₃ 0 = 0
          · rw [hc0]; simp only [Nat.cast_zero, zero_mul, add_zero]
            have hle : ((d 0 - 1 : ℕ) : ℤ) * w (u 2) 1 ≤
                (d 2 : ℤ) * w (u 2) 1 + (c₃ 2 : ℤ) * w (u 2) 2 := by
              by_contra hgt; push Not at hgt
              exact hobs_c0 ⟨hc0, hd_pos, Or.inr hgt⟩
            have hcast : ((d 0 - 1 : ℕ) : ℤ) = (d 0 : ℤ) - 1 := by omega
            rw [hcast] at hle; linarith
          · have hprio1 := hc₃_prio 1 0 hu1_B (le_of_lt hu0_A) (by omega)
            have hprio2 := hc₃_prio 2 0 hu2_B (le_of_lt hu0_A) (by omega)
            change P₃ 0 + ((c₃ 0 - 1 : ℕ) : ℤ) * D₃ + 1 ≤ P₃ 1 + (c₃ 1 : ℤ) * D₃ at hprio1
            change P₃ 0 + ((c₃ 0 - 1 : ℕ) : ℤ) * D₃ + 1 ≤ P₃ 2 + (c₃ 2 : ℤ) * D₃ at hprio2
            exact (froz3_bal_B_vs_A_le (d 0) (d 1) (d 2) (c₃ 0) (c₃ 1) (c₃ 2)
              hD₃_pos hβ₃0_gt hβ₃1_pos hd_ord hd_tail (by omega)
              (hpos (u 1) 1) (hpos (u 1) 2) hu1_B (hpos (u 2) 1) (hpos (u 2) 2) hu2_B
              (by rw [hP₃_0, hP₃_1] at hprio1; linarith)
              (by rw [hP₃_0, hP₃_2] at hprio2; linarith)).2
        · -- `u 2` vs `u 1`:
          by_cases hodd_d : d 1 = d 2 + 1
          · have hc_le : c₃ 1 ≤ c₃ 2 := hc1_le_c2_of_odd_tail hodd_d
            have hm2 : (c₃ 1 : ℤ) * w (u 2) 2 ≤ (c₃ 2 : ℤ) * w (u 2) 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hc_le) (le_of_lt (hpos (u 2) 2))
            rw [hodd_d]; push_cast; linarith
          · have hd12_eq : d 1 = d 2 := by omega
            by_cases hc_le : c₃ 1 ≤ c₃ 2
            · have hm1 : ((d 1 : ℤ) - 1) * w (u 2) 1 ≤ (d 2 : ℤ) * w (u 2) 1 :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos (u 2) 1))
              have hm2 : (c₃ 1 : ℤ) * w (u 2) 2 ≤ (c₃ 2 : ℤ) * w (u 2) 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hc_le) (le_of_lt (hpos (u 2) 2))
              linarith
            · have hc1_eq : c₃ 1 = c₃ 2 + 1 := by omega
              have hpar : (c₃ 1 + c₃ 2) % 2 = 1 := by omega
              exfalso; exact hobs_par ⟨hpar, hd_pos, fun h => False.elim (hodd_d h)⟩
        · -- `u 2` vs `u 2`:
          linarith [hpos (u 2) 1]
    · have hc_pos : 1 ≤ c₃ r₂ := by simpa [hx_u] using hxk
      exact hnum₃ r₁ r₂ hc_pos

/-- Closed-form Walrasian lower-bound witness `Pstar` for any `0`-overlap `b = 2` state
`(0, d₁, d₂, d₃)` (`d₃ ≤ d₂ ≤ d₁`) in which `s₀ ∈ A` holds `(1, 0, 0)`, `ap ∈ A` holds `(0, d₁, 0)`,
`b₁ ∈ B` holds `(0, d₂, 0)`, and `b₂ ∈ B` holds `(0, d₃, 0)` with `(d₂ - d₃) * β b₂ ≤ (d₂ - d₃) * β b₁`. -/
private lemma s0A_pstar_walrasian
    {w : Fin 4 → Fin 3 → ℤ}
    {d₁ d₂ d₃ : ℕ} (hd32 : d₃ ≤ d₂) (hd21 : d₂ ≤ d₁)
    {s₀ ap b₁ b₂ : Fin 4}
    (hs0_ap : s₀ ≠ ap) (hs0_b1 : s₀ ≠ b₁) (hs0_b2 : s₀ ≠ b₂)
    (hap_b1 : ap ≠ b₁) (hap_b2 : ap ≠ b₂) (hb1_b2 : b₁ ≠ b₂)
    (hcov : ∀ i : Fin 4, i = s₀ ∨ i = ap ∨ i = b₁ ∨ i = b₂)
    (hβ_s0 : (∏ l : Fin 4, w l 2) < w s₀ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2))
    (hβ_ap : (∏ l : Fin 4, w l 2) < w ap 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap, w l 2))
    (hβ_b1 : w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2) < (∏ l : Fin 4, w l 2))
    (hβ_b2 : w b₂ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2) < (∏ l : Fin 4, w l 2))
    (hβ_b21 : w b₂ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2) ≤
      w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2))
    {y : Fin 4 → Fin 3 → ℕ}
    (hv_s0 : ∀ r : Fin 4, typeVal (w r) (y s₀) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase r, w l 2) =
      w r 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase r, w l 2))
    (hv_ap : ∀ r : Fin 4, typeVal (w r) (y ap) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase r, w l 2) =
      (d₁ : ℤ) * (w r 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase r, w l 2)))
    (hv_b1 : ∀ r : Fin 4, typeVal (w r) (y b₁) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase r, w l 2) =
      (d₂ : ℤ) * (w r 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase r, w l 2)))
    (hv_b2 : ∀ r : Fin 4, typeVal (w r) (y b₂) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase r, w l 2) =
      (d₃ : ℤ) * (w r 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase r, w l 2)))
    (hw_s0_ap : w ap 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap, w l 2) +
        (d₁ : ℤ) * (w s₀ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2)) ≤
      w s₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2) +
        (d₁ : ℤ) * (w ap 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap, w l 2)))
    (hw_s0_b1 : w b₁ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2) +
        (d₂ : ℤ) * (w s₀ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2)) ≤
      w s₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2) +
        (d₂ : ℤ) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)))
    (hw_cyc_b1 : w b₁ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2) +
        (d₁ : ℤ) * (w s₀ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2)) +
        (d₂ : ℤ) * (w ap 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap, w l 2)) ≤
      w s₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2) +
        (d₁ : ℤ) * (w ap 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap, w l 2)) +
        (d₂ : ℤ) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)))
    (hw_cyc_b2 : w b₂ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2) +
        (d₂ : ℤ) * (w s₀ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2)) +
        (d₃ : ℤ) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)) ≤
      w s₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2) +
        (d₂ : ℤ) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)) +
        (d₃ : ℤ) * (w b₂ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2)))
    (hw_4cyc_b2 : w b₂ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2) +
        (d₁ : ℤ) * (w s₀ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2)) +
        (d₂ : ℤ) * (w ap 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap, w l 2)) +
        (d₃ : ℤ) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)) ≤
      w s₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2) +
        (d₁ : ℤ) * (w ap 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap, w l 2)) +
        (d₂ : ℤ) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)) +
        (d₃ : ℤ) * (w b₂ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2)))
    (hw_cyc_ap : w ap 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap, w l 2) +
        (d₂ : ℤ) * (w s₀ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2)) +
        (d₁ : ℤ) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)) ≤
      w s₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2) +
        (d₁ : ℤ) * (w ap 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap, w l 2)) +
        (d₂ : ℤ) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2))) :
    let D : ℤ := ∏ l : Fin 4, w l 2
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    let pb2 : ℤ := (d₃ : ℤ) * β b₂
    let pb1 : ℤ := pb2 + ((d₂ : ℤ) - (d₃ : ℤ)) * β b₁
    let ps0 : ℤ := min (pb1 + α s₀ - (d₂ : ℤ) * β s₀)
      (pb1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap + α s₀ - (d₁ : ℤ) * β s₀)
    let pap : ℤ := min (pb1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap) (ps0 + (d₁ : ℤ) * β ap - α ap)
    let Pstar : Fin 4 → ℤ := fun i =>
      if i = s₀ then ps0 else if i = ap then pap else if i = b₁ then pb1 else pb2
    (∀ i : Fin 4, Pstar i ≤ typeVal (w i) (y i) * σ i) ∧
    (∀ i j : Fin 4, typeVal (w i) (y j) * σ i - Pstar j ≤ typeVal (w i) (y i) * σ i - Pstar i) ∧
    ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ pap - pb1 := by
  intro D σ α β pb2 pb1 ps0 pap Pstar
  change D < β s₀ at hβ_s0
  change D < β ap at hβ_ap
  change β b₁ < D at hβ_b1
  change β b₂ < D at hβ_b2
  change β b₂ ≤ β b₁ at hβ_b21
  change α ap + (d₁ : ℤ) * β s₀ ≤ α s₀ + (d₁ : ℤ) * β ap at hw_s0_ap
  change α b₁ + (d₂ : ℤ) * β s₀ ≤ α s₀ + (d₂ : ℤ) * β b₁ at hw_s0_b1
  change α b₁ + (d₁ : ℤ) * β s₀ + (d₂ : ℤ) * β ap ≤ α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ at hw_cyc_b1
  change α b₂ + (d₂ : ℤ) * β s₀ + (d₃ : ℤ) * β b₁ ≤ α s₀ + (d₂ : ℤ) * β b₁ + (d₃ : ℤ) * β b₂ at hw_cyc_b2
  change α b₂ + (d₁ : ℤ) * β s₀ + (d₂ : ℤ) * β ap + (d₃ : ℤ) * β b₁ ≤
    α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ + (d₃ : ℤ) * β b₂ at hw_4cyc_b2
  change α ap + (d₂ : ℤ) * β s₀ + (d₁ : ℤ) * β b₁ ≤ α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ at hw_cyc_ap
  have hdiff_b : ((d₂ : ℤ) - (d₃ : ℤ)) * β b₂ ≤ ((d₂ : ℤ) - (d₃ : ℤ)) * β b₁ :=
    mul_le_mul_of_nonneg_left hβ_b21 (by omega)
  have hPs0 : Pstar s₀ = ps0 := by simp [Pstar]
  have hPap : Pstar ap = pap := by simp [Pstar, Ne.symm hs0_ap]
  have hPb1 : Pstar b₁ = pb1 := by simp [Pstar, Ne.symm hs0_b1, Ne.symm hap_b1]
  have hPb2 : Pstar b₂ = pb2 := by simp [Pstar, Ne.symm hs0_b2, Ne.symm hap_b2, Ne.symm hb1_b2]
  have hps0_1 : ps0 ≤ pb1 + α s₀ - (d₂ : ℤ) * β s₀ := min_le_left _ _
  have hps0_2 : ps0 ≤ pb1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap + α s₀ - (d₁ : ℤ) * β s₀ :=
    min_le_right _ _
  have hpap_1 : pap ≤ pb1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap := min_le_left _ _
  have hpap_2 : pap ≤ ps0 + (d₁ : ℤ) * β ap - α ap := min_le_right _ _
  have hpb1_le_s0 : pb1 ≤ (d₂ : ℤ) * β s₀ := by
    dsimp [pb1, pb2]
    have h1 : (d₃ : ℤ) * β b₂ ≤ (d₃ : ℤ) * β s₀ :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h2 : ((d₂ : ℤ) - (d₃ : ℤ)) * β b₁ ≤ ((d₂ : ℤ) - (d₃ : ℤ)) * β s₀ :=
      mul_le_mul_of_nonneg_left (by linarith) (by omega)
    linarith
  have hpb1_le_ap : pb1 ≤ (d₂ : ℤ) * β ap := by
    dsimp [pb1, pb2]
    have h1 : (d₃ : ℤ) * β b₂ ≤ (d₃ : ℤ) * β ap :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h2 : ((d₂ : ℤ) - (d₃ : ℤ)) * β b₁ ≤ ((d₂ : ℤ) - (d₃ : ℤ)) * β ap :=
      mul_le_mul_of_nonneg_left (by linarith) (by omega)
    linarith
  have hs0_b2_le : (d₃ : ℤ) * β s₀ - α s₀ ≤ pb2 - ps0 := by
    have hstep : ((d₂ : ℤ) - (d₃ : ℤ)) * β b₁ ≤ ((d₂ : ℤ) - (d₃ : ℤ)) * β s₀ :=
      mul_le_mul_of_nonneg_left (by linarith) (by omega)
    dsimp [pb1] at hps0_1; linarith
  have hs0_ap_le : (d₁ : ℤ) * β s₀ - α s₀ ≤ pap - ps0 := by
    suffices h : ps0 + (d₁ : ℤ) * β s₀ - α s₀ ≤ pap by linarith
    refine le_min ?_ (by linarith [hw_s0_ap])
    linarith [hps0_2]
  have hb1_s0_le : α b₁ - ps0 ≤ (d₂ : ℤ) * β b₁ - pb1 := by
    suffices h : pb1 + α b₁ - (d₂ : ℤ) * β b₁ ≤ ps0 by linarith
    refine le_min ?_ ?_
    · linarith [hw_s0_b1]
    · linarith [hw_cyc_b1]
  have hb2_s0_le : α b₂ ≤ ps0 := by
    refine le_min ?_ ?_
    · dsimp [pb1, pb2]; linarith [hw_cyc_b2]
    · dsimp [pb1, pb2]; linarith [hw_4cyc_b2]
  have hb1_ap_le : (d₁ : ℤ) * β b₁ - pap ≤ (d₂ : ℤ) * β b₁ - pb1 := by
    have h1 : ((d₁ : ℤ) - (d₂ : ℤ)) * β b₁ ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β ap :=
      mul_le_mul_of_nonneg_left (by linarith) (by omega)
    have hps0_lb : pb1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β b₁ + α ap - (d₁ : ℤ) * β ap ≤ ps0 := by
      refine le_min ?_ ?_
      · linarith [hw_cyc_ap]
      · linarith [hw_s0_ap, h1]
    have hpap_lb : pb1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β b₁ ≤ pap :=
      le_min (by linarith) (by linarith [hps0_lb])
    linarith
  have hb2_ap_le : (d₁ : ℤ) * β b₂ - pap ≤ (d₃ : ℤ) * β b₂ - pb2 := by
    have hstep : ((d₁ : ℤ) - (d₂ : ℤ)) * β b₂ ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β b₁ :=
      mul_le_mul_of_nonneg_left hβ_b21 (by omega)
    dsimp [pb1, pb2] at hb1_ap_le ⊢
    linarith [hdiff_b, hb1_ap_le]
  have hpap_gap : ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ pap - pb1 := by
    have h1 : ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β ap :=
      mul_le_mul_of_nonneg_left (le_of_lt hβ_ap) (by omega)
    have h2 : ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β s₀ :=
      mul_le_mul_of_nonneg_left (le_of_lt hβ_s0) (by omega)
    have hps0_lb : pb1 + ((d₁ : ℤ) - (d₂ : ℤ)) * D + α ap - (d₁ : ℤ) * β ap ≤ ps0 := by
      refine le_min ?_ ?_
      · linarith [hw_s0_ap, h2]
      · linarith [hw_s0_ap, h1]
    suffices h : pb1 + ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ pap by linarith
    exact le_min (by linarith) (by linarith [hps0_lb])
  have hv_s0' : ∀ r : Fin 4, typeVal (w r) (y s₀) * σ r = α r := hv_s0
  have hv_ap' : ∀ r : Fin 4, typeVal (w r) (y ap) * σ r = (d₁ : ℤ) * β r := hv_ap
  have hv_b1' : ∀ r : Fin 4, typeVal (w r) (y b₁) * σ r = (d₂ : ℤ) * β r := hv_b1
  have hv_b2' : ∀ r : Fin 4, typeVal (w r) (y b₂) * σ r = (d₃ : ℤ) * β r := hv_b2
  have hpb1_le_b1 : pb1 ≤ (d₂ : ℤ) * β b₁ := by
    dsimp [pb1, pb2]
    have hm : (d₃ : ℤ) * β b₂ ≤ (d₃ : ℤ) * β b₁ :=
      mul_le_mul_of_nonneg_left hβ_b21 (Nat.cast_nonneg _)
    linarith
  refine ⟨?_, ?_, hpap_gap⟩
  · intro i
    rcases hcov i with hi | hi | hi | hi <;> rw [hi]
    · rw [hPs0, hv_s0']; linarith [hps0_1, hpb1_le_s0]
    · rw [hPap, hv_ap']; linarith [hpap_1, hpb1_le_ap]
    · rw [hPb1, hv_b1']; exact hpb1_le_b1
    · rw [hPb2, hv_b2']
  · intro i j
    rcases hcov i with hi | hi | hi | hi <;> rcases hcov j with hj | hj | hj | hj
    · rw [hi, hj]
    · rw [hi, hj, hPs0, hPap, hv_s0', hv_ap']; linarith [hs0_ap_le]
    · rw [hi, hj, hPs0, hPb1, hv_s0', hv_b1']; linarith [hps0_1]
    · rw [hi, hj, hPs0, hPb2, hv_s0', hv_b2']; linarith [hs0_b2_le]
    · rw [hi, hj, hPap, hPs0, hv_ap', hv_s0']; linarith [hpap_2]
    · rw [hi, hj]
    · rw [hi, hj, hPap, hPb1, hv_ap', hv_b1']; linarith [hpap_1]
    · rw [hi, hj, hPap, hPb2, hv_ap', hv_b2']
      have hstep : ((d₂ : ℤ) - (d₃ : ℤ)) * β b₁ ≤ ((d₂ : ℤ) - (d₃ : ℤ)) * β ap :=
        mul_le_mul_of_nonneg_left (by linarith) (by omega)
      dsimp [pb1] at hpap_1; linarith
    · rw [hi, hj, hPb1, hPs0, hv_b1', hv_s0']; linarith [hb1_s0_le]
    · rw [hi, hj, hPb1, hPap, hv_b1', hv_ap']; linarith [hb1_ap_le]
    · rw [hi, hj]
    · rw [hi, hj, hPb1, hPb2, hv_b1', hv_b2']; dsimp [pb1, pb2]; linarith
    · rw [hi, hj, hPb2, hPs0, hv_b2', hv_s0']; dsimp [pb2]; linarith [hb2_s0_le]
    · rw [hi, hj, hPb2, hPap, hv_b2', hv_ap']; linarith [hb2_ap_le]
    · rw [hi, hj, hPb2, hPb1, hv_b2', hv_b1']; dsimp [pb1, pb2]; linarith [hdiff_b]
    · rw [hi, hj]

/-- `EFX₀` closure helper for `s₀ ∈ A` on `(0, d₁, d₂, d₃)` (`0 ≤ d₃ ≤ d₂ ≤ d₁`, `1 ≤ d₂`,
`d₃ = 0 ∨ d₂ ≤ d₃ + 1`) when the three explicit obstructions (`obs_k0`, `obs_cap0`, `obs_b`) vanish. -/
private lemma s0A_efx0_of_no_obs
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    {d₁ d₂ d₃ : ℕ} (hd32 : d₃ ≤ d₂) (hd21 : d₂ ≤ d₁) (hd2_pos : 1 ≤ d₂)
    (hd_tail : d₃ = 0 ∨ d₂ ≤ d₃ + 1)
    {s₀ ap b₁ b₂ : Fin 4}
    (hs0_b1 : s₀ ≠ b₁)
    (hcov : ∀ i : Fin 4, i = s₀ ∨ i = ap ∨ i = b₁ ∨ i = b₂)
    (hs0_21 : w s₀ 2 < w s₀ 1) (hap_21 : w ap 2 < w ap 1)
    (hb1_12 : w b₁ 1 < w b₁ 2) (hb2_12 : w b₂ 1 < w b₂ 2)
    {y : Fin 4 → Fin 3 → ℕ} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hy_s0 : y s₀ = fun k => if k = 0 then 1 else 0)
    (hy_ap : y ap = fun k => if k = 1 then d₁ else 0)
    (hy_b1 : y b₁ = fun k => if k = 1 then d₂ else 0)
    (hy_b2 : y b₂ = fun k => if k = 1 then d₃ else 0)
    (hy_other : ∀ i : Fin 4, i ≠ s₀ → y i 0 = 0 ∧ y i 2 = 0)
    (hsurp : ∀ i : Fin 4,
      P i ≤ typeVal (w i) (y i) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2))
    (hwal : ∀ i j : Fin 4,
      typeVal (w i) (y j) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) - P j ≤
        typeVal (w i) (y i) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) - P i)
    (hc_water : ∀ i j : Fin 4, 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 2) ≤ P i + (c i : ℤ) * (∏ l : Fin 4, w l 2))
    (hc_prio : ∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 2) + 1 ≤ P i + (c i : ℤ) * (∏ l : Fin 4, w l 2))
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
    (hPb2_eq : P b₂ = (d₃ : ℤ) * (w b₂ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2)))
    (hPb1_eq : P b₁ = P b₂ +
      ((d₂ : ℤ) - (d₃ : ℤ)) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)))
    (hPap_gap : ((d₁ : ℤ) - (d₂ : ℤ)) * (∏ l : Fin 4, w l 2) ≤ P ap - P b₁)
    (hno_k0 : ¬ (1 ≤ c s₀ ∧
      ((w b₁ 0 < w b₁ 2 ∧ (d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < (c s₀ : ℤ) * w b₁ 2) ∨
       (w b₂ 0 < w b₂ 2 ∧ (d₃ : ℤ) * w b₂ 1 + (c b₂ : ℤ) * w b₂ 2 < (c s₀ : ℤ) * w b₂ 2))))
    (hno_cap0 : ¬ (c ap = 0 ∧
      ((w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1) ∨
       ((d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < ((d₁ - 1 : ℕ) : ℤ) * w b₁ 1) ∨
       ((d₃ : ℤ) * w b₂ 1 + (c b₂ : ℤ) * w b₂ 2 < ((d₁ - 1 : ℕ) : ℤ) * w b₂ 1))))
    (hno_b : ¬ ((d₃ = 0 ∧ 2 ≤ d₂ ∧ (c b₂ : ℤ) * w b₂ 2 < ((d₂ - 1 : ℕ) : ℤ) * w b₂ 1 + (c b₁ : ℤ) * w b₂ 2) ∨
      (1 ≤ d₃ ∧ (c b₁ + c b₂) % 2 = 1 ∧
        (d₂ = d₃ + 1 → c b₂ = c b₁ + 1 ∧ 2 * w b₁ 1 < w b₁ 2)))) :
    IsTypeCountEFX0 w (fun i k => y i k + if k = 2 then c i else 0) := by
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
  have hβ_ap : D < β ap := by rw [← hσD ap]; exact mul_lt_mul_of_pos_right hap_21 (hσ_pos ap)
  have hβ_b1 : β b₁ < D := by rw [← hσD b₁]; exact mul_lt_mul_of_pos_right hb1_12 (hσ_pos b₁)
  have hβ_b1_pos : 0 < β b₁ := mul_pos (hpos b₁ 1) (hσ_pos b₁)
  have hβ_b2_pos : 0 < β b₂ := mul_pos (hpos b₂ 1) (hσ_pos b₂)
  change P b₂ = (d₃ : ℤ) * β b₂ at hPb2_eq
  change P b₁ = P b₂ + ((d₂ : ℤ) - (d₃ : ℤ)) * β b₁ at hPb1_eq
  change ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ P ap - P b₁ at hPap_gap
  have hPb2_nn : 0 ≤ P b₂ := by
    rw [hPb2_eq]; exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hβ_b2_pos)
  have hPb1_ge_b2 : P b₂ ≤ P b₁ := by
    rw [hPb1_eq]
    have : 0 ≤ ((d₂ : ℤ) - (d₃ : ℤ)) * β b₁ := mul_nonneg (by omega) (le_of_lt hβ_b1_pos)
    linarith
  -- Key water-filling count relations among `ap`, `b₁`, `b₂`:
  have hcap_le_cb1 : 1 ≤ c ap → (d₁ : ℤ) - (d₂ : ℤ) + (c ap : ℤ) ≤ (c b₁ : ℤ) := by
    intro hcap
    have hpr := hc_prio b₁ ap hb1_12 (le_of_lt hap_21) hcap
    change P ap + ((c ap - 1 : ℕ) : ℤ) * D + 1 ≤ P b₁ + (c b₁ : ℤ) * D at hpr
    have hlt : ((d₁ : ℤ) - (d₂ : ℤ) + ((c ap - 1 : ℕ) : ℤ)) * D < (c b₁ : ℤ) * D := by
      have : ((d₁ : ℤ) - (d₂ : ℤ) + ((c ap - 1 : ℕ) : ℤ)) * D =
          ((d₁ : ℤ) - (d₂ : ℤ)) * D + ((c ap - 1 : ℕ) : ℤ) * D := by ring
      linarith
    have : (d₁ : ℤ) - (d₂ : ℤ) + ((c ap - 1 : ℕ) : ℤ) < (c b₁ : ℤ) :=
      lt_of_mul_lt_mul_right hlt (le_of_lt hD_pos)
    omega
  have hcb1_le_cb2_of_gt : d₃ < d₂ → c b₁ ≤ c b₂ := by
    intro hgt
    by_cases h0 : c b₁ = 0
    · omega
    · have hw := hc_water b₂ b₁ (by omega)
      change P b₁ + ((c b₁ - 1 : ℕ) : ℤ) * D ≤ P b₂ + (c b₂ : ℤ) * D at hw
      have hPgt : P b₂ < P b₁ := by
        rw [hPb1_eq]
        have : 0 < ((d₂ : ℤ) - (d₃ : ℤ)) * β b₁ := mul_pos (by omega) hβ_b1_pos
        linarith
      have hlt : ((c b₁ - 1 : ℕ) : ℤ) * D < (c b₂ : ℤ) * D := by linarith
      have : ((c b₁ - 1 : ℕ) : ℤ) < (c b₂ : ℤ) := lt_of_mul_lt_mul_right hlt (le_of_lt hD_pos)
      omega
  have hcb1_le_cb2 : c b₁ ≤ c b₂ := by
    by_cases hgt : d₃ < d₂
    · exact hcb1_le_cb2_of_gt hgt
    · have hEq : d₂ = d₃ := by omega
      have hd3_pos : 1 ≤ d₃ := by omega
      have hPeq : P b₁ = P b₂ := by rw [hPb1_eq, hEq]; ring
      have hsucc : c b₁ ≤ c b₂ + 1 := by
        by_cases h0 : c b₁ = 0
        · omega
        · have hw := hc_water b₂ b₁ (by omega)
          change P b₁ + ((c b₁ - 1 : ℕ) : ℤ) * D ≤ P b₂ + (c b₂ : ℤ) * D at hw
          rw [hPeq] at hw
          have : ((c b₁ - 1 : ℕ) : ℤ) ≤ (c b₂ : ℤ) :=
            le_of_mul_le_mul_right (by linarith) hD_pos
          omega
      by_cases hle : c b₁ ≤ c b₂
      · exact hle
      · have h1 : c b₁ = c b₂ + 1 := by omega
        exfalso
        exact hno_b (Or.inr ⟨hd3_pos, by omega, fun h => by omega⟩)
  have hcb2_le_cb1_succ : 1 ≤ d₃ → c b₂ ≤ c b₁ + 1 := by
    intro hd3_pos
    rcases hd_tail with hd0 | hdt
    · omega
    · by_cases h0 : c b₂ = 0
      · omega
      · have hw := hc_water b₁ b₂ (by omega)
        change P b₂ + ((c b₂ - 1 : ℕ) : ℤ) * D ≤ P b₁ + (c b₁ : ℤ) * D at hw
        have hPlt : P b₁ - P b₂ < D := by
          rw [hPb1_eq]
          have : ((d₂ : ℤ) - (d₃ : ℤ)) * β b₁ ≤ 1 * β b₁ :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt hβ_b1_pos)
          linarith
        have hlt : ((c b₂ - 1 : ℕ) : ℤ) * D < ((c b₁ : ℤ) + 1) * D := by linarith
        have : ((c b₂ - 1 : ℕ) : ℤ) < (c b₁ : ℤ) + 1 :=
          lt_of_mul_lt_mul_right hlt (le_of_lt hD_pos)
        omega
  have hb2_vs_b1 : ((d₂ - 1 : ℕ) : ℤ) * w b₂ 1 + (c b₁ : ℤ) * w b₂ 2 ≤
      (d₃ : ℤ) * w b₂ 1 + (c b₂ : ℤ) * w b₂ 2 := by
    by_cases hd3_0 : d₃ = 0
    · rw [hd3_0]; simp only [Nat.cast_zero, zero_mul, zero_add]
      by_cases hd2_1 : d₂ = 1
      · rw [hd2_1]; simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcb1_le_cb2) (le_of_lt (hpos b₂ 2))
      · by_contra hgt; push Not at hgt
        exact hno_b (Or.inl ⟨hd3_0, by omega, hgt⟩)
    · have hd3_pos : 1 ≤ d₃ := by omega
      rcases hd_tail with hd0 | hdt
      · exact False.elim (hd3_0 hd0)
      · have hm1 : ((d₂ - 1 : ℕ) : ℤ) * w b₂ 1 ≤ (d₃ : ℤ) * w b₂ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos b₂ 1))
        have hm2 : (c b₁ : ℤ) * w b₂ 2 ≤ (c b₂ : ℤ) * w b₂ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcb1_le_cb2) (le_of_lt (hpos b₂ 2))
        linarith
  have hcap0_of_cb1_0 : c b₁ = 0 → c ap = 0 := by
    intro h0; by_contra hne; have := hcap_le_cb1 (by omega); omega
  refine isTypeCountEFX0_of_b2_0ov hpos s₀ hy_s0 hy_other hsurp hefx_mk
    (fun i hcs0 hwi02 => ?_) (fun j hjs0 hcj0 hyj1 => ?_)
    (fun i j his0 hjs0 hcj0 hyj1 => ?_) (fun i j hjs0 hcj hyj1 hwi12 => ?_)
  · -- `k = 0`, `1 ≤ c s₀`, `w i 0 < w i 2`:
    rcases hcov i with hi | hi | hi | hi <;> rw [hi] at hwi02 ⊢
    · right; rw [typeVal_fin3, hy_s0]; simp; linarith [hpos s₀ 0]
    · by_cases hb2_N : w b₂ 1 < w b₂ 0 ∧ w b₂ 2 < w b₂ 0
      · left
        have hαb2_gt : D < α b₂ := by
          rw [← hσD b₂]; exact mul_lt_mul_of_pos_right hb2_N.2 (hσ_pos b₂)
        have hw_b2_s0 := hwal b₂ s₀
        rw [typeVal_fin3, hy_s0, typeVal_fin3, hy_b2] at hw_b2_s0
        simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
          show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
          Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero, zero_add] at hw_b2_s0
        have hw_b2_s0' : α b₂ - P s₀ ≤ (d₃ : ℤ) * β b₂ - P b₂ := by
          dsimp [α, β, σ]; nlinarith [hw_b2_s0]
        linarith [hPb2_eq, hαb2_gt, hw_b2_s0']
      · right
        let N₀ : Finset (Fin 4) :=
          Finset.univ.filter (fun l : Fin 4 => w l 1 < w l 0 ∧ w l 2 < w l 0)
        have hap_not : ap ∉ N₀ := fun hm => by linarith [(Finset.mem_filter.mp hm).2.2]
        have hb2_not : b₂ ∉ N₀ := fun hm => hb2_N (Finset.mem_filter.mp hm).2
        have hsub : N₀ ⊆ {s₀, b₁} := by
          intro z hz
          rcases hcov z with hz' | hz' | hz' | hz' <;> rw [hz'] at hz ⊢
          · simp
          · exact False.elim (hap_not hz)
          · simp
          · exact False.elim (hb2_not hz)
        have hcard2 : ({s₀, b₁} : Finset (Fin 4)).card = 2 := Finset.card_pair hs0_b1
        change 1 < N₀.card at hN₀
        have hN_eq : N₀ = {s₀, b₁} := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hb1_N : b₁ ∈ N₀ := by rw [hN_eq]; simp
        have hαb1_gt : D < α b₁ := by
          rw [← hσD b₁]
          exact mul_lt_mul_of_pos_right (Finset.mem_filter.mp hb1_N).2.2 (hσ_pos b₁)
        have hw_b1_s0 := hwal b₁ s₀
        rw [typeVal_fin3, hy_s0, typeVal_fin3, hy_b1] at hw_b1_s0
        simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
          show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
          Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero, zero_add] at hw_b1_s0
        have hw_b1_s0' : α b₁ - P s₀ ≤ (d₂ : ℤ) * β b₁ - P b₁ := by
          dsimp [α, β, σ]; nlinarith [hw_b1_s0]
        have hw_ap_b1 := hwal ap b₁
        rw [typeVal_fin3, hy_b1, typeVal_fin3, hy_ap] at hw_ap_b1
        simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
          Nat.cast_zero, zero_mul, zero_add, add_zero] at hw_ap_b1
        have hPap_b1 : P ap - P b₁ ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β ap := by
          dsimp [β]; nlinarith [hw_ap_b1]
        have hd2_lt : (d₂ : ℤ) * β b₁ < (d₂ : ℤ) * D :=
          mul_lt_mul_of_pos_left hβ_b1 (by omega)
        have hd2m1 : ((d₂ : ℤ) - 1) * D ≤ ((d₂ : ℤ) - 1) * β ap :=
          mul_le_mul_of_nonneg_left (le_of_lt hβ_ap) (by omega)
        have hPap_s0 : P ap - P s₀ < (d₁ : ℤ) * β ap - D := by
          have : ((d₁ : ℤ) - (d₂ : ℤ)) * β ap + ((d₂ : ℤ) - 1) * β ap =
              (d₁ : ℤ) * β ap - β ap := by ring
          linarith [hPb2_nn, hPb1_ge_b2, hβ_ap]
        have hwat := hc_water ap s₀ hcs0
        change P s₀ + ((c s₀ - 1 : ℕ) : ℤ) * D ≤ P ap + (c ap : ℤ) * D at hwat
        have hc_cast : ((c s₀ - 1 : ℕ) : ℤ) * D = (c s₀ : ℤ) * D - D := by
          have : ((c s₀ - 1 : ℕ) : ℤ) = (c s₀ : ℤ) - 1 := by omega
          rw [this]; ring
        have hmul_lt : (c s₀ : ℤ) * D ≤ (d₁ : ℤ) * β ap + (c ap : ℤ) * D := by linarith
        have hmul' : ((c s₀ : ℤ) * w ap 2) * σ ap ≤
            ((d₁ : ℤ) * w ap 1 + (c ap : ℤ) * w ap 2) * σ ap := by
          calc ((c s₀ : ℤ) * w ap 2) * σ ap = (c s₀ : ℤ) * D := by rw [mul_assoc, hσD ap]
            _ ≤ (d₁ : ℤ) * β ap + (c ap : ℤ) * D := hmul_lt
            _ = ((d₁ : ℤ) * w ap 1 + (c ap : ℤ) * w ap 2) * σ ap := by
                dsimp [β]; rw [ ← hσD ap]; ring
        have hres := le_of_mul_le_mul_right hmul' (hσ_pos ap)
        rw [typeVal_fin3, hy_ap]; simpa using hres
    · right; rw [typeVal_fin3, hy_b1]
      simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
        Nat.cast_zero, zero_mul, zero_add, add_zero]
      by_contra hgt; push Not at hgt
      exact hno_k0 ⟨hcs0, Or.inl ⟨hwi02, hgt⟩⟩
    · right; rw [typeVal_fin3, hy_b2]
      simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
        Nat.cast_zero, zero_mul, zero_add, add_zero]
      by_contra hgt; push Not at hgt
      exact hno_k0 ⟨hcs0, Or.inr ⟨hwi02, hgt⟩⟩
  · -- `k = 1`, `c j = 0`, `i = s₀`:
    have hcap0_le : c ap = 0 → ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1 ≤ w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 := by
      intro h0; by_contra hgt; push Not at hgt; exact hno_cap0 ⟨h0, Or.inl hgt⟩
    rcases hcov j with hj | hj | hj | hj
    · exact False.elim (hjs0 hj)
    · rw [hj] at hcj0 ⊢; rw [hy_ap]; simp only [↓reduceIte]; exact hcap0_le hcj0
    · rw [hj] at hcj0 ⊢; rw [hy_b1]; simp only [↓reduceIte]
      have h1 : ((d₂ - 1 : ℕ) : ℤ) * w s₀ 1 ≤ ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1 :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos s₀ 1))
      linarith [hcap0_le (hcap0_of_cb1_0 hcj0)]
    · rw [hj] at hcj0 ⊢; rw [hy_b2]; simp only [↓reduceIte]
      have hcb1_0 : c b₁ = 0 := by omega
      have h1 : ((d₃ - 1 : ℕ) : ℤ) * w s₀ 1 ≤ ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1 :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos s₀ 1))
      linarith [hcap0_le (hcap0_of_cb1_0 hcb1_0)]
  · -- `k = 1`, `c j = 0`, `i ≠ s₀`:
    rcases hcov j with hj | hj | hj | hj
    · exact False.elim (hjs0 hj)
    · rw [hj] at hcj0 ⊢; rw [hy_ap]; simp only [↓reduceIte]
      rcases hcov i with hi | hi | hi | hi
      · exact False.elim (his0 hi)
      · rw [hi, hy_ap]; simp only [↓reduceIte]
        have hm : ((d₁ - 1 : ℕ) : ℤ) * w ap 1 ≤ (d₁ : ℤ) * w ap 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos ap 1))
        have hnn : 0 ≤ (c ap : ℤ) * w ap 2 :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos ap 2))
        linarith
      · rw [hi, hy_b1]; simp only [↓reduceIte]
        by_contra hgt; push Not at hgt; exact hno_cap0 ⟨hcj0, Or.inr (Or.inl hgt)⟩
      · rw [hi, hy_b2]; simp only [↓reduceIte]
        by_contra hgt; push Not at hgt; exact hno_cap0 ⟨hcj0, Or.inr (Or.inr hgt)⟩
    · rw [hj] at hcj0 ⊢; rw [hy_b1]; simp only [↓reduceIte]
      rcases hcov i with hi | hi | hi | hi
      · exact False.elim (his0 hi)
      · rw [hi, hy_ap]; simp only [↓reduceIte]
        have hm : ((d₂ - 1 : ℕ) : ℤ) * w ap 1 ≤ (d₁ : ℤ) * w ap 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos ap 1))
        have hnn : 0 ≤ (c ap : ℤ) * w ap 2 :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos ap 2))
        linarith
      · rw [hi, hy_b1]; simp only [↓reduceIte]
        have hm : ((d₂ - 1 : ℕ) : ℤ) * w b₁ 1 ≤ (d₂ : ℤ) * w b₁ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos b₁ 1))
        have hnn : 0 ≤ (c b₁ : ℤ) * w b₁ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos b₁ 2))
        linarith
      · rw [hi, hy_b2]; simp only [↓reduceIte]
        have h := hb2_vs_b1; rw [hcj0] at h; simpa using h
    · rw [hj] at hcj0 hyj1 ⊢; rw [hy_b2] at hyj1 ⊢; simp only [↓reduceIte] at hyj1 ⊢
      rcases hcov i with hi | hi | hi | hi
      · exact False.elim (his0 hi)
      · rw [hi, hy_ap]; simp only [↓reduceIte]
        have hm : ((d₃ - 1 : ℕ) : ℤ) * w ap 1 ≤ (d₁ : ℤ) * w ap 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos ap 1))
        have hnn : 0 ≤ (c ap : ℤ) * w ap 2 :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos ap 2))
        linarith
      · rw [hi, hy_b1]; simp only [↓reduceIte]
        have hm : ((d₃ - 1 : ℕ) : ℤ) * w b₁ 1 ≤ (d₂ : ℤ) * w b₁ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos b₁ 1))
        have hnn : 0 ≤ (c b₁ : ℤ) * w b₁ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos b₁ 2))
        linarith
      · rw [hi, hy_b2]; simp only [↓reduceIte]
        have hm : ((d₃ - 1 : ℕ) : ℤ) * w b₂ 1 ≤ (d₃ : ℤ) * w b₂ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos b₂ 1))
        have hnn : 0 ≤ (c b₂ : ℤ) * w b₂ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos b₂ 2))
        linarith
  · -- `k = 1`, `1 ≤ c j`, `w i 1 < w i 2` (`i ∈ {b₁, b₂}`):
    right
    have hi_B : i = b₁ ∨ i = b₂ := by
      rcases hcov i with hi | hi | hi | hi
      · exfalso; rw [hi] at hwi12; linarith
      · exfalso; rw [hi] at hwi12; linarith
      · exact Or.inl hi
      · exact Or.inr hi
    rcases hcov j with hj | hj | hj | hj
    · exact False.elim (hjs0 hj)
    · rw [hj] at hcj hyj1 ⊢; rw [hy_ap]; simp only [↓reduceIte]
      have hgap := hcap_le_cb1 hcj
      have hd1_cast : ((d₁ - 1 : ℕ) : ℤ) = ((d₂ - 1 : ℕ) : ℤ) + ((d₁ : ℤ) - (d₂ : ℤ)) := by omega
      rcases hi_B with hi | hi <;> rw [hi]
      · rw [typeVal_fin3, hy_b1]
        simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
          Nat.cast_zero, zero_mul, zero_add, add_zero]
        have hm0 : ((d₂ - 1 : ℕ) : ℤ) * w b₁ 1 ≤ (d₂ : ℤ) * w b₁ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos b₁ 1))
        have hm1 : ((d₁ : ℤ) - (d₂ : ℤ)) * w b₁ 1 ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * w b₁ 2 :=
          mul_le_mul_of_nonneg_left (le_of_lt hb1_12) (by omega)
        have hm2 : ((d₁ : ℤ) - (d₂ : ℤ) + (c ap : ℤ)) * w b₁ 2 ≤ (c b₁ : ℤ) * w b₁ 2 :=
          mul_le_mul_of_nonneg_right hgap (le_of_lt (hpos b₁ 2))
        rw [hd1_cast]; linarith
      · rw [typeVal_fin3, hy_b2]
        simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
          Nat.cast_zero, zero_mul, zero_add, add_zero]
        have hm1 : ((d₁ : ℤ) - (d₂ : ℤ)) * w b₂ 1 ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * w b₂ 2 :=
          mul_le_mul_of_nonneg_left (le_of_lt hb2_12) (by omega)
        have hm2 : ((d₁ : ℤ) - (d₂ : ℤ) + (c ap : ℤ)) * w b₂ 2 ≤ (c b₁ : ℤ) * w b₂ 2 :=
          mul_le_mul_of_nonneg_right hgap (le_of_lt (hpos b₂ 2))
        rw [hd1_cast]; linarith [hb2_vs_b1]
    · rw [hj] at hcj hyj1 ⊢; rw [hy_b1]; simp only [↓reduceIte]
      rcases hi_B with hi | hi <;> rw [hi]
      · rw [typeVal_fin3, hy_b1]
        simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
          Nat.cast_zero, zero_mul, zero_add, add_zero]
        have hm : ((d₂ - 1 : ℕ) : ℤ) * w b₁ 1 ≤ (d₂ : ℤ) * w b₁ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos b₁ 1))
        linarith
      · rw [typeVal_fin3, hy_b2]
        simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
          Nat.cast_zero, zero_mul, zero_add, add_zero]
        exact hb2_vs_b1
    · rw [hj] at hcj hyj1 ⊢; rw [hy_b2] at hyj1 ⊢; simp only [↓reduceIte] at hyj1 ⊢
      rcases hi_B with hi | hi <;> rw [hi]
      · rw [typeVal_fin3, hy_b1]
        simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
          Nat.cast_zero, zero_mul, zero_add, add_zero]
        have hsucc := hcb2_le_cb1_succ hyj1
        by_cases hle : c b₂ ≤ c b₁
        · have hm1 : ((d₃ - 1 : ℕ) : ℤ) * w b₁ 1 ≤ (d₂ : ℤ) * w b₁ 1 :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos b₁ 1))
          have hm2 : (c b₂ : ℤ) * w b₁ 2 ≤ (c b₁ : ℤ) * w b₁ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (le_of_lt (hpos b₁ 2))
          linarith
        · have hcb2_eq : c b₂ = c b₁ + 1 := by omega
          have hpar : (c b₁ + c b₂) % 2 = 1 := by omega
          rcases hd_tail with hd0 | hdt
          · omega
          · by_cases hodd : d₂ = d₃ + 1
            · have hw_2le : w b₁ 2 ≤ 2 * w b₁ 1 := by
                by_contra hgt; push Not at hgt
                exact hno_b (Or.inr ⟨hyj1, hpar, fun _ => ⟨hcb2_eq, hgt⟩⟩)
              have hcast : ((d₃ - 1 : ℕ) : ℤ) = (d₃ : ℤ) - 1 := by omega
              rw [hcast, hodd, hcb2_eq]; push_cast; linarith
            · exfalso
              exact hno_b (Or.inr ⟨hyj1, hpar, fun h => False.elim (hodd h)⟩)
      · rw [typeVal_fin3, hy_b2]
        simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
          Nat.cast_zero, zero_mul, zero_add, add_zero]
        have hm : ((d₃ - 1 : ℕ) : ℤ) * w b₂ 1 ≤ (d₃ : ℤ) * w b₂ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos b₂ 1))
        linarith

/-- Near-balanced (`1 ≤ d₃ ≤ d₂ ≤ d₁ ≤ d₃ + 1`) `s₀ ∈ B` water-filling bounds and `EFX₀`
obstruction helper: every `{a₁, a₂, bp} × {a₁, a₂, bp}` pair is automatically `EFX₀`,
`c a₁, c a₂ ∈ {c bp - 1, c bp}`, and any `EFX₀` failure reduces either to `s₀` envying some
`j ∈ {a₁, a₂, bp}` at `k = 1` or to `1 ≤ c s₀` with some `i ∉ N₀` envying `(0, 0, c s₀)`. -/
private lemma s0B_bal_efx0_or_obs
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {d₁ d₂ d₃ : ℕ} (hd3_pos : 1 ≤ d₃) (hd32 : d₃ ≤ d₂) (hd21 : d₂ ≤ d₁) (hd13 : d₁ ≤ d₃ + 1)
    {s₀ bp a₁ a₂ : Fin 4}
    (hcov : ∀ i : Fin 4, i = a₁ ∨ i = a₂ ∨ i = s₀ ∨ i = bp)
    (ha1_21 : w a₁ 2 < w a₁ 1) (ha2_21 : w a₂ 2 < w a₂ 1) (hbp_12 : w bp 1 < w bp 2)
    {y : Fin 4 → Fin 3 → ℕ} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hy_s0 : y s₀ = fun k => if k = 0 then 1 else 0)
    (hy_a1 : y a₁ = fun k => if k = 1 then d₁ else 0)
    (hy_a2 : y a₂ = fun k => if k = 1 then d₂ else 0)
    (hy_bp : y bp = fun k => if k = 1 then d₃ else 0)
    (hwal : ∀ i j : Fin 4,
      typeVal (w i) (y j) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) - P j ≤
        typeVal (w i) (y i) * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) - P i)
    (hc_water : ∀ i j : Fin 4, 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 2) ≤ P i + (c i : ℤ) * (∏ l : Fin 4, w l 2))
    (hc_prio : ∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 2) + 1 ≤ P i + (c i : ℤ) * (∏ l : Fin 4, w l 2))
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
    (hefx : ¬ IsTypeCountEFX0 w (fun i k => y i k + if k = 2 then c i else 0)) :
    c a₁ ≤ c bp ∧ (d₁ = d₃ → c bp ≤ c a₁ + 1) ∧
    c a₂ ≤ c bp ∧ (d₂ = d₃ → c bp ≤ c a₂ + 1) ∧
    ((w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1 + (c a₁ : ℤ) * w s₀ 2) ∨
     (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₂ - 1 : ℕ) : ℤ) * w s₀ 1 + (c a₂ : ℤ) * w s₀ 2) ∨
     (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₃ - 1 : ℕ) : ℤ) * w s₀ 1 + (c bp : ℤ) * w s₀ 2) ∨
     (1 ≤ c s₀ ∧
      ((w a₁ 0 < w a₁ 2 ∧ (d₁ : ℤ) * w a₁ 1 + (c a₁ : ℤ) * w a₁ 2 < (c s₀ : ℤ) * w a₁ 2) ∨
       (w a₂ 0 < w a₂ 2 ∧ (d₂ : ℤ) * w a₂ 1 + (c a₂ : ℤ) * w a₂ 2 < (c s₀ : ℤ) * w a₂ 2) ∨
       (w bp 0 < w bp 2 ∧ (d₃ : ℤ) * w bp 1 + (c bp : ℤ) * w bp 2 < (c s₀ : ℤ) * w bp 2)))) := by
  let D : ℤ := ∏ l : Fin 4, w l 2
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 2 then c i else 0
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hval_d : ∀ (u : Fin 4) (du : ℕ), (y u = fun k => if k = 1 then du else 0) →
      ∀ r : Fin 4, typeVal (w r) (y u) = (du : ℤ) * w r 1 := by
    intro u du hyu r; rw [typeVal_fin3, hyu]; simp
  have hx_s0 : ∀ r : Fin 4, typeVal (w r) (x s₀) = w r 0 + (c s₀ : ℤ) * w r 2 := by
    intro r; rw [typeVal_fin3]; dsimp [x]; rw [hy_s0]; simp
  have hx_d : ∀ (u : Fin 4) (du : ℕ), (y u = fun k => if k = 1 then du else 0) →
      ∀ r : Fin 4, typeVal (w r) (x u) = (du : ℤ) * w r 1 + (c u : ℤ) * w r 2 := by
    intro u du hyu r; rw [typeVal_fin3]; dsimp [x]; rw [hyu]; simp
  have hca_bounds : ∀ (a : Fin 4) (da : ℕ),
      d₃ ≤ da → w a 2 < w a 1 →
      (y a = fun k => if k = 1 then da else 0) →
      c a ≤ c bp ∧ (da = d₃ → c bp ≤ c a + 1) := by
    intro a da hlo ha21 hya
    constructor
    · by_cases hca : 1 ≤ c a
      · have hw_bp_a := hwal bp a
        rw [hval_d a da hya bp, hval_d bp d₃ hy_bp bp] at hw_bp_a
        have hβbp_pos : 0 < w bp 1 * σ bp := mul_pos (hpos bp 1) (hσ_pos bp)
        have hdiff_nn : 0 ≤ ((da : ℤ) - (d₃ : ℤ)) * (w bp 1 * σ bp) :=
          mul_nonneg (by omega) (le_of_lt hβbp_pos)
        dsimp [σ] at hdiff_nn
        have hring1 : ((da : ℤ) - (d₃ : ℤ)) *
            (w bp 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bp, w l 2)) =
            (da : ℤ) * w bp 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bp, w l 2) -
            (d₃ : ℤ) * w bp 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bp, w l 2) := by ring
        rw [hring1] at hdiff_nn
        have hPbp_le : P bp ≤ P a := by linarith
        have hpr := hc_prio bp a hbp_12 (le_of_lt ha21) hca
        have hlt : ((c a - 1 : ℕ) : ℤ) * D < (c bp : ℤ) * D := by dsimp [D]; linarith
        have hnat : c a - 1 < c bp := by
          have := (mul_lt_mul_iff_left₀ hD_pos).mp hlt; omega
        omega
      · omega
    · intro hda_eq
      by_cases hcbp : 1 ≤ c bp
      · have hw_a_bp := hwal a bp
        rw [hval_d bp d₃ hy_bp a, hval_d a da hya a, hda_eq] at hw_a_bp
        have hPa_le : P a ≤ P bp := by linarith
        have hwt := hc_water a bp hcbp
        have hle : ((c bp - 1 : ℕ) : ℤ) * D ≤ (c a : ℤ) * D := by dsimp [D]; linarith
        have hnat : c bp - 1 ≤ c a := by
          have := (mul_le_mul_iff_left₀ hD_pos).mp hle; omega
        omega
      · omega
  obtain ⟨hca1_le, hcbp_a1⟩ := hca_bounds a₁ d₁ (hd32.trans hd21) ha1_21 hy_a1
  obtain ⟨hca2_le, hcbp_a2⟩ := hca_bounds a₂ d₂ hd32 ha2_21 hy_a2
  refine ⟨hca1_le, hcbp_a1, hca2_le, hcbp_a2, ?_⟩
  by_contra hnone
  apply hefx
  apply hefx_mk
  intro i j k
  -- Helper for any type-1 base slot `u ∈ {a₁, a₂, bp}`:
  have hslot1 : ∀ (u : Fin 4) (dj : ℕ), 1 ≤ dj → dj ≤ d₃ + 1 →
      (y u = fun k => if k = 1 then dj else 0) →
      c u ≤ c bp →
      ¬ (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((dj - 1 : ℕ) : ℤ) * w s₀ 1 + (c u : ℤ) * w s₀ 2) →
      (c u = 0 → 1 ≤ y u k → typeVal (w i) (y u) - w i k ≤ typeVal (w i) (x i)) ∧
      (1 ≤ c u → k ≠ 2 → 1 ≤ y u k →
        w i 2 ≤ w i k ∨
        (typeVal (w i) (y u) - w i k) * σ i + D ≤ P u + (typeVal (w i) (y i) * σ i - P i) ∨
        typeVal (w i) (x u) - w i k ≤ typeVal (w i) (x i)) := by
    intro u dj hdj_pos hdj_hi hyj hcj_bp hno_s0
    have hk1_of : 1 ≤ y u k → k = 1 := by
      intro hk; rw [hyj] at hk; by_contra hne; simp [hne] at hk
    constructor
    · intro hcj0 hyjk
      have hk1 := hk1_of hyjk
      rw [hk1, hval_d u dj hyj i]
      have hdm1 : (dj : ℤ) * w i 1 - w i 1 = ((dj - 1 : ℕ) : ℤ) * w i 1 := by
        have : ((dj - 1 : ℕ) : ℤ) = (dj : ℤ) - 1 := by omega
        rw [this]; ring
      rw [hdm1]
      rcases hcov i with hi | hi | hi | hi
      · rw [hi, hx_d a₁ d₁ hy_a1 a₁]
        have : ((dj - 1 : ℕ) : ℤ) * w a₁ 1 ≤ (d₁ : ℤ) * w a₁ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos a₁ 1))
        have : 0 ≤ (c a₁ : ℤ) * w a₁ 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos a₁ 2))
        linarith
      · rw [hi, hx_d a₂ d₂ hy_a2 a₂]
        have : ((dj - 1 : ℕ) : ℤ) * w a₂ 1 ≤ (d₂ : ℤ) * w a₂ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos a₂ 1))
        have : 0 ≤ (c a₂ : ℤ) * w a₂ 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos a₂ 2))
        linarith
      · rw [hi, hx_s0 s₀]; rw [hcj0] at hno_s0; simp at hno_s0; linarith
      · rw [hi, hx_d bp d₃ hy_bp bp]
        have : ((dj - 1 : ℕ) : ℤ) * w bp 1 ≤ (d₃ : ℤ) * w bp 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos bp 1))
        have : 0 ≤ (c bp : ℤ) * w bp 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos bp 2))
        linarith
    · intro hcj_pos _ hyjk
      have hk1 := hk1_of hyjk
      rcases hcov i with hi | hi | hi | hi
      · left; rw [hi, hk1]; exact le_of_lt ha1_21
      · left; rw [hi, hk1]; exact le_of_lt ha2_21
      · right; right; rw [hi, hk1, hx_d u dj hyj s₀, hx_s0 s₀]
        have hdm1 : (dj : ℤ) * w s₀ 1 + (c u : ℤ) * w s₀ 2 - w s₀ 1 =
            ((dj - 1 : ℕ) : ℤ) * w s₀ 1 + (c u : ℤ) * w s₀ 2 := by
          have : ((dj - 1 : ℕ) : ℤ) = (dj : ℤ) - 1 := by omega
          rw [this]; ring
        rw [hdm1]; linarith
      · right; right; rw [hi, hk1, hx_d u dj hyj bp, hx_d bp d₃ hy_bp bp]
        have h1 : ((dj - 1 : ℕ) : ℤ) * w bp 1 ≤ (d₃ : ℤ) * w bp 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos bp 1))
        have h2 : (c u : ℤ) * w bp 2 ≤ (c bp : ℤ) * w bp 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcj_bp) (le_of_lt (hpos bp 2))
        have hdm1 : (dj : ℤ) * w bp 1 + (c u : ℤ) * w bp 2 - w bp 1 =
            ((dj - 1 : ℕ) : ℤ) * w bp 1 + (c u : ℤ) * w bp 2 := by
          have : ((dj - 1 : ℕ) : ℤ) = (dj : ℤ) - 1 := by omega
          rw [this]; ring
        rw [hdm1]; linarith
  rcases hcov j with hj | hj | hj | hj
  · rw [hj]
    exact hslot1 a₁ d₁ (hd3_pos.trans (hd32.trans hd21)) hd13 hy_a1 hca1_le
      (fun h => hnone (Or.inl h))
  · rw [hj]
    exact hslot1 a₂ d₂ (hd3_pos.trans hd32) (hd21.trans hd13) hy_a2 hca2_le
      (fun h => hnone (Or.inr (Or.inl h)))
  · rw [hj]
    have hk0_of : 1 ≤ y s₀ k → k = 0 := by
      intro hk; rw [hy_s0] at hk; by_contra hne; simp [hne] at hk
    constructor
    · intro _ hyjk
      have hk0 := hk0_of hyjk
      rw [hk0, typeVal_fin3, hy_s0]; simp
      exact typeVal_nonneg (fun r => le_of_lt (hpos i r)) (x i)
    · intro hcs0 _ hyjk
      have hk0 := hk0_of hyjk
      by_cases hwi : w i 2 ≤ w i 0
      · left; rwa [hk0]
      · push Not at hwi
        right; right
        rw [hk0, hx_s0 i]
        rcases hcov i with hi | hi | hi | hi
        · rw [hi, hx_d a₁ d₁ hy_a1 a₁]; rw [hi] at hwi
          have hno : ¬ ((d₁ : ℤ) * w a₁ 1 + (c a₁ : ℤ) * w a₁ 2 < (c s₀ : ℤ) * w a₁ 2) :=
            fun h => hnone (Or.inr (Or.inr (Or.inr ⟨hcs0, Or.inl ⟨hwi, h⟩⟩)))
          linarith
        · rw [hi, hx_d a₂ d₂ hy_a2 a₂]; rw [hi] at hwi
          have hno : ¬ ((d₂ : ℤ) * w a₂ 1 + (c a₂ : ℤ) * w a₂ 2 < (c s₀ : ℤ) * w a₂ 2) :=
            fun h => hnone (Or.inr (Or.inr (Or.inr ⟨hcs0, Or.inr (Or.inl ⟨hwi, h⟩)⟩)))
          linarith
        · rw [hi, hx_s0 s₀]; linarith [hpos s₀ 0]
        · rw [hi, hx_d bp d₃ hy_bp bp]; rw [hi] at hwi
          have hno : ¬ ((d₃ : ℤ) * w bp 1 + (c bp : ℤ) * w bp 2 < (c s₀ : ℤ) * w bp 2) :=
            fun h => hnone (Or.inr (Or.inr (Or.inr ⟨hcs0, Or.inr (Or.inr ⟨hwi, h⟩)⟩)))
          linarith
  · rw [hj]
    exact hslot1 bp d₃ hd3_pos (by omega) hy_bp (le_refl _)
      (fun h => hnone (Or.inr (Or.inr (Or.inl h))))

/-- **Unified Four-Agent `b = 2` `s₀ ∈ A` Exact Price & `EFX₀` Dichotomy on `|A| = 2`**:
For any `0`-overlap partition `(0, d₁, d₂, d₃)` (`d₃ ≤ d₂ ≤ d₁`, `1 ≤ d₂`, `d₃ = 0 ∨ d₂ ≤ d₃ + 1`,
`d₁ + d₂ + d₃ = M₁`) on a `β`-sorted `|A| = 2` profile (`A = {0, 1}`, `B = {2, 3}`, `β 3 ≤ β 2`,
`β 1 ≤ β 0`) with `1 < |N₀|`, running `exists_b2_alpha_prio_base` either:
1. produces an `IsTypeCountEFX0 w` allocation `x`;
2. selects `s₀ ∈ {2, 3}` (`b' = if s₀ = 2 then 3 else 2`), bounding every `s₀ ∈ {0, 1}` base
   welfare above by `α s₀ + d₁ * β 0 + d₂ * β 1 + d₃ * β b'`; or
3. selects `s₀ ∈ {0, 1}` (`ap = if s₀ = 0 then 1 else 0`, `{b₁, b₂} = {2, 3}`, `β b₂ ≤ β b₁`)
   with exact closed-form `B`-prices (`P b₂ = d₃ * β b₂`, `P b₁ = P b₂ + (d₂ - d₃) * β b₁`,
   `(d₁ - d₂) * D ≤ P ap - P b₁`, `Pstar s₀ ≤ P s₀`), water-filling + `B`-before-`A` priority,
   and one of the three explicit obstructions (`obs_k0`, `obs_cap0`, `obs_b`). -/
theorem b2_s0A_dichotomy
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    (hβ32 : w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2))
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    {M₁ d₁ d₂ d₃ : ℕ} (hd32 : d₃ ≤ d₂) (hd21 : d₂ ≤ d₁) (hd2_pos : 1 ≤ d₂)
    (hd_tail : d₃ = 0 ∨ d₂ ≤ d₃ + 1) (hd_sum : d₁ + d₂ + d₃ = M₁) (M₂ : ℕ) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (∃ s₀ : Fin 4, (s₀ = 2 ∨ s₀ = 3) ∧
      (∀ a : Fin 4, (a = 0 ∨ a = 1) →
        w a 0 * σ a + (d₁ : ℤ) * (w (if a = 0 then 1 else 0) 1 * σ (if a = 0 then 1 else 0)) +
          (d₂ : ℤ) * (w 2 1 * σ 2) + (d₃ : ℤ) * (w 3 1 * σ 3) ≤
        w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w 0 1 * σ 0) + (d₂ : ℤ) * (w 1 1 * σ 1) +
          (d₃ : ℤ) * (w (if s₀ = 2 then 3 else 2) 1 * σ (if s₀ = 2 then 3 else 2))) ∧
      (d₃ = 0 →
        ∃ u₁ u₂ u₃ : Fin 4,
          s₀ ≠ u₁ ∧ s₀ ≠ u₂ ∧ s₀ ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
          ((u₁ = 0 ∧ u₂ = 1) ∨ (u₁ = 1 ∧ u₂ = 0)) ∧
          (u₃ = 2 ∨ u₃ = 3) ∧
          w u₃ 0 * σ u₃ ≤ w s₀ 0 * σ s₀ ∧
          ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂) ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₁ 1 * σ u₁) ∧
          ((w s₀ 0 * σ s₀ + (d₂ : ℤ) * (w u₂ 1 * σ u₂) - w u₂ 0 * σ u₂ < (d₂ : ℤ) * D ∨
            w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w u₁ 1 * σ u₁) - w u₁ 0 * σ u₁ -
              ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂) < (d₂ : ℤ) * D) ∨
           (∃ c' : Fin 4 → ℕ, (∑ i : Fin 4, c' i = M₂) ∧
             (((d₁ ≤ d₂ + 1 → M₂ + 1 ≤ M₁) ∧ c' u₁ = 0 ∧ ∃ i : Fin 4, i ≠ u₁ ∧
                (if i = s₀ then w s₀ 0 + (c' s₀ : ℤ) * w s₀ 2
                 else (if i = u₂ then (d₂ : ℤ) * w u₂ 1 else 0) + (c' i : ℤ) * w i 2) <
                  ((d₁ - 1 : ℕ) : ℤ) * w i 1) ∨
              (M₂ + 2 ≤ 2 * d₂ ∧ c' u₂ = 0 ∧ ∃ i : Fin 4, i ≠ u₂ ∧
                (if i = s₀ then w s₀ 0 + (c' s₀ : ℤ) * w s₀ 2
                 else (if i = u₁ then (d₁ : ℤ) * w u₁ 1 else 0) + (c' i : ℤ) * w i 2) <
                  ((d₂ - 1 : ℕ) : ℤ) * w i 1))))) ∧
      (1 ≤ d₃ → d₁ ≤ d₃ + 1 →
        let bp : Fin 4 := if s₀ = 2 then 3 else 2
        ∃ (a₁ a₂ : Fin 4) (c : Fin 4 → ℕ),
          ((a₁ = 0 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₂ = 0)) ∧
          c a₁ + c a₂ + c s₀ + c bp = M₂ ∧
          c a₁ ≤ c bp ∧ (d₁ = d₃ → c bp ≤ c a₁ + 1) ∧
          c a₂ ≤ c bp ∧ (d₂ = d₃ → c bp ≤ c a₂ + 1) ∧
          ((w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1 + (c a₁ : ℤ) * w s₀ 2) ∨
           (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₂ - 1 : ℕ) : ℤ) * w s₀ 1 + (c a₂ : ℤ) * w s₀ 2) ∨
           (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₃ - 1 : ℕ) : ℤ) * w s₀ 1 + (c bp : ℤ) * w s₀ 2) ∨
           (1 ≤ c s₀ ∧
            ((w a₁ 0 < w a₁ 2 ∧ (d₁ : ℤ) * w a₁ 1 + (c a₁ : ℤ) * w a₁ 2 < (c s₀ : ℤ) * w a₁ 2) ∨
             (w a₂ 0 < w a₂ 2 ∧ (d₂ : ℤ) * w a₂ 1 + (c a₂ : ℤ) * w a₂ 2 < (c s₀ : ℤ) * w a₂ 2) ∨
             (w bp 0 < w bp 2 ∧ (d₃ : ℤ) * w bp 1 + (c bp : ℤ) * w bp 2 < (c s₀ : ℤ) * w bp 2)))))) ∨
    (∃ (s₀ ap b₁ b₂ : Fin 4) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      (s₀ = 0 ∨ s₀ = 1) ∧
      ap = (if s₀ = 0 then 1 else 0) ∧
      ((b₁ = 2 ∧ b₂ = 3) ∨ (b₁ = 3 ∧ b₂ = 2)) ∧
      w b₂ 1 * σ b₂ ≤ w b₁ 1 * σ b₁ ∧
      c s₀ + c ap + c b₁ + c b₂ = M₂ ∧
      P b₂ = (d₃ : ℤ) * (w b₂ 1 * σ b₂) ∧
      P b₁ = P b₂ + ((d₂ : ℤ) - (d₃ : ℤ)) * (w b₁ 1 * σ b₁) ∧
      ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ P ap - P b₁ ∧
      min (P b₁ + w s₀ 0 * σ s₀ - (d₂ : ℤ) * (w s₀ 1 * σ s₀))
        (P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w ap 1 * σ ap) +
          w s₀ 0 * σ s₀ - (d₁ : ℤ) * (w s₀ 1 * σ s₀)) ≤ P s₀ ∧
      P s₀ ≤ w s₀ 0 * σ s₀ ∧
      w b₂ 0 * σ b₂ ≤ P s₀ ∧
      P s₀ ≤ P b₁ + w s₀ 0 * σ s₀ - (d₂ : ℤ) * (w s₀ 1 * σ s₀) ∧
      P s₀ ≤ P b₂ + w s₀ 0 * σ s₀ - (d₃ : ℤ) * (w s₀ 1 * σ s₀) ∧
      P ap ≤ P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w ap 1 * σ ap) ∧
      P ap ≤ P s₀ + (d₁ : ℤ) * (w ap 1 * σ ap) - w ap 0 * σ ap ∧
      w ap 0 * σ ap + (d₁ : ℤ) * (w s₀ 1 * σ s₀) ≤
        w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w ap 1 * σ ap) ∧
      (∀ b : Fin 4, (b = 2 ∨ b = 3) →
        w b 0 * σ b + (d₁ : ℤ) * (w 0 1 * σ 0) + (d₂ : ℤ) * (w 1 1 * σ 1) +
          (d₃ : ℤ) * (w (if b = 2 then 3 else 2) 1 * σ (if b = 2 then 3 else 2)) ≤
        w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w ap 1 * σ ap) +
          (d₂ : ℤ) * (w b₁ 1 * σ b₁) + (d₃ : ℤ) * (w b₂ 1 * σ b₂)) ∧
      (∀ i j : Fin 4, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      ((1 ≤ c s₀ ∧
        ((w b₁ 0 < w b₁ 2 ∧ (d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < (c s₀ : ℤ) * w b₁ 2) ∨
         (w b₂ 0 < w b₂ 2 ∧ (d₃ : ℤ) * w b₂ 1 + (c b₂ : ℤ) * w b₂ 2 < (c s₀ : ℤ) * w b₂ 2))) ∨
       (c ap = 0 ∧
        ((w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1) ∨
         ((d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < ((d₁ - 1 : ℕ) : ℤ) * w b₁ 1) ∨
         ((d₃ : ℤ) * w b₂ 1 + (c b₂ : ℤ) * w b₂ 2 < ((d₁ - 1 : ℕ) : ℤ) * w b₂ 1))) ∨
       ((d₃ = 0 ∧ 2 ≤ d₂ ∧
          (c b₂ : ℤ) * w b₂ 2 < ((d₂ - 1 : ℕ) : ℤ) * w b₂ 1 + (c b₁ : ℤ) * w b₂ 2) ∨
        (1 ≤ d₃ ∧ (c b₁ + c b₂) % 2 = 1 ∧
          (d₂ = d₃ + 1 → c b₂ = c b₁ + 1 ∧ 2 * w b₁ 1 < w b₁ 2))))) := by
  intro σ D
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let β : Fin 4 → ℤ := fun i => w i 1 * σ i
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  have hβ0 : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1 : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  have hβ2 : β 2 < D := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2B (hσ_pos 2)
  have hβ3 : β 3 < D := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3B (hσ_pos 3)
  rcases exists_b2_alpha_prio_base hpos M₁ M₂ 0 d₁ d₂ d₃ (by omega) with
    ⟨π, P, c, hx_alloc, hc_sum, _, hy_other, hy_ord, hv_max, hwal, hsurp, _, hwalk_nz,
      hc_water, hc_prio, _, _, hefx_mk⟩
  let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
    if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
    else if r = 1 then (if k = 1 then d₁ else 0)
    else if r = 2 then (if k = 1 then d₂ else 0)
    else (if k = 1 then d₃ else 0)
  let y : Fin 4 → Fin 3 → ℕ := fun i => y₀ (π i)
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 2 then c i else 0
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, hx_alloc, hefx⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s : Fin 4, s = π.symm 0 := ⟨_, rfl⟩
  have hfin4 : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := fun r => by fin_cases r <;> simp
  have hy_s0 : y s₀ = fun k => if k = 0 then 1 else 0 := by
    ext k; rw [hs₀]; fin_cases k <;> simp [y, y₀]
  have hy_other' : ∀ i : Fin 4, i ≠ s₀ → y i 0 = 0 ∧ y i 2 = 0 := by
    intro i hi; rw [hs₀] at hi; exact hy_other i hi
  have hy1_bounds : ∀ i : Fin 4, i ≠ s₀ → d₃ ≤ y i 1 ∧ y i 1 ≤ d₁ := by
    intro i hi
    have hpi0 : π i ≠ 0 := fun h => hi (by rw [hs₀, ← h, Equiv.symm_apply_apply])
    rcases hfin4 (π i) with h | h | h | h
    · exact False.elim (hpi0 h)
    · dsimp [y, y₀]; rw [h]; simp; omega
    · dsimp [y, y₀]; rw [h]; simp; omega
    · dsimp [y, y₀]; rw [h]; simp; omega
  have hy1_sum : ∑ i : Fin 4, y i 1 = M₁ := by
    have hbij : Finset.univ.image (fun r : Fin 4 => π.symm r) = Finset.univ := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨π i, Equiv.symm_apply_apply π i⟩
    rw [← hbij, Finset.sum_image (fun _ _ _ _ h => π.symm.injective h), Fin.sum_univ_four]
    dsimp [y, y₀]; simp; omega
  have hval_non0 : ∀ i r : Fin 4, i ≠ s₀ → typeVal (w r) (y i) * σ r = (y i 1 : ℤ) * β r := by
    intro i r hi
    rw [typeVal_fin3, (hy_other' i hi).1, (hy_other' i hi).2]; simp [β]; ring
  have hv_s0 : ∀ r : Fin 4, typeVal (w r) (y s₀) * σ r = α r := by
    intro r; rw [typeVal_fin3, hy_s0]; simp [α]
  by_cases hs0_A : s₀ = 0 ∨ s₀ = 1
  · -- `s₀ ∈ {0, 1}`:
    right; right
    let ap : Fin 4 := if s₀ = 0 then 1 else 0
    have hap_A : ap = 0 ∨ ap = 1 := by dsimp [ap]; split_ifs <;> simp
    have hs0_ap : s₀ ≠ ap := by rcases hs0_A with rfl | rfl <;> decide
    have h2_ne_s0 : (2 : Fin 4) ≠ s₀ := by rcases hs0_A with rfl | rfl <;> decide
    have h3_ne_s0 : (3 : Fin 4) ≠ s₀ := by rcases hs0_A with rfl | rfl <;> decide
    have hap_ne_s0 : ap ≠ s₀ := Ne.symm hs0_ap
    have hβ_s0 : D < β s₀ := by rcases hs0_A with rfl | rfl <;> assumption
    have hβ_ap : D < β ap := by rcases hap_A with h | h <;> rw [h] <;> assumption
    have hy2_le_ap : y 2 1 ≤ y ap 1 :=
      hy_ord ap 2 (hs₀ ▸ hap_ne_s0) (hs₀ ▸ h2_ne_s0) (by linarith)
    have hy3_le_ap : y 3 1 ≤ y ap 1 :=
      hy_ord ap 3 (hs₀ ▸ hap_ne_s0) (hs₀ ▸ h3_ne_s0) (by linarith)
    have hy_ap_ge : d₁ ≤ y ap 1 := by
      obtain ⟨u₁, hu₁⟩ : ∃ u : Fin 4, u = π.symm 1 := ⟨_, rfl⟩
      have hu1_y : y u₁ 1 = d₁ := by rw [hu₁]; simp [y, y₀]
      have hu1_ne : u₁ ≠ s₀ := by
        rw [hu₁, hs₀]; exact fun h => absurd (π.symm.injective h) (by decide)
      rcases hfin4 u₁ with h | h | h | h
      · rcases hs0_A with hs | hs
        · exact False.elim (hu1_ne (h.trans hs.symm))
        · have : u₁ = ap := by dsimp [ap]; rw [hs, h]; rfl
          rw [← this, hu1_y]
      · rcases hs0_A with hs | hs
        · have : u₁ = ap := by dsimp [ap]; rw [hs, h]; rfl
          rw [← this, hu1_y]
        · exact False.elim (hu1_ne (h.trans hs.symm))
      · rw [← hu1_y, h]; exact hy2_le_ap
      · rw [← hu1_y, h]; exact hy3_le_ap
    have hy_ap_1 : y ap 1 = d₁ := le_antisymm (hy1_bounds ap hap_ne_s0).2 hy_ap_ge
    have hy23_sum : y 2 1 + y 3 1 = d₂ + d₃ := by
      have hs4 : ∑ i : Fin 4, y i 1 = y 0 1 + y 1 1 + y 2 1 + y 3 1 := Fin.sum_univ_four _
      have h01 : y 0 1 + y 1 1 = y s₀ 1 + y ap 1 := by
        rcases hs0_A with rfl | rfl <;> [dsimp [ap]; (dsimp [ap]; ring)]
      have hys0_1 : y s₀ 1 = 0 := by rw [hy_s0]; simp
      omega
    have hy23_le_d2 : y 2 1 ≤ d₂ ∧ y 3 1 ≤ d₂ := by
      have h2 := (hy1_bounds 2 h2_ne_s0).1
      have h3 := (hy1_bounds 3 h3_ne_s0).1
      omega
    have hy1_vals : ∀ i : Fin 4, i ≠ s₀ → y i 1 = d₁ ∨ y i 1 = d₂ ∨ y i 1 = d₃ := by
      intro i hi
      have hpi0 : π i ≠ 0 := fun h => hi (by rw [hs₀, ← h, Equiv.symm_apply_apply])
      rcases hfin4 (π i) with h | h | h | h
      · exact False.elim (hpi0 h)
      · left; dsimp [y, y₀]; rw [h]; simp
      · right; left; dsimp [y, y₀]; rw [h]; simp
      · right; right; dsimp [y, y₀]; rw [h]; simp
    have hy2_val := hy1_vals 2 h2_ne_s0
    have hy3_val := hy1_vals 3 h3_ne_s0
    -- Choose `(b₁, b₂)` among `(2, 3)` and `(3, 2)` with `y b₁ 1 = d₂`, `y b₂ 1 = d₃`, `β b₂ ≤ β b₁`:
    obtain ⟨b₁, b₂, hb_pair, hβ_b21, hy_b1_1, hy_b2_1⟩ :
        ∃ b₁ b₂ : Fin 4, ((b₁ = 2 ∧ b₂ = 3) ∨ (b₁ = 3 ∧ b₂ = 2)) ∧
          β b₂ ≤ β b₁ ∧ y b₁ 1 = d₂ ∧ y b₂ 1 = d₃ := by
      by_cases h32_y : y 3 1 ≤ y 2 1
      · refine ⟨2, 3, Or.inl ⟨rfl, rfl⟩, hβ32, ?_, ?_⟩ <;> omega
      · have hβ_eq : β 2 = β 3 := by
          by_contra hne
          have hlt : β 3 < β 2 := lt_of_le_of_ne hβ32 (Ne.symm hne)
          have hord : y 3 1 ≤ y 2 1 := hy_ord 2 3 (hs₀ ▸ h2_ne_s0) (hs₀ ▸ h3_ne_s0) hlt
          exact h32_y hord
        refine ⟨3, 2, Or.inr ⟨rfl, rfl⟩, le_of_eq hβ_eq, ?_, ?_⟩ <;> omega
    have hs0_b1 : s₀ ≠ b₁ := by rcases hs0_A with rfl | rfl <;> rcases hb_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hs0_b2 : s₀ ≠ b₂ := by rcases hs0_A with rfl | rfl <;> rcases hb_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    have hap_b1 : ap ≠ b₁ := by rcases hs0_A with rfl | rfl <;> rcases hb_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hap_b2 : ap ≠ b₂ := by rcases hs0_A with rfl | rfl <;> rcases hb_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    have hb1_b2 : b₁ ≠ b₂ := by rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hcov : ∀ i : Fin 4, i = s₀ ∨ i = ap ∨ i = b₁ ∨ i = b₂ := by
      intro i
      rcases hs0_A with hs | hs <;> rcases hb_pair with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
        (dsimp [ap]; rw [hs, hb1, hb2]; fin_cases i <;> simp)
    have hs0_21 : w s₀ 2 < w s₀ 1 := by rcases hs0_A with rfl | rfl <;> assumption
    have hap_21 : w ap 2 < w ap 1 := by rcases hap_A with h | h <;> rw [h] <;> assumption
    have hb1_12 : w b₁ 1 < w b₁ 2 := by rcases hb_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hb2_12 : w b₂ 1 < w b₂ 2 := by rcases hb_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hβ_b1 : β b₁ < D := by rcases hb_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hβ_b2 : β b₂ < D := by rcases hb_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hy_ap : y ap = fun k => if k = 1 then d₁ else 0 := by
      ext k; fin_cases k
      · exact (hy_other' ap hap_ne_s0).1
      · simpa using hy_ap_1
      · exact (hy_other' ap hap_ne_s0).2
    have hy_b1 : y b₁ = fun k => if k = 1 then d₂ else 0 := by
      ext k; fin_cases k
      · exact (hy_other' b₁ (Ne.symm hs0_b1)).1
      · simpa using hy_b1_1
      · exact (hy_other' b₁ (Ne.symm hs0_b1)).2
    have hy_b2 : y b₂ = fun k => if k = 1 then d₃ else 0 := by
      ext k; fin_cases k
      · exact (hy_other' b₂ (Ne.symm hs0_b2)).1
      · simpa using hy_b2_1
      · exact (hy_other' b₂ (Ne.symm hs0_b2)).2
    have hv_ap : ∀ r : Fin 4, typeVal (w r) (y ap) * σ r = (d₁ : ℤ) * β r := by
      intro r; rw [hval_non0 ap r hap_ne_s0, hy_ap_1]
    have hv_b1 : ∀ r : Fin 4, typeVal (w r) (y b₁) * σ r = (d₂ : ℤ) * β r := by
      intro r; rw [hval_non0 b₁ r (Ne.symm hs0_b1), hy_b1_1]
    have hv_b2 : ∀ r : Fin 4, typeVal (w r) (y b₂) * σ r = (d₃ : ℤ) * β r := by
      intro r; rw [hval_non0 b₂ r (Ne.symm hs0_b2), hy_b2_1]
    have hsum4 : ∀ f : Fin 4 → ℤ, ∑ i : Fin 4, f i = f s₀ + f ap + f b₁ + f b₂ := by
      intro f
      rcases hs0_A with hs | hs <;> rcases hb_pair with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · have hap_eq : ap = 1 := by dsimp [ap]; rw [hs]; rfl
        rw [hs, hap_eq, hb1, hb2, Fin.sum_univ_four]
      · have hap_eq : ap = 1 := by dsimp [ap]; rw [hs]; rfl
        rw [hs, hap_eq, hb1, hb2, Fin.sum_univ_four]; ring
      · have hap_eq : ap = 0 := by dsimp [ap]; rw [hs]; rfl
        rw [hs, hap_eq, hb1, hb2, Fin.sum_univ_four]; ring
      · have hap_eq : ap = 0 := by dsimp [ap]; rw [hs]; rfl
        rw [hs, hap_eq, hb1, hb2, Fin.sum_univ_four]; ring
    have hw_tau : ∀ τ : Equiv.Perm (Fin 4),
        typeVal (w s₀) (y (τ s₀)) * σ s₀ + typeVal (w ap) (y (τ ap)) * σ ap +
          typeVal (w b₁) (y (τ b₁)) * σ b₁ + typeVal (w b₂) (y (τ b₂)) * σ b₂ ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ + (d₃ : ℤ) * β b₂ := by
      intro τ
      have hm := hv_max τ
      rw [hsum4 (fun i => typeVal (w i) (y (τ i)) * σ i),
          hsum4 (fun i => typeVal (w i) (y i) * σ i),
          hv_s0 s₀, hv_ap ap, hv_b1 b₁, hv_b2 b₂] at hm
      exact hm
    have hw_s0_ap : α ap + (d₁ : ℤ) * β s₀ ≤ α s₀ + (d₁ : ℤ) * β ap := by
      have h := hw_tau (Equiv.swap s₀ ap)
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) (Ne.symm hap_b1),
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hap_b2),
        hv_ap s₀, hv_s0 ap, hv_b1 b₁, hv_b2 b₂] at h
      linarith
    have hw_s0_b1 : α b₁ + (d₂ : ℤ) * β s₀ ≤ α s₀ + (d₂ : ℤ) * β b₁ := by
      have h := hw_tau (Equiv.swap s₀ b₁)
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2),
        hv_b1 s₀, hv_ap ap, hv_s0 b₁, hv_b2 b₂] at h
      linarith
    have hw_cyc_b1 : α b₁ + (d₁ : ℤ) * β s₀ + (d₂ : ℤ) * β ap ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ := by
      let τ : Equiv.Perm (Fin 4) := (Equiv.swap s₀ ap).trans (Equiv.swap s₀ b₁)
      have h := hw_tau τ
      have h1 : τ s₀ = ap := by simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1]
      have h2 : τ ap = b₁ := by simp [τ]
      have h3 : τ b₁ = s₀ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) (Ne.symm hap_b1)]
      have h4 : τ b₂ = b₂ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hap_b2),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2)]
      rw [h1, h2, h3, h4, hv_ap s₀, hv_b1 ap, hv_s0 b₁, hv_b2 b₂] at h
      linarith
    have hw_cyc_b2 : α b₂ + (d₂ : ℤ) * β s₀ + (d₃ : ℤ) * β b₁ ≤
        α s₀ + (d₂ : ℤ) * β b₁ + (d₃ : ℤ) * β b₂ := by
      let τ : Equiv.Perm (Fin 4) := (Equiv.swap s₀ b₁).trans (Equiv.swap s₀ b₂)
      have h := hw_tau τ
      have h1 : τ s₀ = b₁ := by simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) hb1_b2]
      have h2 : τ ap = ap := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b2]
      have h3 : τ b₁ = b₂ := by simp [τ]
      have h4 : τ b₂ = s₀ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2)]
      rw [h1, h2, h3, h4, hv_b1 s₀, hv_ap ap, hv_b2 b₁, hv_s0 b₂] at h
      linarith
    have hw_4cyc_b2 : α b₂ + (d₁ : ℤ) * β s₀ + (d₂ : ℤ) * β ap + (d₃ : ℤ) * β b₁ ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ + (d₃ : ℤ) * β b₂ := by
      let τ : Equiv.Perm (Fin 4) :=
        ((Equiv.swap s₀ ap).trans (Equiv.swap s₀ b₁)).trans (Equiv.swap s₀ b₂)
      have h := hw_tau τ
      have h1 : τ s₀ = ap := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b2]
      have h2 : τ ap = b₁ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) hb1_b2]
      have h3 : τ b₁ = b₂ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) (Ne.symm hap_b1)]
      have h4 : τ b₂ = s₀ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hap_b2),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2)]
      rw [h1, h2, h3, h4, hv_ap s₀, hv_b1 ap, hv_b2 b₁, hv_s0 b₂] at h
      linarith
    have hw_cyc_ap : α ap + (d₂ : ℤ) * β s₀ + (d₁ : ℤ) * β b₁ ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ := by
      let τ : Equiv.Perm (Fin 4) := (Equiv.swap s₀ b₁).trans (Equiv.swap s₀ ap)
      have h := hw_tau τ
      have h1 : τ s₀ = b₁ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) (Ne.symm hap_b1)]
      have h2 : τ ap = s₀ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1]
      have h3 : τ b₁ = ap := by simp [τ]
      have h4 : τ b₂ = b₂ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hap_b2)]
      rw [h1, h2, h3, h4, hv_b1 s₀, hv_s0 ap, hv_ap b₁, hv_b2 b₂] at h
      linarith
    have hpstar := s0A_pstar_walrasian hd32 hd21 hs0_ap hs0_b1 hs0_b2 hap_b1 hap_b2 hb1_b2 hcov
      hβ_s0 hβ_ap hβ_b1 hβ_b2 hβ_b21 hv_s0 hv_ap hv_b1 hv_b2
      hw_s0_ap hw_s0_b1 hw_cyc_b1 hw_cyc_b2 hw_4cyc_b2 hw_cyc_ap
    let pb2 : ℤ := (d₃ : ℤ) * β b₂
    let pb1 : ℤ := pb2 + ((d₂ : ℤ) - (d₃ : ℤ)) * β b₁
    let ps0 : ℤ := min (pb1 + α s₀ - (d₂ : ℤ) * β s₀)
      (pb1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap + α s₀ - (d₁ : ℤ) * β s₀)
    let pap : ℤ := min (pb1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap) (ps0 + (d₁ : ℤ) * β ap - α ap)
    let Pstar : Fin 4 → ℤ := fun i =>
      if i = s₀ then ps0 else if i = ap then pap else if i = b₁ then pb1 else pb2
    have hPstar_le : ∀ i : Fin 4, Pstar i ≤ P i := by
      intro i
      rcases hwalk_nz i with ⟨ys, _, _, _, hcost⟩
      exact (le_sellerOptWalkCost_of_walrasian hpstar.1 hpstar.2.1 ys i).trans hcost
    have hPb2_eq : P b₂ = pb2 := by
      have h1 := hPstar_le b₂
      simp only [Pstar, Ne.symm hs0_b2, Ne.symm hap_b2, Ne.symm hb1_b2, ↓reduceIte] at h1
      have h2 := hsurp b₂; rw [hv_b2 b₂] at h2; dsimp [pb2] at h1; linarith
    have hPb1_eq : P b₁ = P b₂ + ((d₂ : ℤ) - (d₃ : ℤ)) * β b₁ := by
      have h1 := hPstar_le b₁
      simp only [Pstar, Ne.symm hs0_b1, Ne.symm hap_b1, ↓reduceIte] at h1
      have hw12 := hwal b₁ b₂
      rw [hv_b2 b₁, hv_b1 b₁, hPb2_eq] at hw12
      dsimp [pb1] at h1; rw [hPb2_eq]; linarith
    have hPap_gap : ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ P ap - P b₁ := by
      have h1 := hPstar_le ap
      simp only [Pstar, Ne.symm hs0_ap, ↓reduceIte] at h1
      have hg : ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ pap - pb1 := hpstar.2.2
      have hb1_pb1 : P b₁ = pb1 := by rw [hPb1_eq, hPb2_eq]
      linarith
    have hPs0_lb : ps0 ≤ P s₀ := by
      have h1 := hPstar_le s₀; simpa [Pstar] using h1
    have hPs0_ub : P s₀ ≤ α s₀ := by
      have h := hsurp s₀; rwa [hv_s0 s₀] at h
    have hPs0_ge_αb2 : α b₂ ≤ P s₀ := by
      have hw_b2_s0 := hwal b₂ s₀
      rw [hv_s0 b₂, hv_b2 b₂, hPb2_eq] at hw_b2_s0
      dsimp [pb2] at hw_b2_s0; linarith
    have hPs0_ub_b1 : P s₀ ≤ P b₁ + α s₀ - (d₂ : ℤ) * β s₀ := by
      have hw_s0_b1' := hwal s₀ b₁
      rw [hv_b1 s₀, hv_s0 s₀] at hw_s0_b1'; linarith
    have hPs0_ub_b2 : P s₀ ≤ P b₂ + α s₀ - (d₃ : ℤ) * β s₀ := by
      have hw_s0_b2' := hwal s₀ b₂
      rw [hv_b2 s₀, hv_s0 s₀] at hw_s0_b2'; linarith
    have hPap_ub : P ap ≤ P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap := by
      have hw_ap_b1 := hwal ap b₁
      rw [hv_b1 ap, hv_ap ap] at hw_ap_b1; linarith
    have hPap_ub_s0 : P ap ≤ P s₀ + (d₁ : ℤ) * β ap - α ap := by
      have hw_ap_s0 := hwal ap s₀
      rw [hv_s0 ap, hv_ap ap] at hw_ap_s0; linarith
    have hW_B_le : ∀ b : Fin 4, (b = 2 ∨ b = 3) →
        α b + (d₁ : ℤ) * β 0 + (d₂ : ℤ) * β 1 +
          (d₃ : ℤ) * β (if b = 2 then 3 else 2) ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ + (d₃ : ℤ) * β b₂ := by
      intro b hb
      rcases hs0_A with hs | hs <;> rcases hb_pair with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
        rcases hb with rfl | rfl
      · have hap1 : ap = 1 := by dsimp [ap]; rw [hs]; rfl
        have h := hw_cyc_b1; rw [hs, hap1, hb1] at h; rw [hs, hap1, hb1, hb2]; dsimp; linarith
      · have hap1 : ap = 1 := by dsimp [ap]; rw [hs]; rfl
        have h := hw_4cyc_b2; rw [hs, hap1, hb1, hb2] at h ⊢; dsimp; linarith
      · have hap1 : ap = 1 := by dsimp [ap]; rw [hs]; rfl
        have h := hw_4cyc_b2; rw [hs, hap1, hb1, hb2] at h ⊢; dsimp; linarith
      · have hap1 : ap = 1 := by dsimp [ap]; rw [hs]; rfl
        have h := hw_cyc_b1; rw [hs, hap1, hb1] at h; rw [hs, hap1, hb1, hb2]; dsimp; linarith
      · have hap0 : ap = 0 := by dsimp [ap]; rw [hs]; decide
        have h := hw_s0_b1; rw [hs, hb1] at h; rw [hs, hap0, hb1, hb2]; dsimp; linarith
      · have hap0 : ap = 0 := by dsimp [ap]; rw [hs]; decide
        have h := hw_cyc_b2; rw [hs, hb1, hb2] at h; rw [hs, hap0, hb1, hb2]; dsimp; linarith
      · have hap0 : ap = 0 := by dsimp [ap]; rw [hs]; decide
        have h := hw_cyc_b2; rw [hs, hb1, hb2] at h; rw [hs, hap0, hb1, hb2]; dsimp; linarith
      · have hap0 : ap = 0 := by dsimp [ap]; rw [hs]; decide
        have h := hw_s0_b1; rw [hs, hb1] at h; rw [hs, hap0, hb1, hb2]; dsimp; linarith
    have hc_sum4 : c s₀ + c ap + c b₁ + c b₂ = M₂ := by
      have h := hsum4 (fun i => (c i : ℤ))
      have hcz : (∑ i : Fin 4, (c i : ℤ)) = (M₂ : ℤ) := by exact_mod_cast hc_sum
      rw [hcz] at h; omega
    have hobs_or :
        (1 ≤ c s₀ ∧
          ((w b₁ 0 < w b₁ 2 ∧ (d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < (c s₀ : ℤ) * w b₁ 2) ∨
           (w b₂ 0 < w b₂ 2 ∧ (d₃ : ℤ) * w b₂ 1 + (c b₂ : ℤ) * w b₂ 2 < (c s₀ : ℤ) * w b₂ 2))) ∨
        (c ap = 0 ∧
          ((w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1) ∨
           ((d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < ((d₁ - 1 : ℕ) : ℤ) * w b₁ 1) ∨
           ((d₃ : ℤ) * w b₂ 1 + (c b₂ : ℤ) * w b₂ 2 < ((d₁ - 1 : ℕ) : ℤ) * w b₂ 1))) ∨
        ((d₃ = 0 ∧ 2 ≤ d₂ ∧
            (c b₂ : ℤ) * w b₂ 2 < ((d₂ - 1 : ℕ) : ℤ) * w b₂ 1 + (c b₁ : ℤ) * w b₂ 2) ∨
          (1 ≤ d₃ ∧ (c b₁ + c b₂) % 2 = 1 ∧
            (d₂ = d₃ + 1 → c b₂ = c b₁ + 1 ∧ 2 * w b₁ 1 < w b₁ 2))) := by
      by_contra hnone
      have hPb2_raw : P b₂ = (d₃ : ℤ) * (w b₂ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2)) := hPb2_eq
      have hPb1_raw : P b₁ = P b₂ + ((d₂ : ℤ) - (d₃ : ℤ)) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)) := hPb1_eq
      have hPap_raw : ((d₁ : ℤ) - (d₂ : ℤ)) * (∏ l : Fin 4, w l 2) ≤ P ap - P b₁ := hPap_gap
      exact hefx (s0A_efx0_of_no_obs hpos hN₀ hd32 hd21 hd2_pos hd_tail hs0_b1 hcov
        hs0_21 hap_21 hb1_12 hb2_12 hy_s0 hy_ap hy_b1 hy_b2 hy_other' hsurp hwal hc_water hc_prio
        hefx_mk hPb2_raw hPb1_raw hPap_raw
        (fun h => hnone (Or.inl h))
        (fun h => hnone (Or.inr (Or.inl h)))
        (fun h => hnone (Or.inr (Or.inr h))))
    have hPs0_lb' : min (P b₁ + α s₀ - (d₂ : ℤ) * β s₀)
        (P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap + α s₀ - (d₁ : ℤ) * β s₀) ≤ P s₀ := by
      have hb1_pb1 : pb1 = P b₁ := by dsimp [pb1]; rw [← hPb2_eq, hPb1_eq]
      dsimp [ps0] at hPs0_lb; rwa [hb1_pb1] at hPs0_lb
    exact ⟨s₀, ap, b₁, b₂, P, c, hs0_A, rfl, hb_pair, hβ_b21, hc_sum4, hPb2_eq, hPb1_eq,
      hPap_gap, hPs0_lb', hPs0_ub, hPs0_ge_αb2, hPs0_ub_b1, hPs0_ub_b2,
      hPap_ub, hPap_ub_s0, hw_s0_ap, hW_B_le, hc_water, hc_prio, hobs_or⟩
  · -- `s₀ ∈ {2, 3}`:
    right; left
    have hs0_B : s₀ = 2 ∨ s₀ = 3 := by
      rcases hfin4 s₀ with h | h | h | h
      · exact False.elim (hs0_A (Or.inl h))
      · exact False.elim (hs0_A (Or.inr h))
      · exact Or.inl h
      · exact Or.inr h
    let bp : Fin 4 := if s₀ = 2 then 3 else 2
    have h0_ne : (0 : Fin 4) ≠ s₀ := by rcases hs0_B with rfl | rfl <;> decide
    have h1_ne : (1 : Fin 4) ≠ s₀ := by rcases hs0_B with rfl | rfl <;> decide
    have hbp_ne : bp ≠ s₀ := by rcases hs0_B with rfl | rfl <;> decide
    have hβ_bp : β bp < D := by rcases hs0_B with rfl | rfl <;> [exact hβ3; exact hβ2]
    have hybp_le0 : y bp 1 ≤ y 0 1 := hy_ord 0 bp (hs₀ ▸ h0_ne) (hs₀ ▸ hbp_ne) (by linarith)
    have hybp_le1 : y bp 1 ≤ y 1 1 := hy_ord 1 bp (hs₀ ▸ h1_ne) (hs₀ ▸ hbp_ne) (by linarith)
    have hybp_le_d3 : y bp 1 ≤ d₃ := by
      obtain ⟨u₃, hu₃⟩ : ∃ u : Fin 4, u = π.symm 3 := ⟨_, rfl⟩
      have hu3_y : y u₃ 1 = d₃ := by rw [hu₃]; simp [y, y₀]
      have hu3_ne : u₃ ≠ s₀ := by
        rw [hu₃, hs₀]; exact fun h => absurd (π.symm.injective h) (by decide)
      rcases hfin4 u₃ with h | h | h | h
      · rw [← hu3_y, h]; exact hybp_le0
      · rw [← hu3_y, h]; exact hybp_le1
      · rcases hs0_B with hs | hs
        · exact False.elim (hu3_ne (h.trans hs.symm))
        · have : u₃ = bp := by dsimp [bp]; rw [hs, h]; rfl
          rw [← hu3_y, this]
      · rcases hs0_B with hs | hs
        · have : u₃ = bp := by dsimp [bp]; rw [hs, h]; rfl
          rw [← hu3_y, this]
        · exact False.elim (hu3_ne (h.trans hs.symm))
    have hybp_1 : y bp 1 = d₃ := le_antisymm hybp_le_d3 (hy1_bounds bp hbp_ne).1
    have hy01_sum : y 0 1 + y 1 1 = d₁ + d₂ := by
      have hs4 : ∑ i : Fin 4, y i 1 = y 0 1 + y 1 1 + y 2 1 + y 3 1 := Fin.sum_univ_four _
      have h23 : y 2 1 + y 3 1 = y s₀ 1 + y bp 1 := by
        rcases hs0_B with rfl | rfl <;> [dsimp [bp]; (dsimp [bp]; ring)]
      have hys0_1 : y s₀ 1 = 0 := by rw [hy_s0]; simp
      omega
    have hy0_bounds := hy1_bounds 0 h0_ne
    have hy1_b := hy1_bounds 1 h1_ne
    refine ⟨s₀, hs0_B, ?_, ?_, ?_⟩
    · intro a ha
      let ap : Fin 4 := if a = 0 then 1 else 0
      have h01_welf : (y 0 1 : ℤ) * β 0 + (y 1 1 : ℤ) * β 1 ≤ (d₁ : ℤ) * β 0 + (d₂ : ℤ) * β 1 := by
        have hdiff : 0 ≤ ((d₁ : ℤ) - (y 0 1 : ℤ)) * (β 0 - β 1) :=
          mul_nonneg (by omega) (by dsimp [β, σ]; linarith [hβ10])
        have hsumz : (y 1 1 : ℤ) = (d₁ : ℤ) + (d₂ : ℤ) - (y 0 1 : ℤ) := by omega
        rw [hsumz]; nlinarith
      let γ : Equiv.Perm (Fin 4) := if a = 0 then Equiv.refl _ else Equiv.swap 0 1
      let τ' : Equiv.Perm (Fin 4) := γ.symm.trans π.symm
      have hπ_τ' : ∀ i : Fin 4, y (τ' i) = y₀ (γ.symm i) := by
        intro i; dsimp [y, τ']; simp
      have hγ0 : γ.symm a = 0 := by rcases ha with rfl | rfl <;> decide
      have hγ1 : γ.symm ap = 1 := by rcases ha with rfl | rfl <;> decide
      have hγ2 : γ.symm 2 = 2 := by rcases ha with rfl | rfl <;> decide
      have hγ3 : γ.symm 3 = 3 := by rcases ha with rfl | rfl <;> decide
      have hm := hv_max τ'
      have hsum_lhs : ∑ i : Fin 4, typeVal (w i) (y (τ' i)) * σ i =
          α a + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β 2 + (d₃ : ℤ) * β 3 := by
        have hsum_a : ∀ f : Fin 4 → ℤ, ∑ i : Fin 4, f i = f a + f ap + f 2 + f 3 := by
          intro f; rcases ha with rfl | rfl <;>
            [(dsimp [ap]; rw [Fin.sum_univ_four]); (dsimp [ap]; rw [Fin.sum_univ_four]; ring)]
        rw [hsum_a]
        simp only [hπ_τ', hγ0, hγ1, hγ2, hγ3]
        have v0 : typeVal (w a) (y₀ 0) * σ a = α a := by rw [typeVal_fin3]; simp [y₀, α]
        have v1 : typeVal (w ap) (y₀ 1) * σ ap = (d₁ : ℤ) * β ap := by
          rw [typeVal_fin3]; simp [y₀, β]; ring
        have v2 : typeVal (w 2) (y₀ 2) * σ 2 = (d₂ : ℤ) * β 2 := by
          rw [typeVal_fin3]; simp [y₀, β]; ring
        have v3 : typeVal (w 3) (y₀ 3) * σ 3 = (d₃ : ℤ) * β 3 := by
          rw [typeVal_fin3]; simp [y₀, β]; ring
        rw [v0, v1, v2, v3]
      have hsum_rhs : ∑ i : Fin 4, typeVal (w i) (y i) * σ i ≤
          α s₀ + (d₁ : ℤ) * β 0 + (d₂ : ℤ) * β 1 + (d₃ : ℤ) * β bp := by
        have hsum_b : ∀ f : Fin 4 → ℤ, ∑ i : Fin 4, f i = f 0 + f 1 + f s₀ + f bp := by
          intro f; rcases hs0_B with rfl | rfl <;>
            [(dsimp [bp]; rw [Fin.sum_univ_four]); (dsimp [bp]; rw [Fin.sum_univ_four]; ring)]
        rw [hsum_b, hval_non0 0 0 h0_ne, hval_non0 1 1 h1_ne, hv_s0 s₀,
          hval_non0 bp bp hbp_ne, hybp_1]
        linarith [h01_welf]
      rw [hsum_lhs] at hm
      exact le_trans hm hsum_rhs
    · intro hd30
      subst hd30
      rcases b2_two_slot_s0B_of_witness hpos h0A h1A h2B h3B hN₀ hd2_pos hd21 (by omega) M₂
        π P c hc_sum hy_other hy_ord hv_max hwal hsurp hwalk_nz hc_water hefx_mk with
        hx_efx | ⟨s₀', u₁, u₂, u₃, hs0_eq, hs01, hs02, hs03, hu12, hu13, hu23, hbranch⟩
      · exact False.elim (hefx hx_efx)
      · have hs0_same : s₀' = s₀ := hs0_eq.trans hs₀.symm
        rw [hs0_same] at hs01 hs02 hs03 hbranch
        rcases hbranch with ⟨hs0A', _⟩ | ⟨_, hu12_A, hu3_B, hw_u3, hdiff_u, hobs_u⟩
        · exact False.elim (hs0_A hs0A')
        · exact ⟨u₁, u₂, u₃, hs01, hs02, hs03, hu12, hu13, hu23,
            hu12_A, hu3_B, hw_u3, hdiff_u, hobs_u⟩
    · intro hd3_pos hd13
      obtain ⟨a₁, a₂, ha_pair, hya1_1, hya2_1⟩ :
          ∃ a₁ a₂ : Fin 4, ((a₁ = 0 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₂ = 0)) ∧
            y a₁ 1 = d₁ ∧ y a₂ 1 = d₂ := by
        by_cases h10_y : y 1 1 ≤ y 0 1
        · refine ⟨0, 1, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩ <;> omega
        · refine ⟨1, 0, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩ <;> omega
      have ha1_ne : a₁ ≠ s₀ := by
        rcases ha_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact h0_ne; exact h1_ne]
      have ha2_ne : a₂ ≠ s₀ := by
        rcases ha_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact h1_ne; exact h0_ne]
      have hy_a1 : y a₁ = fun k => if k = 1 then d₁ else 0 := by
        ext k; fin_cases k
        · exact (hy_other' a₁ ha1_ne).1
        · simpa using hya1_1
        · exact (hy_other' a₁ ha1_ne).2
      have hy_a2 : y a₂ = fun k => if k = 1 then d₂ else 0 := by
        ext k; fin_cases k
        · exact (hy_other' a₂ ha2_ne).1
        · simpa using hya2_1
        · exact (hy_other' a₂ ha2_ne).2
      have hy_bp : y bp = fun k => if k = 1 then d₃ else 0 := by
        ext k; fin_cases k
        · exact (hy_other' bp hbp_ne).1
        · simpa using hybp_1
        · exact (hy_other' bp hbp_ne).2
      have hcov_B : ∀ i : Fin 4, i = a₁ ∨ i = a₂ ∨ i = s₀ ∨ i = bp := by
        intro i
        rcases ha_pair with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hs0_B with hs | hs <;>
          (dsimp [bp]; rw [ha1, ha2, hs]; fin_cases i <;> simp)
      have ha1_21 : w a₁ 2 < w a₁ 1 := by
        rcases ha_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have ha2_21 : w a₂ 2 < w a₂ 1 := by
        rcases ha_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      have hbp_12 : w bp 1 < w bp 2 := by
        rcases hs0_B with rfl | rfl <;> [exact h3B; exact h2B]
      have hc_sum_B : c a₁ + c a₂ + c s₀ + c bp = M₂ := by
        have hs4 : ∑ i : Fin 4, c i = c 0 + c 1 + c 2 + c 3 := Fin.sum_univ_four _
        have h01 : c 0 + c 1 = c a₁ + c a₂ := by
          rcases ha_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; omega]
        have h23 : c 2 + c 3 = c s₀ + c bp := by
          rcases hs0_B with hs | hs
          · have hbp_eq : bp = 3 := by dsimp [bp]; rw [hs]; rfl
            rw [hs, hbp_eq]
          · have hbp_eq : bp = 2 := by dsimp [bp]; rw [hs]; rfl
            rw [hs, hbp_eq]; omega
        omega
      obtain ⟨h1, h2, h3, h4, hobsB⟩ := s0B_bal_efx0_or_obs hpos hd3_pos hd32 hd21 hd13
        hcov_B ha1_21 ha2_21 hbp_12 hy_s0 hy_a1 hy_a2 hy_bp hwal hc_water hc_prio hefx_mk hefx
      exact ⟨a₁, a₂, c, ha_pair, hc_sum_B, h1, h2, h3, h4, hobsB⟩

/-- **Two-Slot (`d₃ = 0, 2 ≤ d₂`) `s₀ ∈ A` `obs_b` Parity & Width-<`D` Uniqueness Lemma**:
When `d₃ = 0` (`P b₂ = 0`, `P b₁ = d₂ * β b₁`) in the `s₀ ∈ A` branch of `b2_s0A_dichotomy`:
1. `c b₁ ≤ c b₂`;
2. if `1 ≤ c b₁`, `(d₂ : ℤ) * β b₁ - D ≤ ((c b₂ : ℤ) - (c b₁ : ℤ)) * D`;
3. whenever `obs_b` (`c b₂ * w b₂ 2 < (d₂ - 1) * w b₂ 1 + c b₁ * w b₂ 2`) holds:
   - `((c b₂ : ℤ) - (c b₁ : ℤ)) * D < ((d₂ - 1 : ℕ) : ℤ) * β b₂`;
   - if `1 ≤ c b₁`, any `q : ℤ` with `(d₂ : ℤ) * β b₁ - D ≤ q * D` and
     `q * D < ((d₂ - 1 : ℕ) : ℤ) * β b₂` equals `(c b₂ : ℤ) - (c b₁ : ℤ)` (at most one integer gap);
   - if `((d₂ - 1 : ℕ) : ℤ) * β b₂ ≤ D`, then `c b₂ = c b₁` and `(c b₁ + c b₂) % 2 = 0`. -/
lemma conc_s0A_obs_b_parity_and_width
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {d₂ : ℕ} (hd2 : 2 ≤ d₂)
    {b₁ b₂ : Fin 4}
    (hβ_b21 : w b₂ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2) ≤
      w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2))
    {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hPb2 : P b₂ = 0)
    (hPb1 : P b₁ = (d₂ : ℤ) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)))
    (hc_water : ∀ i j : Fin 4, 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 2) ≤ P i + (c i : ℤ) * (∏ l : Fin 4, w l 2))
    (hobs_b : (c b₂ : ℤ) * w b₂ 2 < ((d₂ - 1 : ℕ) : ℤ) * w b₂ 1 + (c b₁ : ℤ) * w b₂ 2) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    c b₁ ≤ c b₂ ∧
    (1 ≤ c b₁ → (d₂ : ℤ) * (w b₁ 1 * σ b₁) - D ≤ ((c b₂ : ℤ) - (c b₁ : ℤ)) * D) ∧
    ((c b₂ : ℤ) - (c b₁ : ℤ)) * D < ((d₂ - 1 : ℕ) : ℤ) * (w b₂ 1 * σ b₂) ∧
    (1 ≤ c b₁ → ∀ q : ℤ,
      (d₂ : ℤ) * (w b₁ 1 * σ b₁) - D ≤ q * D →
      q * D < ((d₂ - 1 : ℕ) : ℤ) * (w b₂ 1 * σ b₂) →
      q = (c b₂ : ℤ) - (c b₁ : ℤ)) ∧
    (((d₂ - 1 : ℕ) : ℤ) * (w b₂ 1 * σ b₂) ≤ D → c b₂ = c b₁ ∧ (c b₁ + c b₂) % 2 = 0) := by
  intro σ D
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  have hβb1_pos : 0 < w b₁ 1 * σ b₁ := mul_pos (hpos b₁ 1) (hσ_pos b₁)
  have hβb2_pos : 0 < w b₂ 1 * σ b₂ := mul_pos (hpos b₂ 1) (hσ_pos b₂)
  have hlb_of_pos : 1 ≤ c b₁ → (d₂ : ℤ) * (w b₁ 1 * σ b₁) - D ≤ ((c b₂ : ℤ) - (c b₁ : ℤ)) * D := by
    intro hcb1
    have hwt := hc_water b₂ b₁ hcb1
    rw [hPb1, hPb2] at hwt
    have hc_cast : ((c b₁ - 1 : ℕ) : ℤ) = (c b₁ : ℤ) - 1 := by omega
    rw [hc_cast] at hwt
    dsimp [D, σ]; nlinarith
  have hcb1_le : c b₁ ≤ c b₂ := by
    by_cases hcb1 : 1 ≤ c b₁
    · have hlb := hlb_of_pos hcb1
      have hd2_pos : (0 : ℤ) < (d₂ : ℤ) * (w b₁ 1 * σ b₁) := mul_pos (by omega) hβb1_pos
      have hgt : -D < ((c b₂ : ℤ) - (c b₁ : ℤ)) * D := by linarith
      have hgt1 : (-1 : ℤ) * D < ((c b₂ : ℤ) - (c b₁ : ℤ)) * D := by linarith
      have := (mul_lt_mul_iff_left₀ hD_pos).mp hgt1
      omega
    · omega
  have hub : ((c b₂ : ℤ) - (c b₁ : ℤ)) * D < ((d₂ - 1 : ℕ) : ℤ) * (w b₂ 1 * σ b₂) := by
    have hm := mul_lt_mul_of_pos_right hobs_b (hσ_pos b₂)
    have hlhs : (c b₂ : ℤ) * w b₂ 2 * σ b₂ = (c b₂ : ℤ) * D := by
      rw [mul_assoc, hσD b₂]
    have hrhs : (((d₂ - 1 : ℕ) : ℤ) * w b₂ 1 + (c b₁ : ℤ) * w b₂ 2) * σ b₂ =
        ((d₂ - 1 : ℕ) : ℤ) * (w b₂ 1 * σ b₂) + (c b₁ : ℤ) * D := by
      calc (((d₂ - 1 : ℕ) : ℤ) * w b₂ 1 + (c b₁ : ℤ) * w b₂ 2) * σ b₂
          = ((d₂ - 1 : ℕ) : ℤ) * (w b₂ 1 * σ b₂) + (c b₁ : ℤ) * (w b₂ 2 * σ b₂) := by ring
        _ = ((d₂ - 1 : ℕ) : ℤ) * (w b₂ 1 * σ b₂) + (c b₁ : ℤ) * D := by rw [hσD b₂]
    rw [hlhs, hrhs] at hm
    nlinarith
  refine ⟨hcb1_le, hlb_of_pos, hub, ?_, ?_⟩
  · intro hcb1 q hq_lo hq_hi
    have hlb := hlb_of_pos hcb1
    have hdm1 : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
    have hβ_le : (d₂ : ℤ) * (w b₂ 1 * σ b₂) ≤ (d₂ : ℤ) * (w b₁ 1 * σ b₁) :=
      mul_le_mul_of_nonneg_left hβ_b21 (by omega)
    have hhi1 : ((d₂ - 1 : ℕ) : ℤ) * (w b₂ 1 * σ b₂) < (d₂ : ℤ) * (w b₁ 1 * σ b₁) := by
      rw [hdm1]; linarith
    -- Both `q * D` and `(c b₂ - c b₁) * D` lie in `[d₂ * β b₁ - D, d₂ * β b₁)` of width `D`:
    have hdiff1 : (q - ((c b₂ : ℤ) - (c b₁ : ℤ))) * D < 1 * D := by nlinarith
    have hdiff2 : (-1 : ℤ) * D < (q - ((c b₂ : ℤ) - (c b₁ : ℤ))) * D := by nlinarith
    have h1 := (mul_lt_mul_iff_left₀ hD_pos).mp hdiff1
    have h2 := (mul_lt_mul_iff_left₀ hD_pos).mp hdiff2
    omega
  · intro hsmall
    have hlt_D : ((c b₂ : ℤ) - (c b₁ : ℤ)) * D < 1 * D := by linarith
    have hlt1 := (mul_lt_mul_iff_left₀ hD_pos).mp hlt_D
    have heq : c b₂ = c b₁ := by omega
    exact ⟨heq, by omega⟩

end OneZeroComplete

end TruthMines.AdditiveEFX
