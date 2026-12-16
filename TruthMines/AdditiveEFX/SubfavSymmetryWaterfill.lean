/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.OneZeroMinSubfavTwo
public import TruthMines.AdditiveEFX.TwoZerosScarceThreeGroup

/-!
# Sub-Favorite `M₁ ≤ M₂` Symmetry, Canonical `β`-Sorting, and Frozen/Coalition `b = 2` Water-Filling

This module provides shared structural reductions and `b = 2` Walrasian water-filling lemmas used
by both the `m₀ = 1` (`OneZeroComplete`) and `m₀ = 2` (`TwoZerosComplete`) low-surplus closures:

1. **Sub-Favorite `1 ↔ 2` Type-Swap Symmetry (`one_zero_reduces_to_sorted_m1_le_m2`,
   `two_zeros_reduces_to_sorted_m1_le_m2`)**: Swapping good types `1` and `2` whenever `M₂ < M₁`
   and sorting the four agents in nonincreasing order of `β i = w i 1 * σ i` (where
   `D = ∏ l : Fin 4, w l 2` and `σ i = ∏ l ∈ univ.erase i, w l 2`) reduces:
   - unconditional `m 0 = 1` four-agent complete `EFX₀` existence to canonically `β`-sorted
     instances `(1, M₁, M₂)` with `3 ≤ M₁`, `M₁ ≤ M₂`, `|A| ∈ {1, 2, 3}`, unfreezability, and
     low surplus; and
   - unconditional `m 0 = 2` four-agent complete `EFX₀` existence to canonically `β`-sorted
     instances `(2, M₁, M₂)` with `2 ≤ M₁`, `M₁ ≤ M₂`, `|A| ∈ {1, 2, 3}`, `|A| ≤ M₁`, `|B| ≤ M₂`,
     `3 ≤ |N₀|`, two-agent unfreezability, pure-axis catch-up, and low surplus, returning
     `∀ i, y i 0 ≤ 1`.
2. **Three-Agent Frozen `b = 2` Water-Filling (`exists_froz3_b2_waterfill`)**: Freezing one agent
   `s_fr : Fin 4` on `(1, 0, 0)` and water-filling `M₂` copies of good `2` across the remaining
   three `β`-sorted agents `(u₀, u₁, u₂)` on top of any nonincreasing type-`1` base `(d₀, d₁, d₂)`
   (`d₂ ≤ d₁ ≤ d₀`, `d₀ + d₁ + d₂ = M₁`) at closed-form Myerson–Walrasian prices
   `P₂ = d₂ * β u₂`, `P₁ = P₂ + (d₁ - d₂) * β u₁`, `P₀ = P₁ + (d₀ - d₁) * β u₀`.
3. **Zero-Price `B`-Coalition `b = 2` Water-Filling (`coalitionA_b2_waterfill_no_envy_zero`,
   `coalitionA_b2_waterfill_A_no_envy_type1`)**: Whenever an agent `z` has empty base bundle
   `y z = 0` and price `P z = 0` in `b = 2` Walrasian water-filling, no agent ever `EFX₀`-envies
   `z`; moreover, no agent `i` with `w i 2 < w i 1` (`i ∈ A`) ever `EFX₀`-envies any `j` with
   `1 ≤ c j` upon removing a copy of good `1`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section SubfavSymmetryWaterfill

private def swap12 (k : Fin 3) : Fin 3 :=
  if k = 0 then 0 else if k = 1 then 2 else 1

private theorem swap12_involutive (k : Fin 3) : swap12 (swap12 k) = k := by
  fin_cases k <;> rfl

private def swap12Equiv : Equiv.Perm (Fin 3) :=
  ⟨swap12, swap12, swap12_involutive, swap12_involutive⟩

private theorem typeVal_swap12 (u : Fin 3 → ℤ) (c : Fin 3 → ℕ) :
    typeVal (fun k => u (swap12 k)) (fun k => c (swap12 k)) = typeVal u c := by
  unfold typeVal
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  dsimp [swap12]
  ring

/-- 5-comparator sorting network on `Fin 4` in nonincreasing (`≥`) order: every `f : Fin 4 → ℤ`
admits `e : Equiv.Perm (Fin 4)` with `f (e 3) ≤ f (e 2) ≤ f (e 1) ≤ f (e 0)`. -/
theorem exists_sort_fin4_desc (f : Fin 4 → ℤ) :
    ∃ e : Equiv.Perm (Fin 4),
      f (e 3) ≤ f (e 2) ∧ f (e 2) ≤ f (e 1) ∧ f (e 1) ≤ f (e 0) := by
  let g : Fin 4 → ℤ := fun i => -f i
  let e1 : Equiv.Perm (Fin 4) := if g 1 < g 0 then Equiv.swap 0 1 else Equiv.refl _
  have h1 : g (e1 0) ≤ g (e1 1) := by dsimp [e1]; split_ifs <;> simp <;> omega
  let e2 : Equiv.Perm (Fin 4) :=
    (if g (e1 3) < g (e1 2) then Equiv.swap 2 3 else Equiv.refl _).trans e1
  have h2_01 : g (e2 0) ≤ g (e2 1) := by
    dsimp [e2]; split_ifs with h
    · have s0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
      have s1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
      rw [s0, s1]; exact h1
    · simpa using h1
  have h2_23 : g (e2 2) ≤ g (e2 3) := by
    dsimp [e2]; split_ifs with h
    · have h23 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
      have h32 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
      rw [h23, h32]; omega
    · simp; omega
  let e3 : Equiv.Perm (Fin 4) :=
    (if g (e2 2) < g (e2 0) then Equiv.swap 0 2 else Equiv.refl _).trans e2
  have h3 : g (e3 0) ≤ g (e3 1) ∧ g (e3 0) ≤ g (e3 2) ∧ g (e3 0) ≤ g (e3 3) ∧
      (g (e3 2) ≤ g (e3 1) ∨ g (e3 2) ≤ g (e3 3)) := by
    dsimp [e3]; split_ifs with h
    · have s0 : Equiv.swap (0 : Fin 4) 2 0 = 2 := by decide
      have s1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
      have s2 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by decide
      have s3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
      rw [s0, s1, s2, s3]; omega
    · simp; omega
  let e4 : Equiv.Perm (Fin 4) :=
    (if g (e3 3) < g (e3 1) then Equiv.swap 1 3 else Equiv.refl _).trans e3
  have h4 : g (e4 0) ≤ g (e4 1) ∧ g (e4 0) ≤ g (e4 2) ∧
      g (e4 1) ≤ g (e4 3) ∧ g (e4 2) ≤ g (e4 3) := by
    dsimp [e4]; split_ifs with h
    · have s0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
      have s1 : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
      have s2 : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
      have s3 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide
      rw [s0, s1, s2, s3]; omega
    · simp; omega
  let e5 : Equiv.Perm (Fin 4) :=
    (if g (e4 2) < g (e4 1) then Equiv.swap 1 2 else Equiv.refl _).trans e4
  have h5 : g (e5 0) ≤ g (e5 1) ∧ g (e5 1) ≤ g (e5 2) ∧ g (e5 2) ≤ g (e5 3) := by
    dsimp [e5]; split_ifs with h
    · have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
      have s1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
      have s2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
      have s3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
      rw [s0, s1, s2, s3]; omega
    · simp; omega
  refine ⟨e5, ?_, ?_, ?_⟩ <;> dsimp [g] at h5 <;> omega

/-- Permuting agents by `e : Equiv.Perm (Fin 4)` preserves `max_worst ≤ 2`. -/
private theorem max_worst_perm_fin4
    {w : Fin 4 → Fin 3 → ℤ} (e : Equiv.Perm (Fin 4))
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2) :
    ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w (e i) c ≤ w (e i) k)).card ≤ 2 := by
  intro c
  have hcard :
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w (e i) c ≤ w (e i) k)).card =
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card := by
    rw [← Finset.card_map e.toEmbedding]
    congr 1; ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hj => ⟨e.symm j, by simpa using hj, by simp⟩⟩
  rw [hcard]; exact hmw c

/-- Swapping types `1 ↔ 2` preserves `max_worst ≤ 2`. -/
private theorem max_worst_swap12
    {w : Fin 4 → Fin 3 → ℤ}
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2) :
    ∀ c : Fin 3,
      (Finset.univ.filter
        (fun i : Fin 4 => ∀ k : Fin 3, w i (swap12 c) ≤ w i (swap12 k))).card ≤ 2 := by
  intro c
  have hEq :
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i (swap12 c) ≤ w i (swap12 k))) =
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i (swap12 c) ≤ w i k)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h k => by simpa [swap12_involutive k] using h (swap12 k), fun h k => h (swap12 k)⟩
  rw [hEq]; exact hmw (swap12 c)

/-- **Canonical `β`-Sorted `3 ≤ M₁ ≤ M₂` Reduction for `m₀ = 1` on Four Agents**:
Reduces arbitrary `m 0 = 1` four-agent strict-order profiles (`max_worst ≤ 2`, `1 < |N₀|`) to
`β`-sorted (`β 3 ≤ β 2 ≤ β 1 ≤ β 0`) low-surplus instances `(1, M₁, M₂)` with `3 ≤ M₁`, `M₁ ≤ M₂`,
and `1 ≤ |A| ≤ 3`. -/
theorem one_zero_reduces_to_sorted_m1_le_m2
    (hsorted : ∀ (w : Fin 4 → Fin 3 → ℤ) (M₁ M₂ : ℕ),
      IsPosTypeProfile w →
      IsStrictTypeOrder w →
      (∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2) →
      1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card →
      1 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card →
      (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card ≤ 3 →
      3 ≤ M₁ → M₁ ≤ M₂ →
      w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
        w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) →
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) ≤
        w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) →
      w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
        w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) →
      (∀ s : Fin 4, w s 0 < (M₁ : ℤ) * w s 1 + (M₂ : ℤ) * w s 2) →
      (∃ zStar ∈ Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0),
        ((M₁ - (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card : ℕ) : ℤ) * w zStar 1 +
        ((M₂ - (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)).card : ℕ) : ℤ) * w zStar 2 +
        max (w zStar 1) (w zStar 2) < 3 * w zStar 0) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) y ∧
        IsTypeCountEFX0 w y)
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 1)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  -- Helper sorting an arbitrary `3 ≤ M₁ ≤ M₂` mixed instance in descending `β`:
  have hunsorted_le : ∀ (w₀ : Fin 4 → Fin 3 → ℤ) (M₁ M₂ : ℕ),
      IsPosTypeProfile w₀ → IsStrictTypeOrder w₀ →
      (∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w₀ i c ≤ w₀ i k)).card ≤ 2) →
      1 < (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 0 ∧ w₀ i 2 < w₀ i 0)).card →
      1 ≤ (Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1)).card →
      (Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1)).card ≤ 3 →
      3 ≤ M₁ → M₁ ≤ M₂ →
      (∀ s : Fin 4, w₀ s 0 < (M₁ : ℤ) * w₀ s 1 + (M₂ : ℤ) * w₀ s 2) →
      (∃ zStar ∈ Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 0 ∧ w₀ i 2 < w₀ i 0),
        ((M₁ - (Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1)).card : ℕ) : ℤ) * w₀ zStar 1 +
        ((M₂ - (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 2)).card : ℕ) : ℤ) * w₀ zStar 2 +
        max (w₀ zStar 1) (w₀ zStar 2) < 3 * w₀ zStar 0) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) y ∧
        IsTypeCountEFX0 w₀ y := by
    intro w₀ M₁ M₂ hpos₀ hstrict₀ hmw₀ hN₀ hA1 hA3 hM₁ hM₁₂ hunf₀ hlow₀
    let σ₀ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w₀ l 2
    rcases exists_sort_fin4_desc (fun i => w₀ i 1 * σ₀ i) with ⟨e, he32, he21, he10⟩
    let wS : Fin 4 → Fin 3 → ℤ := fun i k => w₀ (e i) k
    have hposS : IsPosTypeProfile wS := fun i k => hpos₀ (e i) k
    have hstrictS : IsStrictTypeOrder wS := fun i _ _ hab => hstrict₀ (e i) hab
    have hmwS := max_worst_perm_fin4 e hmw₀
    let DS : ℤ := ∏ l : Fin 4, wS l 2
    let σS : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, wS l 2
    have hDS_eq : DS = ∏ l : Fin 4, w₀ l 2 :=
      Equiv.Perm.prod_comp e Finset.univ (fun l => w₀ l 2) (by simp)
    have hσS_eq : ∀ i : Fin 4, σS i = σ₀ (e i) := by
      intro i
      have h1 : wS i 2 * σS i = DS :=
        Finset.mul_prod_erase Finset.univ (fun l => wS l 2) (Finset.mem_univ i)
      have h2 : w₀ (e i) 2 * σ₀ (e i) = ∏ l : Fin 4, w₀ l 2 :=
        Finset.mul_prod_erase Finset.univ (fun l => w₀ l 2) (Finset.mem_univ (e i))
      rw [hDS_eq] at h1
      exact mul_left_cancel₀ (ne_of_gt (hpos₀ (e i) 2)) (h1.trans h2.symm)
    have hN₀S :
        (Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 0 ∧ wS i 2 < wS i 0)).card =
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 0 ∧ w₀ i 2 < w₀ i 0)).card := by
      rw [← Finset.card_map e.toEmbedding]; congr 1; ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, wS]
      exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hj => ⟨e.symm j, by simpa using hj, by simp⟩⟩
    have hAS :
        (Finset.univ.filter (fun i : Fin 4 => wS i 2 < wS i 1)).card =
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1)).card := by
      rw [← Finset.card_map e.toEmbedding]; congr 1; ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, wS]
      exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hj => ⟨e.symm j, by simpa using hj, by simp⟩⟩
    have hBS :
        (Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 2)).card =
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 2)).card := by
      rw [← Finset.card_map e.toEmbedding]; congr 1; ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, wS]
      exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hj => ⟨e.symm j, by simpa using hj, by simp⟩⟩
    rcases hlow₀ with ⟨z₀, hz₀N, hz₀_lt⟩
    have hzSN : e.symm z₀ ∈
        Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 0 ∧ wS i 2 < wS i 0) := by
      have hz := (Finset.mem_filter.mp hz₀N).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [wS] using hz⟩
    rcases hsorted wS M₁ M₂ hposS hstrictS hmwS (by omega) (by omega) (by omega) hM₁ hM₁₂
      (by simpa [wS, σS, hσS_eq] using he32)
      (by simpa [wS, σS, hσS_eq] using he21)
      (by simpa [wS, σS, hσS_eq] using he10)
      (fun s => hunf₀ (e s))
      ⟨e.symm z₀, hzSN, by simpa [wS, hAS, hBS] using hz₀_lt⟩ with ⟨yS, hyS_alloc, hyS_efx⟩
    refine ⟨fun i k => yS (e.symm i) k, ?_, ?_⟩
    · intro k
      rw [Equiv.Perm.sum_comp e.symm Finset.univ (fun l => yS l k) (by simp)]
      exact hyS_alloc k
    · intro i j k hxk
      have h := hyS_efx (e.symm i) (e.symm j) k hxk
      simpa [wS] using h
  refine one_zero_reduces_to_low_surplus_mixed ?_ hpos hstrict hmw hm0 hm0_lt
  intro w₀ M₁ M₂ hpos₀ hstrict₀ hmw₀ hN₀ hA1 hA3 _ _ hunf₀ hlow₀
  by_cases hmin2 : M₁ ≤ 2 ∨ M₂ ≤ 2
  · exact exists_typeCount_efx0_one_zero_min_subfav_le_two hpos₀ hstrict₀
      (m := fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂)
      rfl (by simp only [↓reduceIte]; exact hN₀) (by simpa using hmin2)
  push Not at hmin2
  by_cases hle : M₁ ≤ M₂
  · exact hunsorted_le w₀ M₁ M₂ hpos₀ hstrict₀ hmw₀ hN₀ hA1 hA3 (by omega) hle hunf₀ hlow₀
  · push Not at hle
    -- Swap types `1 ↔ 2` so `(M₂, M₁)` satisfies `3 ≤ M₂ ≤ M₁`!
    let w' : Fin 4 → Fin 3 → ℤ := fun i k => w₀ i (swap12 k)
    have hpos' : IsPosTypeProfile w' := fun i k => hpos₀ i (swap12 k)
    have hstrict' : IsStrictTypeOrder w' := fun i a b hab =>
      hstrict₀ i (fun hEq => hab (by
        have := congrArg swap12 hEq; rwa [swap12_involutive, swap12_involutive] at this))
    have hmw' := max_worst_swap12 hmw₀
    have hN₀_eq :
        (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)) =
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 0 ∧ w₀ i 2 < w₀ i 0)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w', swap12]; tauto
    have hA'_eq :
        (Finset.univ.filter (fun i : Fin 4 => w' i 2 < w' i 1)) =
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 2)) := by
      ext i; simp [w', swap12]
    have hB'_eq :
        (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 2)) =
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1)) := by
      ext i; simp [w', swap12]
    have hAB_sum :
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1)).card +
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 2)).card = 4 := by
      have hd : Disjoint
          (Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1))
          (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 2)) := by
        rw [Finset.disjoint_left]
        intro i h1 h2; linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hu :
          (Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1)) ∪
          (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 2)) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_filter, true_and]
        rcases lt_or_gt_of_ne (hstrict₀ i (by decide : (1 : Fin 3) ≠ 2)) with h12 | h21
        · exact Or.inr h12
        · exact Or.inl h21
      have hc := Finset.card_union_of_disjoint hd
      rw [hu] at hc; simpa using hc.symm
    rcases hlow₀ with ⟨z₀, hz₀N, hz₀_lt⟩
    rcases hunsorted_le w' M₂ M₁ hpos' hstrict' hmw'
      (by rw [hN₀_eq]; exact hN₀)
      (by rw [hA'_eq]; omega)
      (by rw [hA'_eq]; omega)
      (by omega) (by omega)
      (fun s => by dsimp [w', swap12]; linarith [hunf₀ s])
      ⟨z₀, by rwa [hN₀_eq], by
        rw [hA'_eq, hB'_eq]; dsimp [w', swap12]
        rw [max_comm (w₀ z₀ 2) (w₀ z₀ 1)]; linarith⟩ with ⟨y', hy'_alloc, hy'_efx⟩
    refine ⟨fun i k => y' i (swap12 k), ?_, ?_⟩
    · intro k
      have hk := hy'_alloc (swap12 k)
      fin_cases k <;> simpa [swap12] using hk
    · intro i j k hxk
      have h := hy'_efx i j (swap12 k) hxk
      have hw'_inv : (fun r => w' i (swap12 r)) = w₀ i := by
        funext r; dsimp [w']; exact congrArg (w₀ i) (swap12_involutive r)
      have hvi : typeVal (w₀ i) (fun r => y' i (swap12 r)) = typeVal (w' i) (y' i) := by
        rw [← hw'_inv]; exact typeVal_swap12 (w' i) (y' i)
      have hvj : typeVal (w₀ i) (fun r => y' j (swap12 r)) = typeVal (w' i) (y' j) := by
        rw [← hw'_inv]; exact typeVal_swap12 (w' i) (y' j)
      change typeVal (w₀ i) (fun r => y' j (swap12 r)) - w₀ i k ≤
        typeVal (w₀ i) (fun r => y' i (swap12 r))
      rw [hvj, hvi]
      have hwk : w' i (swap12 k) = w₀ i k := by dsimp [w']; rw [swap12_involutive]
      linarith

/-- **Canonical `β`-Sorted `2 ≤ M₁ ≤ M₂` Reduction for `m₀ = 2` on Four Agents**:
Reduces arbitrary `m 0 = 2` four-agent strict-order profiles (`max_worst ≤ 2`, `2 < |N₀|`) to
`β`-sorted (`β 3 ≤ β 2 ≤ β 1 ≤ β 0`) low-surplus instances `(2, M₁, M₂)` with `2 ≤ M₁`, `M₁ ≤ M₂`,
`|A| ≤ M₁`, `|B| ≤ M₂`, `3 ≤ |N₀|`, two-agent unfreezability, pure-axis catch-up, and low surplus,
returning `∀ i, y i 0 ≤ 1`. -/
theorem two_zeros_reduces_to_sorted_m1_le_m2
    (hsorted : ∀ (w : Fin 4 → Fin 3 → ℤ) (M₁ M₂ : ℕ),
      IsPosTypeProfile w →
      IsStrictTypeOrder w →
      (∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2) →
      3 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card →
      (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card ≤ M₁ →
      (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)).card ≤ M₂ →
      2 ≤ M₁ → M₁ ≤ M₂ →
      w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
        w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) →
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) ≤
        w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) →
      w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
        w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) →
      (∀ S : Finset (Fin 4), S.card = 2 →
        ∃ s ∈ S, w s 0 < (M₁ : ℤ) * w s 1 + (M₂ : ℤ) * w s 2) →
      (∃ i : Fin 4, w i 0 ≤ (M₁ : ℤ) * w i 1 ∨ w i 0 ≤ (M₂ : ℤ) * w i 2) →
      (∃ zStar ∈ Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0),
        ((M₁ - (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card : ℕ) : ℤ) * w zStar 1 +
        ((M₂ - (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)).card : ℕ) : ℤ) * w zStar 2 +
        max (w zStar 1) (w zStar 2) < 2 * w zStar 0) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then M₁ else M₂) y ∧
        IsTypeCountEFX0 w y ∧
        (∀ i : Fin 4, y i 0 ≤ 1))
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 2)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  have hunsorted_le : ∀ (w₀ : Fin 4 → Fin 3 → ℤ) (M₁ M₂ : ℕ),
      IsPosTypeProfile w₀ → IsStrictTypeOrder w₀ →
      (∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w₀ i c ≤ w₀ i k)).card ≤ 2) →
      3 ≤ (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 0 ∧ w₀ i 2 < w₀ i 0)).card →
      (Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1)).card ≤ M₁ →
      (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 2)).card ≤ M₂ →
      2 ≤ M₁ → M₁ ≤ M₂ →
      (∀ S : Finset (Fin 4), S.card = 2 →
        ∃ s ∈ S, w₀ s 0 < (M₁ : ℤ) * w₀ s 1 + (M₂ : ℤ) * w₀ s 2) →
      (∃ i : Fin 4, w₀ i 0 ≤ (M₁ : ℤ) * w₀ i 1 ∨ w₀ i 0 ≤ (M₂ : ℤ) * w₀ i 2) →
      (∃ zStar ∈ Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 0 ∧ w₀ i 2 < w₀ i 0),
        ((M₁ - (Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1)).card : ℕ) : ℤ) * w₀ zStar 1 +
        ((M₂ - (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 2)).card : ℕ) : ℤ) * w₀ zStar 2 +
        max (w₀ zStar 1) (w₀ zStar 2) < 2 * w₀ zStar 0) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then M₁ else M₂) y ∧
        IsTypeCountEFX0 w₀ y ∧
        (∀ i : Fin 4, y i 0 ≤ 1) := by
    intro w₀ M₁ M₂ hpos₀ hstrict₀ hmw₀ hN₀ hAM₁ hBM₂ hM₁ hM₁₂ hunf₀ hpure₀ hlow₀
    let σ₀ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w₀ l 2
    rcases exists_sort_fin4_desc (fun i => w₀ i 1 * σ₀ i) with ⟨e, he32, he21, he10⟩
    let wS : Fin 4 → Fin 3 → ℤ := fun i k => w₀ (e i) k
    have hposS : IsPosTypeProfile wS := fun i k => hpos₀ (e i) k
    have hstrictS : IsStrictTypeOrder wS := fun i _ _ hab => hstrict₀ (e i) hab
    have hmwS := max_worst_perm_fin4 e hmw₀
    let DS : ℤ := ∏ l : Fin 4, wS l 2
    let σS : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, wS l 2
    have hDS_eq : DS = ∏ l : Fin 4, w₀ l 2 :=
      Equiv.Perm.prod_comp e Finset.univ (fun l => w₀ l 2) (by simp)
    have hσS_eq : ∀ i : Fin 4, σS i = σ₀ (e i) := by
      intro i
      have h1 : wS i 2 * σS i = DS :=
        Finset.mul_prod_erase Finset.univ (fun l => wS l 2) (Finset.mem_univ i)
      have h2 : w₀ (e i) 2 * σ₀ (e i) = ∏ l : Fin 4, w₀ l 2 :=
        Finset.mul_prod_erase Finset.univ (fun l => w₀ l 2) (Finset.mem_univ (e i))
      rw [hDS_eq] at h1
      exact mul_left_cancel₀ (ne_of_gt (hpos₀ (e i) 2)) (h1.trans h2.symm)
    have hN₀S :
        (Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 0 ∧ wS i 2 < wS i 0)).card =
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 0 ∧ w₀ i 2 < w₀ i 0)).card := by
      rw [← Finset.card_map e.toEmbedding]; congr 1; ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, wS]
      exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hj => ⟨e.symm j, by simpa using hj, by simp⟩⟩
    have hAS :
        (Finset.univ.filter (fun i : Fin 4 => wS i 2 < wS i 1)).card =
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1)).card := by
      rw [← Finset.card_map e.toEmbedding]; congr 1; ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, wS]
      exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hj => ⟨e.symm j, by simpa using hj, by simp⟩⟩
    have hBS :
        (Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 2)).card =
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 2)).card := by
      rw [← Finset.card_map e.toEmbedding]; congr 1; ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, wS]
      exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hj => ⟨e.symm j, by simpa using hj, by simp⟩⟩
    have hunfS : ∀ S : Finset (Fin 4), S.card = 2 →
        ∃ s ∈ S, wS s 0 < (M₁ : ℤ) * wS s 1 + (M₂ : ℤ) * wS s 2 := by
      intro S hScard
      rcases hunf₀ (S.map e.toEmbedding) (by rw [Finset.card_map]; exact hScard) with
        ⟨s₀, hs₀, hlt⟩
      rcases Finset.mem_map.mp hs₀ with ⟨s, hsS, rfl⟩
      exact ⟨s, hsS, by simpa [wS] using hlt⟩
    rcases hpure₀ with ⟨i₀, hi₀⟩
    rcases hlow₀ with ⟨z₀, hz₀N, hz₀_lt⟩
    have hzSN : e.symm z₀ ∈
        Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 0 ∧ wS i 2 < wS i 0) := by
      have hz := (Finset.mem_filter.mp hz₀N).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [wS] using hz⟩
    rcases hsorted wS M₁ M₂ hposS hstrictS hmwS (by omega) (by omega) (by omega) hM₁ hM₁₂
      (by simpa [wS, σS, hσS_eq] using he32)
      (by simpa [wS, σS, hσS_eq] using he21)
      (by simpa [wS, σS, hσS_eq] using he10)
      hunfS
      ⟨e.symm i₀, by simpa [wS] using hi₀⟩
      ⟨e.symm z₀, hzSN, by simpa [wS, hAS, hBS] using hz₀_lt⟩ with
      ⟨yS, hyS_alloc, hyS_efx, hyS_cap⟩
    refine ⟨fun i k => yS (e.symm i) k, ?_, ?_, fun i => hyS_cap (e.symm i)⟩
    · intro k
      rw [Equiv.Perm.sum_comp e.symm Finset.univ (fun l => yS l k) (by simp)]
      exact hyS_alloc k
    · intro i j k hxk
      have h := hyS_efx (e.symm i) (e.symm j) k hxk
      simpa [wS] using h
  refine two_zeros_reduces_to_low_surplus ?_ hpos hstrict hmw hm0 hm0_lt
  intro w₀ M₁ M₂ hpos₀ hstrict₀ hmw₀ hN₀ hAM₁ hBM₂ hM₁ hM₂ hunf₀ hpure₀ hlow₀
  by_cases hle : M₁ ≤ M₂
  · exact hunsorted_le w₀ M₁ M₂ hpos₀ hstrict₀ hmw₀ hN₀ hAM₁ hBM₂ hM₁ hle hunf₀ hpure₀ hlow₀
  · push Not at hle
    let w' : Fin 4 → Fin 3 → ℤ := fun i k => w₀ i (swap12 k)
    have hpos' : IsPosTypeProfile w' := fun i k => hpos₀ i (swap12 k)
    have hstrict' : IsStrictTypeOrder w' := fun i a b hab =>
      hstrict₀ i (fun hEq => hab (by
        have := congrArg swap12 hEq; rwa [swap12_involutive, swap12_involutive] at this))
    have hmw' := max_worst_swap12 hmw₀
    have hN₀_eq :
        (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)) =
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 0 ∧ w₀ i 2 < w₀ i 0)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w', swap12]; tauto
    have hA'_eq :
        (Finset.univ.filter (fun i : Fin 4 => w' i 2 < w' i 1)) =
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 2)) := by
      ext i; simp [w', swap12]
    have hB'_eq :
        (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 2)) =
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1)) := by
      ext i; simp [w', swap12]
    rcases hpure₀ with ⟨i₀, hi₀⟩
    rcases hlow₀ with ⟨z₀, hz₀N, hz₀_lt⟩
    rcases hunsorted_le w' M₂ M₁ hpos' hstrict' hmw'
      (by rw [hN₀_eq]; exact hN₀)
      (by rw [hA'_eq]; exact hBM₂)
      (by rw [hB'_eq]; exact hAM₁)
      hM₂ (by omega)
      (fun S hSc => by
        rcases hunf₀ S hSc with ⟨s, hsS, hlt⟩
        exact ⟨s, hsS, by dsimp [w', swap12]; linarith⟩)
      ⟨i₀, by dsimp [w', swap12]; exact hi₀.symm⟩
      ⟨z₀, by rwa [hN₀_eq], by
        rw [hA'_eq, hB'_eq]; dsimp [w', swap12]
        rw [max_comm (w₀ z₀ 2) (w₀ z₀ 1)]; linarith⟩ with
      ⟨y', hy'_alloc, hy'_efx, hy'_cap⟩
    refine ⟨fun i k => y' i (swap12 k), ?_, ?_, fun i => by simpa [swap12] using hy'_cap i⟩
    · intro k
      have hk := hy'_alloc (swap12 k)
      fin_cases k <;> simpa [swap12] using hk
    · intro i j k hxk
      have h := hy'_efx i j (swap12 k) hxk
      have hw'_inv : (fun r => w' i (swap12 r)) = w₀ i := by
        funext r; dsimp [w']; exact congrArg (w₀ i) (swap12_involutive r)
      have hvi : typeVal (w₀ i) (fun r => y' i (swap12 r)) = typeVal (w' i) (y' i) := by
        rw [← hw'_inv]; exact typeVal_swap12 (w' i) (y' i)
      have hvj : typeVal (w₀ i) (fun r => y' j (swap12 r)) = typeVal (w' i) (y' j) := by
        rw [← hw'_inv]; exact typeVal_swap12 (w' i) (y' j)
      change typeVal (w₀ i) (fun r => y' j (swap12 r)) - w₀ i k ≤
        typeVal (w₀ i) (fun r => y' i (swap12 r))
      rw [hvj, hvi]
      have hwk : w' i (swap12 k) = w₀ i k := by dsimp [w']; rw [swap12_involutive]
      linarith

/-- **Zero-Price Empty-Base Non-Envy Lemma (`b = 2` Walrasian Water-Filling)**:
In any `b = 2` Walrasian water-filling allocation `x i k = y i k + if k = 2 then c i else 0`, if
agent `z` has empty base bundle `y z = 0` (`∀ k, y z k = 0`) and price `P z = 0`, while agent `i`
satisfies individual rationality `P i ≤ typeVal (w i) (y i) * σ i` and water-filling
`1 ≤ c z → P z + (c z - 1) * D ≤ P i + c i * D`, then `i` never `EFX₀`-envies `z`. -/
theorem coalitionA_b2_waterfill_no_envy_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} (hw2_pos : ∀ l : ι, 0 < w l 2)
    {y : ι → Fin 3 → ℕ} {P : ι → ℤ} {c : ι → ℕ}
    {i z : ι}
    (hyz : ∀ k : Fin 3, y z k = 0)
    (hPz : P z = 0)
    (hsurp_i : P i ≤ typeVal (w i) (y i) * (∏ l ∈ (Finset.univ : Finset ι).erase i, w l 2))
    (hwater_iz : 1 ≤ c z →
      P z + ((c z - 1 : ℕ) : ℤ) * (∏ l : ι, w l 2) ≤
        P i + (c i : ℤ) * (∏ l : ι, w l 2)) :
    ∀ k : Fin 3, 1 ≤ (y z k + if k = 2 then c z else 0) →
      typeVal (w i) (fun r => y z r + if r = 2 then c z else 0) - w i k ≤
        typeVal (w i) (fun r => y i r + if r = 2 then c i else 0) := by
  let D : ℤ := ∏ l : ι, w l 2
  let σ : ι → ℤ := fun a => ∏ l ∈ (Finset.univ : Finset ι).erase a, w l 2
  have hσ_pos : 0 < σ i :=
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hw2_pos l)
  have hσD : w i 2 * σ i = D :=
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  intro k hxk
  rw [hyz k, zero_add] at hxk
  have hk2 : k = 2 := by by_contra hne; simp [hne] at hxk
  subst hk2
  have hcz : 1 ≤ c z := by simpa using hxk
  have hw_step := hwater_iz hcz
  change P z + ((c z - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw_step
  change P i ≤ typeVal (w i) (y i) * σ i at hsurp_i
  have hval_z : typeVal (w i) (fun r => y z r + if r = 2 then c z else 0) = (c z : ℤ) * w i 2 := by
    unfold typeVal; rw [Fin.sum_univ_three]; simp [hyz]
  have hval_i : typeVal (w i) (fun r => y i r + if r = 2 then c i else 0) =
      typeVal (w i) (y i) + (c i : ℤ) * w i 2 := by
    rw [typeVal_add]; congr 1; unfold typeVal; simp
  have hmul : (typeVal (w i) (fun r => y z r + if r = 2 then c z else 0) - w i 2) * σ i ≤
      typeVal (w i) (fun r => y i r + if r = 2 then c i else 0) * σ i := by
    rw [hval_z, hval_i, sub_mul, add_mul, mul_assoc, mul_assoc, hσD]
    have hcast : ((c z - 1 : ℕ) : ℤ) * D = (c z : ℤ) * D - D := by
      have : ((c z - 1 : ℕ) : ℤ) = (c z : ℤ) - 1 := by omega
      rw [this, sub_mul, one_mul]
    linarith
  exact le_of_mul_le_mul_right hmul hσ_pos

/-- **Three-Agent Frozen `b = 2` Explicit-Price Water-Filling Lemma**:
Freezing agent `s_fr : Fin 4` on `(1, 0, 0)` (`c[s_fr] = 0`) and ordering the remaining three
agents as `u : Fin 3 → Fin 4` (`u 0, u 1, u 2` pairwise distinct and `≠ s_fr`, covering `Fin 4`)
with nonincreasing `b = 2`-scaled type-`1` weights (`β (u 2) ≤ β (u 1) ≤ β (u 0)`) and
nonincreasing type-`1` shares `d : Fin 3 → ℕ` (`d 2 ≤ d 1 ≤ d 0`, `d 0 + d 1 + d 2 = M₁`),
Myerson–Walrasian water-filling of `M₂` copies of good `2` across `{u 0, u 1, u 2}` at closed-form
prices `P₃ 2 = d 2 * β₃ 2`, `P₃ 1 = P₃ 2 + (d 1 - d 2) * β₃ 1`, `P₃ 0 = P₃ 1 + (d 0 - d 1) * β₃ 0`
yields a complete allocation `x` of `(1, M₁, M₂)` with automatic type-`2` `EFX₀` and full 3-level
priority water-filling bounds on `Fin 3`. -/
theorem exists_froz3_b2_waterfill
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (M₁ M₂ : ℕ)
    (s_fr : Fin 4) (u : Fin 3 → Fin 4)
    (hu_inj : Function.Injective u)
    (hu_ne : ∀ r : Fin 3, u r ≠ s_fr)
    {d : Fin 3 → ℕ}
    (hd_ord : d 2 ≤ d 1 ∧ d 1 ≤ d 0)
    (hd_sum : d 0 + d 1 + d 2 = M₁)
    (hβ_ord :
      w (u 2) 1 * (∏ r ∈ (Finset.univ : Finset (Fin 3)).erase 2, w (u r) 2) ≤
        w (u 1) 1 * (∏ r ∈ (Finset.univ : Finset (Fin 3)).erase 1, w (u r) 2) ∧
      w (u 1) 1 * (∏ r ∈ (Finset.univ : Finset (Fin 3)).erase 1, w (u r) 2) ≤
        w (u 0) 1 * (∏ r ∈ (Finset.univ : Finset (Fin 3)).erase 0, w (u r) 2)) :
    let w₃ : Fin 3 → Fin 3 → ℤ := fun r k => w (u r) k
    let D₃ : ℤ := ∏ r : Fin 3, w₃ r 2
    let σ₃ : Fin 3 → ℤ := fun r => ∏ l ∈ (Finset.univ : Finset (Fin 3)).erase r, w₃ l 2
    let α₃ : Fin 3 → ℤ := fun r => w₃ r 0 * σ₃ r
    let β₃ : Fin 3 → ℤ := fun r => w₃ r 1 * σ₃ r
    let P₃ : Fin 3 → ℤ := fun r =>
      if r = 2 then (d 2 : ℤ) * β₃ 2
      else if r = 1 then (d 2 : ℤ) * β₃ 2 + ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1
      else (d 2 : ℤ) * β₃ 2 + ((d 1 : ℤ) - (d 2 : ℤ)) * β₃ 1 + ((d 0 : ℤ) - (d 1 : ℤ)) * β₃ 0
    ∃ c₃ : Fin 3 → ℕ,
      (∑ r : Fin 3, c₃ r = M₂) ∧
      (∀ r₁ r₂ : Fin 3, 1 ≤ c₃ r₂ →
        P₃ r₂ + ((c₃ r₂ - 1 : ℕ) : ℤ) * D₃ ≤ P₃ r₁ + (c₃ r₁ : ℤ) * D₃) ∧
      (∀ r₁ r₂ : Fin 3, w₃ r₁ 1 < w₃ r₁ 2 → w₃ r₂ 2 ≤ w₃ r₂ 1 → 1 ≤ c₃ r₂ →
        P₃ r₂ + ((c₃ r₂ - 1 : ℕ) : ℤ) * D₃ + 1 ≤ P₃ r₁ + (c₃ r₁ : ℤ) * D₃) ∧
      (∀ r₁ r₂ : Fin 3,
        ((w₃ r₁ 1 < w₃ r₁ 2 ∧ w₃ r₂ 1 < w₃ r₂ 2) ∨ (w₃ r₁ 2 ≤ w₃ r₁ 1 ∧ w₃ r₂ 2 ≤ w₃ r₂ 1)) →
        α₃ r₂ < α₃ r₁ → 1 ≤ c₃ r₂ →
        P₃ r₂ + ((c₃ r₂ - 1 : ℕ) : ℤ) * D₃ + 1 ≤ P₃ r₁ + (c₃ r₁ : ℤ) * D₃) ∧
      (∀ r₁ r₂ : Fin 3, 1 ≤ c₃ r₂ →
        ((d r₂ : ℤ) * w₃ r₁ 1 + (c₃ r₂ : ℤ) * w₃ r₁ 2) - w₃ r₁ 2 ≤
          (d r₁ : ℤ) * w₃ r₁ 1 + (c₃ r₁ : ℤ) * w₃ r₁ 2) ∧
      ∃ x : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
        (∀ k : Fin 3, x s_fr k = if k = 0 then 1 else 0) ∧
        (∀ r : Fin 3, ∀ k : Fin 3,
          x (u r) k = if k = 0 then 0 else if k = 1 then d r else c₃ r) := by
  intro w₃ D₃ σ₃ α₃ β₃ P₃
  let y₃ : Fin 3 → Fin 3 → ℕ := fun r k => if k = 1 then d r else 0
  have hy₃_val : ∀ r₁ r₂ : Fin 3, typeVal (w₃ r₁) (y₃ r₂) * σ₃ r₁ = (d r₂ : ℤ) * β₃ r₁ := by
    intro r₁ r₂; unfold typeVal; rw [Fin.sum_univ_three]; dsimp [y₃, β₃]; ring
  have hβ21 : β₃ 2 ≤ β₃ 1 := hβ_ord.1
  have hβ10 : β₃ 1 ≤ β₃ 0 := hβ_ord.2
  have hd21' : (d 2 : ℤ) ≤ (d 1 : ℤ) := by exact_mod_cast hd_ord.1
  have hd10' : (d 1 : ℤ) ≤ (d 0 : ℤ) := by exact_mod_cast hd_ord.2
  have hsurp₃ : ∀ r : Fin 3, P₃ r ≤ typeVal (w₃ r) (y₃ r) * σ₃ r := by
    intro r; rw [hy₃_val r r]
    fin_cases r <;> dsimp [P₃]
    · nlinarith
    · nlinarith
    · linarith
  have hwal₃ : ∀ r₁ r₂ : Fin 3,
      typeVal (w₃ r₁) (y₃ r₂) * σ₃ r₁ - P₃ r₂ ≤ typeVal (w₃ r₁) (y₃ r₁) * σ₃ r₁ - P₃ r₁ := by
    intro r₁ r₂; rw [hy₃_val r₁ r₂, hy₃_val r₁ r₁]
    fin_cases r₁ <;> fin_cases r₂ <;> dsimp [P₃] <;> nlinarith
  rcases exists_alpha_prio_walrasian_waterfill (w := w₃) 0 1 (b := 2)
    (fun r => hpos (u r) 0) (fun r => hpos (u r) 2) y₃ P₃ M₂ hsurp₃ hwal₃ with
    ⟨c₃, hc₃_sum, _, hc₃_water, hc₃_prio, hc₃_alpha, hnum₃, _⟩
  refine ⟨c₃, hc₃_sum, hc₃_water, hc₃_prio, hc₃_alpha, ?_, ?_⟩
  · intro r₁ r₂ hc₂
    have hn := hnum₃ r₁ r₂ hc₂
    have hv : ∀ r : Fin 3, typeVal (w₃ r₁) (fun k => y₃ r k + if k = 2 then c₃ r else 0) =
        (d r : ℤ) * w₃ r₁ 1 + (c₃ r : ℤ) * w₃ r₁ 2 := by
      intro r; unfold typeVal; rw [Fin.sum_univ_three]; dsimp [y₃]; ring
    rwa [hv r₂, hv r₁] at hn
  · -- Assemble 4-agent allocation `x` covering `{s_fr} ∪ image u = Fin 4`:
    let imgU : Finset (Fin 4) := Finset.univ.image u
    have himg_card : imgU.card = 3 := by
      rw [Finset.card_image_of_injective _ hu_inj]; simp
    have hs_not_img : s_fr ∉ imgU := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨r, _, hEq⟩; exact hu_ne r hEq
    have huniv_eq : insert s_fr imgU = (Finset.univ : Finset (Fin 4)) := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem hs_not_img, himg_card]; rfl
    have hmem_or : ∀ i : Fin 4, i = s_fr ∨ ∃ r : Fin 3, u r = i := by
      intro i
      have hi : i ∈ insert s_fr imgU := huniv_eq.symm ▸ Finset.mem_univ i
      rcases Finset.mem_insert.mp hi with rfl | him
      · exact Or.inl rfl
      · rcases Finset.mem_image.mp him with ⟨r, _, hEq⟩
        exact Or.inr ⟨r, hEq⟩
    let x : Fin 4 → Fin 3 → ℕ := fun i k =>
      if h : i = s_fr then (if k = 0 then 1 else 0)
      else
        let r : Fin 3 := Classical.choose ((hmem_or i).resolve_left h)
        if k = 0 then 0 else if k = 1 then d r else c₃ r
    have hx_sfr : ∀ k : Fin 3, x s_fr k = if k = 0 then 1 else 0 := by
      intro k; simp [x]
    have hx_u : ∀ r : Fin 3, ∀ k : Fin 3,
        x (u r) k = if k = 0 then 0 else if k = 1 then d r else c₃ r := by
      intro r k
      have hne : u r ≠ s_fr := hu_ne r
      simp only [x, hne, ↓reduceDIte]
      have hspec : u (Classical.choose ((hmem_or (u r)).resolve_left hne)) = u r :=
        Classical.choose_spec ((hmem_or (u r)).resolve_left hne)
      rw [hu_inj hspec]
    refine ⟨x, ?_, hx_sfr, hx_u⟩
    intro k
    change (∑ i : Fin 4, x i k) = if k = 0 then 1 else if k = 1 then M₁ else M₂
    rw [← huniv_eq, Finset.sum_insert hs_not_img]
    dsimp [imgU]
    rw [Finset.sum_image (fun a _ b _ h => hu_inj h), hx_sfr k]
    have hsum_u : (∑ r : Fin 3, x (u r) k) =
        ∑ r : Fin 3, (if k = 0 then 0 else if k = 1 then d r else c₃ r) :=
      Finset.sum_congr rfl (fun r _ => hx_u r k)
    rw [hsum_u]
    fin_cases k
    · simp
    · simp [Fin.sum_univ_three]; omega
    · simp [hc₃_sum]

end SubfavSymmetryWaterfill

end TruthMines.AdditiveEFX
