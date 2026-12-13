/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import TruthMines.SeparatedSubsetSumsHarperBound.HarperIsoperimetric

/-!
# Subset-Sum Order Prefixes, Top-Coordinate Sections, and Complement Duality

This module formalizes:
1. Positive real `1`-separated weight tuples (`IsOneSeparatedPosTuple`) and positive integer
   distinct-subset-sum tuples (`IsDistinctSubsetSumPosIntTuple`, Erdős Problem #1 / OEIS A276661),
   along with their extremal functions `realSeparatedThreshold` (`f_ℝ(n)`) and
   `intDistinctSubsetSumMin` (`f_ℤ(n)`).
2. The sorted subset-sum ranking `sumRank`, initial segments `sumPrefix`, `1`-indexed elements
   `nthMask` and values `nthVal`, edge-disjoint gap excess bounds, complement reversal and
   neighborhood duality `N[P_s] ⊆ P_t ↔ N[P_{2^m - t}] ⊆ P_{2^m - s}`, top-coordinate slice
   identities, and the two neighbor-predecessor identities (`last_mem_of_closedNbhd_eq` and
   `eq_insert_last_of_mem_closedNbhd_sdiff`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SeparatedSubsetSumsHarperBound

open Finset

/-! ## Problem Definitions: Real `1`-Separated and Integer Distinct Subset Sums -/

/-- Subset sum `∑_{i ∈ A} x_i` of a mask `A ⊆ Fin n`. -/
def subsetSum {n : ℕ} (x : Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ i ∈ A, x i

@[simp] theorem subsetSum_empty {n : ℕ} (x : Fin n → ℝ) :
    subsetSum x ∅ = 0 := by
  simp [subsetSum]

theorem subsetSum_insert {n : ℕ} (x : Fin n → ℝ) {i : Fin n} {A : Finset (Fin n)}
    (hi : i ∉ A) :
    subsetSum x (insert i A) = x i + subsetSum x A := by
  simp [subsetSum, sum_insert hi]

theorem subsetSum_erase {n : ℕ} (x : Fin n → ℝ) {i : Fin n} {A : Finset (Fin n)}
    (hi : i ∈ A) :
    subsetSum x (A.erase i) = subsetSum x A - x i := by
  have h := sum_erase_add A (f := x) hi
  dsimp [subsetSum]
  linarith

theorem subsetSum_compl {n : ℕ} (x : Fin n → ℝ) (A : Finset (Fin n)) :
    subsetSum x (Aᶜ) = (∑ i : Fin n, x i) - subsetSum x A := by
  have h := sum_union (f := x) (disjoint_compl_right : Disjoint A Aᶜ)
  rw [union_compl] at h
  dsimp [subsetSum]
  linarith

/-- A positive real `n`-tuple `x` has `1`-separated subset sums if `x_i > 0` for all `i` and
`|∑_{A} x_i - ∑_{B} x_i| ≥ 1` for all distinct `A, B ⊆ {0, ..., n - 1}`. -/
def IsOneSeparatedPosTuple (n : ℕ) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 < x i) ∧
  ∀ A B : Finset (Fin n), A ≠ B → (1 : ℝ) ≤ |subsetSum x A - subsetSum x B|

/-- A positive integer `n`-tuple `a` has distinct subset sums (Erdős Problem #1 / OEIS A276661)
if `a_i > 0` for all `i` and the `2^n` subset sums `A ↦ ∑_{i ∈ A} a_i` are pairwise distinct. -/
def IsDistinctSubsetSumPosIntTuple (n : ℕ) (a : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 0 < a i) ∧
  Function.Injective (fun A : Finset (Fin n) => ∑ i ∈ A, a i)

/-- Every positive integer tuple with distinct subset sums is a positive real `1`-separated tuple. -/
theorem isOneSeparatedPosTuple_of_distinctInt {n : ℕ} {a : Fin n → ℕ}
    (ha : IsDistinctSubsetSumPosIntTuple n a) :
    IsOneSeparatedPosTuple n (fun i => (a i : ℝ)) := by
  refine ⟨fun i => Nat.cast_pos.mpr (ha.1 i), fun A B hAB => ?_⟩
  have hne : ∑ i ∈ A, a i ≠ ∑ i ∈ B, a i := fun heq => hAB (ha.2 heq)
  have hcastA : subsetSum (fun i => (a i : ℝ)) A = ((∑ i ∈ A, a i : ℕ) : ℝ) := by
    simp [subsetSum]
  have hcastB : subsetSum (fun i => (a i : ℝ)) B = ((∑ i ∈ B, a i : ℕ) : ℝ) := by
    simp [subsetSum]
  rw [hcastA, hcastB]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (∑ i ∈ A, a i) + 1 ≤ ∑ i ∈ B, a i := hlt
    have hleR : ((∑ i ∈ A, a i : ℕ) : ℝ) + 1 ≤ ((∑ i ∈ B, a i : ℕ) : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hle : (∑ i ∈ B, a i) + 1 ≤ ∑ i ∈ A, a i := hgt
    have hleR : ((∑ i ∈ B, a i : ℕ) : ℝ) + 1 ≤ ((∑ i ∈ A, a i : ℕ) : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Permuting the coordinates of a `1`-separated positive tuple preserves `IsOneSeparatedPosTuple`. -/
theorem isOneSeparatedPosTuple_comp_equiv {n : ℕ} {x : Fin n → ℝ}
    (hx : IsOneSeparatedPosTuple n x) (σ : Fin n ≃ Fin n) :
    IsOneSeparatedPosTuple n (x ∘ σ) := by
  refine ⟨fun i => hx.1 (σ i), fun A B hAB => ?_⟩
  have hmap_ne : A.map σ.toEmbedding ≠ B.map σ.toEmbedding := by
    intro heq
    apply hAB
    ext i
    have := Finset.ext_iff.mp heq (σ i)
    simpa using this
  have hsumA : subsetSum (x ∘ σ) A = subsetSum x (A.map σ.toEmbedding) := by
    simp [subsetSum, sum_map]
  have hsumB : subsetSum (x ∘ σ) B = subsetSum x (B.map σ.toEmbedding) := by
    simp [subsetSum, sum_map]
  rw [hsumA, hsumB]
  exact hx.2 _ _ hmap_ne

/-- Any `1`-separated positive tuple can be sorted into strictly increasing order `x' = x ∘ σ`
preserving `1`-separation and coordinate bounds. -/
theorem exists_strictMono_perm_of_oneSeparated {n : ℕ} {x : Fin n → ℝ}
    (hx : IsOneSeparatedPosTuple n x) :
    ∃ σ : Fin n ≃ Fin n, StrictMono (x ∘ σ) ∧ IsOneSeparatedPosTuple n (x ∘ σ) := by
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    have hsep := hx.2 {i} {j} (by simpa using hne)
    simp [subsetSum, hij] at hsep
    linarith
  let σ : Fin n ≃ Fin n := Tuple.sort x
  have hmono : Monotone (x ∘ σ) := Tuple.monotone_sort x
  have hstrict : StrictMono (x ∘ σ) :=
    hmono.strictMono_of_injective (hinj.comp σ.injective)
  exact ⟨σ, hstrict, isOneSeparatedPosTuple_comp_equiv hx σ⟩

/-- `f_ℝ(n)`: infimum of `max_i x_i` (formulated as `inf { M | ∃ x, IsOneSeparatedPosTuple n x ∧ ∀ i, x_i ≤ M }`)
over all positive real `1`-separated `n`-tuples (Notik 2026). -/
noncomputable def realSeparatedThreshold (n : ℕ) : ℝ :=
  sInf { M : ℝ | ∃ x : Fin n → ℝ, IsOneSeparatedPosTuple n x ∧ ∀ i : Fin n, x i ≤ M }

/-- `f_ℤ(n)`: minimum of `max_i a_i` over all positive integer `n`-tuples with pairwise distinct
subset sums (Erdős Problem #1 / OEIS A276661). -/
noncomputable def intDistinctSubsetSumMin (n : ℕ) : ℕ :=
  sInf { M : ℕ | ∃ a : Fin n → ℕ, IsDistinctSubsetSumPosIntTuple n a ∧ ∀ i : Fin n, a i ≤ M }

theorem powersOfTwo_isDistinctSubsetSumPosIntTuple (n : ℕ) :
    IsDistinctSubsetSumPosIntTuple n (fun i : Fin n => 2 ^ (i : ℕ)) :=
  ⟨fun i => Nat.two_pow_pos (i : ℕ), bitMask_injective n⟩

theorem powersOfTwo_mem_intDistinctSet (n : ℕ) :
    2 ^ n ∈ { M : ℕ | ∃ a : Fin n → ℕ, IsDistinctSubsetSumPosIntTuple n a ∧ ∀ i : Fin n, a i ≤ M } := by
  refine ⟨fun i => 2 ^ (i : ℕ), powersOfTwo_isDistinctSubsetSumPosIntTuple n, fun i => ?_⟩
  exact Nat.pow_le_pow_right (by omega) (le_of_lt i.isLt)

theorem powersOfTwo_mem_realSeparatedSet (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) ∈
      { M : ℝ | ∃ x : Fin n → ℝ, IsOneSeparatedPosTuple n x ∧ ∀ i : Fin n, x i ≤ M } := by
  refine ⟨fun i => ((2 ^ (i : ℕ) : ℕ) : ℝ),
    isOneSeparatedPosTuple_of_distinctInt (powersOfTwo_isDistinctSubsetSumPosIntTuple n),
    fun i => ?_⟩
  have hle : 2 ^ (i : ℕ) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (le_of_lt i.isLt)
  exact Nat.cast_le.mpr hle

theorem le_realSeparatedThreshold_of_forall {n : ℕ} {B : ℝ}
    (hB : ∀ x : Fin n → ℝ, IsOneSeparatedPosTuple n x → ∃ i : Fin n, B ≤ x i) :
    (1 ≤ n) → B ≤ realSeparatedThreshold n := by
  intro _
  apply le_csInf ⟨((2 ^ n : ℕ) : ℝ), powersOfTwo_mem_realSeparatedSet n⟩
  rintro M ⟨x, hx, hM⟩
  obtain ⟨i, hi⟩ := hB x hx
  exact hi.trans (hM i)

theorem le_intDistinctSubsetSumMin_of_forall {n : ℕ} {B : ℕ}
    (hB : ∀ a : Fin n → ℕ, IsDistinctSubsetSumPosIntTuple n a → ∃ i : Fin n, B ≤ a i) :
    B ≤ intDistinctSubsetSumMin n := by
  apply le_csInf ⟨2 ^ n, powersOfTwo_mem_intDistinctSet n⟩
  rintro M ⟨a, ha, hM⟩
  obtain ⟨i, hi⟩ := hB a ha
  exact hi.trans (hM i)

/-! ## Subset-Sum Ranking, Initial Segments `P_s`, and `1`-Indexed Values `v_r` -/

/-- Strictly increasing positive weight tuple with injective subset sums on `Fin m`. -/
structure StrictSubsetSumOrder (m : ℕ) (x : Fin m → ℝ) : Prop where
  pos : ∀ i : Fin m, 0 < x i
  strictMono : StrictMono x
  inj : Function.Injective (subsetSum x)

theorem StrictSubsetSumOrder.of_oneSeparated {m : ℕ} {x : Fin m → ℝ}
    (hx : IsOneSeparatedPosTuple m x) (hmono : StrictMono x) :
    StrictSubsetSumOrder m x where
  pos := hx.1
  strictMono := hmono
  inj := by
    intro A B hAB
    by_contra hne
    have hsep := hx.2 A B hne
    rw [hAB] at hsep
    simp at hsep
    linarith

theorem StrictSubsetSumOrder.init {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : StrictSubsetSumOrder (m + 1) x) :
    StrictSubsetSumOrder m (fun i : Fin m => x i.castSucc) where
  pos i := hx.pos i.castSucc
  strictMono _ _ hij := hx.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hij)
  inj := by
    intro A B hAB
    have hmap : subsetSum x (A.map Fin.castSuccEmb) = subsetSum x (B.map Fin.castSuccEmb) := by
      simpa [subsetSum, sum_map] using hAB
    have heq := hx.inj hmap
    ext i
    have := Finset.ext_iff.mp heq i.castSucc
    simpa using this

/-- `0`-indexed rank `#{B ⊆ Fin m | subsetSum x B < subsetSum x A} ∈ {0, ..., 2^m - 1}`. -/
noncomputable def sumRank {m : ℕ} (x : Fin m → ℝ) (A : Finset (Fin m)) : ℕ :=
  #(univ.filter (fun B => subsetSum x B < subsetSum x A))

/-- Initial segment `P_s^{(m)}` of the first `s` subsets in subset-sum order. -/
noncomputable def sumPrefix {m : ℕ} (x : Fin m → ℝ) (s : ℕ) : Finset (Finset (Fin m)) :=
  univ.filter (fun A => sumRank x A < s)

theorem sumRank_lt_two_pow {m : ℕ} (x : Fin m → ℝ) (A : Finset (Fin m)) :
    sumRank x A < 2 ^ m := by
  have hsub : univ.filter (fun B => subsetSum x B < subsetSum x A) ⊂ univ :=
    ⟨subset_univ _, fun h => by
      have := h (mem_univ A)
      simp at this⟩
  calc sumRank x A < #(univ : Finset (Finset (Fin m))) := card_lt_card hsub
    _ = 2 ^ m := by simp

theorem sumRank_lt_sumRank_iff {m : ℕ} {x : Fin m → ℝ} (_hx : StrictSubsetSumOrder m x)
    {A B : Finset (Fin m)} :
    sumRank x A < sumRank x B ↔ subsetSum x A < subsetSum x B := by
  constructor
  · intro hlt
    by_contra hge
    have hle : subsetSum x B ≤ subsetSum x A := le_of_not_gt hge
    have hsub : univ.filter (fun C => subsetSum x C < subsetSum x B) ⊆
        univ.filter (fun C => subsetSum x C < subsetSum x A) := by
      intro C hC
      simp only [mem_filter, mem_univ, true_and] at hC ⊢
      linarith
    have := card_le_card hsub
    dsimp [sumRank] at hlt
    omega
  · intro hlt
    have hsub : univ.filter (fun C => subsetSum x C < subsetSum x A) ⊂
        univ.filter (fun C => subsetSum x C < subsetSum x B) := by
      refine ⟨fun C hC => ?_, fun h => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hC ⊢; linarith
      · have hA : A ∈ univ.filter (fun C => subsetSum x C < subsetSum x B) :=
          mem_filter.mpr ⟨mem_univ A, hlt⟩
        have := (mem_filter.mp (h hA)).2
        linarith
    exact card_lt_card hsub

theorem sumRank_injective {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x) :
    Function.Injective (sumRank x) := by
  intro A B heq
  by_contra hne
  have hne_sum : subsetSum x A ≠ subsetSum x B := fun h => hne (hx.inj h)
  rcases lt_or_gt_of_ne hne_sum with hlt | hgt
  · have := (sumRank_lt_sumRank_iff hx).mpr hlt; omega
  · have := (sumRank_lt_sumRank_iff hx).mpr hgt; omega

theorem sumRank_le_sumRank_iff {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x)
    {A B : Finset (Fin m)} :
    sumRank x A ≤ sumRank x B ↔ subsetSum x A ≤ subsetSum x B := by
  rw [← not_lt, ← not_lt, sumRank_lt_sumRank_iff hx]

theorem sumRank_image_univ {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x) :
    univ.image (sumRank x) = range (2 ^ m) := by
  apply eq_of_subset_of_card_le
  · intro r hr
    rcases mem_image.mp hr with ⟨A, -, rfl⟩
    exact mem_range.mpr (sumRank_lt_two_pow x A)
  · rw [card_range, card_image_of_injective univ (sumRank_injective hx)]
    simp

theorem exists_unique_sumRank {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x)
    {r : ℕ} (hr : r < 2 ^ m) :
    ∃ A : Finset (Fin m), sumRank x A = r := by
  have hmem : r ∈ univ.image (sumRank x) := by rw [sumRank_image_univ hx]; exact mem_range.mpr hr
  rcases mem_image.mp hmem with ⟨A, -, hA⟩
  exact ⟨A, hA⟩

theorem card_sumPrefix {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x)
    {s : ℕ} (hs : s ≤ 2 ^ m) :
    #(sumPrefix x s) = s := by
  have himg : (sumPrefix x s).image (sumRank x) = range s := by
    ext r
    simp only [sumPrefix, mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨A, hlt, rfl⟩; exact hlt
    · intro hlt
      obtain ⟨A, hA⟩ := exists_unique_sumRank hx (lt_of_lt_of_le hlt hs)
      exact ⟨A, hA ▸ hlt, hA⟩
  have hcard := congrArg Finset.card himg
  rwa [card_image_of_injective _ (sumRank_injective hx), card_range] at hcard

theorem sumPrefix_mono {m : ℕ} (x : Fin m → ℝ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    sumPrefix x s₁ ⊆ sumPrefix x s₂ := by
  intro A hA
  simp only [sumPrefix, mem_filter, mem_univ, true_and] at hA ⊢
  omega

/-- `1`-indexed mask `z_r^{(m)}` (`1 ≤ r ≤ 2^m`, defaulting to `∅` out of range). -/
noncomputable def nthMask {m : ℕ} (x : Fin m → ℝ) (r : ℕ) : Finset (Fin m) :=
  if h : ∃ A : Finset (Fin m), 1 ≤ r ∧ sumRank x A = r - 1 then Classical.choose h else ∅

/-- `1`-indexed subset-sum value `v_r^{(m)} = subsetSum x (nthMask x r)`. -/
noncomputable def nthVal {m : ℕ} (x : Fin m → ℝ) (r : ℕ) : ℝ :=
  subsetSum x (nthMask x r)

theorem sumRank_nthMask {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 ^ m) :
    sumRank x (nthMask x r) = r - 1 := by
  obtain ⟨A, hA⟩ := exists_unique_sumRank hx (by omega : r - 1 < 2 ^ m)
  have hex : ∃ A : Finset (Fin m), 1 ≤ r ∧ sumRank x A = r - 1 := ⟨A, hr1, hA⟩
  have hdef : nthMask x r = Classical.choose hex := by
    unfold nthMask
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [hdef]
  exact (Classical.choose_spec hex).2

theorem nthMask_eq_iff {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 ^ m) {A : Finset (Fin m)} :
    nthMask x r = A ↔ sumRank x A = r - 1 := by
  constructor
  · rintro rfl; exact sumRank_nthMask hx hr1 hr2
  · intro hA
    apply sumRank_injective hx
    rw [sumRank_nthMask hx hr1 hr2, hA]

theorem nthVal_lt_nthVal_iff {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x)
    {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2 ^ m) (hb1 : 1 ≤ b) (hb2 : b ≤ 2 ^ m) :
    nthVal x a < nthVal x b ↔ a < b := by
  dsimp [nthVal]
  rw [← sumRank_lt_sumRank_iff hx, sumRank_nthMask hx ha1 ha2, sumRank_nthMask hx hb1 hb2]
  omega

theorem mem_sumPrefix_iff_le_nthVal {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x)
    {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2 ^ m) {A : Finset (Fin m)} :
    A ∈ sumPrefix x s ↔ subsetSum x A ≤ nthVal x s := by
  simp only [sumPrefix, mem_filter, mem_univ, true_and, nthVal]
  rw [← sumRank_le_sumRank_iff hx, sumRank_nthMask hx hs1 hs2]
  omega

theorem sumPrefix_succ {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x)
    {s : ℕ} (hs : s < 2 ^ m) :
    sumPrefix x (s + 1) = insert (nthMask x (s + 1)) (sumPrefix x s) := by
  ext A
  simp only [sumPrefix, mem_insert, mem_filter, mem_univ, true_and]
  have hrank := sumRank_nthMask hx (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ 2 ^ m)
  constructor
  · intro hlt
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
    · exact Or.inr h1
    · left
      apply sumRank_injective hx
      omega
  · rintro (rfl | hlt)
    · omega
    · omega

theorem nthMask_notMem_sumPrefix {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x)
    {s : ℕ} (hs : s < 2 ^ m) :
    nthMask x (s + 1) ∉ sumPrefix x s := by
  simp only [sumPrefix, mem_filter, mem_univ, true_and]
  have := sumRank_nthMask hx (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ 2 ^ m)
  omega

/-! ## `1`-Separation Gap Bounds and Excess Inequalities -/

theorem one_le_nthVal_succ_sub {m : ℕ} {x : Fin m → ℝ}
    (hsep : IsOneSeparatedPosTuple m x) (hx : StrictSubsetSumOrder m x)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < 2 ^ m) :
    (1 : ℝ) ≤ nthVal x (r + 1) - nthVal x r := by
  have hlt : nthVal x r < nthVal x (r + 1) :=
    (nthVal_lt_nthVal_iff hx hr1 (le_of_lt hr2) (by omega) hr2).mpr (by omega)
  have hne : nthMask x (r + 1) ≠ nthMask x r := fun heq => by
    dsimp [nthVal] at hlt; rw [heq] at hlt; linarith
  have habs := hsep.2 (nthMask x (r + 1)) (nthMask x r) hne
  dsimp [nthVal] at hlt ⊢
  rwa [abs_of_pos (by linarith)] at habs

theorem nat_sub_le_nthVal_sub {m : ℕ} {x : Fin m → ℝ}
    (hsep : IsOneSeparatedPosTuple m x) (hx : StrictSubsetSumOrder m x)
    {a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2 ^ m) :
    ((b - a : ℕ) : ℝ) ≤ nthVal x b - nthVal x a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := one_le_nthVal_succ_sub hsep hx (by omega : 1 ≤ a + d) (by omega : a + d < 2 ^ m)
      have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
      have hidx : a + (d + 1) = (a + d) + 1 := by omega
      rw [hcast, hidx]
      linarith

/-! ## Complement Reversal and Neighborhood Duality -/

theorem sumRank_compl {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x)
    (A : Finset (Fin m)) :
    sumRank x (Aᶜ) = 2 ^ m - 1 - sumRank x A := by
  have hgt_eq : univ.filter (fun B => subsetSum x B < subsetSum x (Aᶜ)) =
      (univ.filter (fun C => subsetSum x A < subsetSum x C)).image (fun C => Cᶜ) := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hlt
      refine ⟨Bᶜ, ?_, compl_compl B⟩
      have h1 := subsetSum_compl x B
      have h2 := subsetSum_compl x A
      have h3 := subsetSum_compl x (Bᶜ)
      rw [compl_compl] at h3
      linarith
    · rintro ⟨C, hgt, rfl⟩
      have h1 := subsetSum_compl x C
      have h2 := subsetSum_compl x A
      linarith
  have hcard1 : sumRank x (Aᶜ) = #(univ.filter (fun C => subsetSum x A < subsetSum x C)) := by
    dsimp [sumRank]
    rw [hgt_eq, card_image_of_injective _ compl_involutive.injective]
  -- Partition univ into (< A), {A}, and (> A):
  let L := univ.filter (fun C => subsetSum x C < subsetSum x A)
  let G := univ.filter (fun C => subsetSum x A < subsetSum x C)
  have hpart : L ∪ (insert A G) = (univ : Finset (Finset (Fin m))) := by
    ext C
    simp only [L, G, mem_union, mem_insert, mem_filter, mem_univ, iff_true, true_and]
    by_cases hCA : C = A
    · exact Or.inr (Or.inl hCA)
    · have hne : subsetSum x C ≠ subsetSum x A := fun h => hCA (hx.inj h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr (Or.inr hgt)
  have hdisj1 : Disjoint L (insert A G) := by
    rw [Finset.disjoint_left]
    intro C hL hAG
    have c1 := (mem_filter.mp hL).2
    rcases mem_insert.mp hAG with rfl | hG
    · linarith
    · have c2 := (mem_filter.mp hG).2; linarith
  have hAnotG : A ∉ G := by simp [G]
  have htot := congrArg Finset.card hpart
  rw [card_union_of_disjoint hdisj1, card_insert_of_notMem hAnotG] at htot
  have huniv : #(univ : Finset (Finset (Fin m))) = 2 ^ m := by simp
  rw [huniv] at htot
  have hL : #L = sumRank x A := rfl
  have hG : #G = sumRank x (Aᶜ) := hcard1.symm
  rw [hL, hG] at htot
  omega

theorem nthMask_compl {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 ^ m) :
    nthMask x (2 ^ m + 1 - r) = (nthMask x r)ᶜ := by
  rw [nthMask_eq_iff hx (by omega) (by omega), sumRank_compl hx, sumRank_nthMask hx hr1 hr2]
  omega

theorem nthVal_compl {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 ^ m) :
    nthVal x (2 ^ m + 1 - r) = (∑ i : Fin m, x i) - nthVal x r := by
  dsimp [nthVal]
  rw [nthMask_compl hx hr1 hr2, subsetSum_compl]

theorem mem_sumPrefix_compl_iff {m : ℕ} {x : Fin m → ℝ} (hx : StrictSubsetSumOrder m x)
    {s : ℕ} (hs : s ≤ 2 ^ m) {A : Finset (Fin m)} :
    A ∈ sumPrefix x (2 ^ m - s) ↔ Aᶜ ∉ sumPrefix x s := by
  simp only [sumPrefix, mem_filter, mem_univ, true_and, sumRank_compl hx]
  have := sumRank_lt_two_pow x A
  omega

/-- **Complement Neighborhood Duality**:
`N_m[P_s] ⊆ P_t` holds if and only if `N_m[P_{2^m - t}] ⊆ P_{2^m - s}`. -/
theorem closedNbhd_subset_sumPrefix_compl_iff {m : ℕ} {x : Fin m → ℝ}
    (hx : StrictSubsetSumOrder m x) {s t : ℕ} (hs : s ≤ 2 ^ m) (ht : t ≤ 2 ^ m) :
    closedNbhd (sumPrefix x s) ⊆ sumPrefix x t ↔
      closedNbhd (sumPrefix x (2 ^ m - t)) ⊆ sumPrefix x (2 ^ m - s) := by
  have hflip_compl : ∀ (Z : Finset (Fin m)) (i : Fin m), (flipBit Z i)ᶜ = flipBit (Zᶜ) i := by
    intro Z i
    ext j
    simp only [mem_compl, mem_flipBit_iff]
    tauto
  suffices ∀ {a b : ℕ}, a ≤ 2 ^ m → b ≤ 2 ^ m →
      closedNbhd (sumPrefix x a) ⊆ sumPrefix x b →
      closedNbhd (sumPrefix x (2 ^ m - b)) ⊆ sumPrefix x (2 ^ m - a) by
    refine ⟨this hs ht, fun h => ?_⟩
    have h' := this (by omega : 2 ^ m - t ≤ 2 ^ m) (by omega : 2 ^ m - s ≤ 2 ^ m) h
    rwa [Nat.sub_sub_self ht, Nat.sub_sub_self hs] at h'
  intro a b ha hb hsub Y hY
  rw [mem_sumPrefix_compl_iff hx ha]
  intro hYc_in_a
  rcases mem_closedNbhd.mp hY with ⟨Z, hZ_in_compl_b, hYZ⟩
  rw [mem_sumPrefix_compl_iff hx hb] at hZ_in_compl_b
  apply hZ_in_compl_b
  apply hsub
  rcases hYZ with rfl | ⟨i, rfl⟩
  · exact subset_closedNbhd _ hYc_in_a
  · have hmem := mem_closedNbhd.mpr ⟨(flipBit Z i)ᶜ, hYc_in_a, Or.inr ⟨i, rfl⟩⟩
    rwa [hflip_compl Z i, flipBit_involutive] at hmem

/-! ## Top-Coordinate Section Decomposition and Predecessor Identities -/

/-- `0`-slice `{B ⊆ Fin m | B.map castSucc ∈ ℱ}` of a family on `Fin (m + 1)`. -/
def slice0 {m : ℕ} (ℱ : Finset (Finset (Fin (m + 1)))) : Finset (Finset (Fin m)) :=
  univ.filter (fun B => B.map Fin.castSuccEmb ∈ ℱ)

/-- `1`-slice `{B ⊆ Fin m | insert (Fin.last m) (B.map castSucc) ∈ ℱ}` of a family on `Fin (m + 1)`. -/
def slice1 {m : ℕ} (ℱ : Finset (Finset (Fin (m + 1)))) : Finset (Finset (Fin m)) :=
  univ.filter (fun B => insert (Fin.last m) (B.map Fin.castSuccEmb) ∈ ℱ)

/-- Top-bit count `c_s = #(slice1 (sumPrefix x s))` in prefix `P_s`. -/
noncomputable def topCount {m : ℕ} (x : Fin (m + 1) → ℝ) (s : ℕ) : ℕ :=
  #(slice1 (sumPrefix x s))

theorem card_eq_card_slice0_add_card_slice1 {m : ℕ} (ℱ : Finset (Finset (Fin (m + 1)))) :
    #ℱ = #(slice0 ℱ) + #(slice1 ℱ) := by
  let F₀ := ℱ.filter (fun A => Fin.last m ∉ A)
  let F₁ := ℱ.filter (fun A => Fin.last m ∈ A)
  have hpart : #ℱ = #F₀ + #F₁ := by
    rw [← card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro A h0 h1; exact (mem_filter.mp h0).2 (mem_filter.mp h1).2)]
    congr 1; ext A; simp only [F₀, F₁, mem_union, mem_filter]; tauto
  have heq0 : F₀ = (slice0 ℱ).image (fun B => B.map Fin.castSuccEmb) := by
    ext A
    simp only [F₀, slice0, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hA, hnot⟩
      let B : Finset (Fin m) := univ.filter (fun i => i.castSucc ∈ A)
      have hmap : B.map Fin.castSuccEmb = A := by
        ext j
        simp only [B, mem_map, mem_filter, mem_univ, true_and, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hj
          have hjne : j ≠ Fin.last m := fun h => hnot (h ▸ hj)
          exact ⟨j.castPred hjne, by simpa using hj, Fin.castSucc_castPred j hjne⟩
      exact ⟨B, hmap.symm ▸ hA, hmap⟩
    · rintro ⟨B, hB, rfl⟩
      refine ⟨hB, ?_⟩
      simp
  have heq1 : F₁ = (slice1 ℱ).image (fun B => insert (Fin.last m) (B.map Fin.castSuccEmb)) := by
    ext A
    simp only [F₁, slice1, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hA, hmem⟩
      let B : Finset (Fin m) := univ.filter (fun i => i.castSucc ∈ A)
      have hmap : insert (Fin.last m) (B.map Fin.castSuccEmb) = A := by
        ext j
        simp only [B, mem_insert, mem_map, mem_filter, mem_univ, true_and, Fin.castSuccEmb_apply]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact hmem
          · exact hi
        · intro hj
          by_cases hjl : j = Fin.last m
          · exact Or.inl hjl
          · exact Or.inr ⟨j.castPred hjl, by simpa using hj, Fin.castSucc_castPred j hjl⟩
      exact ⟨B, hmap.symm ▸ hA, hmap⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨hB, mem_insert_self _ _⟩
  have hinj0 : Function.Injective (fun B : Finset (Fin m) => B.map Fin.castSuccEmb) := by
    intro B₁ B₂ h
    ext i
    have := Finset.ext_iff.mp h i.castSucc
    simpa using this
  have hinj1 : Function.Injective
      (fun B : Finset (Fin m) => insert (Fin.last m) (B.map Fin.castSuccEmb)) := by
    intro B₁ B₂ h
    ext i
    have := Finset.ext_iff.mp h i.castSucc
    simpa [Fin.castSucc_ne_last] using this
  rw [hpart, heq0, heq1, card_image_of_injective _ hinj0, card_image_of_injective _ hinj1]

theorem slice_is_sumPrefix {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : StrictSubsetSumOrder (m + 1) x)
    (s : ℕ) :
    let x₀ : Fin m → ℝ := fun i => x i.castSucc
    slice0 (sumPrefix x s) = sumPrefix x₀ #(slice0 (sumPrefix x s)) ∧
    slice1 (sumPrefix x s) = sumPrefix x₀ #(slice1 (sumPrefix x s)) ∧
    slice1 (sumPrefix x s) ⊆ slice0 (sumPrefix x s) := by
  intro x₀
  have hx₀ : StrictSubsetSumOrder m x₀ := hx.init
  have hdown0 : ∀ A ∈ slice0 (sumPrefix x s), ∀ B : Finset (Fin m),
      sumRank x₀ B < sumRank x₀ A → B ∈ slice0 (sumPrefix x s) := by
    intro A hA B hBA
    have hlt : subsetSum x₀ B < subsetSum x₀ A := (sumRank_lt_sumRank_iff hx₀).mp hBA
    have hmapA : subsetSum x (A.map Fin.castSuccEmb) = subsetSum x₀ A := by
      simp [subsetSum, x₀, sum_map]
    have hmapB : subsetSum x (B.map Fin.castSuccEmb) = subsetSum x₀ B := by
      simp [subsetSum, x₀, sum_map]
    have hrank : sumRank x (B.map Fin.castSuccEmb) < sumRank x (A.map Fin.castSuccEmb) :=
      (sumRank_lt_sumRank_iff hx).mpr (by linarith)
    simp only [slice0, sumPrefix, mem_filter, mem_univ, true_and] at hA ⊢
    omega
  have hdown1 : ∀ A ∈ slice1 (sumPrefix x s), ∀ B : Finset (Fin m),
      sumRank x₀ B < sumRank x₀ A → B ∈ slice1 (sumPrefix x s) := by
    intro A hA B hBA
    have hlt : subsetSum x₀ B < subsetSum x₀ A := (sumRank_lt_sumRank_iff hx₀).mp hBA
    have hnotA : Fin.last m ∉ A.map Fin.castSuccEmb := by simp
    have hnotB : Fin.last m ∉ B.map Fin.castSuccEmb := by simp
    have hmapA : subsetSum x (insert (Fin.last m) (A.map Fin.castSuccEmb)) =
        x (Fin.last m) + subsetSum x₀ A := by
      rw [subsetSum_insert x hnotA]; simp [subsetSum, x₀, sum_map]
    have hmapB : subsetSum x (insert (Fin.last m) (B.map Fin.castSuccEmb)) =
        x (Fin.last m) + subsetSum x₀ B := by
      rw [subsetSum_insert x hnotB]; simp [subsetSum, x₀, sum_map]
    have hrank : sumRank x (insert (Fin.last m) (B.map Fin.castSuccEmb)) <
        sumRank x (insert (Fin.last m) (A.map Fin.castSuccEmb)) :=
      (sumRank_lt_sumRank_iff hx).mpr (by linarith)
    simp only [slice1, sumPrefix, mem_filter, mem_univ, true_and] at hA ⊢
    omega
  have heq_pref : ∀ S : Finset (Finset (Fin m)),
      (∀ A ∈ S, ∀ B, sumRank x₀ B < sumRank x₀ A → B ∈ S) →
      S = sumPrefix x₀ #S := by
    intro S hdown
    have hle : #S ≤ 2 ^ m := by calc #S ≤ #(univ : Finset (Finset (Fin m))) := card_le_univ S
      _ = 2 ^ m := by simp
    apply eq_of_subset_of_card_le _ (by rw [card_sumPrefix hx₀ hle])
    intro A hA
    simp only [sumPrefix, mem_filter, mem_univ, true_and]
    by_contra hge
    have hsub : sumPrefix x₀ #S ⊂ S := by
      refine ⟨fun B hB => ?_, fun h => hge (mem_filter.mp (h hA)).2⟩
      have hBr : sumRank x₀ B < #S := (mem_filter.mp hB).2
      exact hdown A hA B (lt_of_lt_of_le hBr (le_of_not_gt hge))
    have := card_lt_card hsub
    rw [card_sumPrefix hx₀ hle] at this
    omega
  refine ⟨heq_pref _ hdown0, heq_pref _ hdown1, fun B hB => ?_⟩
  have hnotB : Fin.last m ∉ B.map Fin.castSuccEmb := by simp
  have hpos : 0 < x (Fin.last m) := hx.pos (Fin.last m)
  have hlt : subsetSum x (B.map Fin.castSuccEmb) <
      subsetSum x (insert (Fin.last m) (B.map Fin.castSuccEmb)) := by
    rw [subsetSum_insert x hnotB]; linarith
  have hrank := (sumRank_lt_sumRank_iff hx).mpr hlt
  simp only [slice0, slice1, sumPrefix, mem_filter, mem_univ, true_and] at hB ⊢
  omega

/-- Slice identities for closed neighborhoods under `P_1 ⊆ P_0`:
`(N[P])_0 = N[P_0]` and `(N[P])_1 = N[P_1] ∪ P_0`. -/
theorem slice_closedNbhd_sumPrefix {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : StrictSubsetSumOrder (m + 1) x) (s : ℕ) :
    let P := sumPrefix x s
    slice0 (closedNbhd P) = closedNbhd (slice0 P) ∧
    slice1 (closedNbhd P) = closedNbhd (slice1 P) ∪ slice0 P := by
  intro P
  obtain ⟨_, _, h1_sub_0⟩ := slice_is_sumPrefix hx s
  have hmap_flip_cast : ∀ (B : Finset (Fin m)) (j : Fin m),
      (flipBit B j).map Fin.castSuccEmb = flipBit (B.map Fin.castSuccEmb) j.castSucc := by
    intro B j
    by_cases hj : j ∈ B
    · have hj_map : j.castSucc ∈ B.map Fin.castSuccEmb := by
        simp [hj]
      simp [flipBit, hj, hj_map, map_erase]
    · have hj_map : j.castSucc ∉ B.map Fin.castSuccEmb := by
        simp [hj]
      simp [flipBit, hj, hj_map]
  have hmap_flip_ins : ∀ (B : Finset (Fin m)) (j : Fin m),
      insert (Fin.last m) ((flipBit B j).map Fin.castSuccEmb) =
        flipBit (insert (Fin.last m) (B.map Fin.castSuccEmb)) j.castSucc := by
    intro B j
    rw [hmap_flip_cast]
    ext k
    simp only [mem_insert, mem_flipBit_iff]
    by_cases hkl : k = Fin.last m
    · subst hkl
      have hne : Fin.last m ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
      simp [hne]
    · simp [hkl]
  constructor
  · ext B
    simp only [slice0, mem_filter, mem_univ, true_and, mem_closedNbhd]
    constructor
    · rintro ⟨Z, hZP, hZB | ⟨k, hZB⟩⟩
      · exact ⟨B, by rwa [← hZB] at hZP, Or.inl rfl⟩
      · by_cases hkl : k = Fin.last m
        · subst hkl
          have hlastZ : Fin.last m ∈ Z := by
            by_contra hnot
            have : Fin.last m ∈ B.map Fin.castSuccEmb := by
              rw [hZB]; simp [flipBit, hnot]
            simp at this
          have hZeq : Z = insert (Fin.last m) (B.map Fin.castSuccEmb) := by
            have := congrArg (fun S => flipBit S (Fin.last m)) hZB
            simp only [flipBit_involutive] at this
            have hnotB : Fin.last m ∉ B.map Fin.castSuccEmb := by simp
            simpa [flipBit, hnotB] using this.symm
          have hB1 : B ∈ slice1 P := by simp [slice1, ← hZeq, hZP]
          exact ⟨B, mem_filter.mp (h1_sub_0 hB1) |>.2, Or.inl rfl⟩
        · let j : Fin m := k.castPred hkl
          have hk_eq : k = j.castSucc := (Fin.castSucc_castPred k hkl).symm
          have hZeq : Z = (flipBit B j).map Fin.castSuccEmb := by
            have := congrArg (fun S => flipBit S j.castSucc) hZB
            rw [hk_eq, flipBit_involutive, ← hmap_flip_cast] at this
            exact this.symm
          exact ⟨flipBit B j, by rwa [← hZeq], Or.inr ⟨j, (flipBit_involutive B j).symm⟩⟩
    · rintro ⟨C, hCP, hCB | ⟨j, hCB⟩⟩
      · rw [hCB]
        exact ⟨C.map Fin.castSuccEmb, hCP, Or.inl rfl⟩
      · rw [hCB]
        exact ⟨C.map Fin.castSuccEmb, hCP, Or.inr ⟨j.castSucc, hmap_flip_cast C j⟩⟩
  · ext B
    simp only [slice1, slice0, mem_union, mem_filter, mem_univ, true_and, mem_closedNbhd]
    constructor
    · rintro ⟨Z, hZP, hZB | ⟨k, hZB⟩⟩
      · exact Or.inl ⟨B, by rwa [← hZB] at hZP, Or.inl rfl⟩
      · by_cases hkl : k = Fin.last m
        · subst hkl
          have hnotZ : Fin.last m ∉ Z := by
            intro hin
            have : Fin.last m ∈ insert (Fin.last m) (B.map Fin.castSuccEmb) :=
              mem_insert_self _ _
            rw [hZB] at this
            simp [flipBit, hin] at this
          have hZeq : Z = B.map Fin.castSuccEmb := by
            have := congrArg (fun S => flipBit S (Fin.last m)) hZB
            rw [flipBit_involutive] at this
            have hnotB : Fin.last m ∉ B.map Fin.castSuccEmb := by simp
            have her : flipBit (insert (Fin.last m) (B.map Fin.castSuccEmb)) (Fin.last m) =
                B.map Fin.castSuccEmb := by
              simp [flipBit, erase_insert hnotB]
            rw [her] at this
            exact this.symm
          exact Or.inr (by rwa [← hZeq])
        · let j : Fin m := k.castPred hkl
          have hk_eq : k = j.castSucc := (Fin.castSucc_castPred k hkl).symm
          have hZeq : Z = insert (Fin.last m) ((flipBit B j).map Fin.castSuccEmb) := by
            have := congrArg (fun S => flipBit S j.castSucc) hZB
            rw [hk_eq, flipBit_involutive, ← hmap_flip_ins] at this
            exact this.symm
          exact Or.inl ⟨flipBit B j, by rwa [← hZeq], Or.inr ⟨j, (flipBit_involutive B j).symm⟩⟩
    · rintro (⟨C, hCP, hCB | ⟨j, hCB⟩⟩ | hB0)
      · rw [hCB]
        exact ⟨insert (Fin.last m) (C.map Fin.castSuccEmb), hCP, Or.inl rfl⟩
      · rw [hCB]
        exact ⟨insert (Fin.last m) (C.map Fin.castSuccEmb), hCP,
          Or.inr ⟨j.castSucc, hmap_flip_ins C j⟩⟩
      · have hnotB : Fin.last m ∉ B.map Fin.castSuccEmb := by simp
        exact ⟨B.map Fin.castSuccEmb, hB0, Or.inr ⟨Fin.last m, by simp [flipBit, hnotB]⟩⟩

/-- Translation identity: if `v_t = v_s + x_{m+1}`, then `(P_t)_1 = (P_s)_0`, so `c_t = s - c_s`. -/
theorem topCount_of_nthVal_translate {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : StrictSubsetSumOrder (m + 1) x) {s t : ℕ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2 ^ (m + 1)) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 ^ (m + 1))
    (htrans : nthVal x t = nthVal x s + x (Fin.last m)) :
    slice1 (sumPrefix x t) = slice0 (sumPrefix x s) ∧
    topCount x t = s - topCount x s := by
  have hslice_eq : slice1 (sumPrefix x t) = slice0 (sumPrefix x s) := by
    ext B
    simp only [slice1, slice0, mem_filter, mem_univ, true_and,
      mem_sumPrefix_iff_le_nthVal hx ht1 ht2, mem_sumPrefix_iff_le_nthVal hx hs1 hs2]
    have hnot : Fin.last m ∉ B.map Fin.castSuccEmb := by simp
    rw [subsetSum_insert x hnot, htrans]
    constructor <;> intro h <;> linarith
  refine ⟨hslice_eq, ?_⟩
  have hsum := card_eq_card_slice0_add_card_slice1 (sumPrefix x s)
  rw [card_sumPrefix hx hs2] at hsum
  dsimp [topCount]
  rw [hslice_eq]
  omega

/-- Complementation identity for top-bit counts: `c_{2^(m+1) - s} = 2^m - s + c_s`. -/
theorem topCount_compl {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : StrictSubsetSumOrder (m + 1) x) {s : ℕ} (hs : s ≤ 2 ^ (m + 1)) :
    topCount x (2 ^ (m + 1) - s) + s = 2 ^ m + topCount x s := by
  have heq : slice1 (sumPrefix x (2 ^ (m + 1) - s)) =
      (univ \ slice0 (sumPrefix x s)).image (fun C => Cᶜ) := by
    ext B
    simp only [slice1, slice0, mem_filter, mem_univ, true_and, mem_image, mem_sdiff,
      mem_sumPrefix_compl_iff hx hs]
    constructor
    · intro hnot
      refine ⟨Bᶜ, ?_, compl_compl B⟩
      have hmap_compl : (insert (Fin.last m) (B.map Fin.castSuccEmb))ᶜ =
          (Bᶜ).map Fin.castSuccEmb := by
        ext k
        simp only [mem_compl, mem_insert, mem_map, Fin.castSuccEmb_apply]
        by_cases hkl : k = Fin.last m
        · subst hkl
          simp only [true_or, not_true_eq_false, false_iff, not_exists]
          rintro a ⟨_, ha⟩; exact Fin.castSucc_ne_last a ha
        · refine ⟨fun h => ⟨k.castPred hkl, ?_, Fin.castSucc_castPred k hkl⟩, ?_⟩
          · intro hmem
            apply h; right
            exact ⟨k.castPred hkl, hmem, Fin.castSucc_castPred k hkl⟩
          · rintro ⟨i, hi, rfl⟩
            simp [Fin.castSucc_ne_last, hi]
      rwa [← hmap_compl]
    · rintro ⟨C, hnotC, rfl⟩
      have hmap_compl : (insert (Fin.last m) ((Cᶜ).map Fin.castSuccEmb))ᶜ =
          C.map Fin.castSuccEmb := by
        ext k
        simp only [mem_compl, mem_insert, mem_map, Fin.castSuccEmb_apply]
        by_cases hkl : k = Fin.last m
        · subst hkl
          simp only [true_or, not_true_eq_false, false_iff, not_exists]
          rintro a ⟨_, ha⟩; exact Fin.castSucc_ne_last a ha
        · refine ⟨fun h => ⟨k.castPred hkl, ?_, Fin.castSucc_castPred k hkl⟩, ?_⟩
          · by_contra hnC
            apply h; right
            exact ⟨k.castPred hkl, by simpa using hnC, Fin.castSucc_castPred k hkl⟩
          · rintro ⟨i, hi, rfl⟩
            simp [Fin.castSucc_ne_last, hi]
      rwa [hmap_compl]
  have hc1 : topCount x (2 ^ (m + 1) - s) = 2 ^ m - #(slice0 (sumPrefix x s)) := by
    dsimp [topCount]
    rw [heq, card_image_of_injective _ compl_involutive.injective,
      card_sdiff_of_subset (subset_univ _)]
    simp
  have hsum := card_eq_card_slice0_add_card_slice1 (sumPrefix x s)
  rw [card_sumPrefix hx hs] at hsum
  have h0le : #(slice0 (sumPrefix x s)) ≤ 2 ^ m := by
    calc #(slice0 (sumPrefix x s)) ≤ #(univ : Finset (Finset (Fin m))) := card_le_univ _
      _ = 2 ^ m := by simp
  dsimp [topCount] at hc1 ⊢
  omega

/-- **Fact A**: If `N[P_s] = N[P_{s+1}]` in `Q_{m+1}`, then `nthMask x (s + 1)` contains the
largest coordinate `Fin.last m` (so `c_{s+1} = c_s + 1`). -/
theorem last_mem_nthMask_of_closedNbhd_eq {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : StrictSubsetSumOrder (m + 1) x) {s : ℕ} (hs : s < 2 ^ (m + 1))
    (hnb : closedNbhd (sumPrefix x (s + 1)) = closedNbhd (sumPrefix x s)) :
    Fin.last m ∈ nthMask x (s + 1) := by
  let M := nthMask x (s + 1)
  by_contra hnot
  have hM_in : M ∈ sumPrefix x (s + 1) := by
    rw [sumPrefix_succ hx hs]; exact mem_insert_self M _
  have hflip_in : flipBit M (Fin.last m) ∈ closedNbhd (sumPrefix x s) := by
    rw [← hnb]
    exact mem_closedNbhd.mpr ⟨M, hM_in, Or.inr ⟨Fin.last m, rfl⟩⟩
  rcases mem_closedNbhd.mp hflip_in with ⟨Z, hZs, hZeq⟩
  have hZ_lt_M : subsetSum x Z < subsetSum x M := by
    have hZr : sumRank x Z < s := (mem_filter.mp hZs).2
    have hMr : sumRank x M = s := by
      have := sumRank_nthMask hx (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ 2 ^ (m + 1))
      dsimp [M]; omega
    exact (sumRank_lt_sumRank_iff hx).mp (by omega)
  have hflip_sum : subsetSum x (flipBit M (Fin.last m)) = subsetSum x M + x (Fin.last m) := by
    have hnotM : Fin.last m ∉ M := hnot
    simp [flipBit, hnotM, subsetSum_insert x hnotM, add_comm]
  rcases hZeq with h1 | ⟨i, h2⟩
  · have := congrArg (subsetSum x) h1
    have hpos := hx.pos (Fin.last m)
    linarith
  · have := congrArg (subsetSum x) h2
    rw [hflip_sum] at this
    by_cases hiZ : i ∈ Z
    · simp only [flipBit, hiZ, ↓reduceIte, subsetSum_erase x hiZ] at this
      have hi_pos := hx.pos i
      have hlast_pos := hx.pos (Fin.last m)
      linarith
    · simp only [flipBit, hiZ, ↓reduceIte, subsetSum_insert x hiZ] at this
      have hle_last : x i ≤ x (Fin.last m) := by
        rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hx.strictMono hlt)
      linarith

/-- **Fact B**: If `W ∈ N[P_{s+1}] \ N[P_s]` and `Fin.last m ∈ W`, then `Fin.last m ∉ nthMask x (s + 1)`
and `W = insert (Fin.last m) (nthMask x (s + 1))` (so `subsetSum x W = nthVal x (s + 1) + x (Fin.last m)`). -/
theorem eq_insert_last_of_mem_closedNbhd_sdiff {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : StrictSubsetSumOrder (m + 1) x) {s : ℕ} (hs : s < 2 ^ (m + 1))
    {W : Finset (Fin (m + 1))}
    (hW_in : W ∈ closedNbhd (sumPrefix x (s + 1)))
    (hW_not : W ∉ closedNbhd (sumPrefix x s))
    (hlastW : Fin.last m ∈ W) :
    Fin.last m ∉ nthMask x (s + 1) ∧ W = insert (Fin.last m) (nthMask x (s + 1)) := by
  let M := nthMask x (s + 1)
  have hMr : sumRank x M = s := by
    have := sumRank_nthMask hx (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ 2 ^ (m + 1))
    dsimp [M]; omega
  have hlt_in_Ps : ∀ Z : Finset (Fin (m + 1)), subsetSum x Z < subsetSum x M →
      Z ∈ sumPrefix x s := by
    intro Z hlt
    have hr := (sumRank_lt_sumRank_iff hx).mpr hlt
    exact mem_filter.mpr ⟨mem_univ Z, by omega⟩
  rcases mem_closedNbhd.mp hW_in with ⟨Z, hZ_in1, hWZ⟩
  rw [sumPrefix_succ hx hs, mem_insert] at hZ_in1
  rcases hZ_in1 with rfl | hZs
  · -- Witness is M:
    rcases hWZ with rfl | ⟨i, rfl⟩
    · -- Could W = M? Since Fin.last m ∈ M, M.erase (Fin.last m) has sum < M, hence in P_s!
      exfalso
      have hlastM : Fin.last m ∈ M := hlastW
      have her_lt : subsetSum x (M.erase (Fin.last m)) < subsetSum x M := by
        rw [subsetSum_erase x hlastM]; linarith [hx.pos (Fin.last m)]
      have her_in : M.erase (Fin.last m) ∈ sumPrefix x s := hlt_in_Ps _ her_lt
      have hflip : M = flipBit (M.erase (Fin.last m)) (Fin.last m) := by
        simp [flipBit, insert_erase hlastM]
      exact hW_not (mem_closedNbhd.mpr ⟨_, her_in, Or.inr ⟨Fin.last m, hflip⟩⟩)
    · -- W = flipBit M i:
      by_cases hiM : i ∈ M
      · -- W = M.erase i has sum < M, hence in P_s ⊆ N[P_s]!
        exfalso
        have hWeq : flipBit M i = M.erase i := by simp [flipBit, hiM]
        have hWlt : subsetSum x (flipBit M i) < subsetSum x M := by
          rw [hWeq, subsetSum_erase x hiM]; linarith [hx.pos i]
        exact hW_not (subset_closedNbhd _ (hlt_in_Ps _ hWlt))
      · -- W = insert i M: if i = Fin.last m, we are DONE!
        have hWeq : flipBit M i = insert i M := by simp [flipBit, hiM]
        by_cases hil : i = Fin.last m
        · subst hil
          exact ⟨hiM, hWeq⟩
        · -- If i ≠ Fin.last m, then since Fin.last m ∈ insert i M, Fin.last m ∈ M!
          exfalso
          have hlastM : Fin.last m ∈ M := by
            rw [hWeq] at hlastW
            exact (mem_insert.mp hlastW).resolve_left (Ne.symm hil)
          let Z' := insert i (M.erase (Fin.last m))
          have hiNotEr : i ∉ M.erase (Fin.last m) := fun h => hiM (erase_subset _ _ h)
          have hZ'_lt : subsetSum x Z' < subsetSum x M := by
            dsimp [Z']
            rw [subsetSum_insert x hiNotEr, subsetSum_erase x hlastM]
            have hlt_i : x i < x (Fin.last m) :=
              hx.strictMono (lt_of_le_of_ne (Fin.le_last i) hil)
            linarith
          have hZ'_in : Z' ∈ sumPrefix x s := hlt_in_Ps Z' hZ'_lt
          have hlastNotZ' : Fin.last m ∉ Z' := by
            dsimp [Z']; simp [Ne.symm hil]
          have hflipZ' : flipBit M i = flipBit Z' (Fin.last m) := by
            rw [hWeq]
            simp only [flipBit, hlastNotZ', ↓reduceIte, Z']
            rw [insert_comm, insert_erase hlastM]
          exact hW_not (mem_closedNbhd.mpr ⟨Z', hZ'_in, Or.inr ⟨Fin.last m, hflipZ'⟩⟩)
  · exfalso
    exact hW_not (mem_closedNbhd.mpr ⟨Z, hZs, hWZ⟩)

/-! ## Exact Prefix-Neighborhood Bridge Lemmas and Successor Dichotomy -/

/-- Every element in `closedNbhd (sumPrefix x s)` has subset sum at most `nthVal x s + x_last`. -/
theorem subsetSum_le_nthVal_add_last_of_mem_closedNbhd {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : StrictSubsetSumOrder (m + 1) x) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2 ^ (m + 1))
    {W : Finset (Fin (m + 1))} (hW : W ∈ closedNbhd (sumPrefix x s)) :
    subsetSum x W ≤ nthVal x s + x (Fin.last m) := by
  rcases mem_closedNbhd.mp hW with ⟨Z, hZs, hWZ⟩
  have hZle : subsetSum x Z ≤ nthVal x s :=
    (mem_sumPrefix_iff_le_nthVal hx hs1 hs2).mp hZs
  have hpos_last : 0 < x (Fin.last m) := hx.pos (Fin.last m)
  rcases hWZ with rfl | ⟨i, rfl⟩
  · linarith
  · by_cases hiZ : i ∈ Z
    · simp only [flipBit, hiZ, ↓reduceIte, subsetSum_erase x hiZ]
      linarith [hx.pos i]
    · simp only [flipBit, hiZ, ↓reduceIte, subsetSum_insert x hiZ]
      have hile : x i ≤ x (Fin.last m) := by
        rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hx.strictMono hlt)
      linarith

/-- Under `1`-separation and `x_last < H + 1`, `N[P_s] ⊆ P_{s + H}` holds for every `1 ≤ s ≤ 2^(m+1) - H`. -/
theorem closedNbhd_sumPrefix_subset_of_lt_succ {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hsep : IsOneSeparatedPosTuple (m + 1) x) (hx : StrictSubsetSumOrder (m + 1) x)
    {H s : ℕ} (hlt : x (Fin.last m) < (H : ℝ) + 1)
    (hs1 : 1 ≤ s) (hsH : s + H ≤ 2 ^ (m + 1)) :
    closedNbhd (sumPrefix x s) ⊆ sumPrefix x (s + H) := by
  intro W hW
  have hWle := subsetSum_le_nthVal_add_last_of_mem_closedNbhd hx hs1 (by omega) hW
  simp only [sumPrefix, mem_filter, mem_univ, true_and]
  by_contra hge
  have hrank_lt : sumRank x W < 2 ^ (m + 1) := sumRank_lt_two_pow x W
  have hsH_lt : s + H + 1 ≤ 2 ^ (m + 1) := by omega
  have hnth_le : nthVal x (s + H + 1) ≤ subsetSum x W := by
    dsimp [nthVal]
    rw [← sumRank_le_sumRank_iff hx, sumRank_nthMask hx (by omega) hsH_lt]
    omega
  have hgap := nat_sub_le_nthVal_sub hsep hx hs1 (by omega : s ≤ s + H + 1) hsH_lt
  have hsub : ((s + H + 1 - s : ℕ) : ℝ) = (H : ℝ) + 1 := by
    have : s + H + 1 - s = H + 1 := by omega
    rw [this]; push_cast; ring
  rw [hsub] at hgap
  linarith

/-- When `x_last < H + 1` and `harperCascade (m + 1) s = s + H`, we have exact prefix equality
`closedNbhd (sumPrefix x s) = sumPrefix x (s + H)`. -/
theorem closedNbhd_sumPrefix_eq_of_lt_succ {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hsep : IsOneSeparatedPosTuple (m + 1) x) (hx : StrictSubsetSumOrder (m + 1) x)
    {H s : ℕ} (hlt : x (Fin.last m) < (H : ℝ) + 1)
    (hs1 : 1 ≤ s) (hsH : s + H ≤ 2 ^ (m + 1))
    (hcas : harperCascade (m + 1) s = s + H) :
    closedNbhd (sumPrefix x s) = sumPrefix x (s + H) := by
  apply eq_of_subset_of_card_le
    (closedNbhd_sumPrefix_subset_of_lt_succ hsep hx hlt hs1 hsH)
  calc #(sumPrefix x (s + H))
      = s + H := card_sumPrefix hx hsH
    _ = harperCascade (m + 1) s := hcas.symm
    _ = harperCascade (m + 1) #(sumPrefix x s) := by
        rw [card_sumPrefix hx (by omega : s ≤ 2 ^ (m + 1))]
    _ ≤ #(closedNbhd (sumPrefix x s)) := harper_isoperimetric (sumPrefix x s)

/-- Exact top-coordinate decomposition whenever `closedNbhd (sumPrefix x s) = sumPrefix x u`:
automatically `(P_u)_1 = (P_s)_0` (`topCount x u = s - topCount x s`),
`closedNbhd (P_c) ⊆ P_a`, and `closedNbhd (P_a) = P_{u - a}` with exact equality. -/
theorem exact_prefix_slice_decomp {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : StrictSubsetSumOrder (m + 1) x) {s u : ℕ}
    (hs1 : 1 ≤ s) (hsu : s ≤ u) (hu2 : u ≤ 2 ^ (m + 1))
    (hnb : closedNbhd (sumPrefix x s) = sumPrefix x u) :
    let x₀ : Fin m → ℝ := fun i => x i.castSucc
    let c : ℕ := topCount x s
    let a : ℕ := s - c
    c ≤ a ∧ a ≤ 2 ^ m ∧ u - a ≤ 2 ^ m ∧
    slice0 (sumPrefix x s) = sumPrefix x₀ a ∧
    slice1 (sumPrefix x s) = sumPrefix x₀ c ∧
    topCount x u = a ∧
    closedNbhd (sumPrefix x₀ c) ⊆ sumPrefix x₀ a ∧
    harperCascade m c ≤ a ∧
    closedNbhd (sumPrefix x₀ a) = sumPrefix x₀ (u - a) ∧
    harperCascade m a ≤ u - a := by
  intro x₀ c a
  have hx₀ : StrictSubsetSumOrder m x₀ := hx.init
  have hs2 : s ≤ 2 ^ (m + 1) := hsu.trans hu2
  obtain ⟨hs0_eq, hs1_eq, hs1_sub_0⟩ := slice_is_sumPrefix hx s
  obtain ⟨hu0_eq, hu1_eq, _⟩ := slice_is_sumPrefix hx u
  obtain ⟨hnb0, hnb1⟩ := slice_closedNbhd_sumPrefix hx s
  have hsum_s : s = #(slice0 (sumPrefix x s)) + c := by
    have h := card_eq_card_slice0_add_card_slice1 (sumPrefix x s)
    rw [card_sumPrefix hx hs2] at h
    exact h
  have hcard0_s : #(slice0 (sumPrefix x s)) = a := by omega
  rw [hcard0_s] at hs0_eq
  change slice1 (sumPrefix x s) = sumPrefix x₀ c at hs1_eq
  have ha_le : a ≤ 2 ^ m := by
    rw [← hcard0_s]
    calc #(slice0 (sumPrefix x s)) ≤ #(univ : Finset (Finset (Fin m))) := card_le_univ _
      _ = 2 ^ m := by simp
  have hc_le_a : c ≤ a := by
    have := card_le_card hs1_sub_0
    change c ≤ #(slice0 (sumPrefix x s)) at this
    omega
  -- Key 4-line equality: slice1 (sumPrefix x u) = slice0 (sumPrefix x s)
  have hu1_eq_s0 : slice1 (sumPrefix x u) = slice0 (sumPrefix x s) := by
    apply Subset.antisymm
    · intro B hB
      have hW_in_u : insert (Fin.last m) (B.map Fin.castSuccEmb) ∈ sumPrefix x u :=
        (mem_filter.mp hB).2
      rw [← hnb] at hW_in_u
      have hWle := subsetSum_le_nthVal_add_last_of_mem_closedNbhd hx hs1 hs2 hW_in_u
      have hnot : Fin.last m ∉ B.map Fin.castSuccEmb := by simp
      rw [subsetSum_insert x hnot] at hWle
      have hBle : subsetSum x (B.map Fin.castSuccEmb) ≤ nthVal x s := by linarith
      exact mem_filter.mpr ⟨mem_univ B, (mem_sumPrefix_iff_le_nthVal hx hs1 hs2).mpr hBle⟩
    · have : slice0 (sumPrefix x s) ⊆ slice1 (closedNbhd (sumPrefix x s)) := by
        rw [hnb1]; exact subset_union_right
      rwa [hnb] at this
  have hcu : topCount x u = a := by
    dsimp [topCount]
    rw [hu1_eq_s0, hcard0_s]
  have hsum_u : u = #(slice0 (sumPrefix x u)) + topCount x u := by
    have h := card_eq_card_slice0_add_card_slice1 (sumPrefix x u)
    rw [card_sumPrefix hx hu2] at h
    exact h
  have hcard0_u : #(slice0 (sumPrefix x u)) = u - a := by omega
  have hua_le : u - a ≤ 2 ^ m := by
    rw [← hcard0_u]
    calc #(slice0 (sumPrefix x u)) ≤ #(univ : Finset (Finset (Fin m))) := card_le_univ _
      _ = 2 ^ m := by simp
  have hnb_c_sub : closedNbhd (sumPrefix x₀ c) ⊆ sumPrefix x₀ a := by
    rw [← hs1_eq, ← hs0_eq]
    calc closedNbhd (slice1 (sumPrefix x s))
        ⊆ closedNbhd (slice1 (sumPrefix x s)) ∪ slice0 (sumPrefix x s) := subset_union_left
      _ = slice1 (closedNbhd (sumPrefix x s)) := hnb1.symm
      _ = slice1 (sumPrefix x u) := by rw [hnb]
      _ = slice0 (sumPrefix x s) := hu1_eq_s0
  have hcas_c : harperCascade m c ≤ a := by
    have hc_le_pow : c ≤ 2 ^ m := hc_le_a.trans ha_le
    calc harperCascade m c = harperCascade m #(sumPrefix x₀ c) := by rw [card_sumPrefix hx₀ hc_le_pow]
      _ ≤ #(closedNbhd (sumPrefix x₀ c)) := harper_isoperimetric _
      _ ≤ #(sumPrefix x₀ a) := card_le_card hnb_c_sub
      _ = a := card_sumPrefix hx₀ ha_le
  have hnb_a_eq : closedNbhd (sumPrefix x₀ a) = sumPrefix x₀ (u - a) := by
    rw [← hs0_eq, ← hnb0, hnb, hu0_eq, hcard0_u]
  have hcas_a : harperCascade m a ≤ u - a := by
    calc harperCascade m a = harperCascade m #(sumPrefix x₀ a) := by rw [card_sumPrefix hx₀ ha_le]
      _ ≤ #(closedNbhd (sumPrefix x₀ a)) := harper_isoperimetric _
      _ = #(sumPrefix x₀ (u - a)) := by rw [hnb_a_eq]
      _ = u - a := card_sumPrefix hx₀ hua_le
  exact ⟨hc_le_a, ha_le, hua_le, hs0_eq, hs1_eq, hcu, hnb_c_sub, hcas_c, hnb_a_eq, hcas_a⟩

/-- If `closedNbhd (sumPrefix x s) = sumPrefix x u` and `Fin.last m ∉ nthMask x s`,
then `nthVal x u = nthVal x s + x (Fin.last m)`. -/
theorem nthVal_eq_add_last_of_closedNbhd_eq {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : StrictSubsetSumOrder (m + 1) x) {s u : ℕ}
    (hs1 : 1 ≤ s) (hsu : s ≤ u) (hu2 : u ≤ 2 ^ (m + 1))
    (hnb : closedNbhd (sumPrefix x s) = sumPrefix x u)
    (hnot : Fin.last m ∉ nthMask x s) :
    nthVal x u = nthVal x s + x (Fin.last m) := by
  have hs2 : s ≤ 2 ^ (m + 1) := hsu.trans hu2
  have hu1 : 1 ≤ u := hs1.trans hsu
  have hle : nthVal x u ≤ nthVal x s + x (Fin.last m) := by
    have hMu_in : nthMask x u ∈ sumPrefix x u :=
      (mem_sumPrefix_iff_le_nthVal hx hu1 hu2).mpr le_rfl
    rw [← hnb] at hMu_in
    exact subsetSum_le_nthVal_add_last_of_mem_closedNbhd hx hs1 hs2 hMu_in
  have hge : nthVal x s + x (Fin.last m) ≤ nthVal x u := by
    let M := nthMask x s
    have hnotM : Fin.last m ∉ M := hnot
    have hMs_in : M ∈ sumPrefix x s :=
      (mem_sumPrefix_iff_le_nthVal hx hs1 hs2).mpr le_rfl
    have hflip_in : flipBit M (Fin.last m) ∈ sumPrefix x u := by
      rw [← hnb]
      exact mem_closedNbhd.mpr ⟨M, hMs_in, Or.inr ⟨Fin.last m, rfl⟩⟩
    have hsum_le := (mem_sumPrefix_iff_le_nthVal hx hu1 hu2).mp hflip_in
    simp only [flipBit, hnotM, ↓reduceIte, subsetSum_insert x hnotM] at hsum_le
    dsimp [nthVal, M] at hsum_le ⊢
    linarith
  linarith

/-- Step-by-step `topCount` successor dichotomy linking `(topCount x s, topCount x (s + 1))`
directly to whether `Fin.last m ∈ nthMask x (s + 1)` and expressing `nthMask x (s + 1)` and
`nthVal x (s + 1)` in terms of `x₀ = fun i => x i.castSucc` on `Fin m`. -/
theorem topCount_succ_dichotomy {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : StrictSubsetSumOrder (m + 1) x) {s : ℕ} (hs : s < 2 ^ (m + 1)) :
    let x₀ : Fin m → ℝ := fun i => x i.castSucc
    let c : ℕ := topCount x s
    let a : ℕ := s - c
    (Fin.last m ∉ nthMask x (s + 1) →
      topCount x (s + 1) = c ∧
      a + 1 ≤ 2 ^ m ∧
      nthMask x (s + 1) = (nthMask x₀ (a + 1)).map Fin.castSuccEmb ∧
      nthVal x (s + 1) = nthVal x₀ (a + 1)) ∧
    (Fin.last m ∈ nthMask x (s + 1) →
      topCount x (s + 1) = c + 1 ∧
      c + 1 ≤ 2 ^ m ∧
      nthMask x (s + 1) = insert (Fin.last m) ((nthMask x₀ (c + 1)).map Fin.castSuccEmb) ∧
      nthVal x (s + 1) = nthVal x₀ (c + 1) + x (Fin.last m)) := by
  intro x₀ c a
  have hx₀ : StrictSubsetSumOrder m x₀ := hx.init
  have hs_le : s ≤ 2 ^ (m + 1) := le_of_lt hs
  have hs1_le : s + 1 ≤ 2 ^ (m + 1) := hs
  obtain ⟨hs0_eq, hs1_eq, _⟩ := slice_is_sumPrefix hx s
  obtain ⟨ht0_eq, ht1_eq, _⟩ := slice_is_sumPrefix hx (s + 1)
  have hsum_s : s = #(slice0 (sumPrefix x s)) + c := by
    have h := card_eq_card_slice0_add_card_slice1 (sumPrefix x s)
    rw [card_sumPrefix hx hs_le] at h; exact h
  have hcard0_s : #(slice0 (sumPrefix x s)) = a := by omega
  rw [hcard0_s] at hs0_eq
  change slice0 (sumPrefix x s) = sumPrefix x₀ a at hs0_eq
  change slice1 (sumPrefix x s) = sumPrefix x₀ c at hs1_eq
  let M := nthMask x (s + 1)
  have hM_not_s : M ∉ sumPrefix x s := nthMask_notMem_sumPrefix hx hs
  have hPs1 : sumPrefix x (s + 1) = insert M (sumPrefix x s) := sumPrefix_succ hx hs
  constructor
  · intro hnot
    have hnotM : Fin.last m ∉ M := hnot
    have hsl1 : slice1 (sumPrefix x (s + 1)) = slice1 (sumPrefix x s) := by
      ext B
      simp only [slice1, mem_filter, mem_univ, true_and, hPs1, mem_insert]
      refine ⟨fun h => h.resolve_left ?_, fun h => Or.inr h⟩
      intro heq
      exact hnotM (heq ▸ mem_insert_self _ _)
    have htc : topCount x (s + 1) = c := by
      dsimp [topCount, c]; rw [hsl1]
    have hsum_t : s + 1 = #(slice0 (sumPrefix x (s + 1))) + topCount x (s + 1) := by
      have h := card_eq_card_slice0_add_card_slice1 (sumPrefix x (s + 1))
      rw [card_sumPrefix hx hs1_le] at h; exact h
    have hcard0_t : #(slice0 (sumPrefix x (s + 1))) = a + 1 := by omega
    have ha1_le : a + 1 ≤ 2 ^ m := by
      rw [← hcard0_t]
      calc #(slice0 (sumPrefix x (s + 1))) ≤ #(univ : Finset (Finset (Fin m))) := card_le_univ _
        _ = 2 ^ m := by simp
    let B : Finset (Fin m) := univ.filter (fun i => i.castSucc ∈ M)
    have hBmap : B.map Fin.castSuccEmb = M := by
      ext k
      simp only [B, mem_map, mem_filter, mem_univ, true_and, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hk
        have hkl : k ≠ Fin.last m := fun h => hnotM (h ▸ hk)
        exact ⟨k.castPred hkl, by simpa using hk, Fin.castSucc_castPred k hkl⟩
    have hsl0_ins : slice0 (sumPrefix x (s + 1)) = insert B (slice0 (sumPrefix x s)) := by
      ext C
      simp only [slice0, mem_filter, mem_univ, true_and, hPs1, mem_insert]
      constructor
      · rintro (heq | hCs)
        · left
          ext i
          have := Finset.ext_iff.mp (heq.trans hBmap.symm) i.castSucc
          simpa using this
        · exact Or.inr hCs
      · rintro (rfl | hCs)
        · exact Or.inl hBmap
        · exact Or.inr hCs
    have hB_not0 : B ∉ sumPrefix x₀ a := by
      rw [← hs0_eq]
      intro hBin
      exact hM_not_s (hBmap ▸ (mem_filter.mp hBin).2)
    have ha_lt : a < 2 ^ m := by omega
    have hins_eq : insert B (sumPrefix x₀ a) = insert (nthMask x₀ (a + 1)) (sumPrefix x₀ a) := by
      calc insert B (sumPrefix x₀ a)
          = insert B (slice0 (sumPrefix x s)) := by rw [← hs0_eq]
        _ = slice0 (sumPrefix x (s + 1)) := hsl0_ins.symm
        _ = sumPrefix x₀ (a + 1) := by rw [ht0_eq, hcard0_t]
        _ = insert (nthMask x₀ (a + 1)) (sumPrefix x₀ a) := sumPrefix_succ hx₀ ha_lt
    have hBeq : B = nthMask x₀ (a + 1) := by
      have hBin : B ∈ insert (nthMask x₀ (a + 1)) (sumPrefix x₀ a) :=
        hins_eq ▸ mem_insert_self B _
      exact (mem_insert.mp hBin).resolve_right hB_not0
    have hMeq : M = (nthMask x₀ (a + 1)).map Fin.castSuccEmb := by
      rw [← hBeq, hBmap]
    have hVeq : nthVal x (s + 1) = nthVal x₀ (a + 1) := by
      dsimp [nthVal]
      change subsetSum x M = subsetSum x₀ (nthMask x₀ (a + 1))
      rw [hMeq]
      simp [subsetSum, x₀, sum_map]
    exact ⟨htc, ha1_le, hMeq, hVeq⟩
  · intro hin
    have hinM : Fin.last m ∈ M := hin
    have hsl0 : slice0 (sumPrefix x (s + 1)) = slice0 (sumPrefix x s) := by
      ext B
      simp only [slice0, mem_filter, mem_univ, true_and, hPs1, mem_insert]
      refine ⟨fun h => h.resolve_left ?_, fun h => Or.inr h⟩
      intro heq
      have : Fin.last m ∈ B.map Fin.castSuccEmb := heq.symm ▸ hinM
      simp at this
    have hsum_t : s + 1 = #(slice0 (sumPrefix x (s + 1))) + topCount x (s + 1) := by
      have h := card_eq_card_slice0_add_card_slice1 (sumPrefix x (s + 1))
      rw [card_sumPrefix hx hs1_le] at h; exact h
    rw [hsl0, hcard0_s] at hsum_t
    have htc : topCount x (s + 1) = c + 1 := by omega
    have hc1_le : c + 1 ≤ 2 ^ m := by
      rw [← htc]
      calc #(slice1 (sumPrefix x (s + 1))) ≤ #(univ : Finset (Finset (Fin m))) := card_le_univ _
        _ = 2 ^ m := by simp
    let B : Finset (Fin m) := univ.filter (fun i => i.castSucc ∈ M)
    have hBmap : insert (Fin.last m) (B.map Fin.castSuccEmb) = M := by
      ext k
      simp only [B, mem_insert, mem_map, mem_filter, mem_univ, true_and, Fin.castSuccEmb_apply]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact hinM
        · exact hi
      · intro hk
        by_cases hkl : k = Fin.last m
        · exact Or.inl hkl
        · exact Or.inr ⟨k.castPred hkl, by simpa using hk, Fin.castSucc_castPred k hkl⟩
    have hsl1_ins : slice1 (sumPrefix x (s + 1)) = insert B (slice1 (sumPrefix x s)) := by
      ext C
      simp only [slice1, mem_filter, mem_univ, true_and, hPs1, mem_insert]
      constructor
      · rintro (heq | hCs)
        · left
          ext i
          have := Finset.ext_iff.mp (heq.trans hBmap.symm) i.castSucc
          simpa [Fin.castSucc_ne_last] using this
        · exact Or.inr hCs
      · rintro (rfl | hCs)
        · exact Or.inl hBmap
        · exact Or.inr hCs
    have hB_not1 : B ∉ sumPrefix x₀ c := by
      rw [← hs1_eq]
      intro hBin
      exact hM_not_s (hBmap ▸ (mem_filter.mp hBin).2)
    have hc_lt : c < 2 ^ m := by omega
    have hins_eq : insert B (sumPrefix x₀ c) = insert (nthMask x₀ (c + 1)) (sumPrefix x₀ c) := by
      have hcard1_t : #(slice1 (sumPrefix x (s + 1))) = c + 1 := htc
      calc insert B (sumPrefix x₀ c)
          = insert B (slice1 (sumPrefix x s)) := by rw [← hs1_eq]
        _ = slice1 (sumPrefix x (s + 1)) := hsl1_ins.symm
        _ = sumPrefix x₀ (c + 1) := by rw [ht1_eq, hcard1_t]
        _ = insert (nthMask x₀ (c + 1)) (sumPrefix x₀ c) := sumPrefix_succ hx₀ hc_lt
    have hBeq : B = nthMask x₀ (c + 1) := by
      have hBin : B ∈ insert (nthMask x₀ (c + 1)) (sumPrefix x₀ c) :=
        hins_eq ▸ mem_insert_self B _
      exact (mem_insert.mp hBin).resolve_right hB_not1
    have hMeq : M = insert (Fin.last m) ((nthMask x₀ (c + 1)).map Fin.castSuccEmb) := by
      rw [← hBeq, hBmap]
    have hVeq : nthVal x (s + 1) = nthVal x₀ (c + 1) + x (Fin.last m) := by
      dsimp [nthVal]
      change subsetSum x M = subsetSum x₀ (nthMask x₀ (c + 1)) + x (Fin.last m)
      rw [hMeq]
      have hnot_cast : Fin.last m ∉ (nthMask x₀ (c + 1)).map Fin.castSuccEmb := by simp
      rw [subsetSum_insert x hnot_cast]
      have hmap_sum : subsetSum x ((nthMask x₀ (c + 1)).map Fin.castSuccEmb) =
          subsetSum x₀ (nthMask x₀ (c + 1)) := by
        simp [subsetSum, x₀, sum_map]
      linarith
    exact ⟨htc, hc1_le, hMeq, hVeq⟩

end TruthMines.SeparatedSubsetSumsHarperBound
