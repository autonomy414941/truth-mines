/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import TruthMines.Results.NonOverlappingCodes.ExactAlphabetThreshold

/-!
# Boundary-Aware `K = 3` Dyadic Tail Bound and Binary Upper Bounds (`n = 30 .. 35`)

This module establishes a sharp boundary-aware `K = 3` dyadic tail lower bound for binary
non-overlapping codes (`q = 2`) and derives six improved upper bounds on `S_n(2)` for
`30 ≤ n ≤ 35`:

1. **Boundary-Aware `K = 3` Dyadic Tail Bound (`tail_ge_nineteen_thirtyseconds`)**:
   For every `n ≥ 10`, every real binary profile `P : RealBinaryProfile n`, and every
   `ρ ≥ 1 / 2`,
   `P.tail ρ ≥ (19 / 32) * ρ * (P.size * ρ ^ n - P.bVal ρ)`,
   improving Blackburn's `K = 1` tail coefficient `1 / 2` (`arXiv:2611.21913v1`, Lemma 11)
   to `19 / 32 = 0.59375`.
2. **Balanced Root-Tail System**:
   Combining level-`(n - 1)` continuous balancing (`P.l (n - 1) = 0 ∨ P.polyR ρ = 1`),
   derivative-free root localization `1 / 2 < ρ ≤ n / (2 * (n - 1))`, Blackburn's boundary
   quadratic lower bound `P.tail ρ ≥ ((1 - ρ) / ρ) * b - b ^ 2 / (4 * ρ ^ 2)`, and the
   `K = 3` dyadic bound yields a rigorous pure-`ℕ` 256-interval certificate system.
3. **Six Improved Binary Upper Bounds (`30 ≤ n ≤ 35`)**:
   - `S_{30}(2) ≤ 10,887,222` (improving `11,190,039`),
   - `S_{31}(2) ≤ 21,060,859` (improving `21,644,022`),
   - `S_{32}(2) ≤ 40,785,147` (improving `41,909,716`),
   - `S_{33}(2) ≤ 79,061,627` (improving `81,232,962`),
   - `S_{34}(2) ≤ 153,405,402` (improving `157,602,775`),
   - `S_{35}(2) ≤ 297,921,980` (improving `306,044,776`).
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes

open scoped BigOperators

/-! ### Real binary profiles and generating-function identity -/

/-- Continuous relaxation of a binary (`q = 2`) Fimmel–Stanovnik–Blackburn profile. -/
structure RealBinaryProfile (n : ℕ) where
  l : ℕ → ℝ
  r : ℕ → ℝ
  l_nonneg : ∀ i, 1 ≤ i → i ≤ n - 1 → 0 ≤ l i
  r_nonneg : ∀ i, 1 ≤ i → i ≤ n - 1 → 0 ≤ r i
  l1 : l 1 = 1
  r1 : r 1 = 1
  step : ∀ m, 2 ≤ m → m ≤ n - 1 →
    l m + r m = ∑ i ∈ Finset.Icc 1 (m - 1), l i * r (m - i)

namespace RealBinaryProfile

/-- Canonical embedding of an integer binary `FeasibleProfile 2 n` into `RealBinaryProfile n`. -/
def ofFeasible {n : ℕ} (F : FeasibleProfile 2 n) : RealBinaryProfile n where
  l := fun i => (F.l i : ℝ)
  r := fun i => (F.r i : ℝ)
  l_nonneg := fun i _ _ => Nat.cast_nonneg (F.l i)
  r_nonneg := fun i _ _ => Nat.cast_nonneg (F.r i)
  l1 := by
    have h1 := F.l1_pos
    have h2 := F.r1_pos
    have hs := F.level1_sum
    have heq : F.l 1 = 1 := by omega
    exact_mod_cast heq
  r1 := by
    have h1 := F.l1_pos
    have h2 := F.r1_pos
    have hs := F.level1_sum
    have heq : F.r 1 = 1 := by omega
    exact_mod_cast heq
  step := by
    intro m hm2 hmn
    exact_mod_cast F.level_step m hm2 hmn

/-- Total size `m = ∑_{i=1}^{n-1} ℓ_i r_{n-i}` of a real binary profile. -/
noncomputable def size {n : ℕ} (P : RealBinaryProfile n) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (n - 1), P.l i * P.r (n - i)

lemma size_ofFeasible {n : ℕ} (F : FeasibleProfile 2 n) :
    (ofFeasible F).size = (F.size : ℝ) := by
  unfold size ofFeasible FeasibleProfile.size
  push_cast
  rfl

lemma size_nonneg {n : ℕ} (P : RealBinaryProfile n) : 0 ≤ P.size := by
  apply Finset.sum_nonneg
  intro i hi
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
  exact mul_nonneg (P.l_nonneg i hi1 hin) (P.r_nonneg (n - i) (by omega) (by omega))

/-- Left-right reversal of a real binary profile. -/
def symm {n : ℕ} (P : RealBinaryProfile n) : RealBinaryProfile n where
  l := P.r
  r := P.l
  l_nonneg := P.r_nonneg
  r_nonneg := P.l_nonneg
  l1 := P.r1
  r1 := P.l1
  step := by
    intro m hm2 hmn
    rw [add_comm, P.step m hm2 hmn]
    refine Finset.sum_bij (fun i _ => m - i) ?_ ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i1 hi1 i2 hi2 h
      have h1 := (Finset.mem_Icc.mp hi1).2
      have h2 := (Finset.mem_Icc.mp hi2).2
      omega
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
      refine ⟨m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro i hi
      have him := (Finset.mem_Icc.mp hi).2
      have hsub : m - (m - i) = i := by omega
      rw [hsub, mul_comm]

lemma size_symm {n : ℕ} (P : RealBinaryProfile n) : P.symm.size = P.size := by
  unfold size symm
  dsimp
  refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i1 hi1 i2 hi2 h
    have h1 := (Finset.mem_Icc.mp hi1).2
    have h2 := (Finset.mem_Icc.mp hi2).2
    omega
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    omega
  · intro i hi
    have hin := (Finset.mem_Icc.mp hi).2
    have hsub : n - (n - i) = i := by omega
    rw [hsub, mul_comm]

/-- Left generating polynomial `L(z) = ∑_{i=1}^{n-1} ℓ_i z^i`. -/
noncomputable def polyL {n : ℕ} (P : RealBinaryProfile n) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (n - 1), P.l i * z ^ i

/-- Right generating polynomial `R(z) = ∑_{i=1}^{n-1} r_i z^i`. -/
noncomputable def polyR {n : ℕ} (P : RealBinaryProfile n) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (n - 1), P.r i * z ^ i

/-- Tail generating polynomial `T(z) = ∑_{i+j ≥ n+1} ℓ_i r_j z^{i+j}`. -/
noncomputable def tail {n : ℕ} (P : RealBinaryProfile n) (z : ℝ) : ℝ :=
  ∑ p ∈ tailIndexSet n, P.l p.1 * P.r p.2 * z ^ (p.1 + p.2)

/-- Boundary mass `b(z) = (ℓ_{n-1} + r_{n-1}) z^n`. -/
noncomputable def bVal {n : ℕ} (P : RealBinaryProfile n) (z : ℝ) : ℝ :=
  (P.l (n - 1) + P.r (n - 1)) * z ^ n

lemma symm_polyL {n : ℕ} (P : RealBinaryProfile n) (z : ℝ) : P.symm.polyL z = P.polyR z := rfl

lemma symm_polyR {n : ℕ} (P : RealBinaryProfile n) (z : ℝ) : P.symm.polyR z = P.polyL z := rfl

lemma tail_nonneg {n : ℕ} (P : RealBinaryProfile n) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ P.tail z := by
  apply Finset.sum_nonneg
  intro p hp
  simp only [tailIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  exact mul_nonneg
    (mul_nonneg (P.l_nonneg p.1 hp.1.1.1 hp.1.1.2) (P.r_nonneg p.2 hp.1.2.1 hp.1.2.2))
    (pow_nonneg hz _)

/-- Blackburn's generating-function identity (`arXiv:2611.21913v1`, Eq. (9)):
`(1 - L(z)) (1 - R(z)) = 1 - 2 z + m z^n + T(z)`. -/
theorem one_sub_polyL_mul_one_sub_polyR {n : ℕ} (hn : 3 ≤ n) (P : RealBinaryProfile n) (z : ℝ) :
    (1 - P.polyL z) * (1 - P.polyR z) = 1 - 2 * z + P.size * z ^ n + P.tail z := by
  let S := Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 1 (n - 1)
  let term : ℕ × ℕ → ℝ := fun p => P.l p.1 * P.r p.2 * z ^ (p.1 + p.2)
  have hprod : P.polyL z * P.polyR z = ∑ p ∈ S, term p := by
    unfold polyL polyR
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro p _
    dsimp [term]
    rw [pow_add]
    ring
  have hsplit1 : ∑ p ∈ S, term p =
      (∑ p ∈ S.filter (fun p => n + 1 ≤ p.1 + p.2), term p) +
      (∑ p ∈ S.filter (fun p => ¬(n + 1 ≤ p.1 + p.2)), term p) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => n + 1 ≤ p.1 + p.2) term).symm
  let S_le := S.filter (fun p => ¬(n + 1 ≤ p.1 + p.2))
  have hsplit2 : ∑ p ∈ S_le, term p =
      (∑ p ∈ S_le.filter (fun p => p.1 + p.2 = n), term p) +
      (∑ p ∈ S_le.filter (fun p => ¬(p.1 + p.2 = n)), term p) :=
    (Finset.sum_filter_add_sum_filter_not S_le (fun p => p.1 + p.2 = n) term).symm
  have h_eq_n : ∑ p ∈ S_le.filter (fun p => p.1 + p.2 = n), term p = P.size * z ^ n := by
    unfold size
    rw [Finset.sum_mul]
    symm
    refine Finset.sum_bij (fun i _ => (i, n - i)) ?_ ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
      simp only [S_le, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    · intro i1 _ i2 _ h; exact (Prod.mk.inj h).1
    · intro p hp
      simp only [S_le, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨p.1, Finset.mem_Icc.mpr hp.1.1.1, ?_⟩
      apply Prod.ext; rfl; dsimp; omega
    · intro i hi
      dsimp [term]
      have h1 : i + (n - i) = n := by have := (Finset.mem_Icc.mp hi).2; omega
      rw [h1]
  let S_lt := S_le.filter (fun p => ¬(p.1 + p.2 = n))
  have h_lt_n : ∑ p ∈ S_lt, term p =
      ∑ m ∈ Finset.Icc 2 (n - 1), (P.l m + P.r m) * z ^ m := by
    have hbiU : S_lt = (Finset.Icc 2 (n - 1)).biUnion
        (fun m => S_lt.filter (fun p => p.1 + p.2 = m)) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, S_lt, S_le, S,
        Finset.mem_product, Finset.mem_Icc]
      constructor
      · intro hp; refine ⟨p.1 + p.2, ?_, hp, rfl⟩; omega
      · rintro ⟨m, _, hp, _⟩; exact hp
    rw [hbiU, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm2, hmn⟩
      rw [P.step m hm2 hmn, Finset.sum_mul]
      symm
      refine Finset.sum_bij (fun i _ => (i, m - i)) ?_ ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
        simp only [S_lt, S_le, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      · intro i1 _ i2 _ h; exact (Prod.mk.inj h).1
      · intro p hp
        simp only [S_lt, S_le, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        refine ⟨p.1, Finset.mem_Icc.mpr ⟨hp.1.1.1.1.1, by omega⟩, ?_⟩
        apply Prod.ext; rfl; dsimp; omega
      · intro i hi
        dsimp [term]
        have h1 : i + (m - i) = m := by have := (Finset.mem_Icc.mp hi).2; omega
        rw [h1]
    · intro m1 _ m2 _ hne s hs1 hs2 p hp
      have h1 := (Finset.mem_filter.mp (hs1 hp)).2
      have h2 := (Finset.mem_filter.mp (hs2 hp)).2
      exact False.elim (hne (h1.symm.trans h2))
  have hlin_sum : P.polyL z + P.polyR z =
      2 * z + ∑ m ∈ Finset.Icc 2 (n - 1), (P.l m + P.r m) * z ^ m := by
    unfold polyL polyR
    rw [← Finset.sum_add_distrib]
    have hfirst : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hfirst, Finset.sum_insert (by simp), P.l1, P.r1]
    have hrest : ∑ x ∈ Finset.Icc 2 (n - 1), (P.l x * z ^ x + P.r x * z ^ x) =
        ∑ m ∈ Finset.Icc 2 (n - 1), (P.l m + P.r m) * z ^ m := by
      apply Finset.sum_congr rfl
      intro m _; ring
    rw [hrest]; ring
  have htail_def : ∑ p ∈ S.filter (fun p => n + 1 ≤ p.1 + p.2), term p = P.tail z := rfl
  calc
    (1 - P.polyL z) * (1 - P.polyR z)
      = 1 - (P.polyL z + P.polyR z) + P.polyL z * P.polyR z := by ring
    _ = 1 - (2 * z + ∑ m ∈ Finset.Icc 2 (n - 1), (P.l m + P.r m) * z ^ m) +
          (P.tail z + (P.size * z ^ n + ∑ m ∈ Finset.Icc 2 (n - 1), (P.l m + P.r m) * z ^ m)) := by
        rw [hlin_sum, hprod, hsplit1, hsplit2, htail_def, h_eq_n, h_lt_n]
    _ = 1 - 2 * z + P.size * z ^ n + P.tail z := by ring

/-! ### Monotonicity, root existence, and level-`(n - 1)` continuous balancing -/

lemma continuous_polyL {n : ℕ} (P : RealBinaryProfile n) : Continuous P.polyL := by
  unfold polyL
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow _)

lemma continuous_polyR {n : ℕ} (P : RealBinaryProfile n) : Continuous P.polyR := by
  unfold polyR
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow _)

lemma polyL_strictMono {n : ℕ} (hn : 2 ≤ n) (P : RealBinaryProfile n) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) : P.polyL x < P.polyL y := by
  unfold polyL
  have hfirst : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hfirst, Finset.sum_insert (by simp), Finset.sum_insert (by simp), P.l1]
  have hrest : ∑ k ∈ Finset.Icc 2 (n - 1), P.l k * x ^ k ≤
      ∑ k ∈ Finset.Icc 2 (n - 1), P.l k * y ^ k := by
    apply Finset.sum_le_sum
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk2, hkn⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le k)
      (P.l_nonneg k (by omega) hkn)
  linarith

lemma polyL_mono {n : ℕ} (hn : 2 ≤ n) (P : RealBinaryProfile n) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : P.polyL x ≤ P.polyL y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (P.polyL_strictMono hn hx hlt).le

lemma polyR_strictMono {n : ℕ} (hn : 2 ≤ n) (P : RealBinaryProfile n) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) : P.polyR x < P.polyR y :=
  P.symm.polyL_strictMono hn hx hxy

lemma polyR_mono {n : ℕ} (hn : 2 ≤ n) (P : RealBinaryProfile n) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : P.polyR x ≤ P.polyR y :=
  P.symm.polyL_mono hn hx hxy

lemma exists_polyL_root {n : ℕ} (hn : 2 ≤ n) (P : RealBinaryProfile n) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ P.polyL ρ = 1 := by
  have h0 : P.polyL 0 = 0 := by
    unfold polyL
    apply Finset.sum_eq_zero
    intro i hi
    have hi1 := (Finset.mem_Icc.mp hi).1
    rw [zero_pow (by omega), mul_zero]
  have h1 : 1 ≤ P.polyL 1 := by
    unfold polyL
    have hfirst : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hfirst, Finset.sum_insert (by simp), P.l1]
    have hrest : 0 ≤ ∑ k ∈ Finset.Icc 2 (n - 1), P.l k * (1 : ℝ) ^ k :=
      Finset.sum_nonneg fun k hk =>
        mul_nonneg (P.l_nonneg k (by have := (Finset.mem_Icc.mp hk).1; omega)
          (Finset.mem_Icc.mp hk).2) (by norm_num)
    linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (P.polyL 0) (P.polyL 1) := ⟨by linarith, h1⟩
  obtain ⟨ρ, hρ_Icc, hρ_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) P.continuous_polyL.continuousOn hmem
  have hρ_ne0 : ρ ≠ 0 := by
    intro hzero; rw [hzero, h0] at hρ_eq; norm_num at hρ_eq
  exact ⟨ρ, lt_of_le_of_ne hρ_Icc.1 (Ne.symm hρ_ne0), hρ_Icc.2, hρ_eq⟩

lemma exists_oriented_root {n : ℕ} (hn : 2 ≤ n) (P : RealBinaryProfile n) :
    ∃ (P0 : RealBinaryProfile n) (ρ0 : ℝ),
      P0.size = P.size ∧ 0 < ρ0 ∧ ρ0 ≤ 1 ∧ P0.polyL ρ0 = 1 ∧ P0.polyR ρ0 ≤ 1 := by
  obtain ⟨ρL, hρL_pos, hρL_le1, hL⟩ := P.exists_polyL_root hn
  obtain ⟨ρR, hρR_pos, hρR_le1, hR⟩ := P.symm.exists_polyL_root hn
  rw [symm_polyL] at hR
  by_cases hle : ρL ≤ ρR
  · refine ⟨P, ρL, rfl, hρL_pos, hρL_le1, hL, ?_⟩
    exact (P.polyR_mono hn hρL_pos.le hle).trans_eq hR
  · refine ⟨P.symm, ρR, P.size_symm, hρR_pos, hρR_le1, hR, ?_⟩
    rw [symm_polyR]
    exact (P.polyL_mono hn hρR_pos.le (le_of_not_ge hle)).trans_eq hL

/-- Continuous mass shift at level `n - 1` (`arXiv:2611.21913v1`, Section 3.1). -/
def shiftLast {n : ℕ} (hn : 3 ≤ n) (P : RealBinaryProfile n) (x : ℝ)
    (hx0 : 0 ≤ x) (hxW : x ≤ P.l (n - 1) + P.r (n - 1)) : RealBinaryProfile n where
  l := fun i => if i = n - 1 then x else P.l i
  r := fun i => if i = n - 1 then P.l (n - 1) + P.r (n - 1) - x else P.r i
  l_nonneg := by
    intro i hi1 hin
    split_ifs with h
    · exact hx0
    · exact P.l_nonneg i hi1 hin
  r_nonneg := by
    intro i hi1 hin
    split_ifs with h
    · linarith
    · exact P.r_nonneg i hi1 hin
  l1 := by
    have hne : (1 : ℕ) ≠ n - 1 := by omega
    simp [hne, P.l1]
  r1 := by
    have hne : (1 : ℕ) ≠ n - 1 := by omega
    simp [hne, P.r1]
  step := by
    intro m hm2 hmn
    have hrhs : ∑ i ∈ Finset.Icc 1 (m - 1),
          (if i = n - 1 then x else P.l i) *
          (if m - i = n - 1 then P.l (n - 1) + P.r (n - 1) - x else P.r (m - i)) =
        ∑ i ∈ Finset.Icc 1 (m - 1), P.l i * P.r (m - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
      have h1 : i ≠ n - 1 := by omega
      have h2 : m - i ≠ n - 1 := by omega
      simp [h1, h2]
    rw [hrhs, ← P.step m hm2 hmn]
    by_cases hm_eq : m = n - 1
    · subst hm_eq; simp
    · simp [hm_eq]

lemma size_shiftLast {n : ℕ} (hn : 3 ≤ n) (P : RealBinaryProfile n) (x : ℝ)
    (hx0 : 0 ≤ x) (hxW : x ≤ P.l (n - 1) + P.r (n - 1)) :
    (P.shiftLast hn x hx0 hxW).size = P.size := by
  unfold size shiftLast
  dsimp
  have hdecomp : Finset.Icc 1 (n - 1) =
      insert 1 (insert (n - 1) (Finset.Icc 2 (n - 2))) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1_not : (1 : ℕ) ∉ insert (n - 1) (Finset.Icc 2 (n - 2)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hn1_not : n - 1 ∉ Finset.Icc 2 (n - 2) := by
    simp only [Finset.mem_Icc]; omega
  rw [hdecomp, Finset.sum_insert h1_not, Finset.sum_insert hn1_not,
    Finset.sum_insert h1_not, Finset.sum_insert hn1_not]
  have hmid : ∑ i ∈ Finset.Icc 2 (n - 2),
        (if i = n - 1 then x else P.l i) *
        (if n - i = n - 1 then P.l (n - 1) + P.r (n - 1) - x else P.r (n - i)) =
      ∑ i ∈ Finset.Icc 2 (n - 2), P.l i * P.r (n - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi2, hin2⟩
    have h1 : i ≠ n - 1 := by omega
    have h2 : n - i ≠ n - 1 := by omega
    simp [h1, h2]
  have h1_ne : (1 : ℕ) ≠ n - 1 := by omega
  have hsub1 : n - (n - 1) = 1 := by omega
  rw [hmid, hsub1]
  simp only [h1_ne, ↓reduceIte, P.l1, P.r1]
  ring

lemma polyL_shiftLast {n : ℕ} (hn : 3 ≤ n) (P : RealBinaryProfile n) (x : ℝ)
    (hx0 : 0 ≤ x) (hxW : x ≤ P.l (n - 1) + P.r (n - 1)) (z : ℝ) :
    (P.shiftLast hn x hx0 hxW).polyL z =
      (∑ i ∈ Finset.Icc 1 (n - 2), P.l i * z ^ i) + x * z ^ (n - 1) := by
  unfold polyL shiftLast
  dsimp
  have hsplit : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n - 1 ∉ Finset.Icc 1 (n - 2) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnot]
  have hrest : ∑ i ∈ Finset.Icc 1 (n - 2), (if i = n - 1 then x else P.l i) * z ^ i =
      ∑ i ∈ Finset.Icc 1 (n - 2), P.l i * z ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ n - 1 := by have := (Finset.mem_Icc.mp hi).2; omega
    simp [hne]
  rw [hrest]; simp [add_comm]

lemma polyL_add_polyR_shiftLast {n : ℕ} (hn : 3 ≤ n) (P : RealBinaryProfile n) (x : ℝ)
    (hx0 : 0 ≤ x) (hxW : x ≤ P.l (n - 1) + P.r (n - 1)) (z : ℝ) :
    (P.shiftLast hn x hx0 hxW).polyL z + (P.shiftLast hn x hx0 hxW).polyR z =
      P.polyL z + P.polyR z := by
  unfold polyL polyR shiftLast
  dsimp
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = n - 1
  · subst h; simp; ring
  · simp [h]

/-- Blackburn's Condition (13): every profile admits a size-preserving balanced representative
`(P, ρ)` with `0 < ρ ≤ 1`, `P.polyL ρ = 1`, `P.polyR ρ ≤ 1`, and
`P.l (n - 1) = 0 ∨ P.polyR ρ = 1`. -/
theorem exists_balanced_profile {n : ℕ} (hn : 3 ≤ n) (P_in : RealBinaryProfile n) :
    ∃ (P : RealBinaryProfile n) (ρ : ℝ),
      P.size = P_in.size ∧ 0 < ρ ∧ ρ ≤ 1 ∧ P.polyL ρ = 1 ∧ P.polyR ρ ≤ 1 ∧
      (P.l (n - 1) = 0 ∨ P.polyR ρ = 1) := by
  obtain ⟨P0, ρ0, hsize0, hρ0_pos, hρ0_le1, hL0, hR0⟩ :=
    P_in.exists_oriented_root (by omega)
  have hW_nn : 0 ≤ P0.l (n - 1) + P0.r (n - 1) :=
    add_nonneg (P0.l_nonneg _ (by omega) le_rfl) (P0.r_nonneg _ (by omega) le_rfl)
  let Pz := P0.shiftLast hn 0 le_rfl hW_nn
  obtain ⟨ρ1, hρ1_pos, hρ1_le1, hLz1⟩ := Pz.exists_polyL_root (by omega)
  have hPz_le_P0 : ∀ z : ℝ, 0 ≤ z → Pz.polyL z ≤ P0.polyL z := by
    intro z hz
    have hsplit : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n - 1 ∉ Finset.Icc 1 (n - 2) := by simp only [Finset.mem_Icc]; omega
    have hP0_eq : P0.polyL z =
        (∑ i ∈ Finset.Icc 1 (n - 2), P0.l i * z ^ i) + P0.l (n - 1) * z ^ (n - 1) := by
      unfold polyL
      rw [hsplit, Finset.sum_insert hnot, add_comm]
    rw [P0.polyL_shiftLast hn 0 le_rfl hW_nn z, hP0_eq]
    have hnn : 0 ≤ P0.l (n - 1) * z ^ (n - 1) :=
      mul_nonneg (P0.l_nonneg _ (by omega) le_rfl) (pow_nonneg hz _)
    linarith
  have hρ0_le_ρ1 : ρ0 ≤ ρ1 := by
    by_contra hlt
    have hgt : ρ1 < ρ0 := lt_of_not_ge hlt
    have hstrict := Pz.polyL_strictMono (by omega) hρ1_pos.le hgt
    have hle := hPz_le_P0 ρ0 hρ0_pos.le
    linarith
  by_cases hRz1 : Pz.polyR ρ1 ≤ 1
  · refine ⟨Pz, ρ1, ?_, hρ1_pos, hρ1_le1, hLz1, hRz1, Or.inl ?_⟩
    · rw [P0.size_shiftLast hn 0 le_rfl hW_nn, hsize0]
    · simp [Pz, shiftLast]
  · have hRz1_gt : 1 < Pz.polyR ρ1 := lt_of_not_ge hRz1
    let g : ℝ → ℝ := fun z => P0.polyL z + P0.polyR z
    have hg_cont : Continuous g := P0.continuous_polyL.add P0.continuous_polyR
    have hg0 : g ρ0 ≤ 2 := by dsimp [g]; linarith
    have hg1 : 2 ≤ g ρ1 := by
      dsimp [g]
      rw [← P0.polyL_add_polyR_shiftLast hn 0 le_rfl hW_nn ρ1]
      linarith
    obtain ⟨ρ, hρ_Icc, hρ_eq⟩ :=
      intermediate_value_Icc hρ0_le_ρ1 hg_cont.continuousOn ⟨hg0, hg1⟩
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ0_pos hρ_Icc.1
    have hρ_le1 : ρ ≤ 1 := hρ_Icc.2.trans hρ1_le1
    let baseL := ∑ i ∈ Finset.Icc 1 (n - 2), P0.l i * ρ ^ i
    have hPz_ρ : Pz.polyL ρ = baseL := by
      rw [P0.polyL_shiftLast hn 0 le_rfl hW_nn ρ]; ring
    have hbase_le1 : baseL ≤ 1 := by
      rw [← hPz_ρ, ← hLz1]
      exact Pz.polyL_mono (by omega) hρ_pos.le hρ_Icc.2
    have hP0_ρ : P0.polyL ρ = baseL + P0.l (n - 1) * ρ ^ (n - 1) := by
      unfold polyL
      have hsplit : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n - 1 ∉ Finset.Icc 1 (n - 2) := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot, add_comm]
    have h1_le_P0 : 1 ≤ P0.polyL ρ := by
      rw [← hL0]
      exact P0.polyL_mono (by omega) hρ0_pos.le hρ_Icc.1
    have hpow_pos : 0 < ρ ^ (n - 1) := pow_pos hρ_pos _
    let x := (1 - baseL) / ρ ^ (n - 1)
    have hx0 : 0 ≤ x := div_nonneg (by linarith) hpow_pos.le
    have hx_le_l : x ≤ P0.l (n - 1) := by
      rw [div_le_iff₀ hpow_pos]
      linarith
    have hxW : x ≤ P0.l (n - 1) + P0.r (n - 1) :=
      hx_le_l.trans (le_add_of_nonneg_right (P0.r_nonneg _ (by omega) le_rfl))
    let P := P0.shiftLast hn x hx0 hxW
    have hPL : P.polyL ρ = 1 := by
      rw [P0.polyL_shiftLast hn x hx0 hxW ρ]
      dsimp [x]
      rw [div_mul_cancel₀ _ (ne_of_gt hpow_pos)]
      ring
    have hPR : P.polyR ρ = 1 := by
      have hsum := P0.polyL_add_polyR_shiftLast hn x hx0 hxW ρ
      change P.polyL ρ + P.polyR ρ = g ρ at hsum
      linarith
    refine ⟨P, ρ, ?_, hρ_pos, hρ_le1, hPL, hPR.le, Or.inr hPR⟩
    rw [P0.size_shiftLast hn x hx0 hxW, hsize0]

/-! ### Derivative-free root localization `1 / 2 < ρ ≤ n / (2 * (n - 1))` and Lemma 9 -/

private lemma pow_sub_pow_ge_deriv {n : ℕ} (hn : 1 ≤ n) {z ρ : ℝ}
    (hz : 0 ≤ z) (hzρ : z ≤ ρ) :
    (n : ℝ) * z ^ (n - 1) * (ρ - z) ≤ ρ ^ n - z ^ n := by
  induction' n with m ih
  · omega
  · by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hstep := ih hm1
      have h1 : (m : ℝ) * z ^ (m - 1) * (ρ - z) ≥ 0 :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hz _)) (by linarith)
      have h2 : z * ((m : ℝ) * z ^ (m - 1) * (ρ - z)) ≤ ρ * (ρ ^ m - z ^ m) := by
        calc
          z * ((m : ℝ) * z ^ (m - 1) * (ρ - z))
            ≤ ρ * ((m : ℝ) * z ^ (m - 1) * (ρ - z)) :=
              mul_le_mul_of_nonneg_right hzρ h1
          _ ≤ ρ * (ρ ^ m - z ^ m) :=
              mul_le_mul_of_nonneg_left hstep (hz.trans hzρ)
      have hpow : z * z ^ (m - 1) = z ^ m := by
        have : m = (m - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
        ring
      have hdecomp : ρ ^ (m + 1) - z ^ (m + 1) = ρ * (ρ ^ m - z ^ m) + z ^ m * (ρ - z) := by
        simp only [pow_succ]; ring
      have h3 : z * ((m : ℝ) * z ^ (m - 1) * (ρ - z)) + z ^ m * (ρ - z) =
          ((m + 1 : ℕ) : ℝ) * z ^ m * (ρ - z) := by
        push_cast
        calc
          z * ((m : ℝ) * z ^ (m - 1) * (ρ - z)) + z ^ m * (ρ - z)
            = (m : ℝ) * (z * z ^ (m - 1)) * (ρ - z) + z ^ m * (ρ - z) := by ring
          _ = (m : ℝ) * z ^ m * (ρ - z) + z ^ m * (ρ - z) := by rw [hpow]
          _ = ((m : ℝ) + 1) * z ^ m * (ρ - z) := by ring
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub, ← h3, hdecomp]
      linarith

private lemma one_sub_pow_ge (m : ℕ) {δ : ℝ} (_h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    1 - (m : ℝ) * δ ≤ (1 - δ) ^ m := by
  induction' m with k ih
  · simp
  · push_cast
    rw [pow_succ]
    have h1d : 0 ≤ 1 - δ := by linarith
    calc
      1 - ((k : ℝ) + 1) * δ
        ≤ 1 - ((k : ℝ) + 1) * δ + (k : ℝ) * δ ^ 2 := by
          have : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
          linarith
      _ = (1 - (k : ℝ) * δ) * (1 - δ) := by ring
      _ ≤ (1 - δ) ^ k * (1 - δ) := mul_le_mul_of_nonneg_right ih h1d

/-- Blackburn's Lemma 8 (`arXiv:2611.21913v1`), proved algebraically without calculus:
if `P.size > 0`, `ρ > 0`, `P.polyL ρ = 1`, and `P.polyR ρ ≤ 1`, then
`1 / 2 < ρ ≤ n / (2 * (n - 1))`. -/
theorem root_bounds {n : ℕ} (hn : 3 ≤ n) (P : RealBinaryProfile n) {ρ : ℝ}
    (hsize : 0 < P.size) (hρ_pos : 0 < ρ) (hL : P.polyL ρ = 1) (hR : P.polyR ρ ≤ 1) :
    1 / 2 < ρ ∧ ρ ≤ (n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)) := by
  have hid_ρ := P.one_sub_polyL_mul_one_sub_polyR hn ρ
  rw [hL, sub_self, zero_mul] at hid_ρ
  have h2ρ_eq : 2 * ρ - 1 = P.size * ρ ^ n + P.tail ρ := by linarith
  have htail_nn : 0 ≤ P.tail ρ := P.tail_nonneg hρ_pos.le
  have h2ρ_pos : 0 < 2 * ρ - 1 := by
    have : 0 < P.size * ρ ^ n := mul_pos hsize (pow_pos hρ_pos n)
    linarith
  refine ⟨by linarith, ?_⟩
  have h_for_z : ∀ z : ℝ, 0 < z → z < ρ →
      (2 * ρ - 1) * (n : ℝ) * z ^ (n - 1) ≤ 2 * ρ ^ n := by
    intro z hz0 hzρ
    have hLz : P.polyL z < 1 := by rw [← hL]; exact P.polyL_strictMono (by omega) hz0.le hzρ
    have hRz : P.polyR z ≤ 1 := (P.polyR_mono (by omega) hz0.le hzρ.le).trans hR
    have hprod_nn : 0 ≤ (1 - P.polyL z) * (1 - P.polyR z) :=
      mul_nonneg (by linarith) (by linarith)
    rw [P.one_sub_polyL_mul_one_sub_polyR hn z] at hprod_nn
    have hdiff : P.size * (ρ ^ n - z ^ n) + (P.tail ρ - P.tail z) ≤ 2 * (ρ - z) := by
      linarith
    have htail_diff : P.tail ρ * (ρ ^ n - z ^ n) ≤ ρ ^ n * (P.tail ρ - P.tail z) := by
      unfold tail
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      simp only [tailIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      have hc_nn : 0 ≤ P.l p.1 * P.r p.2 :=
        mul_nonneg (P.l_nonneg p.1 hp.1.1.1 hp.1.1.2) (P.r_nonneg p.2 hp.1.2.1 hp.1.2.2)
      have hk : p.1 + p.2 = (p.1 + p.2 - n) + n := by omega
      have hz_le : z ^ (p.1 + p.2 - n) ≤ ρ ^ (p.1 + p.2 - n) :=
        pow_le_pow_left₀ hz0.le hzρ.le _
      have hpow_in : ρ ^ (p.1 + p.2) * (ρ ^ n - z ^ n) ≤
          ρ ^ n * (ρ ^ (p.1 + p.2) - z ^ (p.1 + p.2)) := by
        conv_lhs => rw [hk, pow_add]
        conv_rhs => rw [hk, pow_add, pow_add]
        have hzn : 0 ≤ ρ ^ n * z ^ n := mul_nonneg (pow_nonneg hρ_pos.le n) (pow_nonneg hz0.le n)
        nlinarith
      calc
        P.l p.1 * P.r p.2 * ρ ^ (p.1 + p.2) * (ρ ^ n - z ^ n)
          = (P.l p.1 * P.r p.2) * (ρ ^ (p.1 + p.2) * (ρ ^ n - z ^ n)) := by ring
        _ ≤ (P.l p.1 * P.r p.2) * (ρ ^ n * (ρ ^ (p.1 + p.2) - z ^ (p.1 + p.2))) :=
            mul_le_mul_of_nonneg_left hpow_in hc_nn
        _ = ρ ^ n * (P.l p.1 * P.r p.2 * ρ ^ (p.1 + p.2) -
            P.l p.1 * P.r p.2 * z ^ (p.1 + p.2)) := by ring
    have hρn_pos : 0 < ρ ^ n := pow_pos hρ_pos n
    have hcomb1 : (2 * ρ - 1) * (ρ ^ n - z ^ n) ≤ 2 * ρ ^ n * (ρ - z) := by
      have hmul := mul_le_mul_of_nonneg_left hdiff hρn_pos.le
      have h1 : (2 * ρ - 1) * (ρ ^ n - z ^ n) =
          P.size * ρ ^ n * (ρ ^ n - z ^ n) + P.tail ρ * (ρ ^ n - z ^ n) := by
        rw [h2ρ_eq]; ring
      have h2 : ρ ^ n * (P.size * (ρ ^ n - z ^ n) + (P.tail ρ - P.tail z)) =
          P.size * ρ ^ n * (ρ ^ n - z ^ n) + ρ ^ n * (P.tail ρ - P.tail z) := by ring
      have h3 : ρ ^ n * (2 * (ρ - z)) = 2 * ρ ^ n * (ρ - z) := by ring
      linarith
    have hderiv := pow_sub_pow_ge_deriv (by omega : 1 ≤ n) hz0.le hzρ.le
    have hcomb2 : (2 * ρ - 1) * ((n : ℝ) * z ^ (n - 1) * (ρ - z)) ≤ 2 * ρ ^ n * (ρ - z) :=
      (mul_le_mul_of_nonneg_left hderiv h2ρ_pos.le).trans hcomb1
    have hsub_pos : 0 < ρ - z := by linarith
    have hrearrange : ((2 * ρ - 1) * (n : ℝ) * z ^ (n - 1)) * (ρ - z) ≤ (2 * ρ ^ n) * (ρ - z) := by
      linarith
    exact le_of_mul_le_mul_right hrearrange hsub_pos
  have h_lin : (2 * ρ - 1) * (n : ℝ) ≤ 2 * ρ := by
    by_contra hgt
    have hgap : 0 < (2 * ρ - 1) * (n : ℝ) - 2 * ρ := by linarith
    let gap := (2 * ρ - 1) * (n : ℝ) - 2 * ρ
    let D := 2 * (2 * ρ - 1) * (n : ℝ) * ((n - 1 : ℕ) : ℝ)
    have hD_pos : 0 < D := by
      dsimp [D]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        have : 1 ≤ n - 1 := by omega
        positivity
      positivity
    let δ := min (1 / 2 : ℝ) (gap / D)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hgap hD_pos)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_gap : δ ≤ gap / D := min_le_right _ _
    let z := ρ * (1 - δ)
    have hz0 : 0 < z := mul_pos hρ_pos (by linarith)
    have hzρ : z < ρ := by dsimp [z]; nlinarith
    have hz_ineq := h_for_z z hz0 hzρ
    have hpow_z : z ^ (n - 1) = ρ ^ (n - 1) * (1 - δ) ^ (n - 1) := by
      dsimp [z]; rw [mul_pow]
    rw [hpow_z] at hz_ineq
    have hρn_split : ρ ^ n = ρ ^ (n - 1) * ρ := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hρn_split] at hz_ineq
    have hρn1_pos : 0 < ρ ^ (n - 1) := pow_pos hρ_pos _
    have hcancel : (2 * ρ - 1) * (n : ℝ) * (1 - δ) ^ (n - 1) ≤ 2 * ρ := by
      have : ((2 * ρ - 1) * (n : ℝ) * (1 - δ) ^ (n - 1)) * ρ ^ (n - 1) ≤
          (2 * ρ) * ρ ^ (n - 1) := by linarith
      exact le_of_mul_le_mul_right this hρn1_pos
    have hbern := one_sub_pow_ge (n - 1) hδ_pos.le (by linarith)
    have hstep1 : (2 * ρ - 1) * (n : ℝ) * (1 - ((n - 1 : ℕ) : ℝ) * δ) ≤ 2 * ρ :=
      (mul_le_mul_of_nonneg_left hbern (by positivity)).trans hcancel
    have hstep2 : (2 * ρ - 1) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * δ ≤ gap / 2 := by
      have hmul := (le_div_iff₀ hD_pos).mp hδ_le_gap
      dsimp [D] at hmul
      linarith
    dsimp [gap] at hstep2
    linarith
  have hdenom_pos : (0 : ℝ) < 2 * ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    positivity
  rw [le_div_iff₀ hdenom_pos]
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hn_cast]
  linarith

/-- Blackburn's Lemma 9 (`arXiv:2611.21913v1`) and boundary range `0 ≤ b ≤ 2 ρ (1 - ρ)`. -/
theorem bVal_bounds_and_tail_quad {n : ℕ} (hn : 3 ≤ n) (P : RealBinaryProfile n) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (_hρ_le1 : ρ ≤ 1) (hL : P.polyL ρ = 1) (hR : P.polyR ρ ≤ 1)
    (hbal : P.l (n - 1) = 0 ∨ P.polyR ρ = 1) :
    0 ≤ P.bVal ρ ∧ P.bVal ρ ≤ 2 * ρ * (1 - ρ) ∧
      ((1 - ρ) / ρ) * P.bVal ρ - (P.bVal ρ) ^ 2 / (4 * ρ ^ 2) ≤ P.tail ρ := by
  have hb_nn : 0 ≤ P.bVal ρ := by
    unfold bVal
    exact mul_nonneg
      (add_nonneg (P.l_nonneg _ (by omega) le_rfl) (P.r_nonneg _ (by omega) le_rfl))
      (pow_nonneg hρ_pos.le n)
  let A : Finset (ℕ × ℕ) := (Finset.Icc 2 (n - 1)).image (fun j => (n - 1, j))
  let B : Finset (ℕ × ℕ) := (Finset.Icc 2 (n - 2)).image (fun i => (i, n - 1))
  have hA_sub : A ⊆ tailIndexSet n := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hjn⟩
    simp only [tailIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  have hB_sub : B ⊆ tailIndexSet n := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi2, hin2⟩
    simp only [tailIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    rcases Finset.mem_image.mp hpA with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hpB with ⟨i, hi, heq⟩
    have hi_ub := (Finset.mem_Icc.mp hi).2
    have h1 : i = n - 1 := (Prod.mk.inj heq).1
    omega
  have hunion_sub : A ∪ B ⊆ tailIndexSet n := Finset.union_subset hA_sub hB_sub
  have htail_ge_AB :
      (∑ p ∈ A, P.l p.1 * P.r p.2 * ρ ^ (p.1 + p.2)) +
      (∑ p ∈ B, P.l p.1 * P.r p.2 * ρ ^ (p.1 + p.2)) ≤ P.tail ρ := by
    rw [← Finset.sum_union hdisj]
    unfold tail
    apply Finset.sum_le_sum_of_subset_of_nonneg hunion_sub
    intro p hp _
    simp only [tailIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    exact mul_nonneg
      (mul_nonneg (P.l_nonneg p.1 hp.1.1.1 hp.1.1.2) (P.r_nonneg p.2 hp.1.2.1 hp.1.2.2))
      (pow_nonneg hρ_pos.le _)
  have hsumA : ∑ p ∈ A, P.l p.1 * P.r p.2 * ρ ^ (p.1 + p.2) =
      P.l (n - 1) * ρ ^ (n - 1) * (P.polyR ρ - ρ) := by
    dsimp [A]
    rw [Finset.sum_image (fun j1 _ j2 _ h => (Prod.mk.inj h).2)]
    have hR_split : P.polyR ρ - ρ = ∑ j ∈ Finset.Icc 2 (n - 1), P.r j * ρ ^ j := by
      unfold polyR
      have hfirst : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hfirst, Finset.sum_insert (by simp), P.r1]; ring
    rw [hR_split, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; rw [pow_add]; ring
  have hL_split : ∑ i ∈ Finset.Icc 2 (n - 2), P.l i * ρ ^ i =
      1 - ρ - P.l (n - 1) * ρ ^ (n - 1) := by
    have hL_eq := hL
    unfold polyL at hL_eq
    have h1 : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 2 (n - 1) = insert (n - 1) (Finset.Icc 2 (n - 2)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n - 1 ∉ Finset.Icc 2 (n - 2) := by simp only [Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp), P.l1, h2, Finset.sum_insert hnot] at hL_eq
    linarith
  have hsumB : ∑ p ∈ B, P.l p.1 * P.r p.2 * ρ ^ (p.1 + p.2) =
      P.r (n - 1) * ρ ^ (n - 1) * (1 - ρ - P.l (n - 1) * ρ ^ (n - 1)) := by
    dsimp [B]
    rw [Finset.sum_image (fun i1 _ i2 _ h => (Prod.mk.inj h).1), ← hL_split, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; rw [pow_add]; ring
  rw [hsumA, hsumB] at htail_ge_AB
  have hR_tail_bound : P.r (n - 1) * ρ ^ (n - 1) ≤ P.polyR ρ - ρ := by
    unfold polyR
    have h1 : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 2 (n - 1) = insert (n - 1) (Finset.Icc 2 (n - 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n - 1 ∉ Finset.Icc 2 (n - 2) := by simp only [Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp), P.r1, h2, Finset.sum_insert hnot]
    have hmid_nn : 0 ≤ ∑ j ∈ Finset.Icc 2 (n - 2), P.r j * ρ ^ j :=
      Finset.sum_nonneg fun j hj =>
        mul_nonneg (P.r_nonneg j (by have := (Finset.mem_Icc.mp hj).1; omega)
          (by have := (Finset.mem_Icc.mp hj).2; omega)) (pow_nonneg hρ_pos.le j)
    linarith
  have hρn_split : ρ ^ n = ρ ^ (n - 1) * ρ := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have h4ρ2_pos : 0 < 4 * ρ ^ 2 := by positivity
  rcases hbal with hl0 | hR1
  · have hb_eq : P.bVal ρ = (P.r (n - 1) * ρ ^ (n - 1)) * ρ := by
      unfold bVal; rw [hl0, hρn_split]; ring
    have hr_le : P.r (n - 1) * ρ ^ (n - 1) ≤ 1 - ρ := by linarith
    have hb_ub : P.bVal ρ ≤ 2 * ρ * (1 - ρ) := by
      rw [hb_eq]
      have h1 : (P.r (n - 1) * ρ ^ (n - 1)) * ρ ≤ (1 - ρ) * ρ :=
        mul_le_mul_of_nonneg_right hr_le hρ_pos.le
      nlinarith
    have hq_le : ((1 - ρ) / ρ) * P.bVal ρ - (P.bVal ρ) ^ 2 / (4 * ρ ^ 2) ≤ P.tail ρ := by
      rw [hl0] at htail_ge_AB
      have h1 : ((1 - ρ) / ρ) * P.bVal ρ = P.r (n - 1) * ρ ^ (n - 1) * (1 - ρ) := by
        rw [hb_eq]; field_simp [hρ_ne]
      have h2 : 0 ≤ (P.bVal ρ) ^ 2 / (4 * ρ ^ 2) := by positivity
      linarith
    exact ⟨hb_nn, hb_ub, hq_le⟩
  · let α := P.l (n - 1) * ρ ^ (n - 1)
    let β := P.r (n - 1) * ρ ^ (n - 1)
    have hα_le : α ≤ 1 - ρ := by
      have hmid_nn : 0 ≤ ∑ i ∈ Finset.Icc 2 (n - 2), P.l i * ρ ^ i :=
        Finset.sum_nonneg fun i hi =>
          mul_nonneg (P.l_nonneg i (by have := (Finset.mem_Icc.mp hi).1; omega)
            (by have := (Finset.mem_Icc.mp hi).2; omega)) (pow_nonneg hρ_pos.le i)
      dsimp [α]; linarith
    have hβ_le : β ≤ 1 - ρ := by dsimp [β]; linarith
    have hb_eq : P.bVal ρ = (α + β) * ρ := by
      unfold bVal; dsimp [α, β]; rw [hρn_split]; ring
    have hb_ub : P.bVal ρ ≤ 2 * ρ * (1 - ρ) := by
      rw [hb_eq]
      have : (α + β) * ρ ≤ (2 * (1 - ρ)) * ρ :=
        mul_le_mul_of_nonneg_right (by linarith) hρ_pos.le
      linarith
    have hq_le : ((1 - ρ) / ρ) * P.bVal ρ - (P.bVal ρ) ^ 2 / (4 * ρ ^ 2) ≤ P.tail ρ := by
      rw [hR1] at htail_ge_AB
      change α * (1 - ρ) + β * (1 - ρ - α) ≤ P.tail ρ at htail_ge_AB
      have h1 : ((1 - ρ) / ρ) * P.bVal ρ = (α + β) * (1 - ρ) := by
        rw [hb_eq]; field_simp [hρ_ne]
      have h2 : (P.bVal ρ) ^ 2 / (4 * ρ ^ 2) = (α + β) ^ 2 / 4 := by
        rw [hb_eq]; field_simp [hρ_ne]
      have hamgm : α * β ≤ (α + β) ^ 2 / 4 := by nlinarith [sq_nonneg (α - β)]
      rw [h1, h2]
      linarith
    exact ⟨hb_nn, hb_ub, hq_le⟩

/-! ### Boundary-aware `K = 3` dyadic matrices and `19 / 32` tail inequality -/

/-- Blackburn's cross-bilinear form `Q(u, w) = u₁ w₂ + u₂ w₁` on `ℝ²`. -/
def qForm (u w : ℝ × ℝ) : ℝ := u.1 * w.2 + u.2 * w.1

/-- `ℓ₁`-norm `|u| = u₁ + u₂` on the non-negative quadrant of `ℝ²`. -/
def vNorm (u : ℝ × ℝ) : ℝ := u.1 + u.2

/-- Level-`i` profile vector `(ℓ_i ρ^i, r_i ρ^i)`. -/
noncomputable def vec {n : ℕ} (P : RealBinaryProfile n) (ρ : ℝ) (i : ℕ) : ℝ × ℝ :=
  (P.l i * ρ ^ i, P.r i * ρ ^ i)

lemma qForm_comm (u w : ℝ × ℝ) : qForm u w = qForm w u := by
  unfold qForm; ring

lemma vNorm_vec_step {n : ℕ} (P : RealBinaryProfile n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {i : ℕ} (hi2 : 2 ≤ i) (hin2 : i ≤ n - 2) :
    ρ * vNorm (P.vec ρ i) ≤ vNorm (P.vec ρ (i + 1)) := by
  unfold vNorm vec
  dsimp
  rw [← add_mul, ← add_mul, P.step (i + 1) (by omega) (by omega)]
  have hsub : ({1, i} : Finset ℕ) ⊆ Finset.Icc 1 (i + 1 - 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_Icc]; omega
  have h1_ne_i : (1 : ℕ) ≠ i := by omega
  have hpair : P.l i + P.r i ≤ ∑ j ∈ Finset.Icc 1 (i + 1 - 1), P.l j * P.r (i + 1 - j) := by
    calc
      P.l i + P.r i
        = P.l 1 * P.r (i + 1 - 1) + P.l i * P.r (i + 1 - i) := by
            have h1 : i + 1 - 1 = i := by omega
            have h2 : i + 1 - i = 1 := by omega
            rw [h1, h2, P.l1, P.r1]; ring
      _ = ∑ j ∈ ({1, i} : Finset ℕ), P.l j * P.r (i + 1 - j) := by
            rw [Finset.sum_pair h1_ne_i]
      _ ≤ ∑ j ∈ Finset.Icc 1 (i + 1 - 1), P.l j * P.r (i + 1 - j) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro j hj _
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
            exact mul_nonneg (P.l_nonneg j hj1 (by omega))
              (P.r_nonneg (i + 1 - j) (by omega) (by omega))
  calc
    ρ * ((P.l i + P.r i) * ρ ^ i)
      = (P.l i + P.r i) * ρ ^ (i + 1) := by rw [pow_succ]; ring
    _ ≤ (∑ j ∈ Finset.Icc 1 (i + 1 - 1), P.l j * P.r (i + 1 - j)) * ρ ^ (i + 1) :=
        mul_le_mul_of_nonneg_right hpair (pow_nonneg hρ _)

lemma vNorm_vec_shift {n : ℕ} (P : RealBinaryProfile n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {i : ℕ} (hi2 : 2 ≤ i) :
    ∀ k : ℕ, i + k ≤ n - 1 → ρ ^ k * vNorm (P.vec ρ i) ≤ vNorm (P.vec ρ (i + k)) := by
  intro k
  induction' k with k ih
  · intro _; simp
  · intro hik
    have hstep := P.vNorm_vec_step hρ (i := i + k) (by omega) (by omega)
    have hprev := ih (by omega)
    have hadd : i + (k + 1) = (i + k) + 1 := by omega
    rw [hadd, pow_succ']
    calc
      ρ * ρ ^ k * vNorm (P.vec ρ i)
        = ρ * (ρ ^ k * vNorm (P.vec ρ i)) := by ring
      _ ≤ ρ * vNorm (P.vec ρ (i + k)) := mul_le_mul_of_nonneg_left hprev hρ
      _ ≤ vNorm (P.vec ρ ((i + k) + 1)) := hstep

end RealBinaryProfile

/-- Interior `K = 3` dyadic matrix (`denom = 128`). -/
def w0_128 : ℕ → ℕ → ℕ
  | 0, 1 => 60
  | 0, 3 => 64
  | 1, 0 => 68
  | 1, 1 => 120
  | 1, 3 => 64
  | 2, 0 => 8
  | 2, 3 => 64
  | 3, 0 => 16
  | 3, 3 => 128
  | _, _ => 0

/-- Boundary `i = 2` dyadic matrix (`denom = 128`, transposed at `i = n - 2`). -/
def w2_128 : ℕ → ℕ → ℕ
  | 0, 1 => 128
  | 1, 0 => 53
  | 1, 1 => 106
  | 2, 0 => 22
  | 2, 1 => 44
  | 3, 0 => 48
  | 3, 1 => 96
  | _, _ => 0

/-- Boundary `i = 3` dyadic matrix (`denom = 128`, transposed at `i = n - 3`). -/
def w3_128 : ℕ → ℕ → ℕ
  | 0, 1 => 65
  | 0, 2 => 22
  | 1, 0 => 62
  | 1, 1 => 102
  | 1, 2 => 44
  | 2, 0 => 4
  | 2, 1 => 8
  | 3, 0 => 48
  | 3, 1 => 96
  | _, _ => 0

/-- Position-dependent `K = 3` dyadic weight matrix `W_i(a, c)` (`denom = 128`). -/
def wMat128 (n i a c : ℕ) : ℕ :=
  if i < 2 ∨ n - 2 < i then 0
  else if i = 2 then w2_128 a c
  else if i = 3 then w3_128 a c
  else if i = n - 3 then w3_128 c a
  else if i = n - 2 then w2_128 c a
  else w0_128 a c

private lemma sum_range4 {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ a ∈ Finset.range 4, f a = f 0 + f 1 + f 2 + f 3 := by
  have h : Finset.range 4 = {0, 1, 2, 3} := by decide
  rw [h]; simp [add_assoc]

private lemma unit_box_w0 (p q : ℕ → ℝ)
    (hp : ∀ a < 4, 0 ≤ p a ∧ p a ≤ 1) (hq : ∀ c < 4, 0 ≤ q c ∧ q c ≤ 1) :
    2432 * (p 0 * (1 - q 0) + (1 - p 0) * q 0) ≤
      ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
        ((w0_128 a c * 2 ^ (6 - (a + c)) : ℕ) : ℝ) *
          (p a * (1 - q c) + (1 - p a) * q c) := by
  simp only [sum_range4, w0_128]
  push_cast
  have hp0 := hp 0 (by omega); have hp1 := hp 1 (by omega)
  have hp2 := hp 2 (by omega); have hp3 := hp 3 (by omega)
  have hq0 := hq 0 (by omega); have hq1 := hq 1 (by omega)
  have hq3 := hq 3 (by omega)
  let f10 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun x1 x2 x3 y1 y3 =>
    3840 * x1 * (1 - y1) + 512 * x1 * (1 - y3) + 256 * x2 * (1 - y3) + 256 * x3 * (1 - y3)
  have hf10_nn : ∀ x1 x2 x3 y1 y3 : ℝ,
      0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → y1 ≤ 1 → y3 ≤ 1 → 0 ≤ f10 x1 x2 x3 y1 y3 := by
    intro x1 x2 x3 y1 y3 hx1 hx2 hx3 hy1 hy3
    dsimp [f10]
    nlinarith [mul_nonneg hx1 (sub_nonneg.mpr hy1), mul_nonneg hx1 (sub_nonneg.mpr hy3),
      mul_nonneg hx2 (sub_nonneg.mpr hy3), mul_nonneg hx3 (sub_nonneg.mpr hy3)]
  have h10 : 0 ≤ f10 (p 1) (p 2) (p 3) (q 1) (q 3) :=
    hf10_nn _ _ _ _ _ hp1.1 hp2.1 hp3.1 hq1.2 hq3.2
  have h01 : 0 ≤ f10 (1 - p 1) (1 - p 2) (1 - p 3) (1 - q 1) (1 - q 3) :=
    hf10_nn _ _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  let f00 : ℝ := 1920 * q 1 + 512 * q 3 + 2176 * p 1 + 128 * p 2 + 128 * p 3 +
    1920 * (p 1 * (1 - q 1) + (1 - p 1) * q 1) +
    256 * (p 1 * (1 - q 3) + (1 - p 1) * q 3) +
    128 * (p 2 * (1 - q 3) + (1 - p 2) * q 3) +
    128 * (p 3 * (1 - q 3) + (1 - p 3) * q 3)
  let f11 : ℝ := 1920 * (1 - q 1) + 512 * (1 - q 3) +
    2176 * (1 - p 1) + 128 * (1 - p 2) + 128 * (1 - p 3) +
    1920 * (p 1 * (1 - q 1) + (1 - p 1) * q 1) +
    256 * (p 1 * (1 - q 3) + (1 - p 1) * q 3) +
    128 * (p 2 * (1 - q 3) + (1 - p 2) * q 3) +
    128 * (p 3 * (1 - q 3) + (1 - p 3) * q 3)
  have hf00 : 0 ≤ f00 := by
    dsimp [f00]
    nlinarith [mul_nonneg hp1.1 (sub_nonneg.mpr hq1.2), mul_nonneg (sub_nonneg.mpr hp1.2) hq1.1,
      mul_nonneg hp1.1 (sub_nonneg.mpr hq3.2), mul_nonneg (sub_nonneg.mpr hp1.2) hq3.1,
      mul_nonneg hp2.1 (sub_nonneg.mpr hq3.2), mul_nonneg (sub_nonneg.mpr hp2.2) hq3.1,
      mul_nonneg hp3.1 (sub_nonneg.mpr hq3.2), mul_nonneg (sub_nonneg.mpr hp3.2) hq3.1]
  have hf11 : 0 ≤ f11 := by
    dsimp [f11]
    nlinarith [mul_nonneg hp1.1 (sub_nonneg.mpr hq1.2), mul_nonneg (sub_nonneg.mpr hp1.2) hq1.1,
      mul_nonneg hp1.1 (sub_nonneg.mpr hq3.2), mul_nonneg (sub_nonneg.mpr hp1.2) hq3.1,
      mul_nonneg hp2.1 (sub_nonneg.mpr hq3.2), mul_nonneg (sub_nonneg.mpr hp2.2) hq3.1,
      mul_nonneg hp3.1 (sub_nonneg.mpr hq3.2), mul_nonneg (sub_nonneg.mpr hp3.2) hq3.1]
  have hid : ((0 * 64) * (p 0 * (1 - q 0) + (1 - p 0) * q 0) +
      (60 * 32) * (p 0 * (1 - q 1) + (1 - p 0) * q 1) +
      (0 * 16) * (p 0 * (1 - q 2) + (1 - p 0) * q 2) +
      (64 * 8) * (p 0 * (1 - q 3) + (1 - p 0) * q 3) +
      ((68 * 32) * (p 1 * (1 - q 0) + (1 - p 1) * q 0) +
       (120 * 16) * (p 1 * (1 - q 1) + (1 - p 1) * q 1) +
       (0 * 8) * (p 1 * (1 - q 2) + (1 - p 1) * q 2) +
       (64 * 4) * (p 1 * (1 - q 3) + (1 - p 1) * q 3)) +
      ((8 * 16) * (p 2 * (1 - q 0) + (1 - p 2) * q 0) +
       (0 * 8) * (p 2 * (1 - q 1) + (1 - p 2) * q 1) +
       (0 * 4) * (p 2 * (1 - q 2) + (1 - p 2) * q 2) +
       (64 * 2) * (p 2 * (1 - q 3) + (1 - p 2) * q 3)) +
      ((16 * 8) * (p 3 * (1 - q 0) + (1 - p 3) * q 0) +
       (0 * 4) * (p 3 * (1 - q 1) + (1 - p 3) * q 1) +
       (0 * 2) * (p 3 * (1 - q 2) + (1 - p 3) * q 2) +
       (128 * 1) * (p 3 * (1 - q 3) + (1 - p 3) * q 3))) -
      2432 * (p 0 * (1 - q 0) + (1 - p 0) * q 0) =
      p 0 * q 0 * f11 + p 0 * (1 - q 0) * f10 (p 1) (p 2) (p 3) (q 1) (q 3) +
      (1 - p 0) * q 0 * f10 (1 - p 1) (1 - p 2) (1 - p 3) (1 - q 1) (1 - q 3) +
      (1 - p 0) * (1 - q 0) * f00 := by
    dsimp [f10, f00, f11]; ring
  have hcomb : 0 ≤ p 0 * q 0 * f11 + p 0 * (1 - q 0) * f10 (p 1) (p 2) (p 3) (q 1) (q 3) +
      (1 - p 0) * q 0 * f10 (1 - p 1) (1 - p 2) (1 - p 3) (1 - q 1) (1 - q 3) +
      (1 - p 0) * (1 - q 0) * f00 := by
    have t1 : 0 ≤ p 0 * q 0 * f11 :=
      mul_nonneg (mul_nonneg hp0.1 hq0.1) hf11
    have t2 : 0 ≤ p 0 * (1 - q 0) * f10 (p 1) (p 2) (p 3) (q 1) (q 3) :=
      mul_nonneg (mul_nonneg hp0.1 (sub_nonneg.mpr hq0.2)) h10
    have t3 : 0 ≤ (1 - p 0) * q 0 * f10 (1 - p 1) (1 - p 2) (1 - p 3) (1 - q 1) (1 - q 3) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hp0.2) hq0.1) h01
    have t4 : 0 ≤ (1 - p 0) * (1 - q 0) * f00 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hp0.2) (sub_nonneg.mpr hq0.2)) hf00
    linarith
  norm_num at hid ⊢
  linarith

private lemma unit_box_w2 (p q : ℕ → ℝ)
    (hp : ∀ a < 4, 0 ≤ p a ∧ p a ≤ 1) (hq : ∀ c < 4, 0 ≤ q c ∧ q c ≤ 1) :
    2432 * (p 0 * (1 - q 0) + (1 - p 0) * q 0) ≤
      ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
        ((w2_128 a c * 2 ^ (6 - (a + c)) : ℕ) : ℝ) *
          (p a * (1 - q c) + (1 - p a) * q c) := by
  simp only [sum_range4, w2_128]
  push_cast
  have hp0 := hp 0 (by omega); have hp1 := hp 1 (by omega)
  have hp2 := hp 2 (by omega); have hp3 := hp 3 (by omega)
  have hq0 := hq 0 (by omega); have hq1 := hq 1 (by omega)
  let f10 : ℝ → ℝ → ℝ → ℝ → ℝ := fun x1 x2 x3 y1 =>
    (1664 + 3392 * x1 + 704 * x2 + 768 * x3) * (1 - y1)
  have hf10_nn : ∀ x1 x2 x3 y1 : ℝ,
      0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → y1 ≤ 1 → 0 ≤ f10 x1 x2 x3 y1 := by
    intro x1 x2 x3 y1 hx1 hx2 hx3 hy1
    dsimp [f10]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr hy1)
  have h10 : 0 ≤ f10 (p 1) (p 2) (p 3) (q 1) := hf10_nn _ _ _ _ hp1.1 hp2.1 hp3.1 hq1.2
  have h01 : 0 ≤ f10 (1 - p 1) (1 - p 2) (1 - p 3) (1 - q 1) :=
    hf10_nn _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)
  let f00 : ℝ := 4096 * q 1 + 1696 * p 1 + 352 * p 2 + 384 * p 3 +
    1696 * (p 1 * (1 - q 1) + (1 - p 1) * q 1) +
    352 * (p 2 * (1 - q 1) + (1 - p 2) * q 1) +
    384 * (p 3 * (1 - q 1) + (1 - p 3) * q 1)
  let f11 : ℝ := 4096 * (1 - q 1) + 1696 * (1 - p 1) + 352 * (1 - p 2) + 384 * (1 - p 3) +
    1696 * (p 1 * (1 - q 1) + (1 - p 1) * q 1) +
    352 * (p 2 * (1 - q 1) + (1 - p 2) * q 1) +
    384 * (p 3 * (1 - q 1) + (1 - p 3) * q 1)
  have hf00 : 0 ≤ f00 := by
    dsimp [f00]
    nlinarith [mul_nonneg hp1.1 (sub_nonneg.mpr hq1.2), mul_nonneg (sub_nonneg.mpr hp1.2) hq1.1,
      mul_nonneg hp2.1 (sub_nonneg.mpr hq1.2), mul_nonneg (sub_nonneg.mpr hp2.2) hq1.1,
      mul_nonneg hp3.1 (sub_nonneg.mpr hq1.2), mul_nonneg (sub_nonneg.mpr hp3.2) hq1.1]
  have hf11 : 0 ≤ f11 := by
    dsimp [f11]
    nlinarith [mul_nonneg hp1.1 (sub_nonneg.mpr hq1.2), mul_nonneg (sub_nonneg.mpr hp1.2) hq1.1,
      mul_nonneg hp2.1 (sub_nonneg.mpr hq1.2), mul_nonneg (sub_nonneg.mpr hp2.2) hq1.1,
      mul_nonneg hp3.1 (sub_nonneg.mpr hq1.2), mul_nonneg (sub_nonneg.mpr hp3.2) hq1.1]
  have hid : ((0 * 64) * (p 0 * (1 - q 0) + (1 - p 0) * q 0) +
      (128 * 32) * (p 0 * (1 - q 1) + (1 - p 0) * q 1) +
      (0 * 16) * (p 0 * (1 - q 2) + (1 - p 0) * q 2) +
      (0 * 8) * (p 0 * (1 - q 3) + (1 - p 0) * q 3) +
      ((53 * 32) * (p 1 * (1 - q 0) + (1 - p 1) * q 0) +
       (106 * 16) * (p 1 * (1 - q 1) + (1 - p 1) * q 1) +
       (0 * 8) * (p 1 * (1 - q 2) + (1 - p 1) * q 2) +
       (0 * 4) * (p 1 * (1 - q 3) + (1 - p 1) * q 3)) +
      ((22 * 16) * (p 2 * (1 - q 0) + (1 - p 2) * q 0) +
       (44 * 8) * (p 2 * (1 - q 1) + (1 - p 2) * q 1) +
       (0 * 4) * (p 2 * (1 - q 2) + (1 - p 2) * q 2) +
       (0 * 2) * (p 2 * (1 - q 3) + (1 - p 2) * q 3)) +
      ((48 * 8) * (p 3 * (1 - q 0) + (1 - p 3) * q 0) +
       (96 * 4) * (p 3 * (1 - q 1) + (1 - p 3) * q 1) +
       (0 * 2) * (p 3 * (1 - q 2) + (1 - p 3) * q 2) +
       (0 * 1) * (p 3 * (1 - q 3) + (1 - p 3) * q 3))) -
      2432 * (p 0 * (1 - q 0) + (1 - p 0) * q 0) =
      p 0 * q 0 * f11 + p 0 * (1 - q 0) * f10 (p 1) (p 2) (p 3) (q 1) +
      (1 - p 0) * q 0 * f10 (1 - p 1) (1 - p 2) (1 - p 3) (1 - q 1) +
      (1 - p 0) * (1 - q 0) * f00 := by
    dsimp [f10, f00, f11]; ring
  have hcomb : 0 ≤ p 0 * q 0 * f11 + p 0 * (1 - q 0) * f10 (p 1) (p 2) (p 3) (q 1) +
      (1 - p 0) * q 0 * f10 (1 - p 1) (1 - p 2) (1 - p 3) (1 - q 1) +
      (1 - p 0) * (1 - q 0) * f00 := by
    have t1 : 0 ≤ p 0 * q 0 * f11 := mul_nonneg (mul_nonneg hp0.1 hq0.1) hf11
    have t2 : 0 ≤ p 0 * (1 - q 0) * f10 (p 1) (p 2) (p 3) (q 1) :=
      mul_nonneg (mul_nonneg hp0.1 (sub_nonneg.mpr hq0.2)) h10
    have t3 : 0 ≤ (1 - p 0) * q 0 * f10 (1 - p 1) (1 - p 2) (1 - p 3) (1 - q 1) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hp0.2) hq0.1) h01
    have t4 : 0 ≤ (1 - p 0) * (1 - q 0) * f00 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hp0.2) (sub_nonneg.mpr hq0.2)) hf00
    linarith
  norm_num at hid ⊢
  linarith

private lemma unit_box_w3 (p q : ℕ → ℝ)
    (hp : ∀ a < 4, 0 ≤ p a ∧ p a ≤ 1) (hq : ∀ c < 4, 0 ≤ q c ∧ q c ≤ 1) :
    2432 * (p 0 * (1 - q 0) + (1 - p 0) * q 0) ≤
      ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
        ((w3_128 a c * 2 ^ (6 - (a + c)) : ℕ) : ℝ) *
          (p a * (1 - q c) + (1 - p a) * q c) := by
  simp only [sum_range4, w3_128]
  push_cast
  have hp0 := hp 0 (by omega); have hp1 := hp 1 (by omega)
  have hp2 := hp 2 (by omega); have hp3 := hp 3 (by omega)
  have hq0 := hq 0 (by omega); have hq1 := hq 1 (by omega)
  have hq2 := hq 2 (by omega)
  let f10 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun x1 x2 x3 y1 y2 =>
    3264 * x1 * (1 - y1) + 704 * x1 * (1 - y2) + 128 * x2 * (1 - y1) + 768 * x3 * (1 - y1)
  have hf10_nn : ∀ x1 x2 x3 y1 y2 : ℝ,
      0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → y1 ≤ 1 → y2 ≤ 1 → 0 ≤ f10 x1 x2 x3 y1 y2 := by
    intro x1 x2 x3 y1 y2 hx1 hx2 hx3 hy1 hy2
    dsimp [f10]
    nlinarith [mul_nonneg hx1 (sub_nonneg.mpr hy1), mul_nonneg hx1 (sub_nonneg.mpr hy2),
      mul_nonneg hx2 (sub_nonneg.mpr hy1), mul_nonneg hx3 (sub_nonneg.mpr hy1)]
  have h10 : 0 ≤ f10 (p 1) (p 2) (p 3) (q 1) (q 2) :=
    hf10_nn _ _ _ _ _ hp1.1 hp2.1 hp3.1 hq1.2 hq2.2
  have h01 : 0 ≤ f10 (1 - p 1) (1 - p 2) (1 - p 3) (1 - q 1) (1 - q 2) :=
    hf10_nn _ _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  let f00 : ℝ := 2080 * q 1 + 352 * q 2 + 1984 * p 1 + 64 * p 2 + 384 * p 3 +
    1632 * (p 1 * (1 - q 1) + (1 - p 1) * q 1) +
    352 * (p 1 * (1 - q 2) + (1 - p 1) * q 2) +
    64 * (p 2 * (1 - q 1) + (1 - p 2) * q 1) +
    384 * (p 3 * (1 - q 1) + (1 - p 3) * q 1)
  let f11 : ℝ := 2080 * (1 - q 1) + 352 * (1 - q 2) +
    1984 * (1 - p 1) + 64 * (1 - p 2) + 384 * (1 - p 3) +
    1632 * (p 1 * (1 - q 1) + (1 - p 1) * q 1) +
    352 * (p 1 * (1 - q 2) + (1 - p 1) * q 2) +
    64 * (p 2 * (1 - q 1) + (1 - p 2) * q 1) +
    384 * (p 3 * (1 - q 1) + (1 - p 3) * q 1)
  have hf00 : 0 ≤ f00 := by
    dsimp [f00]
    nlinarith [mul_nonneg hp1.1 (sub_nonneg.mpr hq1.2), mul_nonneg (sub_nonneg.mpr hp1.2) hq1.1,
      mul_nonneg hp1.1 (sub_nonneg.mpr hq2.2), mul_nonneg (sub_nonneg.mpr hp1.2) hq2.1,
      mul_nonneg hp2.1 (sub_nonneg.mpr hq1.2), mul_nonneg (sub_nonneg.mpr hp2.2) hq1.1,
      mul_nonneg hp3.1 (sub_nonneg.mpr hq1.2), mul_nonneg (sub_nonneg.mpr hp3.2) hq1.1]
  have hf11 : 0 ≤ f11 := by
    dsimp [f11]
    nlinarith [mul_nonneg hp1.1 (sub_nonneg.mpr hq1.2), mul_nonneg (sub_nonneg.mpr hp1.2) hq1.1,
      mul_nonneg hp1.1 (sub_nonneg.mpr hq2.2), mul_nonneg (sub_nonneg.mpr hp1.2) hq2.1,
      mul_nonneg hp2.1 (sub_nonneg.mpr hq1.2), mul_nonneg (sub_nonneg.mpr hp2.2) hq1.1,
      mul_nonneg hp3.1 (sub_nonneg.mpr hq1.2), mul_nonneg (sub_nonneg.mpr hp3.2) hq1.1]
  have hid : ((0 * 64) * (p 0 * (1 - q 0) + (1 - p 0) * q 0) +
      (65 * 32) * (p 0 * (1 - q 1) + (1 - p 0) * q 1) +
      (22 * 16) * (p 0 * (1 - q 2) + (1 - p 0) * q 2) +
      (0 * 8) * (p 0 * (1 - q 3) + (1 - p 0) * q 3) +
      ((62 * 32) * (p 1 * (1 - q 0) + (1 - p 1) * q 0) +
       (102 * 16) * (p 1 * (1 - q 1) + (1 - p 1) * q 1) +
       (44 * 8) * (p 1 * (1 - q 2) + (1 - p 1) * q 2) +
       (0 * 4) * (p 1 * (1 - q 3) + (1 - p 1) * q 3)) +
      ((4 * 16) * (p 2 * (1 - q 0) + (1 - p 2) * q 0) +
       (8 * 8) * (p 2 * (1 - q 1) + (1 - p 2) * q 1) +
       (0 * 4) * (p 2 * (1 - q 2) + (1 - p 2) * q 2) +
       (0 * 2) * (p 2 * (1 - q 3) + (1 - p 2) * q 3)) +
      ((48 * 8) * (p 3 * (1 - q 0) + (1 - p 3) * q 0) +
       (96 * 4) * (p 3 * (1 - q 1) + (1 - p 3) * q 1) +
       (0 * 2) * (p 3 * (1 - q 2) + (1 - p 3) * q 2) +
       (0 * 1) * (p 3 * (1 - q 3) + (1 - p 3) * q 3))) -
      2432 * (p 0 * (1 - q 0) + (1 - p 0) * q 0) =
      p 0 * q 0 * f11 + p 0 * (1 - q 0) * f10 (p 1) (p 2) (p 3) (q 1) (q 2) +
      (1 - p 0) * q 0 * f10 (1 - p 1) (1 - p 2) (1 - p 3) (1 - q 1) (1 - q 2) +
      (1 - p 0) * (1 - q 0) * f00 := by
    dsimp [f10, f00, f11]; ring
  have hcomb : 0 ≤ p 0 * q 0 * f11 + p 0 * (1 - q 0) * f10 (p 1) (p 2) (p 3) (q 1) (q 2) +
      (1 - p 0) * q 0 * f10 (1 - p 1) (1 - p 2) (1 - p 3) (1 - q 1) (1 - q 2) +
      (1 - p 0) * (1 - q 0) * f00 := by
    have t1 : 0 ≤ p 0 * q 0 * f11 := mul_nonneg (mul_nonneg hp0.1 hq0.1) hf11
    have t2 : 0 ≤ p 0 * (1 - q 0) * f10 (p 1) (p 2) (p 3) (q 1) (q 2) :=
      mul_nonneg (mul_nonneg hp0.1 (sub_nonneg.mpr hq0.2)) h10
    have t3 : 0 ≤ (1 - p 0) * q 0 * f10 (1 - p 1) (1 - p 2) (1 - p 3) (1 - q 1) (1 - q 2) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hp0.2) hq0.1) h01
    have t4 : 0 ≤ (1 - p 0) * (1 - q 0) * f00 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hp0.2) (sub_nonneg.mpr hq0.2)) hf00
    linarith
  norm_num at hid ⊢
  linarith

private lemma ray_bound_of_unit_box (W : ℕ → ℕ → ℕ)
    (hW00 : W 0 0 = 0)
    (hunit : ∀ p q : ℕ → ℝ,
      (∀ a < 4, 0 ≤ p a ∧ p a ≤ 1) → (∀ c < 4, 0 ≤ q c ∧ q c ≤ 1) →
      2432 * (p 0 * (1 - q 0) + (1 - p 0) * q 0) ≤
        ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
          ((W a c * 2 ^ (6 - (a + c)) : ℕ) : ℝ) * (p a * (1 - q c) + (1 - p a) * q c))
    {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) (u w : ℕ → ℝ × ℝ)
    (hu_nn : ∀ a < 4, (∀ c < 4, W a c = 0) ∨ (0 ≤ (u a).1 ∧ 0 ≤ (u a).2))
    (hw_nn : ∀ c < 4, (∀ a < 4, W a c = 0) ∨ (0 ≤ (w c).1 ∧ 0 ≤ (w c).2))
    (hu0_nn : 0 ≤ (u 0).1 ∧ 0 ≤ (u 0).2)
    (hw0_nn : 0 ≤ (w 0).1 ∧ 0 ≤ (w 0).2)
    (hu_step : ∀ a < 4, ∀ c < 4, W a c ≠ 0 →
      ρ ^ a * RealBinaryProfile.vNorm (u 0) ≤ RealBinaryProfile.vNorm (u a))
    (hw_step : ∀ a < 4, ∀ c < 4, W a c ≠ 0 →
      ρ ^ c * RealBinaryProfile.vNorm (w 0) ≤ RealBinaryProfile.vNorm (w c)) :
    (76 : ℝ) * ρ * RealBinaryProfile.qForm (u 0) (w 0) ≤
      ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
        (W a c : ℝ) * RealBinaryProfile.qForm (u a) (w c) := by
  have hρ_pos : 0 < ρ := by linarith
  have hsum_nn : 0 ≤ ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
      (W a c : ℝ) * RealBinaryProfile.qForm (u a) (w c) := by
    apply Finset.sum_nonneg; intro a ha
    apply Finset.sum_nonneg; intro c hc
    by_cases hw0 : W a c = 0
    · simp [hw0]
    · have ha4 := Finset.mem_range.mp ha
      have hc4 := Finset.mem_range.mp hc
      rcases hu_nn a ha4 with hall | hua
      · exact False.elim (hw0 (hall c hc4))
      · rcases hw_nn c hc4 with hall' | hwc
        · exact False.elim (hw0 (hall' a ha4))
        · unfold RealBinaryProfile.qForm
          exact mul_nonneg (Nat.cast_nonneg _)
            (add_nonneg (mul_nonneg hua.1 hwc.2) (mul_nonneg hua.2 hwc.1))
  by_cases hu0_z : RealBinaryProfile.vNorm (u 0) ≤ 0
  · have hu0_eq : (u 0).1 = 0 ∧ (u 0).2 = 0 := by
      unfold RealBinaryProfile.vNorm at hu0_z
      exact ⟨by linarith [hu0_nn.1, hu0_nn.2], by linarith [hu0_nn.1, hu0_nn.2]⟩
    have hq0 : RealBinaryProfile.qForm (u 0) (w 0) = 0 := by
      unfold RealBinaryProfile.qForm; rw [hu0_eq.1, hu0_eq.2]; ring
    rw [hq0]; linarith
  by_cases hw0_z : RealBinaryProfile.vNorm (w 0) ≤ 0
  · have hw0_eq : (w 0).1 = 0 ∧ (w 0).2 = 0 := by
      unfold RealBinaryProfile.vNorm at hw0_z
      exact ⟨by linarith [hw0_nn.1, hw0_nn.2], by linarith [hw0_nn.1, hw0_nn.2]⟩
    have hq0 : RealBinaryProfile.qForm (u 0) (w 0) = 0 := by
      unfold RealBinaryProfile.qForm; rw [hw0_eq.1, hw0_eq.2]; ring
    rw [hq0]; linarith
  have hu0_pos : 0 < RealBinaryProfile.vNorm (u 0) := lt_of_not_ge hu0_z
  have hw0_pos : 0 < RealBinaryProfile.vNorm (w 0) := lt_of_not_ge hw0_z
  let p : ℕ → ℝ := fun a =>
    if 0 ≤ (u a).1 ∧ 0 ≤ (u a).2 ∧ 0 < RealBinaryProfile.vNorm (u a) then
      (u a).1 / RealBinaryProfile.vNorm (u a)
    else 0
  let q : ℕ → ℝ := fun c =>
    if 0 ≤ (w c).1 ∧ 0 ≤ (w c).2 ∧ 0 < RealBinaryProfile.vNorm (w c) then
      (w c).1 / RealBinaryProfile.vNorm (w c)
    else 0
  have hp_box : ∀ a < 4, 0 ≤ p a ∧ p a ≤ 1 := by
    intro a _
    dsimp [p]
    split_ifs with h
    · refine ⟨div_nonneg h.1 h.2.2.le, (div_le_one h.2.2).mpr ?_⟩
      unfold RealBinaryProfile.vNorm; linarith [h.2.1]
    · exact ⟨le_rfl, by norm_num⟩
  have hq_box : ∀ c < 4, 0 ≤ q c ∧ q c ≤ 1 := by
    intro c _
    dsimp [q]
    split_ifs with h
    · refine ⟨div_nonneg h.1 h.2.2.le, (div_le_one h.2.2).mpr ?_⟩
      unfold RealBinaryProfile.vNorm; linarith [h.2.1]
    · exact ⟨le_rfl, by norm_num⟩
  have hU := hunit p q hp_box hq_box
  let S := ρ * RealBinaryProfile.vNorm (u 0) * RealBinaryProfile.vNorm (w 0)
  have hS_pos : 0 < S := mul_pos (mul_pos hρ_pos hu0_pos) hw0_pos
  have hp0_val : p 0 = (u 0).1 / RealBinaryProfile.vNorm (u 0) := by
    dsimp [p]; split_ifs with h
    · rfl
    · exact False.elim (h ⟨hu0_nn.1, hu0_nn.2, hu0_pos⟩)
  have hq0_val : q 0 = (w 0).1 / RealBinaryProfile.vNorm (w 0) := by
    dsimp [q]; split_ifs with h
    · rfl
    · exact False.elim (h ⟨hw0_nn.1, hw0_nn.2, hw0_pos⟩)
  have h0_id : S * (p 0 * (1 - q 0) + (1 - p 0) * q 0) =
      ρ * RealBinaryProfile.qForm (u 0) (w 0) := by
    rw [hp0_val, hq0_val]
    dsimp [S]
    unfold RealBinaryProfile.qForm RealBinaryProfile.vNorm at hu0_pos hw0_pos ⊢
    have hnu : (u 0).1 + (u 0).2 ≠ 0 := ne_of_gt hu0_pos
    have hnw : (w 0).1 + (w 0).2 ≠ 0 := ne_of_gt hw0_pos
    field_simp [hnu, hnw]
    ring
  have hterm_le : ∀ a ∈ Finset.range 4, ∀ c ∈ Finset.range 4,
      (S / 32) * (((W a c * 2 ^ (6 - (a + c)) : ℕ) : ℝ) *
        (p a * (1 - q c) + (1 - p a) * q c)) ≤
      (W a c : ℝ) * RealBinaryProfile.qForm (u a) (w c) := by
    intro a ha c hc
    by_cases hwz : W a c = 0
    · simp [hwz]
    · have ha4 := Finset.mem_range.mp ha
      have hc4 := Finset.mem_range.mp hc
      have hac_pos : 1 ≤ a + c := by
        by_contra h0
        have ha0 : a = 0 := by omega
        have hc0 : c = 0 := by omega
        subst ha0 hc0
        exact hwz hW00
      have hac_le6 : a + c ≤ 6 := by omega
      have hua_nn : 0 ≤ (u a).1 ∧ 0 ≤ (u a).2 := by
        rcases hu_nn a ha4 with hall | h
        · exact False.elim (hwz (hall c hc4))
        · exact h
      have hwc_nn : 0 ≤ (w c).1 ∧ 0 ≤ (w c).2 := by
        rcases hw_nn c hc4 with hall | h
        · exact False.elim (hwz (hall a ha4))
        · exact h
      have hua_ge := hu_step a ha4 c hc4 hwz
      have hwc_ge := hw_step a ha4 c hc4 hwz
      have hua_pos : 0 < RealBinaryProfile.vNorm (u a) :=
        lt_of_lt_of_le (mul_pos (pow_pos hρ_pos a) hu0_pos) hua_ge
      have hwc_pos : 0 < RealBinaryProfile.vNorm (w c) :=
        lt_of_lt_of_le (mul_pos (pow_pos hρ_pos c) hw0_pos) hwc_ge
      have hpa : p a = (u a).1 / RealBinaryProfile.vNorm (u a) := by
        dsimp [p]; split_ifs with h
        · rfl
        · exact False.elim (h ⟨hua_nn.1, hua_nn.2, hua_pos⟩)
      have hqc : q c = (w c).1 / RealBinaryProfile.vNorm (w c) := by
        dsimp [q]; split_ifs with h
        · rfl
        · exact False.elim (h ⟨hwc_nn.1, hwc_nn.2, hwc_pos⟩)
      have hq_eq : RealBinaryProfile.qForm (u a) (w c) =
          RealBinaryProfile.vNorm (u a) * RealBinaryProfile.vNorm (w c) *
            (p a * (1 - q c) + (1 - p a) * q c) := by
        rw [hpa, hqc]
        unfold RealBinaryProfile.qForm RealBinaryProfile.vNorm at hua_pos hwc_pos ⊢
        have hnu : (u a).1 + (u a).2 ≠ 0 := ne_of_gt hua_pos
        have hnw : (w c).1 + (w c).2 ≠ 0 := ne_of_gt hwc_pos
        field_simp [hnu, hnw]
        ring
      have hbox_nn : 0 ≤ p a * (1 - q c) + (1 - p a) * q c := by
        have hpa_b := hp_box a ha4
        have hqc_b := hq_box c hc4
        nlinarith [mul_nonneg hpa_b.1 (sub_nonneg.mpr hqc_b.2),
          mul_nonneg (sub_nonneg.mpr hpa_b.2) hqc_b.1]
      have hpow_dyadic : ((2 ^ (6 - (a + c)) : ℕ) : ℝ) / 32 * ρ ≤ ρ ^ (a + c) := by
        have h1 : ((2 ^ (6 - (a + c)) : ℕ) : ℝ) / 32 = (1 / 2 : ℝ) ^ (a + c - 1) := by
          have hexp : (6 - (a + c)) + (a + c - 1) = 5 := by omega
          have h32 : (32 : ℝ) = (2 : ℝ) ^ (6 - (a + c)) * (2 : ℝ) ^ (a + c - 1) := by
            rw [← pow_add, hexp]; norm_num
          push_cast
          rw [h32, div_mul_eq_div_div, div_self (by positivity), one_div_pow]
        rw [h1]
        have h2 : (1 / 2 : ℝ) ^ (a + c - 1) ≤ ρ ^ (a + c - 1) :=
          pow_le_pow_left₀ (by norm_num) hρ _
        calc
          (1 / 2 : ℝ) ^ (a + c - 1) * ρ ≤ ρ ^ (a + c - 1) * ρ :=
            mul_le_mul_of_nonneg_right h2 hρ_pos.le
          _ = ρ ^ (a + c) := by
            rw [← pow_succ]; congr 1; omega
      have hnorm_prod :
          ((2 ^ (6 - (a + c)) : ℕ) : ℝ) / 32 * S ≤
          RealBinaryProfile.vNorm (u a) * RealBinaryProfile.vNorm (w c) := by
        calc
          ((2 ^ (6 - (a + c)) : ℕ) : ℝ) / 32 * S
            = (((2 ^ (6 - (a + c)) : ℕ) : ℝ) / 32 * ρ) *
                (RealBinaryProfile.vNorm (u 0) * RealBinaryProfile.vNorm (w 0)) := by
                  dsimp [S]; ring
          _ ≤ ρ ^ (a + c) * (RealBinaryProfile.vNorm (u 0) * RealBinaryProfile.vNorm (w 0)) :=
              mul_le_mul_of_nonneg_right hpow_dyadic
                (mul_nonneg hu0_pos.le hw0_pos.le)
          _ = (ρ ^ a * RealBinaryProfile.vNorm (u 0)) *
                (ρ ^ c * RealBinaryProfile.vNorm (w 0)) := by rw [pow_add]; ring
          _ ≤ RealBinaryProfile.vNorm (u a) * RealBinaryProfile.vNorm (w c) :=
              mul_le_mul hua_ge hwc_ge
                (mul_nonneg (pow_nonneg hρ_pos.le c) hw0_pos.le) hua_pos.le
      rw [hq_eq]
      push_cast
      have hrew : (S / 32) * ((W a c : ℝ) * (2 : ℝ) ^ (6 - (a + c)) *
            (p a * (1 - q c) + (1 - p a) * q c)) =
          (W a c : ℝ) * ((((2 ^ (6 - (a + c)) : ℕ) : ℝ) / 32 * S) *
            (p a * (1 - q c) + (1 - p a) * q c)) := by
        push_cast; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hnorm_prod hbox_nn) (Nat.cast_nonneg _)
  have hsum_scaled : (S / 32) * (2432 * (p 0 * (1 - q 0) + (1 - p 0) * q 0)) ≤
      ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
        (W a c : ℝ) * RealBinaryProfile.qForm (u a) (w c) := by
    calc
      (S / 32) * (2432 * (p 0 * (1 - q 0) + (1 - p 0) * q 0))
        ≤ (S / 32) * ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
            ((W a c * 2 ^ (6 - (a + c)) : ℕ) : ℝ) *
              (p a * (1 - q c) + (1 - p a) * q c) :=
          mul_le_mul_of_nonneg_left hU (by positivity)
      _ = ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
            (S / 32) * (((W a c * 2 ^ (6 - (a + c)) : ℕ) : ℝ) *
              (p a * (1 - q c) + (1 - p a) * q c)) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
            (W a c : ℝ) * RealBinaryProfile.qForm (u a) (w c) := by
          apply Finset.sum_le_sum; intro a ha
          apply Finset.sum_le_sum; intro c hc
          exact hterm_le a ha c hc
  have hlhs_eq : (S / 32) * (2432 * (p 0 * (1 - q 0) + (1 - p 0) * q 0)) =
      (76 : ℝ) * ρ * RealBinaryProfile.qForm (u 0) (w 0) := by
    have : (S / 32) * (2432 * (p 0 * (1 - q 0) + (1 - p 0) * q 0)) =
        76 * (S * (p 0 * (1 - q 0) + (1 - p 0) * q 0)) := by ring
    rw [this, h0_id]; ring
  linarith

private lemma wMat128_support {n i a c : ℕ} (hn : 10 ≤ n) (hi : i ∈ Finset.Icc 2 (n - 2))
    (ha : a < 4) (hc : c < 4) (hw : wMat128 n i a c ≠ 0) :
    1 ≤ i + a ∧ i + a ≤ n - 1 ∧ 1 ≤ n - i + c ∧ n - i + c ≤ n - 1 ∧ 1 ≤ a + c := by
  rcases Finset.mem_Icc.mp hi with ⟨hi2, hin2⟩
  unfold wMat128 at hw
  have hcond : ¬(i < 2 ∨ n - 2 < i) := by omega
  simp only [hcond, ↓reduceIte] at hw
  split_ifs at hw with h2 h3 hn3 hn2
  · subst h2
    have hc_le1 : c ≤ 1 := by
      by_contra hgt
      have hc23 : c = 2 ∨ c = 3 := by omega
      rcases hc23 with rfl | rfl <;> (revert hw; interval_cases a <;> decide)
    have hac1 : 1 ≤ a + c := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hc0 : c = 0 := by omega
      subst ha0 hc0; exact hw rfl
    omega
  · subst h3
    have hc_le2 : c ≤ 2 := by
      by_contra hgt
      have hc3 : c = 3 := by omega
      subst hc3; revert hw; interval_cases a <;> decide
    have hac1 : 1 ≤ a + c := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hc0 : c = 0 := by omega
      subst ha0 hc0; exact hw rfl
    omega
  · subst hn3
    have ha_le2 : a ≤ 2 := by
      by_contra hgt
      have ha3 : a = 3 := by omega
      subst ha3; revert hw; interval_cases c <;> decide
    have hac1 : 1 ≤ a + c := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hc0 : c = 0 := by omega
      subst ha0 hc0; exact hw rfl
    omega
  · subst hn2
    have ha_le1 : a ≤ 1 := by
      by_contra hgt
      have ha23 : a = 2 ∨ a = 3 := by omega
      rcases ha23 with rfl | rfl <;> (revert hw; interval_cases c <;> decide)
    have hac1 : 1 ≤ a + c := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hc0 : c = 0 := by omega
      subst ha0 hc0; exact hw rfl
    omega
  · have hac1 : 1 ≤ a + c := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hc0 : c = 0 := by omega
      subst ha0 hc0; exact hw rfl
    omega

private lemma wMat128_ray_bound {n : ℕ} (hn : 10 ≤ n) (P : RealBinaryProfile n)
    {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) {i : ℕ} (hi : i ∈ Finset.Icc 2 (n - 2)) :
    (76 : ℝ) * ρ * RealBinaryProfile.qForm (P.vec ρ i) (P.vec ρ (n - i)) ≤
      ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
        (wMat128 n i a c : ℝ) *
          RealBinaryProfile.qForm (P.vec ρ (i + a)) (P.vec ρ (n - i + c)) := by
  have hρ0 : 0 ≤ ρ := by linarith
  rcases Finset.mem_Icc.mp hi with ⟨hi2, hin2⟩
  have hvec_nn : ∀ k, 1 ≤ k → k ≤ n - 1 →
      0 ≤ (P.vec ρ k).1 ∧ 0 ≤ (P.vec ρ k).2 := fun k hk1 hkn =>
    ⟨mul_nonneg (P.l_nonneg k hk1 hkn) (pow_nonneg hρ0 k),
     mul_nonneg (P.r_nonneg k hk1 hkn) (pow_nonneg hρ0 k)⟩
  have hu0 := hvec_nn i (by omega) (by omega)
  have hw0 := hvec_nn (n - i) (by omega) (by omega)
  have hdirect : ∀ (W : ℕ → ℕ → ℕ),
      W 0 0 = 0 →
      (∀ p q : ℕ → ℝ,
        (∀ a < 4, 0 ≤ p a ∧ p a ≤ 1) → (∀ c < 4, 0 ≤ q c ∧ q c ≤ 1) →
        2432 * (p 0 * (1 - q 0) + (1 - p 0) * q 0) ≤
          ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
            ((W a c * 2 ^ (6 - (a + c)) : ℕ) : ℝ) * (p a * (1 - q c) + (1 - p a) * q c)) →
      (∀ a < 4, ∀ c < 4, wMat128 n i a c = W a c) →
      (76 : ℝ) * ρ * RealBinaryProfile.qForm (P.vec ρ i) (P.vec ρ (n - i)) ≤
        ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
          (wMat128 n i a c : ℝ) *
            RealBinaryProfile.qForm (P.vec ρ (i + a)) (P.vec ρ (n - i + c)) := by
    intro W hW00 hU hEq
    have hrw : ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
          (wMat128 n i a c : ℝ) *
            RealBinaryProfile.qForm (P.vec ρ (i + a)) (P.vec ρ (n - i + c)) =
        ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
          (W a c : ℝ) *
            RealBinaryProfile.qForm (P.vec ρ (i + a)) (P.vec ρ (n - i + c)) := by
      apply Finset.sum_congr rfl; intro a ha
      apply Finset.sum_congr rfl; intro c hc
      rw [hEq a (Finset.mem_range.mp ha) c (Finset.mem_range.mp hc)]
    rw [hrw]
    refine ray_bound_of_unit_box W hW00 hU hρ
      (fun a => P.vec ρ (i + a)) (fun c => P.vec ρ (n - i + c)) ?_ ?_
      (by simpa using hu0) (by simpa using hw0) ?_ ?_
    · intro a ha4
      by_cases hall : ∀ c < 4, W a c = 0
      · exact Or.inl hall
      · push Not at hall
        rcases hall with ⟨c, hc4, hne⟩
        rw [← hEq a ha4 c hc4] at hne
        have hsup := wMat128_support hn hi ha4 hc4 hne
        exact Or.inr (hvec_nn (i + a) hsup.1 hsup.2.1)
    · intro c hc4
      by_cases hall : ∀ a < 4, W a c = 0
      · exact Or.inl hall
      · push Not at hall
        rcases hall with ⟨a, ha4, hne⟩
        rw [← hEq a ha4 c hc4] at hne
        have hsup := wMat128_support hn hi ha4 hc4 hne
        exact Or.inr (hvec_nn (n - i + c) hsup.2.2.1 hsup.2.2.2.1)
    · intro a ha4 c hc4 hne
      rw [← hEq a ha4 c hc4] at hne
      have hsup := wMat128_support hn hi ha4 hc4 hne
      exact P.vNorm_vec_shift hρ0 hi2 a hsup.2.1
    · intro a ha4 c hc4 hne
      rw [← hEq a ha4 c hc4] at hne
      have hsup := wMat128_support hn hi ha4 hc4 hne
      exact P.vNorm_vec_shift hρ0 (by omega) c hsup.2.2.2.1
  have htrans : ∀ (W : ℕ → ℕ → ℕ),
      W 0 0 = 0 →
      (∀ p q : ℕ → ℝ,
        (∀ a < 4, 0 ≤ p a ∧ p a ≤ 1) → (∀ c < 4, 0 ≤ q c ∧ q c ≤ 1) →
        2432 * (p 0 * (1 - q 0) + (1 - p 0) * q 0) ≤
          ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
            ((W a c * 2 ^ (6 - (a + c)) : ℕ) : ℝ) * (p a * (1 - q c) + (1 - p a) * q c)) →
      (∀ a < 4, ∀ c < 4, wMat128 n i a c = W c a) →
      (76 : ℝ) * ρ * RealBinaryProfile.qForm (P.vec ρ i) (P.vec ρ (n - i)) ≤
        ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
          (wMat128 n i a c : ℝ) *
            RealBinaryProfile.qForm (P.vec ρ (i + a)) (P.vec ρ (n - i + c)) := by
    intro W hW00 hU hEq
    refine hdirect (fun a c => W c a) hW00 ?_ hEq
    intro p q hp hq
    have h1 := hU q p hq hp
    have hrw1 : q 0 * (1 - p 0) + (1 - q 0) * p 0 = p 0 * (1 - q 0) + (1 - p 0) * q 0 := by ring
    rw [hrw1] at h1
    refine h1.trans_eq ?_
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro c _
    rw [add_comm c a]; ring
  by_cases h2 : i = 2
  · refine hdirect w2_128 rfl unit_box_w2 ?_
    intro a _ c _; unfold wMat128; split_ifs <;> first | rfl | omega
  by_cases h3 : i = 3
  · refine hdirect w3_128 rfl unit_box_w3 ?_
    intro a _ c _; unfold wMat128; split_ifs <;> first | rfl | omega
  by_cases hn3 : i = n - 3
  · refine htrans w3_128 rfl unit_box_w3 ?_
    intro a _ c _; unfold wMat128; split_ifs <;> first | rfl | omega
  by_cases hn2 : i = n - 2
  · refine htrans w2_128 rfl unit_box_w2 ?_
    intro a _ c _; unfold wMat128; split_ifs <;> first | rfl | omega
  · refine hdirect w0_128 rfl unit_box_w0 ?_
    intro a _ c _; unfold wMat128; split_ifs <;> first | rfl | omega

/-! ### Capacity bound `totalCap128 n u v ≤ 256` for all `n ≥ 10` -/

/-- Direct capacity sum over `(i, a, c)` contributing to `(u, v)`. -/
def halfCap128 (n u v : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
    if i + a = u ∧ n - i + c = v then wMat128 n i a c else 0

/-- Total dyadic weight (`denom = 128`) on `ℓ_u r_v ρ^{u+v}` across all `Q(v_{i+a}, v_{n-i+c})`. -/
def totalCap128 (n u v : ℕ) : ℕ :=
  halfCap128 n u v + halfCap128 n v u

/-- Fast 4-term closed form of `halfCap128 n u v` when `n + 1 ≤ u + v`, depending only on
`(n, u, s)` where `s = u + v - n`. -/
def halfCapFast (n u s : ℕ) : ℕ :=
  ∑ a ∈ Finset.range 4,
    if a ≤ u ∧ a ≤ s ∧ s - a < 4 then wMat128 n (u - a) a (s - a) else 0

private lemma halfCap128_eq_fast {n u v : ℕ} (huv : n + 1 ≤ u + v) :
    halfCap128 n u v = halfCapFast n u (u + v - n) := by
  unfold halfCap128 halfCapFast
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  split_ifs with hcond
  · by_cases hi_mem : u - a ∈ Finset.Icc 2 (n - 2)
    · rw [Finset.sum_eq_single (u - a)]
      · rw [Finset.sum_eq_single ((u + v - n) - a)]
        · have h1 : (u - a) + a = u := by omega
          have h2 : n - (u - a) + ((u + v - n) - a) = v := by
            have := (Finset.mem_Icc.mp hi_mem).2; omega
          simp [h1, h2]
        · intro c _ hne
          have : ¬((u - a) + a = u ∧ n - (u - a) + c = v) := by
            have := (Finset.mem_Icc.mp hi_mem).2; omega
          simp [this]
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr hcond.2.2))
      · intro i _ hne
        apply Finset.sum_eq_zero
        intro c _
        have : ¬(i + a = u ∧ n - i + c = v) := by omega
        simp [this]
      · intro hnot; exact False.elim (hnot hi_mem)
    · rw [Finset.sum_eq_zero]
      · simp only [Finset.mem_Icc] at hi_mem
        unfold wMat128
        split_ifs <;> first | rfl | omega
      · intro i hi
        apply Finset.sum_eq_zero
        intro c _
        have : i + a ≠ u := by
          intro heq; apply hi_mem; have : u - a = i := by omega
          rw [this]; exact hi
        simp [this]
  · apply Finset.sum_eq_zero; intro i hi
    apply Finset.sum_eq_zero; intro c hc
    have hi_ub := (Finset.mem_Icc.mp hi).2
    have hc_ub := Finset.mem_range.mp hc
    have : ¬(i + a = u ∧ n - i + c = v) := by omega
    simp [this]

private lemma halfCapFast_of_gt_six (n u s : ℕ) (hs : 7 ≤ s) :
    halfCapFast n u s = 0 := by
  unfold halfCapFast
  apply Finset.sum_eq_zero
  intro a ha
  have ha4 := Finset.mem_range.mp ha
  have : ¬(a ≤ u ∧ a ≤ s ∧ s - a < 4) := by omega
  simp [this]

private lemma halfCapFast_le_nine {n u s : ℕ} (hn : 13 ≤ n) (hu : u ≤ 9) :
    halfCapFast n u s = halfCapFast 20 u s := by
  unfold halfCapFast
  apply Finset.sum_congr rfl
  intro a ha
  split_ifs with h
  · unfold wMat128
    have h1 : ¬(n - 2 < u - a) := by omega
    have h2 : ¬(20 - 2 < u - a) := by omega
    have h3 : u - a ≠ n - 3 := by omega
    have h4 : u - a ≠ n - 2 := by omega
    have h5 : u - a ≠ 20 - 3 := by omega
    have h6 : u - a ≠ 20 - 2 := by omega
    simp [h1, h2, h3, h4, h5, h6]
  · rfl

private lemma halfCapFast_ge_seven_shift {n v s : ℕ} (hn : 20 ≤ n)
    (hv0 : 7 ≤ v - (n - 20)) :
    halfCapFast n v s = halfCapFast 20 (v - (n - 20)) s := by
  unfold halfCapFast
  apply Finset.sum_congr rfl
  intro a ha
  have ha4 := Finset.mem_range.mp ha
  unfold wMat128
  split_ifs <;> first | rfl | omega

private lemma halfCapFast_interior {n u s : ℕ} (hu7 : 7 ≤ u) (hun4 : u ≤ n - 4) :
    halfCapFast n u s = halfCapFast 20 10 s := by
  unfold halfCapFast
  apply Finset.sum_congr rfl
  intro a ha
  have ha4 := Finset.mem_range.mp ha
  unfold wMat128
  split_ifs <;> first | rfl | omega

private def checkCapBaseBool : Bool :=
  (List.range' 10 11).all fun n =>
    (List.range' 1 (n - 1)).all fun u =>
      (List.range' 1 6).all fun s =>
        if n + s < u + n ∧ u < n + s then
          decide (halfCapFast n u s + halfCapFast n (n + s - u) s ≤ 256)
        else true

private lemma checkCapBaseBool_true : checkCapBaseBool = true := rfl

private lemma totalCap_base_le_256 {n u v : ℕ} (hn10 : 10 ≤ n) (hn20 : n ≤ 20)
    (hu1 : 1 ≤ u) (hun : u ≤ n - 1) (hv1 : 1 ≤ v) (hvn : v ≤ n - 1)
    (huv1 : n + 1 ≤ u + v) (huv6 : u + v ≤ n + 6) :
    halfCapFast n u (u + v - n) + halfCapFast n v (u + v - n) ≤ 256 := by
  have hchk := checkCapBaseBool_true
  unfold checkCapBaseBool at hchk
  rw [List.all_eq_true] at hchk
  have hn_mem : n ∈ List.range' 10 11 := List.mem_range'.mpr ⟨n - 10, by omega, by omega⟩
  have h1 := hchk n hn_mem
  rw [List.all_eq_true] at h1
  have hu_mem : u ∈ List.range' 1 (n - 1) := List.mem_range'.mpr ⟨u - 1, by omega, by omega⟩
  have h2 := h1 u hu_mem
  rw [List.all_eq_true] at h2
  let s := u + v - n
  have hs_mem : s ∈ List.range' 1 6 := List.mem_range'.mpr ⟨s - 1, by omega, by omega⟩
  have h3 := h2 s hs_mem
  have hcond1 : n + s < u + n := by omega
  have hcond2 : u < n + s := by omega
  simp only [hcond1, hcond2, and_self, ↓reduceIte] at h3
  have hv_eq : n + s - u = v := by omega
  rw [hv_eq] at h3
  exact of_decide_eq_true h3

lemma totalCap128_le_256 {n u v : ℕ} (hn : 10 ≤ n) (hp : (u, v) ∈ tailIndexSet n) :
    totalCap128 n u v ≤ 256 := by
  simp only [tailIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  rcases hp with ⟨⟨⟨hu1, hun⟩, ⟨hv1, hvn⟩⟩, huv⟩
  unfold totalCap128
  rw [halfCap128_eq_fast huv, halfCap128_eq_fast (by omega : n + 1 ≤ v + u)]
  have hvu : v + u - n = u + v - n := by omega
  rw [hvu]
  let s := u + v - n
  change halfCapFast n u s + halfCapFast n v s ≤ 256
  by_cases hs7 : 7 ≤ s
  · rw [halfCapFast_of_gt_six n u s hs7, halfCapFast_of_gt_six n v s hs7]; omega
  have hs6 : u + v ≤ n + 6 := by omega
  by_cases hn20 : n ≤ 20
  · exact totalCap_base_le_256 hn hn20 hu1 hun hv1 hvn huv hs6
  · have hn21 : 21 ≤ n := by omega
    by_cases hu9 : u ≤ 9
    · let v0 := v - (n - 20)
      have hv0_ge : 12 ≤ v0 := by omega
      rw [halfCapFast_le_nine (by omega) hu9,
          halfCapFast_ge_seven_shift (by omega) (by omega : 7 ≤ v0)]
      have hs_eq : u + v0 - 20 = s := by omega
      rw [← hs_eq]
      exact totalCap_base_le_256 (by omega) le_rfl hu1 (by omega)
        (by omega) (by omega) (by omega) (by omega)
    by_cases hv9 : v ≤ 9
    · let u0 := u - (n - 20)
      have hu0_ge : 12 ≤ u0 := by omega
      rw [halfCapFast_ge_seven_shift (by omega) (by omega : 7 ≤ u0),
          halfCapFast_le_nine (by omega) hv9]
      have hs_eq : u0 + v - 20 = s := by omega
      rw [← hs_eq]
      exact totalCap_base_le_256 (by omega) le_rfl (by omega) (by omega)
        hv1 (by omega) (by omega) (by omega)
    · have hu_int : 7 ≤ u ∧ u ≤ n - 4 := by omega
      have hv_int : 7 ≤ v ∧ v ≤ n - 4 := by omega
      have h1 := halfCapFast_interior (s := s) hu_int.1 hu_int.2
      have h2 := halfCapFast_interior (s := s) hv_int.1 hv_int.2
      have h3 := halfCapFast_interior (n := 20) (u := 10 + s) (s := s) (by omega) (by omega)
      have hs_eq : 10 + (10 + (u + v - n)) - 20 = u + v - n := by omega
      have hbase := totalCap_base_le_256 (n := 20) (u := 10) (v := 10 + (u + v - n))
        (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hs_eq] at hbase
      dsimp only [s] at h1 h2 h3 ⊢
      omega

/-- **Boundary-Aware `K = 3` Dyadic Tail Lower Bound**:
for every `n ≥ 10`, every real binary profile `P`, and every `ρ ≥ 1 / 2`,
`P.tail ρ ≥ (19 / 32) * ρ * (P.size * ρ ^ n - P.bVal ρ)`. -/
theorem tail_ge_nineteen_thirtyseconds {n : ℕ} (hn : 10 ≤ n) (P : RealBinaryProfile n)
    {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) :
    (19 / 32 : ℝ) * ρ * (P.size * ρ ^ n - P.bVal ρ) ≤ P.tail ρ := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hmid_sum : ∑ i ∈ Finset.Icc 2 (n - 2),
        RealBinaryProfile.qForm (P.vec ρ i) (P.vec ρ (n - i)) =
      2 * (P.size * ρ ^ n - P.bVal ρ) := by
    have hsize_split : P.size * ρ ^ n - P.bVal ρ =
        ∑ i ∈ Finset.Icc 2 (n - 2), P.l i * P.r (n - i) * ρ ^ n := by
      unfold RealBinaryProfile.size RealBinaryProfile.bVal
      have hdecomp : Finset.Icc 1 (n - 1) =
          insert 1 (insert (n - 1) (Finset.Icc 2 (n - 2))) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1_not : (1 : ℕ) ∉ insert (n - 1) (Finset.Icc 2 (n - 2)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hn1_not : n - 1 ∉ Finset.Icc 2 (n - 2) := by
        simp only [Finset.mem_Icc]; omega
      rw [hdecomp, Finset.sum_insert h1_not, Finset.sum_insert hn1_not]
      have hsub1 : n - (n - 1) = 1 := by omega
      rw [hsub1, P.l1, P.r1, add_mul, add_mul, Finset.sum_mul]
      ring
    have hsymm_mid : ∑ i ∈ Finset.Icc 2 (n - 2), P.r i * P.l (n - i) * ρ ^ n =
        ∑ i ∈ Finset.Icc 2 (n - 2), P.l i * P.r (n - i) * ρ ^ n := by
      refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi2, hin2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i1 hi1 i2 hi2 h
        have h1 := (Finset.mem_Icc.mp hi1).2
        have h2 := (Finset.mem_Icc.mp hi2).2
        omega
      · intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨hj2, hjn2⟩
        refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        omega
      · intro i hi
        have hin2 := (Finset.mem_Icc.mp hi).2
        have hsub : n - (n - i) = i := by omega
        rw [hsub]; ring
    have hq_expand : ∑ i ∈ Finset.Icc 2 (n - 2),
          RealBinaryProfile.qForm (P.vec ρ i) (P.vec ρ (n - i)) =
        (∑ i ∈ Finset.Icc 2 (n - 2), P.l i * P.r (n - i) * ρ ^ n) +
        (∑ i ∈ Finset.Icc 2 (n - 2), P.r i * P.l (n - i) * ρ ^ n) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hin2 := (Finset.mem_Icc.mp hi).2
      unfold RealBinaryProfile.qForm RealBinaryProfile.vec
      dsimp
      have hexp : i + (n - i) = n := by omega
      calc
        P.l i * ρ ^ i * (P.r (n - i) * ρ ^ (n - i)) +
          P.r i * ρ ^ i * (P.l (n - i) * ρ ^ (n - i))
          = P.l i * P.r (n - i) * (ρ ^ i * ρ ^ (n - i)) +
            P.r i * P.l (n - i) * (ρ ^ i * ρ ^ (n - i)) := by ring
        _ = P.l i * P.r (n - i) * ρ ^ n + P.r i * P.l (n - i) * ρ ^ n := by
            rw [← pow_add, hexp]
    rw [hq_expand, hsymm_mid, ← hsize_split]
    ring
  have hlow : (152 : ℝ) * ρ * (P.size * ρ ^ n - P.bVal ρ) ≤
      ∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
        (wMat128 n i a c : ℝ) *
          RealBinaryProfile.qForm (P.vec ρ (i + a)) (P.vec ρ (n - i + c)) := by
    calc
      (152 : ℝ) * ρ * (P.size * ρ ^ n - P.bVal ρ)
        = (76 : ℝ) * ρ * (2 * (P.size * ρ ^ n - P.bVal ρ)) := by ring
      _ = (76 : ℝ) * ρ * ∑ i ∈ Finset.Icc 2 (n - 2),
            RealBinaryProfile.qForm (P.vec ρ i) (P.vec ρ (n - i)) := by rw [← hmid_sum]
      _ = ∑ i ∈ Finset.Icc 2 (n - 2),
            (76 : ℝ) * ρ * RealBinaryProfile.qForm (P.vec ρ i) (P.vec ρ (n - i)) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
            (wMat128 n i a c : ℝ) *
              RealBinaryProfile.qForm (P.vec ρ (i + a)) (P.vec ρ (n - i + c)) :=
            Finset.sum_le_sum fun i hi => wMat128_ray_bound hn P hρ hi
  let term : ℕ × ℕ → ℝ := fun p => P.l p.1 * P.r p.2 * ρ ^ (p.1 + p.2)
  have hreindex1 :
      ∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
        (wMat128 n i a c : ℝ) * term (i + a, n - i + c) =
      ∑ p ∈ tailIndexSet n, (halfCap128 n p.1 p.2 : ℝ) * term p := by
    have hsingle : ∀ i ∈ Finset.Icc 2 (n - 2), ∀ a ∈ Finset.range 4, ∀ c ∈ Finset.range 4,
        (wMat128 n i a c : ℝ) * term (i + a, n - i + c) =
        ∑ p ∈ tailIndexSet n,
          (if i + a = p.1 ∧ n - i + c = p.2 then (wMat128 n i a c : ℝ) else 0) * term p := by
      intro i hi a ha c hc
      by_cases hwz : wMat128 n i a c = 0
      · simp [hwz]
      · have hsup := wMat128_support hn hi (Finset.mem_range.mp ha)
          (Finset.mem_range.mp hc) hwz
        have hmem : (i + a, n - i + c) ∈ tailIndexSet n := by
          rcases Finset.mem_Icc.mp hi with ⟨_, hin2⟩
          simp only [tailIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          omega
        rw [Finset.sum_eq_single (i + a, n - i + c)]
        · simp
        · intro p _ hne
          have hnot : ¬(i + a = p.1 ∧ n - i + c = p.2) := by
            rintro ⟨h1, h2⟩; apply hne; cases p; dsimp at h1 h2; subst h1 h2; rfl
          simp [hnot]
        · intro hnot; exact False.elim (hnot hmem)
    calc
      ∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
          (wMat128 n i a c : ℝ) * term (i + a, n - i + c)
        = ∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
            ∑ p ∈ tailIndexSet n,
              (if i + a = p.1 ∧ n - i + c = p.2 then (wMat128 n i a c : ℝ) else 0) * term p := by
          apply Finset.sum_congr rfl; intro i hi
          apply Finset.sum_congr rfl; intro a ha
          apply Finset.sum_congr rfl; intro c hc
          exact hsingle i hi a ha c hc
      _ = ∑ p ∈ tailIndexSet n,
            (∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
              if i + a = p.1 ∧ n - i + c = p.2 then (wMat128 n i a c : ℝ) else 0) * term p := by
          conv_lhs =>
            arg 2; ext i; arg 2; ext a
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext i
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          simp_rw [Finset.sum_mul]
      _ = ∑ p ∈ tailIndexSet n, (halfCap128 n p.1 p.2 : ℝ) * term p := by
          apply Finset.sum_congr rfl; intro p _
          congr 1; unfold halfCap128; push_cast; rfl
  have hreindex2 :
      ∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
        (wMat128 n i a c : ℝ) * term (n - i + c, i + a) =
      ∑ p ∈ tailIndexSet n, (halfCap128 n p.2 p.1 : ℝ) * term p := by
    have hsingle : ∀ i ∈ Finset.Icc 2 (n - 2), ∀ a ∈ Finset.range 4, ∀ c ∈ Finset.range 4,
        (wMat128 n i a c : ℝ) * term (n - i + c, i + a) =
        ∑ p ∈ tailIndexSet n,
          (if i + a = p.2 ∧ n - i + c = p.1 then (wMat128 n i a c : ℝ) else 0) * term p := by
      intro i hi a ha c hc
      by_cases hwz : wMat128 n i a c = 0
      · simp [hwz]
      · have hsup := wMat128_support hn hi (Finset.mem_range.mp ha)
          (Finset.mem_range.mp hc) hwz
        have hmem : (n - i + c, i + a) ∈ tailIndexSet n := by
          rcases Finset.mem_Icc.mp hi with ⟨_, hin2⟩
          simp only [tailIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          omega
        rw [Finset.sum_eq_single (n - i + c, i + a)]
        · simp
        · intro p _ hne
          have hnot : ¬(i + a = p.2 ∧ n - i + c = p.1) := by
            rintro ⟨h1, h2⟩; apply hne; cases p; dsimp at h1 h2; subst h1 h2; rfl
          simp [hnot]
        · intro hnot; exact False.elim (hnot hmem)
    calc
      ∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
          (wMat128 n i a c : ℝ) * term (n - i + c, i + a)
        = ∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
            ∑ p ∈ tailIndexSet n,
              (if i + a = p.2 ∧ n - i + c = p.1 then (wMat128 n i a c : ℝ) else 0) * term p := by
          apply Finset.sum_congr rfl; intro i hi
          apply Finset.sum_congr rfl; intro a ha
          apply Finset.sum_congr rfl; intro c hc
          exact hsingle i hi a ha c hc
      _ = ∑ p ∈ tailIndexSet n,
            (∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
              if i + a = p.2 ∧ n - i + c = p.1 then (wMat128 n i a c : ℝ) else 0) * term p := by
          conv_lhs =>
            arg 2; ext i; arg 2; ext a
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext i
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          simp_rw [Finset.sum_mul]
      _ = ∑ p ∈ tailIndexSet n, (halfCap128 n p.2 p.1 : ℝ) * term p := by
          apply Finset.sum_congr rfl; intro p _
          congr 1; unfold halfCap128; push_cast; rfl
  have hup : ∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
        (wMat128 n i a c : ℝ) *
          RealBinaryProfile.qForm (P.vec ρ (i + a)) (P.vec ρ (n - i + c)) ≤
      256 * P.tail ρ := by
    have hsplit_q : ∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
          (wMat128 n i a c : ℝ) *
            RealBinaryProfile.qForm (P.vec ρ (i + a)) (P.vec ρ (n - i + c)) =
        (∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
          (wMat128 n i a c : ℝ) * term (i + a, n - i + c)) +
        (∑ i ∈ Finset.Icc 2 (n - 2), ∑ a ∈ Finset.range 4, ∑ c ∈ Finset.range 4,
          (wMat128 n i a c : ℝ) * term (n - i + c, i + a)) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro c _
      unfold RealBinaryProfile.qForm RealBinaryProfile.vec
      dsimp [term]
      rw [pow_add, pow_add]; ring
    rw [hsplit_q, hreindex1, hreindex2, ← Finset.sum_add_distrib]
    unfold RealBinaryProfile.tail
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    simp only [tailIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hterm_nn : 0 ≤ term p :=
      mul_nonneg
        (mul_nonneg (P.l_nonneg p.1 hp.1.1.1 hp.1.1.2) (P.r_nonneg p.2 hp.1.2.1 hp.1.2.2))
        (pow_nonneg hρ0 _)
    have hcap : ((halfCap128 n p.1 p.2 : ℝ) + (halfCap128 n p.2 p.1 : ℝ)) ≤ 256 := by
      have := totalCap128_le_256 hn (by
        simp only [tailIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact hp)
      unfold totalCap128 at this
      exact_mod_cast this
    calc
      (halfCap128 n p.1 p.2 : ℝ) * term p + (halfCap128 n p.2 p.1 : ℝ) * term p
        = ((halfCap128 n p.1 p.2 : ℝ) + (halfCap128 n p.2 p.1 : ℝ)) * term p := by ring
      _ ≤ 256 * term p := mul_le_mul_of_nonneg_right hcap hterm_nn
  have hcomb := hlow.trans hup
  linarith

/-! ### Pure-`ℕ` 256-interval certificate checker and world-record binary upper bounds -/

private lemma pow_add_ge_first_order {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    a ^ (n - 1) * (a + (n : ℝ) * d) ≤ (a + d) ^ n := by
  induction' n with m ih
  · omega
  · by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hstep := ih hm1
      have hpow : a * a ^ (m - 1) = a ^ m := by
        have : m = (m - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
        ring
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub, pow_succ]
      push_cast
      calc
        a ^ m * (a + ((m : ℝ) + 1) * d)
          ≤ a ^ m * (a + ((m : ℝ) + 1) * d) + (m : ℝ) * a ^ (m - 1) * d ^ 2 := by
            have : 0 ≤ (m : ℝ) * a ^ (m - 1) * d ^ 2 := by positivity
            linarith
        _ = (a * a ^ (m - 1)) * (a + ((m : ℝ) + 1) * d) + (m : ℝ) * a ^ (m - 1) * d ^ 2 := by
            rw [hpow]
        _ = (a ^ (m - 1) * (a + (m : ℝ) * d)) * (a + d) := by ring
        _ ≤ (a + d) ^ m * (a + d) := mul_le_mul_of_nonneg_right hstep (by linarith)

/-- Pure-`ℕ` Padé `[1/1]` split threshold `b0` (numerator over `Q^2`) on sub-interval `k`. -/
def binarySplitB0Nat (n k : ℕ) : ℕ :=
  let Q := 2 * (n - 1) * 256
  let QQ := 2 * Q
  let p := (n - 1) * 256 + k
  let pm := 2 * p + 1
  let ac := 32 * QQ + 19 * pm
  let bc := 4 * pm * ((QQ - pm) * (32 * QQ + 19 * pm) + 19 * pm * pm)
  let cc := 76 * (pm * pm * pm) * QQ * (2 * pm - QQ)
  let denom := 4 * (bc * bc - ac * cc)
  let cand := if 0 < denom then (bc * cc) / denom else 0
  let cap_b := 2 * (p + 1) * (Q - p)
  min cap_b cand

/-- Pure-`ℕ` core interval predicate parameterized by `(n, M1, Q, p, b0)`. -/
def checkBinaryCoreNat (n M1 Q p b0 : ℕ) : Bool :=
  let cap_b := 2 * (p + 1) * (Q - p)
  let p_pow_n1 := p ^ (n - 1)
  let p_pow_n := p_pow_n1 * p
  let Q_pow_n2 := Q ^ (n - 2)
  let Q_pow_n1 := Q_pow_n2 * Q
  let Q_pow_n := Q_pow_n1 * Q
  if Q < p + 1 then false
  else if 2 * p < Q then false
  else if M1 * p_pow_n ≤ b0 * Q_pow_n2 then false
  else
    let A_num := M1 * p_pow_n - b0 * Q_pow_n2
    let B_num := M1 * n * p_pow_n1
    let v_d0 := 19 * p * A_num + 32 * Q * M1 * p_pow_n
    let rhs_d0 := 32 * Q_pow_n * (2 * p - Q)
    let v_d1 := 19 * ((p + 1) * A_num + p * B_num) + 32 * Q * (M1 * p_pow_n + B_num)
    let rhs_d1 := 32 * Q_pow_n * (2 * (p + 1) - Q)
    let ok1 := decide (rhs_d0 < v_d0) && decide (rhs_d1 < v_d1)
    let ok2 :=
      if b0 < cap_b then
        let pos_f := 4 * p * p * (Q - (p + 1)) * b0
        let neg_f := (p + 1) * b0 * b0
        let b2_lhs0 := pos_f * Q_pow_n2 + 4 * p * p * (p + 1) * M1 * p_pow_n
        let b2_rhs0 := neg_f * Q_pow_n2 + 4 * p * p * (p + 1) * Q_pow_n1 * (2 * p - Q)
        let b2_lhs1 := pos_f * Q_pow_n2 + 4 * p * p * (p + 1) * (M1 * p_pow_n + B_num)
        let b2_rhs1 := neg_f * Q_pow_n2 + 4 * p * p * (p + 1) * Q_pow_n1 * (2 * (p + 1) - Q)
        decide (b2_rhs0 < b2_lhs0) && decide (b2_rhs1 < b2_lhs1)
      else true
    ok1 && ok2

/-- Pure-`ℕ` certificate check on the `k`-th dyadic sub-interval `[p / Q, (p + 1) / Q]`. -/
def checkBinaryIntervalNat (n M1 k : ℕ) : Bool :=
  checkBinaryCoreNat n M1 (2 * (n - 1) * 256) ((n - 1) * 256 + k) (binarySplitB0Nat n k)

/-- Pure-`ℕ` 256-interval (`16 × 16`) verifier certifying `S_n(2) < M1` (`0 native_decide`). -/
def checkBinaryAllNat (n M1 : ℕ) : Bool :=
  (List.range 16).all fun hi =>
    (List.range 16).all fun lo =>
      checkBinaryIntervalNat n M1 (16 * hi + lo)

private lemma checkBinaryCoreNat_spec {n M1 Q p b0 : ℕ}
    (hchk : checkBinaryCoreNat n M1 Q p b0 = true) :
    p + 1 ≤ Q ∧
    Q ≤ 2 * p ∧
    b0 * Q ^ (n - 2) < M1 * (p ^ (n - 1) * p) ∧
    32 * (Q ^ (n - 2) * Q * Q) * (2 * p - Q) <
      19 * p * (M1 * (p ^ (n - 1) * p) - b0 * Q ^ (n - 2)) +
        32 * Q * M1 * (p ^ (n - 1) * p) ∧
    32 * (Q ^ (n - 2) * Q * Q) * (2 * (p + 1) - Q) <
      19 * ((p + 1) * (M1 * (p ^ (n - 1) * p) - b0 * Q ^ (n - 2)) +
        p * (M1 * n * p ^ (n - 1))) +
        32 * Q * (M1 * (p ^ (n - 1) * p) + M1 * n * p ^ (n - 1)) ∧
    (b0 < 2 * (p + 1) * (Q - p) →
      (p + 1) * b0 * b0 * Q ^ (n - 2) +
        4 * p * p * (p + 1) * (Q ^ (n - 2) * Q) * (2 * p - Q) <
      4 * p * p * (Q - (p + 1)) * b0 * Q ^ (n - 2) +
        4 * p * p * (p + 1) * M1 * (p ^ (n - 1) * p) ∧
      (p + 1) * b0 * b0 * Q ^ (n - 2) +
        4 * p * p * (p + 1) * (Q ^ (n - 2) * Q) * (2 * (p + 1) - Q) <
      4 * p * p * (Q - (p + 1)) * b0 * Q ^ (n - 2) +
        4 * p * p * (p + 1) * (M1 * (p ^ (n - 1) * p) + M1 * n * p ^ (n - 1))) := by
  unfold checkBinaryCoreNat at hchk
  dsimp only [] at hchk
  by_cases h1 : Q < p + 1
  · simp only [h1, ↓reduceIte, Bool.false_eq_true] at hchk
  simp only [h1, ↓reduceIte] at hchk
  by_cases h2 : 2 * p < Q
  · simp only [h2, ↓reduceIte, Bool.false_eq_true] at hchk
  simp only [h2, ↓reduceIte] at hchk
  by_cases h3 : M1 * (p ^ (n - 1) * p) ≤ b0 * Q ^ (n - 2)
  · simp only [h3, ↓reduceIte, Bool.false_eq_true] at hchk
  simp only [h3, ↓reduceIte] at hchk
  by_cases h4 : b0 < 2 * (p + 1) * (Q - p)
  · simp only [h4, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨by omega, by omega, by omega, hchk.1.1, hchk.1.2, fun _ => hchk.2⟩
  · simp only [h4, ↓reduceIte, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨by omega, by omega, by omega, hchk.1, hchk.2, fun hlt => False.elim (h4 hlt)⟩

private lemma affine_pos_on_unit_grid {α β Q : ℝ} (hQ : 0 < Q)
    (h0 : 0 < α) (h1 : 0 < α + β * (1 / Q)) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / Q) :
    0 < α + β * d := by
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ
  have ht0 : 0 ≤ Q * d := mul_nonneg hQ.le hd0
  have ht1 : Q * d ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hd1 hQ.le
    rwa [mul_one_div_cancel hQ_ne] at this
  have hid : α + β * d = (1 - Q * d) * α + (Q * d) * (α + β * (1 / Q)) := by
    field_simp [hQ_ne]; ring
  rw [hid]
  by_cases hqd : Q * d = 0
  · rw [hqd]; linarith
  · have hqd_pos : 0 < Q * d := lt_of_le_of_ne ht0 (Ne.symm hqd)
    have t1 : 0 ≤ (1 - Q * d) * α := mul_nonneg (by linarith) h0.le
    have t2 : 0 < (Q * d) * (α + β * (1 / Q)) := mul_pos hqd_pos h1
    linarith

private lemma checkBinaryCoreNat_sound {n M1 Q p b0 : ℕ} (hn : 10 ≤ n) (hp_pos_nat : 0 < p)
    (hchk : checkBinaryCoreNat n M1 Q p b0 = true)
    (P : RealBinaryProfile n) {ρ : ℝ}
    (hρ_half : 1 / 2 ≤ ρ)
    (hL : P.polyL ρ = 1) (hR : P.polyR ρ ≤ 1)
    (hbal : P.l (n - 1) = 0 ∨ P.polyR ρ = 1)
    (hρ_lo : (p : ℝ) / (Q : ℝ) ≤ ρ)
    (hρ_hi : ρ ≤ ((p : ℝ) + 1) / (Q : ℝ)) :
    P.size < (M1 : ℝ) := by
  rcases checkBinaryCoreNat_spec hchk with
    ⟨hQp1, h2p_ge_Q, hM1_gt_b0, hd0_nat, hd1_nat, hok2⟩
  clear hchk
  by_contra hge
  have hsize_ge : (M1 : ℝ) ≤ P.size := le_of_not_gt hge
  have hQ_pos_nat : 0 < Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos_nat
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_nat
  have hQ_ne : (Q : ℝ) ≠ 0 := ne_of_gt hQ_pos
  have hρ_pos : 0 < ρ := by linarith
  have hρ_le1 : ρ ≤ 1 := by
    have hfrac : ((p : ℝ) + 1) / (Q : ℝ) ≤ 1 :=
      (div_le_one hQ_pos).mpr (by exact_mod_cast hQp1)
    exact hρ_hi.trans hfrac
  have hid := P.one_sub_polyL_mul_one_sub_polyR (by omega) ρ
  rw [hL, sub_self, zero_mul] at hid
  have heq_main : P.size * ρ ^ n + P.tail ρ = 2 * ρ - 1 := by linarith
  rcases P.bVal_bounds_and_tail_quad (by omega) hρ_pos hρ_le1 hL hR hbal with
    ⟨hb_nn, hb_ub, htail_quad⟩
  have htail_k3 := tail_ge_nineteen_thirtyseconds hn P hρ_half
  let r_lo : ℝ := (p : ℝ) / (Q : ℝ)
  let d : ℝ := ρ - r_lo
  have hd0 : 0 ≤ d := sub_nonneg.mpr hρ_lo
  have hd1 : d ≤ 1 / (Q : ℝ) := by
    dsimp [d, r_lo]
    linarith [add_div (p : ℝ) 1 (Q : ℝ)]
  have hr_lo_nn : 0 ≤ r_lo := div_nonneg hp_pos.le hQ_pos.le
  have hρ_eq : ρ = r_lo + d := by dsimp [d]; ring
  have hbern_ρ : r_lo ^ (n - 1) * (r_lo + (n : ℝ) * d) ≤ ρ ^ n := by
    rw [hρ_eq]
    exact pow_add_ge_first_order hr_lo_nn hd0 (by omega)
  have hsize_ρn : (M1 : ℝ) * (r_lo ^ (n - 1) * (r_lo + (n : ℝ) * d)) ≤ P.size * ρ ^ n := by
    calc
      (M1 : ℝ) * (r_lo ^ (n - 1) * (r_lo + (n : ℝ) * d))
        ≤ (M1 : ℝ) * ρ ^ n := mul_le_mul_of_nonneg_left hbern_ρ (Nat.cast_nonneg _)
      _ ≤ P.size * ρ ^ n := mul_le_mul_of_nonneg_right hsize_ge (pow_nonneg hρ_pos.le n)
  have hp_pow_n : (p : ℝ) ^ (n - 1) * (p : ℝ) = (p : ℝ) ^ n := by
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
  have hQ_pow_n1 : (Q : ℝ) ^ (n - 2) * (Q : ℝ) = (Q : ℝ) ^ (n - 1) := by
    have : n - 1 = (n - 2) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
  have hQ_pow_n : (Q : ℝ) ^ (n - 1) * (Q : ℝ) = (Q : ℝ) ^ n := by
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
  have hQ2_n : (Q : ℝ) ^ n = (Q : ℝ) ^ (n - 2) * (Q : ℝ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hM_aff : (M1 : ℝ) * r_lo ^ n +
      (((M1 : ℝ) * (n : ℝ) * (p : ℝ) ^ (n - 1)) / (Q : ℝ) ^ (n - 1)) * d =
      (M1 : ℝ) * (r_lo ^ (n - 1) * (r_lo + (n : ℝ) * d)) := by
    apply mul_right_cancel₀ (pow_ne_zero n hQ_ne)
    dsimp [r_lo]
    rw [div_pow, div_pow, add_mul, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hQ_ne)]
    have h1 : (((M1 : ℝ) * (n : ℝ) * (p : ℝ) ^ (n - 1)) / (Q : ℝ) ^ (n - 1)) * d * (Q : ℝ) ^ n =
        (M1 : ℝ) * (n : ℝ) * (p : ℝ) ^ (n - 1) * d * (Q : ℝ) := by
      rw [← hQ_pow_n]
      calc
        (((M1 : ℝ) * (n : ℝ) * (p : ℝ) ^ (n - 1)) / (Q : ℝ) ^ (n - 1)) * d *
            ((Q : ℝ) ^ (n - 1) * (Q : ℝ))
          = ((((M1 : ℝ) * (n : ℝ) * (p : ℝ) ^ (n - 1)) / (Q : ℝ) ^ (n - 1)) *
              (Q : ℝ) ^ (n - 1)) * d * (Q : ℝ) := by ring
        _ = (M1 : ℝ) * (n : ℝ) * (p : ℝ) ^ (n - 1) * d * (Q : ℝ) := by
            rw [div_mul_cancel₀ _ (pow_ne_zero (n - 1) hQ_ne)]
    have h2 : (M1 : ℝ) * ((p : ℝ) ^ (n - 1) / (Q : ℝ) ^ (n - 1) * ((p : ℝ) / (Q : ℝ) + (n : ℝ) * d)) *
        (Q : ℝ) ^ n =
        (M1 : ℝ) * (p : ℝ) ^ n + (M1 : ℝ) * (n : ℝ) * (p : ℝ) ^ (n - 1) * d * (Q : ℝ) := by
      rw [← hQ_pow_n, ← hp_pow_n]
      calc
        (M1 : ℝ) * ((p : ℝ) ^ (n - 1) / (Q : ℝ) ^ (n - 1) * ((p : ℝ) / (Q : ℝ) + (n : ℝ) * d)) *
            ((Q : ℝ) ^ (n - 1) * (Q : ℝ))
          = (M1 : ℝ) * (((p : ℝ) ^ (n - 1) / (Q : ℝ) ^ (n - 1)) * (Q : ℝ) ^ (n - 1)) *
              (((p : ℝ) / (Q : ℝ) + (n : ℝ) * d) * (Q : ℝ)) := by ring
        _ = (M1 : ℝ) * (p : ℝ) ^ (n - 1) * ((p : ℝ) + (n : ℝ) * d * (Q : ℝ)) := by
            rw [div_mul_cancel₀ _ (pow_ne_zero (n - 1) hQ_ne), add_mul,
              div_mul_cancel₀ _ hQ_ne]
        _ = (M1 : ℝ) * ((p : ℝ) ^ (n - 1) * (p : ℝ)) +
            (M1 : ℝ) * (n : ℝ) * (p : ℝ) ^ (n - 1) * d * (Q : ℝ) := by ring
    rw [h1, h2]
  by_cases hb_case : P.bVal ρ ≤ (b0 : ℝ) / (Q : ℝ) ^ 2
  · clear hok2
    let A_real : ℝ := (M1 : ℝ) * (p : ℝ) ^ n - (b0 : ℝ) * (Q : ℝ) ^ (n - 2)
    let B_real : ℝ := (M1 : ℝ) * (n : ℝ) * (p : ℝ) ^ (n - 1)
    have hdiff_lb : A_real / (Q : ℝ) ^ n + (B_real / (Q : ℝ) ^ (n - 1)) * d ≤
        P.size * ρ ^ n - P.bVal ρ := by
      have h1 : (M1 : ℝ) * r_lo ^ n - (b0 : ℝ) / (Q : ℝ) ^ 2 = A_real / (Q : ℝ) ^ n := by
        apply mul_right_cancel₀ (pow_ne_zero n hQ_ne)
        dsimp [r_lo, A_real]
        rw [div_pow, sub_mul, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hQ_ne),
          div_mul_cancel₀ _ (pow_ne_zero n hQ_ne)]
        have hsub_q : (b0 : ℝ) / (Q : ℝ) ^ 2 * (Q : ℝ) ^ n = (b0 : ℝ) * (Q : ℝ) ^ (n - 2) := by
          rw [hQ2_n]
          calc
            (b0 : ℝ) / (Q : ℝ) ^ 2 * ((Q : ℝ) ^ (n - 2) * (Q : ℝ) ^ 2)
              = ((b0 : ℝ) / (Q : ℝ) ^ 2 * (Q : ℝ) ^ 2) * (Q : ℝ) ^ (n - 2) := by ring
            _ = (b0 : ℝ) * (Q : ℝ) ^ (n - 2) := by
                rw [div_mul_cancel₀ _ (pow_ne_zero 2 hQ_ne)]
        rw [hsub_q]
      dsimp [B_real]
      linarith
    have hquad_drop : r_lo * (A_real / (Q : ℝ) ^ n) +
        (r_lo * (B_real / (Q : ℝ) ^ (n - 1)) + A_real / (Q : ℝ) ^ n) * d ≤
        ρ * (P.size * ρ ^ n - P.bVal ρ) := by
      have h0_nn : 0 ≤ (B_real / (Q : ℝ) ^ (n - 1)) * d ^ 2 := by
        dsimp [B_real]; positivity
      calc
        r_lo * (A_real / (Q : ℝ) ^ n) +
          (r_lo * (B_real / (Q : ℝ) ^ (n - 1)) + A_real / (Q : ℝ) ^ n) * d
          ≤ (r_lo + d) * (A_real / (Q : ℝ) ^ n + (B_real / (Q : ℝ) ^ (n - 1)) * d) := by
            linarith
        _ = ρ * (A_real / (Q : ℝ) ^ n + (B_real / (Q : ℝ) ^ (n - 1)) * d) := by rw [← hρ_eq]
        _ ≤ ρ * (P.size * ρ ^ n - P.bVal ρ) :=
            mul_le_mul_of_nonneg_left hdiff_lb hρ_pos.le
    let α1 : ℝ := (19 / 32 : ℝ) * (r_lo * (A_real / (Q : ℝ) ^ n)) +
      (M1 : ℝ) * r_lo ^ n - (2 * r_lo - 1)
    let β1 : ℝ := (19 / 32 : ℝ) *
      (r_lo * (B_real / (Q : ℝ) ^ (n - 1)) + A_real / (Q : ℝ) ^ n) +
      B_real / (Q : ℝ) ^ (n - 1) - 2
    have haff_le : α1 + β1 * d ≤ P.size * ρ ^ n + P.tail ρ - (2 * ρ - 1) := by
      have h19 : (19 / 32 : ℝ) * (r_lo * (A_real / (Q : ℝ) ^ n) +
          (r_lo * (B_real / (Q : ℝ) ^ (n - 1)) + A_real / (Q : ℝ) ^ n) * d) ≤ P.tail ρ :=
        (mul_le_mul_of_nonneg_left hquad_drop (by norm_num)).trans
          (by simpa [mul_assoc] using htail_k3)
      have h2ρ_aff : 2 * ρ - 1 = (2 * r_lo - 1) + 2 * d := by rw [hρ_eq]; ring
      dsimp [α1, β1, B_real] at h19 ⊢
      rw [h2ρ_aff]
      linarith
    have hdenom : (0 : ℝ) < 32 * ((Q : ℝ) ^ n * (Q : ℝ)) := by positivity
    have hα1_pos : 0 < α1 := by
      have hnat_cast := (Nat.cast_lt (α := ℝ)).mpr hd0_nat
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2p_ge_Q,
        Nat.cast_sub hM1_gt_b0.le] at hnat_cast
      push_cast at hnat_cast
      rw [hp_pow_n, hQ_pow_n1, hQ_pow_n] at hnat_cast
      have heq_α : α1 * (32 * ((Q : ℝ) ^ n * (Q : ℝ))) =
          19 * (p : ℝ) * A_real + 32 * (Q : ℝ) * (M1 : ℝ) * (p : ℝ) ^ n -
          32 * (Q : ℝ) ^ n * (2 * (p : ℝ) - (Q : ℝ)) := by
        dsimp [α1, r_lo]
        rw [div_pow]
        have h1 : (p : ℝ) / (Q : ℝ) * (A_real / (Q : ℝ) ^ n) * ((Q : ℝ) ^ n * (Q : ℝ)) =
            (p : ℝ) * A_real := by
          calc
            (p : ℝ) / (Q : ℝ) * (A_real / (Q : ℝ) ^ n) * ((Q : ℝ) ^ n * (Q : ℝ))
              = ((p : ℝ) / (Q : ℝ) * (Q : ℝ)) * (A_real / (Q : ℝ) ^ n * (Q : ℝ) ^ n) := by ring
            _ = (p : ℝ) * A_real := by
                rw [div_mul_cancel₀ _ hQ_ne, div_mul_cancel₀ _ (pow_ne_zero n hQ_ne)]
        have h2 : (p : ℝ) ^ n / (Q : ℝ) ^ n * ((Q : ℝ) ^ n * (Q : ℝ)) =
            (p : ℝ) ^ n * (Q : ℝ) := by
          calc
            (p : ℝ) ^ n / (Q : ℝ) ^ n * ((Q : ℝ) ^ n * (Q : ℝ))
              = ((p : ℝ) ^ n / (Q : ℝ) ^ n * (Q : ℝ) ^ n) * (Q : ℝ) := by ring
            _ = (p : ℝ) ^ n * (Q : ℝ) := by rw [div_mul_cancel₀ _ (pow_ne_zero n hQ_ne)]
        have h3 : (p : ℝ) / (Q : ℝ) * ((Q : ℝ) ^ n * (Q : ℝ)) = (p : ℝ) * (Q : ℝ) ^ n := by
          calc
            (p : ℝ) / (Q : ℝ) * ((Q : ℝ) ^ n * (Q : ℝ))
              = ((p : ℝ) / (Q : ℝ) * (Q : ℝ)) * (Q : ℝ) ^ n := by ring
            _ = (p : ℝ) * (Q : ℝ) ^ n := by rw [div_mul_cancel₀ _ hQ_ne]
        calc
          ((19 / 32 : ℝ) * ((p : ℝ) / (Q : ℝ) * (A_real / (Q : ℝ) ^ n)) +
              (M1 : ℝ) * ((p : ℝ) ^ n / (Q : ℝ) ^ n) - (2 * ((p : ℝ) / (Q : ℝ)) - 1)) *
              (32 * ((Q : ℝ) ^ n * (Q : ℝ)))
            = 19 * ((p : ℝ) / (Q : ℝ) * (A_real / (Q : ℝ) ^ n) * ((Q : ℝ) ^ n * (Q : ℝ))) +
              32 * (M1 : ℝ) * ((p : ℝ) ^ n / (Q : ℝ) ^ n * ((Q : ℝ) ^ n * (Q : ℝ))) -
              64 * ((p : ℝ) / (Q : ℝ) * ((Q : ℝ) ^ n * (Q : ℝ))) +
              32 * ((Q : ℝ) ^ n * (Q : ℝ)) := by ring
          _ = 19 * ((p : ℝ) * A_real) + 32 * (M1 : ℝ) * ((p : ℝ) ^ n * (Q : ℝ)) -
              64 * ((p : ℝ) * (Q : ℝ) ^ n) + 32 * ((Q : ℝ) ^ n * (Q : ℝ)) := by
              rw [h1, h2, h3]
          _ = 19 * (p : ℝ) * A_real + 32 * (Q : ℝ) * (M1 : ℝ) * (p : ℝ) ^ n -
              32 * (Q : ℝ) ^ n * (2 * (p : ℝ) - (Q : ℝ)) := by ring
      dsimp [A_real] at heq_α
      have : 0 < α1 * (32 * ((Q : ℝ) ^ n * (Q : ℝ))) := by linarith
      exact pos_of_mul_pos_left this hdenom.le
    have hαβ1_pos : 0 < α1 + β1 * (1 / (Q : ℝ)) := by
      have h2p1_ge_Q : Q ≤ 2 * (p + 1) := by omega
      have hnat_cast := (Nat.cast_lt (α := ℝ)).mpr hd1_nat
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2p1_ge_Q,
        Nat.cast_sub hM1_gt_b0.le] at hnat_cast
      push_cast at hnat_cast
      rw [hp_pow_n, hQ_pow_n1, hQ_pow_n] at hnat_cast
      have heq_αβ : (α1 + β1 * (1 / (Q : ℝ))) * (32 * ((Q : ℝ) ^ n * (Q : ℝ))) =
          19 * (((p : ℝ) + 1) * A_real + (p : ℝ) * B_real) +
          32 * (Q : ℝ) * ((M1 : ℝ) * (p : ℝ) ^ n + B_real) -
          32 * (Q : ℝ) ^ n * (2 * ((p : ℝ) + 1) - (Q : ℝ)) := by
        dsimp [α1, β1, r_lo]
        rw [div_pow]
        have h1 : (p : ℝ) / (Q : ℝ) * (A_real / (Q : ℝ) ^ n) * ((Q : ℝ) ^ n * (Q : ℝ)) =
            (p : ℝ) * A_real := by
          calc
            (p : ℝ) / (Q : ℝ) * (A_real / (Q : ℝ) ^ n) * ((Q : ℝ) ^ n * (Q : ℝ))
              = ((p : ℝ) / (Q : ℝ) * (Q : ℝ)) * (A_real / (Q : ℝ) ^ n * (Q : ℝ) ^ n) := by ring
            _ = (p : ℝ) * A_real := by
                rw [div_mul_cancel₀ _ hQ_ne, div_mul_cancel₀ _ (pow_ne_zero n hQ_ne)]
        have h1b : A_real / (Q : ℝ) ^ n * (1 / (Q : ℝ)) * ((Q : ℝ) ^ n * (Q : ℝ)) = A_real := by
          calc
            A_real / (Q : ℝ) ^ n * (1 / (Q : ℝ)) * ((Q : ℝ) ^ n * (Q : ℝ))
              = (A_real / (Q : ℝ) ^ n * (Q : ℝ) ^ n) * ((1 / (Q : ℝ)) * (Q : ℝ)) := by ring
            _ = A_real := by
                rw [div_mul_cancel₀ _ (pow_ne_zero n hQ_ne), one_div_mul_cancel hQ_ne, mul_one]
        have h1c : (p : ℝ) / (Q : ℝ) * (B_real / (Q : ℝ) ^ (n - 1)) * (1 / (Q : ℝ)) *
            ((Q : ℝ) ^ n * (Q : ℝ)) = (p : ℝ) * B_real := by
          rw [← hQ_pow_n]
          calc
            (p : ℝ) / (Q : ℝ) * (B_real / (Q : ℝ) ^ (n - 1)) * (1 / (Q : ℝ)) *
                ((Q : ℝ) ^ (n - 1) * (Q : ℝ) * (Q : ℝ))
              = ((p : ℝ) / (Q : ℝ) * (Q : ℝ)) *
                (B_real / (Q : ℝ) ^ (n - 1) * (Q : ℝ) ^ (n - 1)) *
                ((1 / (Q : ℝ)) * (Q : ℝ)) := by ring
            _ = (p : ℝ) * B_real := by
                rw [div_mul_cancel₀ _ hQ_ne, div_mul_cancel₀ _ (pow_ne_zero (n - 1) hQ_ne),
                  one_div_mul_cancel hQ_ne, mul_one]
        have h2 : (p : ℝ) ^ n / (Q : ℝ) ^ n * ((Q : ℝ) ^ n * (Q : ℝ)) =
            (p : ℝ) ^ n * (Q : ℝ) := by
          calc
            (p : ℝ) ^ n / (Q : ℝ) ^ n * ((Q : ℝ) ^ n * (Q : ℝ))
              = ((p : ℝ) ^ n / (Q : ℝ) ^ n * (Q : ℝ) ^ n) * (Q : ℝ) := by ring
            _ = (p : ℝ) ^ n * (Q : ℝ) := by rw [div_mul_cancel₀ _ (pow_ne_zero n hQ_ne)]
        have h2b : B_real / (Q : ℝ) ^ (n - 1) * (1 / (Q : ℝ)) * ((Q : ℝ) ^ n * (Q : ℝ)) =
            B_real * (Q : ℝ) := by
          rw [← hQ_pow_n]
          calc
            B_real / (Q : ℝ) ^ (n - 1) * (1 / (Q : ℝ)) *
                ((Q : ℝ) ^ (n - 1) * (Q : ℝ) * (Q : ℝ))
              = (B_real / (Q : ℝ) ^ (n - 1) * (Q : ℝ) ^ (n - 1)) *
                ((1 / (Q : ℝ)) * (Q : ℝ)) * (Q : ℝ) := by ring
            _ = B_real * (Q : ℝ) := by
                rw [div_mul_cancel₀ _ (pow_ne_zero (n - 1) hQ_ne),
                  one_div_mul_cancel hQ_ne, mul_one]
        have h3 : (p : ℝ) / (Q : ℝ) * ((Q : ℝ) ^ n * (Q : ℝ)) = (p : ℝ) * (Q : ℝ) ^ n := by
          calc
            (p : ℝ) / (Q : ℝ) * ((Q : ℝ) ^ n * (Q : ℝ))
              = ((p : ℝ) / (Q : ℝ) * (Q : ℝ)) * (Q : ℝ) ^ n := by ring
            _ = (p : ℝ) * (Q : ℝ) ^ n := by rw [div_mul_cancel₀ _ hQ_ne]
        have h3b : (1 / (Q : ℝ)) * ((Q : ℝ) ^ n * (Q : ℝ)) = (Q : ℝ) ^ n := by
          calc
            (1 / (Q : ℝ)) * ((Q : ℝ) ^ n * (Q : ℝ))
              = ((1 / (Q : ℝ)) * (Q : ℝ)) * (Q : ℝ) ^ n := by ring
            _ = (Q : ℝ) ^ n := by rw [one_div_mul_cancel hQ_ne, one_mul]
        calc
          (((19 / 32 : ℝ) * ((p : ℝ) / (Q : ℝ) * (A_real / (Q : ℝ) ^ n)) +
              (M1 : ℝ) * ((p : ℝ) ^ n / (Q : ℝ) ^ n) - (2 * ((p : ℝ) / (Q : ℝ)) - 1)) +
            ((19 / 32 : ℝ) * ((p : ℝ) / (Q : ℝ) * (B_real / (Q : ℝ) ^ (n - 1)) +
              A_real / (Q : ℝ) ^ n) + B_real / (Q : ℝ) ^ (n - 1) - 2) * (1 / (Q : ℝ))) *
              (32 * ((Q : ℝ) ^ n * (Q : ℝ)))
            = 19 * ((p : ℝ) / (Q : ℝ) * (A_real / (Q : ℝ) ^ n) * ((Q : ℝ) ^ n * (Q : ℝ))) +
              19 * ((p : ℝ) / (Q : ℝ) * (B_real / (Q : ℝ) ^ (n - 1)) * (1 / (Q : ℝ)) *
                ((Q : ℝ) ^ n * (Q : ℝ))) +
              19 * (A_real / (Q : ℝ) ^ n * (1 / (Q : ℝ)) * ((Q : ℝ) ^ n * (Q : ℝ))) +
              32 * (M1 : ℝ) * ((p : ℝ) ^ n / (Q : ℝ) ^ n * ((Q : ℝ) ^ n * (Q : ℝ))) +
              32 * (B_real / (Q : ℝ) ^ (n - 1) * (1 / (Q : ℝ)) * ((Q : ℝ) ^ n * (Q : ℝ))) -
              64 * ((p : ℝ) / (Q : ℝ) * ((Q : ℝ) ^ n * (Q : ℝ))) -
              64 * ((1 / (Q : ℝ)) * ((Q : ℝ) ^ n * (Q : ℝ))) +
              32 * ((Q : ℝ) ^ n * (Q : ℝ)) := by ring
          _ = 19 * (((p : ℝ) + 1) * A_real + (p : ℝ) * B_real) +
              32 * (Q : ℝ) * ((M1 : ℝ) * (p : ℝ) ^ n + B_real) -
              32 * (Q : ℝ) ^ n * (2 * ((p : ℝ) + 1) - (Q : ℝ)) := by
              rw [h1, h1c, h1b, h2, h2b, h3, h3b]; ring
      dsimp [A_real, B_real] at heq_αβ
      have : 0 < (α1 + β1 * (1 / (Q : ℝ))) * (32 * ((Q : ℝ) ^ n * (Q : ℝ))) := by linarith
      exact pos_of_mul_pos_left this hdenom.le
    have hpos := affine_pos_on_unit_grid hQ_pos hα1_pos hαβ1_pos hd0 hd1
    linarith
  · clear hd0_nat hd1_nat
    have hb_gt : (b0 : ℝ) / (Q : ℝ) ^ 2 < P.bVal ρ := lt_of_not_ge hb_case
    have hcap_ub : P.bVal ρ ≤ ((2 * (p + 1) * (Q - p) : ℕ) : ℝ) / (Q : ℝ) ^ 2 := by
      have h2 : 1 - ρ ≤ ((Q : ℝ) - (p : ℝ)) / (Q : ℝ) := by
        rw [sub_div, div_self hQ_ne]; linarith
      calc
        P.bVal ρ ≤ 2 * ρ * (1 - ρ) := hb_ub
        _ = 2 * (ρ * (1 - ρ)) := by ring
        _ ≤ 2 * ((((p : ℝ) + 1) / (Q : ℝ)) * (((Q : ℝ) - (p : ℝ)) / (Q : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hρ_hi h2 (by linarith) (by positivity)) (by norm_num)
        _ = ((2 * (p + 1) * (Q - p) : ℕ) : ℝ) / (Q : ℝ) ^ 2 := by
            push_cast
            rw [Nat.cast_sub (by omega : p ≤ Q)]
            ring
    have hb0_lt_cap : b0 < 2 * (p + 1) * (Q - p) := by
      have : (b0 : ℝ) / (Q : ℝ) ^ 2 < ((2 * (p + 1) * (Q - p) : ℕ) : ℝ) / (Q : ℝ) ^ 2 :=
        hb_gt.trans_le hcap_ub
      have : (b0 : ℝ) < ((2 * (p + 1) * (Q - p) : ℕ) : ℝ) :=
        lt_of_mul_lt_mul_right (by simpa [div_eq_mul_inv] using this) (by positivity)
      exact_mod_cast this
    rcases hok2 hb0_lt_cap with ⟨hb2_0, hb2_1⟩
    let b0_r : ℝ := (b0 : ℝ) / (Q : ℝ) ^ 2
    have hquad_mono : ((1 - ρ) / ρ) * b0_r - b0_r ^ 2 / (4 * ρ ^ 2) ≤
        ((1 - ρ) / ρ) * P.bVal ρ - (P.bVal ρ) ^ 2 / (4 * ρ ^ 2) := by
      have hdiff_eq : (((1 - ρ) / ρ) * P.bVal ρ - (P.bVal ρ) ^ 2 / (4 * ρ ^ 2)) -
          (((1 - ρ) / ρ) * b0_r - b0_r ^ 2 / (4 * ρ ^ 2)) =
          ((P.bVal ρ - b0_r) / (4 * ρ ^ 2)) * (4 * ρ * (1 - ρ) - (P.bVal ρ + b0_r)) := by
        have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
        field_simp [hρ_ne]; ring
      have h1 : 0 ≤ (P.bVal ρ - b0_r) / (4 * ρ ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      have h2 : 0 ≤ 4 * ρ * (1 - ρ) - (P.bVal ρ + b0_r) := by linarith
      linarith [mul_nonneg h1 h2]
    let f_const : ℝ :=
      (4 * (p : ℝ) ^ 2 * ((Q : ℝ) - ((p : ℝ) + 1)) * (b0 : ℝ) -
        ((p : ℝ) + 1) * (b0 : ℝ) ^ 2) /
        (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ 2)
    have hquad_floor : f_const ≤ ((1 - ρ) / ρ) * b0_r - b0_r ^ 2 / (4 * ρ ^ 2) := by
      have h1 : (((Q : ℝ) - ((p : ℝ) + 1)) / ((p : ℝ) + 1)) ≤ (1 - ρ) / ρ := by
        rw [div_le_div_iff₀ (by positivity) hρ_pos]
        have hmul_hi : ρ * (Q : ℝ) ≤ (p : ℝ) + 1 := (le_div_iff₀ hQ_pos).mp hρ_hi
        have hid_h1 : (1 - ρ) * ((p : ℝ) + 1) - ((Q : ℝ) - ((p : ℝ) + 1)) * ρ =
            ((p : ℝ) + 1) - ρ * (Q : ℝ) := by ring
        linarith [hmul_hi, hid_h1]
      have h2 : b0_r ^ 2 / (4 * ρ ^ 2) ≤ b0_r ^ 2 / (4 * ((p : ℝ) / (Q : ℝ)) ^ 2) := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        have hsq : ((p : ℝ) / (Q : ℝ)) ^ 2 ≤ ρ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hρ_lo 2
        linarith
      have hb0_r_nn : 0 ≤ b0_r := by dsimp [b0_r]; positivity
      have h1_mul : (((Q : ℝ) - ((p : ℝ) + 1)) / ((p : ℝ) + 1)) * b0_r ≤ ((1 - ρ) / ρ) * b0_r :=
        mul_le_mul_of_nonneg_right h1 hb0_r_nn
      have hrat_eq : f_const =
          (((Q : ℝ) - ((p : ℝ) + 1)) / ((p : ℝ) + 1)) * b0_r -
            b0_r ^ 2 / (4 * ((p : ℝ) / (Q : ℝ)) ^ 2) := by
        have hden : 4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ 2 ≠ 0 := by positivity
        apply mul_right_cancel₀ hden
        dsimp [f_const, b0_r]
        rw [div_mul_cancel₀ _ hden, sub_mul]
        have ht1 : (((Q : ℝ) - ((p : ℝ) + 1)) / ((p : ℝ) + 1)) * ((b0 : ℝ) / (Q : ℝ) ^ 2) *
            (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ 2) =
            4 * (p : ℝ) ^ 2 * ((Q : ℝ) - ((p : ℝ) + 1)) * (b0 : ℝ) := by
          calc
            (((Q : ℝ) - ((p : ℝ) + 1)) / ((p : ℝ) + 1)) * ((b0 : ℝ) / (Q : ℝ) ^ 2) *
                (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ 2)
              = 4 * (p : ℝ) ^ 2 * ((((Q : ℝ) - ((p : ℝ) + 1)) / ((p : ℝ) + 1)) * ((p : ℝ) + 1)) *
                (((b0 : ℝ) / (Q : ℝ) ^ 2) * (Q : ℝ) ^ 2) := by ring
            _ = 4 * (p : ℝ) ^ 2 * ((Q : ℝ) - ((p : ℝ) + 1)) * (b0 : ℝ) := by
                rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (pow_ne_zero 2 hQ_ne)]
        have ht2 : ((b0 : ℝ) / (Q : ℝ) ^ 2) ^ 2 / (4 * ((p : ℝ) / (Q : ℝ)) ^ 2) *
            (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ 2) =
            ((p : ℝ) + 1) * (b0 : ℝ) ^ 2 := by
          let Y : ℝ := 4 * ((p : ℝ) / (Q : ℝ)) ^ 2
          have hY_ne : Y ≠ 0 := by dsimp [Y]; positivity
          have hY_eq : 4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ 2 =
              Y * ((p : ℝ) + 1) * ((Q : ℝ) ^ 2) ^ 2 := by
            dsimp [Y]
            calc
              4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ 2
                = 4 * ((p : ℝ) / (Q : ℝ) * (Q : ℝ)) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ 2 := by
                  rw [div_mul_cancel₀ _ hQ_ne]
              _ = 4 * ((p : ℝ) / (Q : ℝ)) ^ 2 * ((p : ℝ) + 1) * ((Q : ℝ) ^ 2) ^ 2 := by ring
          calc
            ((b0 : ℝ) / (Q : ℝ) ^ 2) ^ 2 / Y *
                (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ 2)
              = (((b0 : ℝ) / (Q : ℝ) ^ 2) ^ 2 / Y * Y) *
                ((p : ℝ) + 1) * ((Q : ℝ) ^ 2) ^ 2 := by rw [hY_eq]; ring
            _ = ((b0 : ℝ) / (Q : ℝ) ^ 2 * (Q : ℝ) ^ 2) ^ 2 * ((p : ℝ) + 1) := by
                rw [div_mul_cancel₀ _ hY_ne]; ring
            _ = ((p : ℝ) + 1) * (b0 : ℝ) ^ 2 := by
                rw [div_mul_cancel₀ _ (pow_ne_zero 2 hQ_ne)]; ring
        rw [ht1, ht2]
      rw [hrat_eq]
      linarith
    have htail_ge_fc : f_const ≤ P.tail ρ :=
      (hquad_floor.trans hquad_mono).trans htail_quad
    let B_real : ℝ := (M1 : ℝ) * (n : ℝ) * (p : ℝ) ^ (n - 1)
    let α2 : ℝ := f_const + (M1 : ℝ) * r_lo ^ n - (2 * r_lo - 1)
    let β2 : ℝ := B_real / (Q : ℝ) ^ (n - 1) - 2
    have haff_le : α2 + β2 * d ≤ P.size * ρ ^ n + P.tail ρ - (2 * ρ - 1) := by
      have h2ρ_aff : 2 * ρ - 1 = (2 * r_lo - 1) + 2 * d := by rw [hρ_eq]; ring
      dsimp [α2, β2, B_real]
      rw [h2ρ_aff]
      linarith
    have hdenom2 : (0 : ℝ) < 4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n := by positivity
    have hfc_mul : f_const * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) =
        (4 * (p : ℝ) ^ 2 * ((Q : ℝ) - ((p : ℝ) + 1)) * (b0 : ℝ) -
          ((p : ℝ) + 1) * (b0 : ℝ) ^ 2) * (Q : ℝ) ^ (n - 2) := by
      dsimp [f_const]
      rw [hQ2_n]
      have hden : 4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ 2 ≠ 0 := by positivity
      calc
        (4 * (p : ℝ) ^ 2 * ((Q : ℝ) - ((p : ℝ) + 1)) * (b0 : ℝ) -
            ((p : ℝ) + 1) * (b0 : ℝ) ^ 2) /
            (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ 2) *
            (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * ((Q : ℝ) ^ (n - 2) * (Q : ℝ) ^ 2))
          = ((4 * (p : ℝ) ^ 2 * ((Q : ℝ) - ((p : ℝ) + 1)) * (b0 : ℝ) -
              ((p : ℝ) + 1) * (b0 : ℝ) ^ 2) /
              (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ 2) *
              (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ 2)) * (Q : ℝ) ^ (n - 2) := by ring
        _ = (4 * (p : ℝ) ^ 2 * ((Q : ℝ) - ((p : ℝ) + 1)) * (b0 : ℝ) -
              ((p : ℝ) + 1) * (b0 : ℝ) ^ 2) * (Q : ℝ) ^ (n - 2) := by
            rw [div_mul_cancel₀ _ hden]
    have hα2_pos : 0 < α2 := by
      have hnat_cast := (Nat.cast_lt (α := ℝ)).mpr hb2_0
      rw [Nat.cast_add, Nat.cast_add] at hnat_cast
      simp only [Nat.cast_mul, Nat.cast_sub h2p_ge_Q, Nat.cast_sub hQp1] at hnat_cast
      push_cast at hnat_cast
      rw [hp_pow_n, hQ_pow_n1] at hnat_cast
      have heq_α2 : α2 * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) =
          (4 * (p : ℝ) * (p : ℝ) * ((Q : ℝ) - ((p : ℝ) + 1)) * (b0 : ℝ) * (Q : ℝ) ^ (n - 2) +
            4 * (p : ℝ) * (p : ℝ) * ((p : ℝ) + 1) * (M1 : ℝ) * (p : ℝ) ^ n) -
          (((p : ℝ) + 1) * (b0 : ℝ) * (b0 : ℝ) * (Q : ℝ) ^ (n - 2) +
            4 * (p : ℝ) * (p : ℝ) * ((p : ℝ) + 1) * (Q : ℝ) ^ (n - 1) *
              (2 * (p : ℝ) - (Q : ℝ))) := by
        have hm1 : (M1 : ℝ) * r_lo ^ n * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) =
            4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (M1 : ℝ) * (p : ℝ) ^ n := by
          dsimp [r_lo]; rw [div_pow]
          calc
            (M1 : ℝ) * ((p : ℝ) ^ n / (Q : ℝ) ^ n) *
                (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n)
              = 4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (M1 : ℝ) *
                ((p : ℝ) ^ n / (Q : ℝ) ^ n * (Q : ℝ) ^ n) := by ring
            _ = 4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (M1 : ℝ) * (p : ℝ) ^ n := by
                rw [div_mul_cancel₀ _ (pow_ne_zero n hQ_ne)]
        have hm2 : (2 * r_lo - 1) * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) =
            4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ (n - 1) * (2 * (p : ℝ) - (Q : ℝ)) := by
          dsimp [r_lo]; rw [← hQ_pow_n]
          calc
            (2 * ((p : ℝ) / (Q : ℝ)) - 1) *
                (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * ((Q : ℝ) ^ (n - 1) * (Q : ℝ)))
              = 4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ (n - 1) *
                (2 * ((p : ℝ) / (Q : ℝ) * (Q : ℝ)) - (Q : ℝ)) := by ring
            _ = 4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ (n - 1) *
                (2 * (p : ℝ) - (Q : ℝ)) := by rw [div_mul_cancel₀ _ hQ_ne]
        calc
          α2 * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n)
            = f_const * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) +
              (M1 : ℝ) * r_lo ^ n * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) -
              (2 * r_lo - 1) * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) := by
              dsimp [α2]; ring
          _ = (4 * (p : ℝ) * (p : ℝ) * ((Q : ℝ) - ((p : ℝ) + 1)) * (b0 : ℝ) * (Q : ℝ) ^ (n - 2) +
                4 * (p : ℝ) * (p : ℝ) * ((p : ℝ) + 1) * (M1 : ℝ) * (p : ℝ) ^ n) -
              (((p : ℝ) + 1) * (b0 : ℝ) * (b0 : ℝ) * (Q : ℝ) ^ (n - 2) +
                4 * (p : ℝ) * (p : ℝ) * ((p : ℝ) + 1) * (Q : ℝ) ^ (n - 1) *
                  (2 * (p : ℝ) - (Q : ℝ))) := by
              rw [hfc_mul, hm1, hm2]; ring
      have : 0 < α2 * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) := by linarith
      exact pos_of_mul_pos_left this hdenom2.le
    have hαβ2_pos : 0 < α2 + β2 * (1 / (Q : ℝ)) := by
      have h2p1_ge_Q : Q ≤ 2 * (p + 1) := by omega
      have hnat_cast := (Nat.cast_lt (α := ℝ)).mpr hb2_1
      rw [Nat.cast_add, Nat.cast_add] at hnat_cast
      simp only [Nat.cast_mul, Nat.cast_sub h2p1_ge_Q, Nat.cast_sub hQp1, Nat.cast_add] at hnat_cast
      push_cast at hnat_cast
      rw [hp_pow_n, hQ_pow_n1] at hnat_cast
      have hβ2_mul : β2 * (1 / (Q : ℝ)) * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) =
          4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * B_real -
          8 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ (n - 1) := by
        dsimp [β2]; rw [← hQ_pow_n]
        calc
          (B_real / (Q : ℝ) ^ (n - 1) - 2) * (1 / (Q : ℝ)) *
              (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * ((Q : ℝ) ^ (n - 1) * (Q : ℝ)))
            = 4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) *
              (B_real / (Q : ℝ) ^ (n - 1) * (Q : ℝ) ^ (n - 1)) *
              ((1 / (Q : ℝ)) * (Q : ℝ)) -
              8 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ (n - 1) *
              ((1 / (Q : ℝ)) * (Q : ℝ)) := by ring
          _ = 4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * B_real -
              8 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ (n - 1) := by
              rw [div_mul_cancel₀ _ (pow_ne_zero (n - 1) hQ_ne), one_div_mul_cancel hQ_ne]; ring
      have hm1 : (M1 : ℝ) * r_lo ^ n * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) =
          4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (M1 : ℝ) * (p : ℝ) ^ n := by
        dsimp [r_lo]; rw [div_pow]
        calc
          (M1 : ℝ) * ((p : ℝ) ^ n / (Q : ℝ) ^ n) *
              (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n)
            = 4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (M1 : ℝ) *
              ((p : ℝ) ^ n / (Q : ℝ) ^ n * (Q : ℝ) ^ n) := by ring
          _ = 4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (M1 : ℝ) * (p : ℝ) ^ n := by
              rw [div_mul_cancel₀ _ (pow_ne_zero n hQ_ne)]
      have hm2 : (2 * r_lo - 1) * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) =
          4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ (n - 1) * (2 * (p : ℝ) - (Q : ℝ)) := by
        dsimp [r_lo]; rw [← hQ_pow_n]
        calc
          (2 * ((p : ℝ) / (Q : ℝ)) - 1) *
              (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * ((Q : ℝ) ^ (n - 1) * (Q : ℝ)))
            = 4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ (n - 1) *
              (2 * ((p : ℝ) / (Q : ℝ) * (Q : ℝ)) - (Q : ℝ)) := by ring
          _ = 4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ (n - 1) *
              (2 * (p : ℝ) - (Q : ℝ)) := by rw [div_mul_cancel₀ _ hQ_ne]
      have heq_αβ2 : (α2 + β2 * (1 / (Q : ℝ))) *
          (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) =
          (4 * (p : ℝ) * (p : ℝ) * ((Q : ℝ) - ((p : ℝ) + 1)) * (b0 : ℝ) * (Q : ℝ) ^ (n - 2) +
            4 * (p : ℝ) * (p : ℝ) * ((p : ℝ) + 1) * ((M1 : ℝ) * (p : ℝ) ^ n + B_real)) -
          (((p : ℝ) + 1) * (b0 : ℝ) * (b0 : ℝ) * (Q : ℝ) ^ (n - 2) +
            4 * (p : ℝ) * (p : ℝ) * ((p : ℝ) + 1) * (Q : ℝ) ^ (n - 1) *
              (2 * ((p : ℝ) + 1) - (Q : ℝ))) := by
        calc
          (α2 + β2 * (1 / (Q : ℝ))) * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n)
            = f_const * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) +
              (M1 : ℝ) * r_lo ^ n * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) -
              (2 * r_lo - 1) * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) +
              β2 * (1 / (Q : ℝ)) * (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) := by
              dsimp [α2]; ring
          _ = (4 * (p : ℝ) * (p : ℝ) * ((Q : ℝ) - ((p : ℝ) + 1)) * (b0 : ℝ) * (Q : ℝ) ^ (n - 2) +
                4 * (p : ℝ) * (p : ℝ) * ((p : ℝ) + 1) * ((M1 : ℝ) * (p : ℝ) ^ n + B_real)) -
              (((p : ℝ) + 1) * (b0 : ℝ) * (b0 : ℝ) * (Q : ℝ) ^ (n - 2) +
                4 * (p : ℝ) * (p : ℝ) * ((p : ℝ) + 1) * (Q : ℝ) ^ (n - 1) *
                  (2 * ((p : ℝ) + 1) - (Q : ℝ))) := by
              rw [hfc_mul, hm1, hm2, hβ2_mul]; ring
      dsimp [B_real] at heq_αβ2
      have : 0 < (α2 + β2 * (1 / (Q : ℝ))) *
          (4 * (p : ℝ) ^ 2 * ((p : ℝ) + 1) * (Q : ℝ) ^ n) := by linarith
      exact pos_of_mul_pos_left this hdenom2.le
    have hpos := affine_pos_on_unit_grid hQ_pos hα2_pos hαβ2_pos hd0 hd1
    linarith

/-- Master binary certificate soundness theorem: if `checkBinaryAllNat n (M + 1) = true`
(`n ≥ 10`), then `maxNonOverlappingCard 2 n ≤ M`. -/
theorem maxBinaryNonOverlapping_le_of_cert {n M : ℕ} (hn : 10 ≤ n)
    (hcert : checkBinaryAllNat n (M + 1) = true) :
    maxNonOverlappingCard 2 n ≤ M := by
  apply maxNonOverlappingCard_le_of_profile_bound (by norm_num) (by omega)
  intro F _
  by_contra hgt
  have hge_M1 : M + 1 ≤ F.size := by omega
  let P_in := RealBinaryProfile.ofFeasible F
  have hsize_pos : 0 < P_in.size := by
    rw [RealBinaryProfile.size_ofFeasible]
    have : 0 < F.size := by omega
    exact_mod_cast this
  obtain ⟨P, ρ, hsize_eq, hρ_pos, _, hL, hR, hbal⟩ :=
    P_in.exists_balanced_profile (by omega)
  have hP_pos : 0 < P.size := by rwa [hsize_eq]
  obtain ⟨hρ_gt_half, hρ_le_top⟩ := P.root_bounds (by omega) hP_pos hρ_pos hL hR
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  let Q : ℕ := 2 * (n - 1) * 256
  have hQ_nat : 0 < Q := by dsimp [Q]; omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_nat
  have hQ_real : (Q : ℝ) = 512 * ((n : ℝ) - 1) := by
    dsimp [Q]; push_cast; rw [hn_sub]; ring
  let t : ℝ := ρ * (Q : ℝ) - 256 * ((n : ℝ) - 1)
  have ht_pos : 0 < t := by
    have hn1_nat : 0 < n - 1 := by omega
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      rw [← hn_sub]; exact_mod_cast hn1_nat
    dsimp [t]; rw [hQ_real]; nlinarith
  have ht_le : t ≤ 256 := by
    have hdenom_pos : (0 : ℝ) < 2 * ((n - 1 : ℕ) : ℝ) := by
      have : 0 < n - 1 := by omega
      have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hmul := (le_div_iff₀ hdenom_pos).mp hρ_le_top
    rw [hn_sub] at hmul
    dsimp [t]; rw [hQ_real]; linarith
  let k : ℕ := if 255 ≤ t then 255 else Nat.floor t
  have hk_lt : k < 256 := by
    dsimp [k]
    split_ifs with h255
    · omega
    · have ht_lt : t < (255 : ℕ) := by push_cast; linarith
      exact lt_trans ((Nat.floor_lt ht_pos.le).mpr ht_lt) (by omega)
  have hk_lo : (k : ℝ) ≤ t := by
    dsimp [k]
    split_ifs with h255
    · push_cast; exact h255
    · exact Nat.floor_le ht_pos.le
  have hk_hi : t ≤ (k : ℝ) + 1 := by
    dsimp [k]
    split_ifs with h255
    · push_cast; linarith
    · exact (Nat.lt_floor_add_one t).le
  let p_nat : ℕ := (n - 1) * 256 + k
  have hn1_pos_nat : 0 < n - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 10) hn)
  have hp_nat_pos : 0 < p_nat := Nat.add_pos_left (Nat.mul_pos hn1_pos_nat (by decide)) k
  have hp_real : (p_nat : ℝ) = 256 * ((n : ℝ) - 1) + (k : ℝ) := by
    dsimp [p_nat]; push_cast; rw [hn_sub]; ring
  have hρ_lo : (p_nat : ℝ) / (Q : ℝ) ≤ ρ := by
    rw [div_le_iff₀ hQ_pos, hp_real]
    dsimp [t] at hk_lo
    linarith
  have hρ_hi : ρ ≤ ((p_nat : ℝ) + 1) / (Q : ℝ) := by
    rw [le_div_iff₀ hQ_pos, hp_real]
    dsimp [t] at hk_hi
    linarith
  unfold checkBinaryAllNat at hcert
  rw [List.all_eq_true] at hcert
  have h1 := hcert (k / 16) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 (k % 16) (List.mem_range.mpr (by omega))
  have hk_div : 16 * (k / 16) + k % 16 = k := Nat.div_add_mod k 16
  rw [hk_div] at h2
  have hlt := checkBinaryCoreNat_sound hn hp_nat_pos h2 P
    hρ_gt_half.le hL hR hbal hρ_lo hρ_hi
  rw [hsize_eq, RealBinaryProfile.size_ofFeasible] at hlt
  have hlt_nat : F.size < M + 1 := by exact_mod_cast hlt
  omega

private lemma cert_binary_30 : checkBinaryAllNat 30 10887223 = true := rfl
private lemma cert_binary_31 : checkBinaryAllNat 31 21060860 = true := rfl
private lemma cert_binary_32 : checkBinaryAllNat 32 40785148 = true := rfl
private lemma cert_binary_33 : checkBinaryAllNat 33 79061628 = true := rfl
private lemma cert_binary_34 : checkBinaryAllNat 34 153405403 = true := rfl
private lemma cert_binary_35 : checkBinaryAllNat 35 297921981 = true := rfl

/-- **Binary Non-Overlapping Code Upper Bound (`n = 30`)**: `S_{30}(2) ≤ 10,887,222`
(strictly improving the prior best upper bound `11,190,039`). -/
theorem maxBinaryNonOverlapping_30_le : maxNonOverlappingCard 2 30 ≤ 10887222 :=
  maxBinaryNonOverlapping_le_of_cert (by norm_num) cert_binary_30

/-- **Binary Non-Overlapping Code Upper Bound (`n = 31`)**: `S_{31}(2) ≤ 21,060,859`
(strictly improving the prior best upper bound `21,644,022`). -/
theorem maxBinaryNonOverlapping_31_le : maxNonOverlappingCard 2 31 ≤ 21060859 :=
  maxBinaryNonOverlapping_le_of_cert (by norm_num) cert_binary_31

/-- **Binary Non-Overlapping Code Upper Bound (`n = 32`)**: `S_{32}(2) ≤ 40,785,147`
(strictly improving the prior best upper bound `41,909,716`). -/
theorem maxBinaryNonOverlapping_32_le : maxNonOverlappingCard 2 32 ≤ 40785147 :=
  maxBinaryNonOverlapping_le_of_cert (by norm_num) cert_binary_32

/-- **Binary Non-Overlapping Code Upper Bound (`n = 33`)**: `S_{33}(2) ≤ 79,061,627`
(strictly improving the prior best upper bound `81,232,962`). -/
theorem maxBinaryNonOverlapping_33_le : maxNonOverlappingCard 2 33 ≤ 79061627 :=
  maxBinaryNonOverlapping_le_of_cert (by norm_num) cert_binary_33

/-- **Binary Non-Overlapping Code Upper Bound (`n = 34`)**: `S_{34}(2) ≤ 153,405,402`
(strictly improving the prior best upper bound `157,602,775`). -/
theorem maxBinaryNonOverlapping_34_le : maxNonOverlappingCard 2 34 ≤ 153405402 :=
  maxBinaryNonOverlapping_le_of_cert (by norm_num) cert_binary_34

/-- **Binary Non-Overlapping Code Upper Bound (`n = 35`)**: `S_{35}(2) ≤ 297,921,980`
(strictly improving the prior best upper bound `306,044,776`). -/
theorem maxBinaryNonOverlapping_35_le : maxNonOverlappingCard 2 35 ≤ 297921980 :=
  maxBinaryNonOverlapping_le_of_cert (by norm_num) cert_binary_35

/-- Direct `Fin n → Fin 2` formulation of all six improved binary upper bounds (`30 ≤ n ≤ 35`). -/
theorem binaryNonOverlappingFin_bounds :
    (∀ C : Finset (Fin 30 → Fin 2), IsNonOverlappingFin C → C.card ≤ 10887222) ∧
    (∀ C : Finset (Fin 31 → Fin 2), IsNonOverlappingFin C → C.card ≤ 21060859) ∧
    (∀ C : Finset (Fin 32 → Fin 2), IsNonOverlappingFin C → C.card ≤ 40785147) ∧
    (∀ C : Finset (Fin 33 → Fin 2), IsNonOverlappingFin C → C.card ≤ 79061627) ∧
    (∀ C : Finset (Fin 34 → Fin 2), IsNonOverlappingFin C → C.card ≤ 153405402) ∧
    (∀ C : Finset (Fin 35 → Fin 2), IsNonOverlappingFin C → C.card ≤ 297921980) :=
  ⟨fun _ h => (card_fin_le_maxNonOverlappingCard h).trans maxBinaryNonOverlapping_30_le,
   fun _ h => (card_fin_le_maxNonOverlappingCard h).trans maxBinaryNonOverlapping_31_le,
   fun _ h => (card_fin_le_maxNonOverlappingCard h).trans maxBinaryNonOverlapping_32_le,
   fun _ h => (card_fin_le_maxNonOverlappingCard h).trans maxBinaryNonOverlapping_33_le,
   fun _ h => (card_fin_le_maxNonOverlappingCard h).trans maxBinaryNonOverlapping_34_le,
   fun _ h => (card_fin_le_maxNonOverlappingCard h).trans maxBinaryNonOverlapping_35_le⟩

end TruthMines.NonOverlappingCodes
