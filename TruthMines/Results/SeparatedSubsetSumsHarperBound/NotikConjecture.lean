/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.ClearExcept
public import TruthMines.Results.SeparatedSubsetSumsHarperBound.SubsetSumPrefixes
public import TruthMines.Results.SeparatedSubsetSumsHarperBound.CascadeProfiles

/-!
# Resolution of Esther Notik's Conjecture on Separated Subset Sums at the Harper Bound

This module resolves **Esther Notik's Conjecture** (`arXiv:2611.17360v1`, Section 7, Item 4) in
full generality for every dimension `n ≥ 6`:

* **Real `1`-separated threshold (`notik_conjecture_real` / `notik_conjecture_realSeparatedThreshold`)**:
  For every `n ≥ 6` and every positive real `n`-tuple `x : Fin n → ℝ` whose `2^n` subset sums are
  pairwise separated by at least `1` (`IsOneSeparatedPosTuple n x`),
  `∃ i : Fin n, (harperH n + 1 : ℝ) ≤ x i`, and hence
  `((harperH n + 1 : ℕ) : ℝ) ≤ realSeparatedThreshold n`.
* **Integer distinct-subset-sum corollary (`erdos_distinct_subset_sums_harper_plus_one` /
  `harperH_succ_le_intDistinctSubsetSumMin`, Erdős Problem #1 / OEIS A276661)**:
  For every `n ≥ 6` and every positive integer `n`-tuple `a : Fin n → ℕ` with pairwise distinct
  subset sums (`IsDistinctSubsetSumPosIntTuple n a`), `∃ i : Fin n, harperH n + 1 ≤ a i`, and
  `harperH n + 1 ≤ intDistinctSubsetSumMin n`.
* **Exact threshold dichotomy (`realSeparatedThreshold_eq_harperH_iff` and
  `intDistinctSubsetSumMin_eq_harperH_iff`)**:
  For all `n ≥ 1`, `realSeparatedThreshold n = harperH n ↔ n ≤ 5` and
  `intDistinctSubsetSumMin n = harperH n ↔ n ≤ 5`.

## Proof Architecture

1. **Baseline Harper bound and small-dimension sharpness (`1 ≤ n ≤ 5`)**:
   Evaluating `harperCascade n (k0 n) = k0 n + harperH n` immediately gives `f_ℝ(n) ≥ H_n` for all
   `n ≥ 1`, matched for `1 ≤ n ≤ 5` by `[1]`, `[1, 2]`, `[1, 2, 4]`, `[3, 5, 6, 7]`, and
   `[3, 6, 11, 12, 13]`.
2. **Depth-stratified critical cuts (`HasCritCuts L m x`) and universal top-bit exclusion**:
   Under `x_last < H_n + 1`, `closedNbhd (sumPrefix x (k0 n + o)) = sumPrefix x (u0 n + o)` and
   `closedNbhd (sumPrefix x (Am n - o)) = sumPrefix x (Bm n - o)` hold for all binary offsets
   `o = e_1 + 3 e_2 + 10 e_3`. Complement duality paired with exact slice decomposition proves that
   at every such critical cut `(s, u)`, `nthMask x s` omits the top coordinate and
   `nthVal x u = nthVal x s + x_last`.
3. **Two-step self-similar reduction (`Q_{r+3} → Q_{r+1}`) and shift-invariant five-pair collision**:
   Two applications of the `Q_{r+3} → Q_{r+1}` reduction (`n = r + 5 → r + 3 → r + 1`, `r ≥ 1`)
   together with the two end-cut gap lemmas and the `s = k0 n + 5` cascade bound yield eight
   dimension-independent shift-invariant linear inequalities linking `(x_{n-4}, ..., x_n)` and
   `δ = v^{(r+1)}_{k_0(r+1)+1} - v^{(r+1)}_{k_0(r+1)}`, where both `M_0 = nthMask x₄ (k0 (r + 1))`
   and `M_1 = nthMask x₄ (k0 (r + 1) + 1)` omit `Fin.last r`. Five equal-cardinality subset pairs
   supported on `{M_0, M_1} × 𝒫({n - 4, ..., n})` then force an impossible `1`-separation system.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SeparatedSubsetSumsHarperBound

open Finset

/-! ## Coordinate Projections and Subset-Sum Lifting -/

/-- Drop the top coordinate `Fin.last m` of a tuple on `Fin (m + 1)`. -/
def init1 {m : ℕ} (x : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  fun i => x i.castSucc

/-- Drop the top two coordinates of a tuple on `Fin (m + 2)`. -/
def init2 {m : ℕ} (x : Fin (m + 2) → ℝ) : Fin m → ℝ :=
  init1 (init1 x)

@[simp] theorem subsetSum_map_castSuccEmb {m : ℕ} (x : Fin (m + 1) → ℝ) (B : Finset (Fin m)) :
    subsetSum x (B.map Fin.castSuccEmb) = subsetSum (init1 x) B := by
  simp [subsetSum, init1, sum_map]

/-- Lift a mask `M : Finset (Fin (r + 1))` four levels into `Fin (r + 5)` via `castSuccEmb`. -/
def lift4 {r : ℕ} (M : Finset (Fin (r + 1))) : Finset (Fin (r + 5)) :=
  (((M.map Fin.castSuccEmb).map Fin.castSuccEmb).map Fin.castSuccEmb).map Fin.castSuccEmb

theorem subsetSum_lift4 {r : ℕ} (x : Fin (r + 5) → ℝ) (M : Finset (Fin (r + 1))) :
    subsetSum x (lift4 M) = subsetSum (init2 (init2 x)) M := by
  simp [lift4, init2]

theorem val_lt_of_mem_lift4_notMem_last {r : ℕ} {M : Finset (Fin (r + 1))}
    (hnot : Fin.last r ∉ M) {j : Fin (r + 5)} (hj : j ∈ lift4 M) :
    (j : ℕ) < r := by
  simp only [lift4, mem_map, Fin.castSuccEmb_apply] at hj
  rcases hj with ⟨i₃, ⟨i₂, ⟨i₁, ⟨i₀, hi₀, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  have hne : i₀ ≠ Fin.last r := fun h => hnot (h ▸ hi₀)
  have hlt : (i₀ : ℕ) < r := lt_of_le_of_ne (Fin.le_last i₀) (Fin.val_ne_of_ne hne)
  simpa using hlt

/-! ## Baseline Harper Bound `f_ℝ(n) ≥ H_n` and Exact Sharpness for `1 ≤ n ≤ 5` -/

theorem harperH_mono {a b : ℕ} (hab : a ≤ b) : harperH a ≤ harperH b := by
  dsimp [harperH]
  exact sum_le_sum_of_subset (range_mono hab)

theorem harperH_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ harperH n := by
  calc 1 = harperH 1 := by decide
    _ ≤ harperH n := harperH_mono hn

/-- **Costa–Della Fiore / Notik Baseline Bound**: Every positive real `1`-separated `n`-tuple
(`n ≥ 1`) has at least one coordinate `≥ harperH n`. -/
theorem harperH_le_of_oneSeparated {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : IsOneSeparatedPosTuple n x) :
    ∃ i : Fin n, (harperH n : ℝ) ≤ x i := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨0, ?_⟩
    have hsep := hx.2 {0} ∅ (by decide)
    have hpos := hx.1 0
    have hH1 : (harperH 1 : ℝ) = 1 := by norm_num [harperH]
    simp only [subsetSum, sum_singleton, sum_empty, sub_zero, abs_of_pos hpos] at hsep
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨σ, hstrict, hy_sep⟩ := exists_strictMono_perm_of_oneSeparated hx
    let y := x ∘ σ
    have hy : StrictSubsetSumOrder (m + 1) y := .of_oneSeparated hy_sep hstrict
    refine ⟨σ (Fin.last m), ?_⟩
    change (harperH (m + 1) : ℝ) ≤ y (Fin.last m)
    by_contra hlt
    rw [not_le] at hlt
    have hHpos : 1 ≤ harperH (m + 1) := harperH_pos (by omega)
    let H' : ℕ := harperH (m + 1) - 1
    have hlt' : y (Fin.last m) < (H' : ℝ) + 1 := by
      have : (H' : ℝ) + 1 = (harperH (m + 1) : ℝ) := by
        dsimp [H']; rw [Nat.cast_sub hHpos]; norm_num
      linarith
    have hv0 : ValidOffset (m + 1) 0 0 0 := ⟨by omega, by omega, by omega, fun _ => rfl, fun _ => rfl⟩
    obtain ⟨hk1, hu_le, hcas, _, _, _, _⟩ := crit_cut_bounds_and_eval (m := m + 1) (by omega) hv0
    simp only [Nat.mul_zero, Nat.add_zero] at hk1 hu_le hcas
    have hsH' : k0 (m + 1) + H' ≤ 2 ^ (m + 1) := by
      dsimp [u0, H'] at hu_le ⊢; omega
    have hsub := closedNbhd_sumPrefix_subset_of_lt_succ hy_sep hy hlt' hk1 hsH'
    have hcard_le := card_le_card hsub
    rw [card_sumPrefix hy hsH'] at hcard_le
    have hiso : harperCascade (m + 1) (k0 (m + 1)) ≤ #(closedNbhd (sumPrefix y (k0 (m + 1)))) := by
      simpa [card_sumPrefix hy (by omega : k0 (m + 1) ≤ 2 ^ (m + 1))] using
        harper_isoperimetric (sumPrefix y (k0 (m + 1)))
    rw [hcas] at hiso
    dsimp [u0, H', y] at hiso hcard_le
    omega

theorem harperH_le_realSeparatedThreshold {n : ℕ} (hn : 1 ≤ n) :
    (harperH n : ℝ) ≤ realSeparatedThreshold n :=
  le_realSeparatedThreshold_of_forall (fun _ hx => harperH_le_of_oneSeparated hn hx) hn

theorem harperH_le_intDistinctSubsetSumMin {n : ℕ} (hn : 1 ≤ n) :
    harperH n ≤ intDistinctSubsetSumMin n := by
  apply le_intDistinctSubsetSumMin_of_forall
  intro a ha
  obtain ⟨i, hi⟩ := harperH_le_of_oneSeparated hn (isOneSeparatedPosTuple_of_distinctInt ha)
  exact ⟨i, by exact_mod_cast hi⟩

/-- Explicit integer tuples attaining `max_i a_i = harperH n` for `1 ≤ n ≤ 5`. -/
def harperSharpWitness : (n : ℕ) → Fin n → ℕ
  | 1 => ![1]
  | 2 => ![1, 2]
  | 3 => ![1, 2, 4]
  | 4 => ![3, 5, 6, 7]
  | 5 => ![3, 6, 11, 12, 13]
  | _ => fun i => 2 ^ (i : ℕ)

theorem harperSharpWitness_spec {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    IsDistinctSubsetSumPosIntTuple n (harperSharpWitness n) ∧
    ∀ i : Fin n, harperSharpWitness n i ≤ harperH n := by
  have hdec :
      (∀ i : Fin n, 0 < harperSharpWitness n i) ∧
      (∀ A B : Finset (Fin n),
        (∑ i ∈ A, harperSharpWitness n i) = (∑ i ∈ B, harperSharpWitness n i) → A = B) ∧
      (∀ i : Fin n, harperSharpWitness n i ≤ harperH n) := by
    interval_cases n <;> decide
  exact ⟨⟨hdec.1, hdec.2.1⟩, hdec.2.2⟩

theorem intDistinctSubsetSumMin_eq_harperH_of_le_five {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    intDistinctSubsetSumMin n = harperH n := by
  apply le_antisymm _ (harperH_le_intDistinctSubsetSumMin hn1)
  apply Nat.sInf_le
  exact ⟨harperSharpWitness n, (harperSharpWitness_spec hn1 hn5).1, (harperSharpWitness_spec hn1 hn5).2⟩

theorem realSeparatedThreshold_eq_harperH_of_le_five {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    realSeparatedThreshold n = (harperH n : ℝ) := by
  apply le_antisymm _ (harperH_le_realSeparatedThreshold hn1)
  apply csInf_le ⟨0, by rintro M ⟨x, hx, hM⟩; exact le_trans (le_of_lt (hx.1 ⟨0, by omega⟩)) (hM _)⟩
  obtain ⟨hdist, hle⟩ := harperSharpWitness_spec hn1 hn5
  refine ⟨fun i => (harperSharpWitness n i : ℝ), isOneSeparatedPosTuple_of_distinctInt hdist, ?_⟩
  intro i
  dsimp only
  exact Nat.cast_le.mpr (hle i)

/-! ## Depth-Stratified Critical Cuts and Universal Top-Bit Exclusion -/

/-- Stratified offset predicate at recursion depth `L ∈ {1, 2, 3}`. -/
def LevelOffset (L e1 e2 e3 : ℕ) : Prop :=
  e1 ≤ 1 ∧ e2 ≤ 1 ∧ e3 ≤ 1 ∧ (L < 2 → e2 = 0) ∧ (L < 3 → e3 = 0)

theorem LevelOffset.toValidOffset {L m e1 e2 e3 : ℕ} (hLm : 2 * L ≤ m)
    (h : LevelOffset L e1 e2 e3) : ValidOffset m e1 e2 e3 :=
  ⟨h.1, h.2.1, h.2.2.1, fun hm4 => h.2.2.2.1 (by omega), fun hm6 => h.2.2.2.2 (by omega)⟩

theorem LevelOffset.lift_pair {L e2 e3 : ℕ} (hL1 : 1 ≤ L) (h : LevelOffset L e2 e3 0) :
    LevelOffset (L + 1) 0 e2 e3 ∧ LevelOffset (L + 1) 1 e2 e3 := by
  rcases h with ⟨he2, he3, _, hL2, _⟩
  refine ⟨⟨by omega, he2, he3, fun hlt => by omega, fun hlt => hL2 (by omega)⟩,
    ⟨by omega, he2, he3, fun hlt => by omega, fun hlt => hL2 (by omega)⟩⟩

/-- Exactness of all depth-`L` critical prefix neighborhoods `(k0 m + o, u0 m + o)` and
`(Am m - o, Bm m - o)` on `Q_m`. -/
def HasCritCuts (L m : ℕ) (x : Fin m → ℝ) : Prop :=
  ∀ e1 e2 e3 : ℕ, LevelOffset L e1 e2 e3 →
    let o := e1 + 3 * e2 + 10 * e3
    closedNbhd (sumPrefix x (k0 m + o)) = sumPrefix x (u0 m + o) ∧
    closedNbhd (sumPrefix x (Am m - o)) = sumPrefix x (Bm m - o)

theorem hasCritCuts_of_lt_succ {L r : ℕ} (hL1 : 1 ≤ L) (hLm : 2 * L ≤ r + 1)
    {x : Fin (r + 1) → ℝ} (hsep : IsOneSeparatedPosTuple (r + 1) x)
    (hx : StrictSubsetSumOrder (r + 1) x)
    (hlt : x (Fin.last r) < (harperH (r + 1) : ℝ) + 1) :
    HasCritCuts L (r + 1) x := by
  intro e1 e2 e3 hlo
  dsimp only
  have hv : ValidOffset (r + 1) e1 e2 e3 := hlo.toValidOffset hLm
  obtain ⟨hk1, hu_le, hcas_k, hAm1, ho_lt, hBm_le, hcas_A⟩ :=
    crit_cut_bounds_and_eval (m := r + 1) (by omega) hv
  let o := e1 + 3 * e2 + 10 * e3
  have hu_eq : (k0 (r + 1) + o) + harperH (r + 1) = u0 (r + 1) + o := by
    dsimp [u0]; omega
  have hB_eq : (Am (r + 1) - o) + harperH (r + 1) = Bm (r + 1) - o := by
    dsimp [Bm]; omega
  refine ⟨?_, ?_⟩
  · rw [← hu_eq] at hu_le hcas_k ⊢
    exact closedNbhd_sumPrefix_eq_of_lt_succ hsep hx hlt hk1 hu_le hcas_k
  · rw [← hB_eq] at hBm_le hcas_A ⊢
    exact closedNbhd_sumPrefix_eq_of_lt_succ hsep hx hlt hAm1 hBm_le hcas_A

/-- **Universal Top-Bit Exclusion**: Whenever `closedNbhd (sumPrefix x s) = sumPrefix x u` and
`closedNbhd (sumPrefix x (s - 1)) ⊆ sumPrefix x (u - 1)` on `Fin (r + 1)`, the `s`-th subset
`nthMask x s` omits `Fin.last r` and `nthVal x u = nthVal x s + x (Fin.last r)`. -/
theorem notMem_last_of_closedNbhd_eq_and_pred_subset {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : StrictSubsetSumOrder (r + 1) x) {s u : ℕ}
    (hs1 : 1 ≤ s) (hsu : s ≤ u) (hu2 : u ≤ 2 ^ (r + 1))
    (hnb : closedNbhd (sumPrefix x s) = sumPrefix x u)
    (hpred : closedNbhd (sumPrefix x (s - 1)) ⊆ sumPrefix x (u - 1)) :
    Fin.last r ∉ nthMask x s ∧ nthVal x u = nthVal x s + x (Fin.last r) := by
  have hnot : Fin.last r ∉ nthMask x s := by
    intro hmem
    let s' := s - 1
    have hs'_eq : s' + 1 = s := by omega
    have hs'_lt : s' < 2 ^ (r + 1) := by omega
    have hmem' : Fin.last r ∈ nthMask x (s' + 1) := by rwa [hs'_eq]
    have hdich := (topCount_succ_dichotomy hx hs'_lt).2 hmem'
    have htc_s : topCount x s = topCount x s' + 1 := by
      simpa [hs'_eq] using hdich.1
    let a := s - topCount x s
    have ha_s' : s' - topCount x s' = a := by omega
    obtain ⟨_, _, _, _, _, _, _, _, hnb_a, _⟩ := exact_prefix_slice_decomp hx hs1 hsu hu2 hnb
    change closedNbhd (sumPrefix (init1 x) a) = sumPrefix (init1 x) (u - a) at hnb_a
    obtain ⟨hs0', _, _⟩ := slice_is_sumPrefix hx s'
    have hsum_s' : s' = #(slice0 (sumPrefix x s')) + topCount x s' := by
      have h := card_eq_card_slice0_add_card_slice1 (sumPrefix x s')
      rw [card_sumPrefix hx (le_of_lt hs'_lt)] at h; exact h
    have hc0' : #(slice0 (sumPrefix x s')) = a := by omega
    rw [hc0'] at hs0'
    change slice0 (sumPrefix x s') = sumPrefix (init1 x) a at hs0'
    obtain ⟨hnb0', hnb1'⟩ := slice_closedNbhd_sumPrefix hx s'
    have hx₀ : StrictSubsetSumOrder r (init1 x) := hx.init
    have ha_le : a ≤ 2 ^ r := by
      rw [← hc0']
      calc #(slice0 (sumPrefix x s')) ≤ #(univ : Finset (Finset (Fin r))) := card_le_univ _
        _ = 2 ^ r := by simp
    have hua_le : u - a ≤ 2 ^ r := by
      obtain ⟨_, _, h, _⟩ := exact_prefix_slice_decomp hx hs1 hsu hu2 hnb; exact h
    have hsub0 : sumPrefix (init1 x) (u - a) ⊆ slice0 (closedNbhd (sumPrefix x s')) := by
      rw [← hnb_a, ← hs0', hnb0']
    have hsub1 : sumPrefix (init1 x) a ⊆ slice1 (closedNbhd (sumPrefix x s')) := by
      rw [← hs0', hnb1']; exact subset_union_right
    have hcard0 := card_le_card hsub0
    have hcard1 := card_le_card hsub1
    rw [card_sumPrefix hx₀ hua_le] at hcard0
    rw [card_sumPrefix hx₀ ha_le] at hcard1
    have htot := card_eq_card_slice0_add_card_slice1 (closedNbhd (sumPrefix x s'))
    have hpred_card := card_le_card hpred
    rw [card_sumPrefix hx (by omega : u - 1 ≤ 2 ^ (r + 1))] at hpred_card
    change #(closedNbhd (sumPrefix x s')) ≤ u - 1 at hpred_card
    have hau : a ≤ u := by omega
    omega
  exact ⟨hnot, nthVal_eq_add_last_of_closedNbhd_eq hx hs1 hsu hu2 hnb hnot⟩

/-- Under `HasCritCuts L (r + 1) x`, every critical cut `k0 (r + 1) + o` and `Am (r + 1) - o`
omits `Fin.last r` and translates under `+ x (Fin.last r)` to `u0 (r + 1) + o` and `Bm (r + 1) - o`. -/
theorem crit_cut_notMem_and_translate {L r e1 e2 e3 : ℕ} (hLm : 2 * L ≤ r + 1)
    (hL1 : 1 ≤ L) {x : Fin (r + 1) → ℝ} (hx : StrictSubsetSumOrder (r + 1) x)
    (hcrit : HasCritCuts L (r + 1) x) (hlo : LevelOffset L e1 e2 e3) :
    let o := e1 + 3 * e2 + 10 * e3
    Fin.last r ∉ nthMask x (k0 (r + 1) + o) ∧
    nthVal x (u0 (r + 1) + o) = nthVal x (k0 (r + 1) + o) + x (Fin.last r) ∧
    Fin.last r ∉ nthMask x (Am (r + 1) - o) ∧
    nthVal x (Bm (r + 1) - o) = nthVal x (Am (r + 1) - o) + x (Fin.last r) := by
  dsimp only
  let o := e1 + 3 * e2 + 10 * e3
  have hv := hlo.toValidOffset hLm
  obtain ⟨hk1, hu_le, _, hAm1, ho_lt, hBm_le, _⟩ :=
    crit_cut_bounds_and_eval (m := r + 1) (by omega) hv
  obtain ⟨hnb_k, hnb_A⟩ := hcrit e1 e2 e3 hlo
  obtain ⟨_, _, huAm, hBmk, _, _, _, _⟩ := algebraic_param_laws (r + 1) (by omega)
  have hku : k0 (r + 1) + o ≤ u0 (r + 1) + o := by dsimp [u0]; omega
  have hAB : Am (r + 1) - o ≤ Bm (r + 1) - o := by dsimp [Bm]; omega
  have hpred_k : closedNbhd (sumPrefix x (k0 (r + 1) + o - 1)) ⊆
      sumPrefix x (u0 (r + 1) + o - 1) := by
    have hsubA : closedNbhd (sumPrefix x (Am (r + 1) - o)) ⊆ sumPrefix x (Bm (r + 1) - o) := by
      rw [hnb_A]
    have hcompl := (closedNbhd_subset_sumPrefix_compl_iff hx (hAB.trans hBm_le) hBm_le).mp hsubA
    have heq1 : 2 ^ (r + 1) - (Bm (r + 1) - o) = k0 (r + 1) + o - 1 := by omega
    have heq2 : 2 ^ (r + 1) - (Am (r + 1) - o) = u0 (r + 1) + o - 1 := by omega
    rwa [heq1, heq2] at hcompl
  have hpred_A : closedNbhd (sumPrefix x (Am (r + 1) - o - 1)) ⊆
      sumPrefix x (Bm (r + 1) - o - 1) := by
    have hsubk : closedNbhd (sumPrefix x (k0 (r + 1) + o)) ⊆ sumPrefix x (u0 (r + 1) + o) := by
      rw [hnb_k]
    have hcompl := (closedNbhd_subset_sumPrefix_compl_iff hx (hku.trans hu_le) hu_le).mp hsubk
    have heq1 : 2 ^ (r + 1) - (u0 (r + 1) + o) = Am (r + 1) - o - 1 := by omega
    have heq2 : 2 ^ (r + 1) - (k0 (r + 1) + o) = Bm (r + 1) - o - 1 := by omega
    rwa [heq1, heq2] at hcompl
  obtain ⟨hnk, hvk⟩ := notMem_last_of_closedNbhd_eq_and_pred_subset hx hk1 hku hu_le hnb_k hpred_k
  obtain ⟨hnA, hvA⟩ := notMem_last_of_closedNbhd_eq_and_pred_subset hx hAm1 hAB hBm_le hnb_A hpred_A
  exact ⟨hnk, hvk, hnA, hvA⟩

/-! ## Master Two-Step Self-Similar Reduction (`Q_{r+3} → Q_{r+1}`) -/

private theorem two_le_k0 {d : ℕ} (hd : 3 ≤ d) : 2 ≤ k0 d := by
  by_cases hd8 : d < 8
  · interval_cases d <;> decide
  · rcases Nat.even_or_odd' d with ⟨q, rfl | rfl⟩
    · obtain ⟨hk_lo, _⟩ := rem_upper_bounds q (by omega)
      have := (param_identities_even q (by omega)).1; omega
    · obtain ⟨hk_lo, _⟩ := rem_upper_bounds q (by omega)
      have := (param_identities_odd q (by omega)).1; omega

private theorem two_le_Am {d : ℕ} (hd : 2 ≤ d) : 2 ≤ Am d := by
  by_cases hd8 : d < 8
  · interval_cases d <;> decide
  · rcases Nat.even_or_odd' d with ⟨q, rfl | rfl⟩
    · obtain ⟨_, _, _, _, ha_lo, _⟩ := rem_upper_bounds q (by omega)
      have := (param_identities_even q (by omega)).2.2.2.1; omega
    · obtain ⟨_, _, _, _, ha_lo, _⟩ := rem_upper_bounds (q + 1) (by omega)
      have := (param_identities_odd q (by omega)).2.2.2.1; omega

private theorem Am_add_three_le_harperCascade_c0_add_three {d : ℕ} (hd : 5 ≤ d) :
    Am d + 3 ≤ harperCascade d (c0 d + 3) := by
  by_cases hd8 : d < 8
  · interval_cases d <;> decide
  · have hAm_ge : 21 ≤ Am d := by
      rcases Nat.even_or_odd' d with ⟨q, rfl | rfl⟩
      · obtain ⟨_, _, _, _, ha_lo, _⟩ := rem_upper_bounds q (by omega)
        have := (param_identities_even q (by omega)).2.2.2.1; omega
      · obtain ⟨_, _, _, _, ha_lo, _⟩ := rem_upper_bounds (q + 1) (by omega)
        have := (param_identities_odd q (by omega)).2.2.2.1; omega
    have hsh := harperCascade_c0_shift d (by omega) (d := 3) (by omega)
    have hv : shiftC0Nat 3 = 6 := rfl
    rw [hv] at hsh; omega

private theorem harperH_two : harperH 2 = 2 := by decide
private theorem harperH_three : harperH 3 = 4 := by decide
private theorem harperH_six : harperH 6 = 23 := by decide

private theorem card_slice1_sumPrefix_eq_topCount {m : ℕ} (x : Fin (m + 1) → ℝ) (s : ℕ) :
    #(slice1 (sumPrefix x s)) = topCount x s := rfl

private theorem topCount_le_two_pow {m : ℕ} (x : Fin (m + 1) → ℝ) (s : ℕ) :
    topCount x s ≤ 2 ^ m := by
  dsimp [topCount]
  calc #(slice1 (sumPrefix x s)) ≤ #(univ : Finset (Finset (Fin m))) := card_le_univ _
    _ = 2 ^ m := by simp

private theorem slice0_mono {m : ℕ} {S T : Finset (Finset (Fin (m + 1)))} (h : S ⊆ T) :
    slice0 S ⊆ slice0 T :=
  fun B hB => mem_filter.mpr ⟨mem_univ B, h (mem_filter.mp hB).2⟩

private theorem mem_slice0_iff {m : ℕ} {S : Finset (Finset (Fin (m + 1)))} {B : Finset (Fin m)} :
    B ∈ slice0 S ↔ B.map Fin.castSuccEmb ∈ S := by
  simp [slice0]

private theorem mem_sumPrefix_iff_sumRank_lt {m : ℕ} (x : Fin m → ℝ) (s : ℕ)
    (A : Finset (Fin m)) : A ∈ sumPrefix x s ↔ sumRank x A < s := by
  simp [sumPrefix]

attribute [local irreducible]
  k0 Am c0 harperH topCount slice0 slice1 sumPrefix sumRank nthMask closedNbhd harperCascade

local macro "fast_omega" : tactic =>
  `(tactic| first
    | omega (config := { splitNatSub := false, splitDisjunctions := false })
    | omega)

set_option maxHeartbeats 400000 in
/-- **Two-Step Self-Similar Reduction**: If `x : Fin (r + 3) → ℝ` (`1 ≤ r`, `1 ≤ L ≤ 2`,
`2 * (L + 1) ≤ r + 3`) satisfies `HasCritCuts (L + 1) (r + 3) x`, then `x₂ := init2 x` on
`Fin (r + 1)` satisfies `HasCritCuts L (r + 1) x₂`, and for every `(e2, e3)` with
`LevelOffset L e2 e3 0` (`o0 = 3 * e2 + 10 * e3`, `o2 = e2 + 3 * e3`):
* `nthVal x (k0 (r + 3) + o0) = nthVal x₂ (k0 (r + 1) + o2) + x ((Fin.last r).castSucc.castSucc)`,
* `nthVal x (k0 (r + 3) + 1 + o0) = nthVal x₂ (k0 (r + 1) + o2) + x ((Fin.last (r + 1)).castSucc)`. -/
theorem two_step_self_similar_reduction {L r : ℕ} (hr : 1 ≤ r) (hL1 : 1 ≤ L) (hL2 : L ≤ 2)
    (hLm : 2 * (L + 1) ≤ r + 3) {x : Fin (r + 3) → ℝ} (hx : StrictSubsetSumOrder (r + 3) x)
    (hcrit : HasCritCuts (L + 1) (r + 3) x) :
    let x₂ := init2 x
    HasCritCuts L (r + 1) x₂ ∧
    ∀ e2 e3 : ℕ, LevelOffset L e2 e3 0 →
      let o0 := 3 * e2 + 10 * e3
      let o2 := e2 + 3 * e3
      nthVal x (k0 (r + 3) + o0) =
        nthVal x₂ (k0 (r + 1) + o2) + x ((Fin.last r).castSucc.castSucc) ∧
      nthVal x (k0 (r + 3) + 1 + o0) =
        nthVal x₂ (k0 (r + 1) + o2) + x ((Fin.last (r + 1)).castSucc) := by
  intro x₂
  let x₁ : Fin (r + 2) → ℝ := init1 x
  have hx₁ : StrictSubsetSumOrder (r + 2) x₁ := hx.init
  have hx₂ : StrictSubsetSumOrder (r + 1) x₂ := hx₁.init
  -- Core 2-step reduction at a single pair (e2, e3)
  have hcore : ∀ e2 e3 : ℕ, LevelOffset L e2 e3 0 →
      let o0 := 3 * e2 + 10 * e3
      let o2 := e2 + 3 * e3
      closedNbhd (sumPrefix x₂ (k0 (r + 1) + o2)) = sumPrefix x₂ (u0 (r + 1) + o2) ∧
      closedNbhd (sumPrefix x₂ (Am (r + 1) - o2)) = sumPrefix x₂ (Bm (r + 1) - o2) ∧
      nthVal x (k0 (r + 3) + o0) = nthVal x₂ (u0 (r + 1) + o2) ∧
      nthVal x (k0 (r + 3) + 1 + o0) =
        nthVal x₂ (k0 (r + 1) + o2) + x ((Fin.last (r + 1)).castSucc) := by
    intro e2 e3 hlo2
    dsimp only
    let o0 := 3 * e2 + 10 * e3
    let o2 := e2 + 3 * e3
    obtain ⟨hlo_0, hlo_1⟩ := hlo2.lift_pair hL1
    have hv0 : ValidOffset (r + 3) 0 e2 e3 := hlo_0.toValidOffset hLm
    have hv1 : ValidOffset (r + 3) 1 e2 e3 := hlo_1.toValidOffset hLm
    have hv_sub : ValidOffset (r + 1) e2 e3 0 := hlo2.toValidOffset (by fast_omega)
    obtain ⟨hk0_1, hu0_le, _, hAm0_1, ho0_lt, hBm0_le, _⟩ :=
      crit_cut_bounds_and_eval (m := r + 3) (by fast_omega) hv0
    obtain ⟨hk1_1, hu1_le, _, hAm1_1, ho1_lt, hBm1_le, _⟩ :=
      crit_cut_bounds_and_eval (m := r + 3) (by fast_omega) hv1
    obtain ⟨hsub_k1, hsub_u_le, hsub_cas_k, hsub_Am1, hsub_o_lt, hsub_Bm_le, hsub_cas_A⟩ :=
      crit_cut_bounds_and_eval (m := r + 1) (by fast_omega) hv_sub
    simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at hk0_1 hu0_le hAm0_1 ho0_lt hBm0_le hsub_k1 hsub_u_le hsub_cas_k hsub_Am1 hsub_o_lt hsub_Bm_le hsub_cas_A
    obtain ⟨hnb_k0, hnb_A0⟩ := hcrit 0 e2 e3 hlo_0
    obtain ⟨hnb_k1, hnb_A1⟩ := hcrit 1 e2 e3 hlo_1
    simp only [Nat.zero_add] at hnb_k0 hnb_A0
    have h0o0 : 3 * e2 + 10 * e3 = o0 := rfl
    have h1o0 : 1 + 3 * e2 + 10 * e3 = 1 + o0 := by dsimp [o0]; fast_omega
    rw [h0o0] at hk0_1 hu0_le hAm0_1 ho0_lt hBm0_le hnb_k0 hnb_A0
    rw [h1o0] at hk1_1 hu1_le hAm1_1 ho1_lt hBm1_le hnb_k1 hnb_A1
    -- Step 1 at k0(r+3) + o0 and k0(r+3) + 1 + o0
    have hku0 : k0 (r + 3) + o0 ≤ u0 (r + 3) + o0 := by dsimp [u0]; fast_omega
    have hku1 : k0 (r + 3) + (1 + o0) ≤ u0 (r + 3) + (1 + o0) := by dsimp [u0]; fast_omega
    obtain ⟨hc0_le, ha0_le, _, _, _, _, _, hFc0, hnb_a0, hFa0⟩ :=
      exact_prefix_slice_decomp hx hk0_1 hku0 hu0_le hnb_k0
    obtain ⟨hc1_le, ha1_le, _, _, _, _, _, hFc1, hnb_a1, hFa1⟩ :=
      exact_prefix_slice_decomp hx hk1_1 hku1 hu1_le hnb_k1
    let c_0 := topCount x (k0 (r + 3) + o0)
    let a_0 := (k0 (r + 3) + o0) - c_0
    let c_1 := topCount x (k0 (r + 3) + (1 + o0))
    let a_1 := (k0 (r + 3) + (1 + o0)) - c_1
    have hst0 := step1_unique_k0 (m := r + 3) (a := a_0) (c := c_0) (by clear * -; omega) hv0
      (by simp only [Nat.zero_add, h0o0]; clear * - hc0_le; dsimp only [a_0, c_0]; omega)
      ha0_le hFc0
      (by simp only [Nat.zero_add, h0o0]; exact hFa0)
    have hst1 := step1_unique_k0 (m := r + 3) (a := a_1) (c := c_1) (by clear * -; omega) hv1
      (by rw [h1o0]; clear * - hc1_le; dsimp only [a_1, c_1]; omega)
      ha1_le hFc1
      (by rw [h1o0]; exact hFa1)
    change a_0 = Am (r + 2) + 0 + 2 * e2 + 6 * e3 ∧ c_0 = c0 (r + 2) + e2 + 4 * e3 at hst0
    change a_1 = Am (r + 2) + 1 + 2 * e2 + 6 * e3 ∧ c_1 = c0 (r + 2) + e2 + 4 * e3 at hst1
    have ha0_val : a_0 = Am (r + 2) + 2 * e2 + 6 * e3 := by clear * - hst0; omega
    have hc0_val : c_0 = c0 (r + 2) + e2 + 4 * e3 := by clear * - hst0; omega
    have ha1_val : a_1 = a_0 + 1 := by clear * - hst0 hst1; omega
    -- NotMem last at k0(r+3) + 1 + o0 gives nthVal x (k0 + 1 + o0) = nthVal x₁ a_1
    have hnot_k1 := (crit_cut_notMem_and_translate (r := r + 2) hLm (by clear * - hL1; omega) hx hcrit hlo_1).1
    have hk0_lt : k0 (r + 3) + o0 < 2 ^ (r + 3) := by
      have h : k0 (r + 3) + (1 + o0) ≤ 2 ^ (r + 3) := hku1.trans hu1_le
      clear * - h; omega
    have hnot_k1' : Fin.last (r + 2) ∉ nthMask x ((k0 (r + 3) + o0) + 1) := by
      have hidx : k0 ((r + 2) + 1) + (1 + 3 * e2 + 10 * e3) = (k0 (r + 3) + o0) + 1 := by
        rw [show (r + 2) + 1 = r + 3 from rfl, h1o0]; clear * -; omega
      rwa [hidx] at hnot_k1
    have hdich_k1 := (topCount_succ_dichotomy hx hk0_lt).1 hnot_k1'
    have hv_k1_eq : nthVal x (k0 (r + 3) + 1 + o0) = nthVal x₁ a_1 := by
      have h := hdich_k1.2.2.2
      rw [show (k0 (r + 3) + o0) + 1 = k0 (r + 3) + 1 + o0 by clear * -; omega] at h
      rwa [← ha1_val] at h
    -- Step 2 paired uniqueness on Fin (r + 2)
    have hAm2_pos := (algebraic_param_laws (r + 2) (by clear * -; omega)).2.1
    have ha0_pos : 1 ≤ a_0 := by clear * - hAm2_pos ha0_val; omega
    have ha1_pos : 1 ≤ a_1 := by clear * - ha1_val; omega
    have ha0_ub : a_0 ≤ (u0 (r + 3) + o0) - a_0 := by
      have hself := self_le_harperCascade (r + 2) ha0_le
      exact hself.trans hFa0
    have ha1_ub : a_1 ≤ (u0 (r + 3) + (1 + o0)) - a_1 := by
      have hself := self_le_harperCascade (r + 2) ha1_le
      exact hself.trans hFa1
    change closedNbhd (sumPrefix x₁ a_0) = sumPrefix x₁ ((u0 (r + 3) + o0) - a_0) at hnb_a0
    change closedNbhd (sumPrefix x₁ a_1) = sumPrefix x₁ ((u0 (r + 3) + (1 + o0)) - a_1) at hnb_a1
    have hua0_le : (u0 (r + 3) + o0) - a_0 ≤ 2 ^ (r + 2) := by
      obtain ⟨_, _, h, _⟩ := exact_prefix_slice_decomp hx hk0_1 hku0 hu0_le hnb_k0; exact h
    have hua1_le : (u0 (r + 3) + (1 + o0)) - a_1 ≤ 2 ^ (r + 2) := by
      obtain ⟨_, _, h, _⟩ := exact_prefix_slice_decomp hx hk1_1 hku1 hu1_le hnb_k1; exact h
    obtain ⟨ht1_0_le, ht0_0_le, _, hs0_a0, _, _, _, hFt1_0, _, _⟩ :=
      exact_prefix_slice_decomp hx₁ ha0_pos ha0_ub hua0_le hnb_a0
    obtain ⟨ht1_1_le, ht0_1_le, _, hs0_a1, _, _, hnb_t1_1_sub, hFt1_1, _, hFt0_1⟩ :=
      exact_prefix_slice_decomp hx₁ ha1_pos ha1_ub hua1_le hnb_a1
    let t1_0 := topCount x₁ a_0
    let t0_0 := a_0 - t1_0
    let t1_1 := topCount x₁ a_1
    let t0_1 := a_1 - t1_1
    have ht0_mono : t0_0 ≤ t0_1 := by
      have hsub_pref : sumPrefix x₁ a_0 ⊆ sumPrefix x₁ a_1 := sumPrefix_mono x₁ (by clear * - ha1_val; omega)
      have hsub_sl0 : slice0 (sumPrefix x₁ a_0) ⊆ slice0 (sumPrefix x₁ a_1) :=
        slice0_mono hsub_pref
      have hcl := card_le_card hsub_sl0
      rw [hs0_a0, hs0_a1] at hcl
      change #(sumPrefix x₂ t0_0) ≤ #(sumPrefix x₂ t0_1) at hcl
      rw [card_sumPrefix hx₂ ht0_0_le, card_sumPrefix hx₂ ht0_1_le] at hcl
      exact hcl
    have ha1_full : Am (r + 2) + 1 + 2 * e2 + 6 * e3 = a_1 := by clear * - ha0_val ha1_val; omega
    have hst2 := step2_paired_unique_k0 (m := r + 3) (by clear * - hr; omega) hv0
      (t0_0 := t0_0) (t1_0 := t1_0) (t0_1 := t0_1) (t1_1 := t1_1)
      (by change t1_0 + t0_0 = Am (r + 2) + 2 * e2 + 6 * e3; clear * - ht1_0_le ha0_val; dsimp only [t0_0, t1_0]; omega)
      (by change t1_1 + t0_1 = Am (r + 2) + 1 + 2 * e2 + 6 * e3; clear * - ht1_1_le ha0_val ha1_val; dsimp only [t0_1, t1_1]; omega)
      ht0_mono ht0_1_le hFt1_0
      (by
        change harperCascade (r + 1) t0_1 ≤
          (u0 (r + 3) + (1 + 3 * e2 + 10 * e3) - (Am (r + 2) + 1 + 2 * e2 + 6 * e3)) - t0_1
        rw [h1o0, ha1_full]; exact hFt0_1)
    change t0_0 = u0 (r + 1) + o2 ∧ t1_0 = k0 (r + 1) - 1 + o2 ∧
      t0_1 = u0 (r + 1) + o2 ∧ t1_1 = k0 (r + 1) + o2 at hst2
    rcases hst2 with ⟨ht0_0_eq, ht1_0_eq, ht0_1_eq, ht1_1_eq⟩
    -- Exactness of closedNbhd (sumPrefix x₂ (k0(r+1) + o2)) = sumPrefix x₂ (u0(r+1) + o2)
    have hnb_x2_k : closedNbhd (sumPrefix x₂ (k0 (r + 1) + o2)) =
        sumPrefix x₂ (u0 (r + 1) + o2) := by
      change closedNbhd (sumPrefix x₂ t1_1) ⊆ sumPrefix x₂ t0_1 at hnb_t1_1_sub
      rw [ht1_1_eq, ht0_1_eq] at hnb_t1_1_sub
      apply eq_of_subset_of_card_le hnb_t1_1_sub
      calc #(sumPrefix x₂ (u0 (r + 1) + o2))
          = u0 (r + 1) + o2 := card_sumPrefix hx₂ hsub_u_le
        _ = harperCascade (r + 1) (k0 (r + 1) + o2) := hsub_cas_k.symm
        _ = harperCascade (r + 1) #(sumPrefix x₂ (k0 (r + 1) + o2)) := by
            rw [card_sumPrefix hx₂ (by clear * - hsub_u_le; dsimp [u0] at hsub_u_le; omega)]
        _ ≤ #(closedNbhd (sumPrefix x₂ (k0 (r + 1) + o2))) := harper_isoperimetric _
    -- Value at k0(r+3) + 1 + o0 via topCount_succ_dichotomy on Fin (r + 2)
    have hk0_r1_pos := (algebraic_param_laws (r + 1) (by clear * -; omega)).1
    have ha0_lt : a_0 < 2 ^ (r + 2) := by clear * - ha1_le ha1_val; omega
    have hmem_a1 : Fin.last (r + 1) ∈ nthMask x₁ (a_0 + 1) := by
      by_contra hnot_a1
      have htc_eq := ((topCount_succ_dichotomy hx₁ ha0_lt).1 hnot_a1).1
      rw [← ha1_val] at htc_eq
      change t1_1 = t1_0 at htc_eq
      clear * - htc_eq ht1_0_eq ht1_1_eq hk0_r1_pos; omega
    have hv_a1 := ((topCount_succ_dichotomy hx₁ ha0_lt).2 hmem_a1).2.2.2
    rw [← ha1_val] at hv_a1
    have ht1_0_succ : t1_0 + 1 = k0 (r + 1) + o2 := by clear * - ht1_0_eq hk0_r1_pos; omega
    rw [ht1_0_succ] at hv_a1
    have hv_k1_final : nthVal x (k0 (r + 3) + 1 + o0) =
        nthVal x₂ (k0 (r + 1) + o2) + x ((Fin.last (r + 1)).castSucc) := by
      rw [hv_k1_eq]; exact hv_a1
    clear * - L r hr hL1 hL2 hLm x hx hcrit x₂ x₁ hx₁ hx₂ e2 e3 hlo2 o0 o2
      hlo_0 hv0 hu0_le hAm0_1 ho0_lt hBm0_le hAm1_1 ho1_lt hBm1_le
      hsub_Am1 hsub_o_lt hsub_Bm_le hsub_cas_A hnb_A0 hnb_A1 h0o0
      c_0 a_0 ha0_le ha0_val t1_0 t0_0 ht1_0_le ht0_0_eq ht1_0_eq hnb_x2_k hv_k1_final
    -- Dual Step 1 & Step 2 at Am(r+3) - o0 and Am(r+3) - (1 + o0)
    have hAB0 : Am (r + 3) - o0 ≤ Bm (r + 3) - o0 := by clear * -; dsimp [Bm]; omega
    have hAB1 : Am (r + 3) - (1 + o0) ≤ Bm (r + 3) - (1 + o0) := by clear * -; dsimp [Bm]; omega
    obtain ⟨hc'0_le, ha'0_le, hua'0_le, _, _, _, _, hFc'0, hnb_a'0, hFa'0⟩ :=
      exact_prefix_slice_decomp hx hAm0_1 hAB0 hBm0_le hnb_A0
    obtain ⟨_, ha'1_le, _, _, _, _, _, _, hnb_a'1, _⟩ :=
      exact_prefix_slice_decomp hx hAm1_1 hAB1 hBm1_le hnb_A1
    let c'_0 := topCount x (Am (r + 3) - o0)
    let a'_0 := (Am (r + 3) - o0) - c'_0
    have hstA := step1_unique_Am_even (m := r + 3) (a := a'_0) (c := c'_0) (by clear * - hr; omega) hv0
      (by clear * - hc'0_le h0o0; dsimp only [a'_0, c'_0]; omega)
      ha'0_le hFc'0
      (by rw [h0o0]; exact hFa'0)
    change a'_0 = u0 (r + 2) - (2 * e2 + 6 * e3) ∧
      c'_0 = (k0 (r + 2) - 1) - (e2 + 4 * e3) at hstA
    obtain ⟨_, _, hnot_A0, hv_B0⟩ := crit_cut_notMem_and_translate (r := r + 2) hLm (by clear * - hL1; omega) hx hcrit hlo_0
    simp only [Nat.zero_add, show (r + 2) + 1 = r + 3 from rfl, h0o0] at hnot_A0 hv_B0
    let sA1 := Am (r + 3) - (1 + o0)
    have hsA1_succ : sA1 + 1 = Am (r + 3) - o0 := by clear * - ho1_lt; dsimp [sA1]; omega
    have hsA1_lt : sA1 < 2 ^ (r + 3) := by clear * - hsA1_succ hAB0 hBm0_le; omega
    have hnot_A0' : Fin.last (r + 2) ∉ nthMask x (sA1 + 1) := by rwa [hsA1_succ]
    have hdich_A := (topCount_succ_dichotomy hx hsA1_lt).1 hnot_A0'
    have htc_sA1 : topCount x sA1 = c'_0 := by
      have h := hdich_A.1; rw [hsA1_succ] at h; exact h.symm
    let a'_1 := sA1 - topCount x sA1
    have ha'1_succ : a'_1 + 1 = a'_0 := by
      have h := hc'0_le
      clear * - h hsA1_succ htc_sA1
      dsimp [a'_1, a'_0, c'_0] at h htc_sA1 ⊢
      omega
    have hv_A0_eq : nthVal x (Am (r + 3) - o0) = nthVal x₁ a'_0 := by
      have h := hdich_A.2.2.2; rwa [hsA1_succ, ha'1_succ] at h
    -- Complement relation 2^(r+2) - a_0 = a'_1 on Fin (r + 2)
    have huAm_r2 := (algebraic_param_laws (r + 2) (by clear * -; omega)).2.2.1
    have huAm_r1 := (algebraic_param_laws (r + 1) (by clear * -; omega)).2.2.1
    have hcompl_a0 : 2 ^ (r + 2) - a_0 = a'_1 := by
      have h1 := hstA.1
      clear * - huAm_r2 ha0_val ha'1_succ h1
      omega
    have ha0_sum : a_0 = t0_0 + t1_0 := by
      have h : t1_0 ≤ t0_0 := ht1_0_le
      clear * - h
      dsimp [t0_0] at h ⊢
      omega
    have htc_a'1 : topCount x₁ a'_1 = Am (r + 1) - 1 - o2 := by
      have hc := topCount_compl hx₁ ha0_le
      rw [hcompl_a0] at hc
      change topCount x₁ a'_1 + a_0 = 2 ^ (r + 1) + t1_0 at hc
      clear * - hc ha0_sum ht0_0_eq huAm_r1 hsub_o_lt
      dsimp [o2] at ht0_0_eq ⊢
      omega
    -- Equal closed neighborhoods on Fin (r + 2) give Fact A: Fin.last (r + 1) ∈ nthMask x₁ a'_0
    change closedNbhd (sumPrefix x₁ a'_0) = sumPrefix x₁ ((Bm (r + 3) - o0) - a'_0) at hnb_a'0
    change closedNbhd (sumPrefix x₁ a'_1) = sumPrefix x₁ ((Bm (r + 3) - (1 + o0)) - a'_1) at hnb_a'1
    have hrhs_eq : (Bm (r + 3) - o0) - a'_0 = (Bm (r + 3) - (1 + o0)) - a'_1 := by
      clear * - ha'1_succ ho1_lt
      dsimp [Bm]
      omega
    have hnb_eq_x1 : closedNbhd (sumPrefix x₁ (a'_1 + 1)) = closedNbhd (sumPrefix x₁ a'_1) := by
      rw [ha'1_succ, hnb_a'0, hnb_a'1, hrhs_eq]
    have ha'1_lt : a'_1 < 2 ^ (r + 2) := by clear * - ha'1_succ ha'0_le; omega
    have hlast_a'0 : Fin.last (r + 1) ∈ nthMask x₁ (a'_1 + 1) :=
      last_mem_nthMask_of_closedNbhd_eq hx₁ ha'1_lt hnb_eq_x1
    have hdich_a'0 := (topCount_succ_dichotomy hx₁ ha'1_lt).2 hlast_a'0
    have htc_a'0 : topCount x₁ a'_0 = Am (r + 1) - o2 := by
      have h := hdich_a'0.1
      rw [ha'1_succ, htc_a'1] at h
      clear * - h hsub_o_lt
      dsimp [o2] at h ⊢
      omega
    have hv_a'0 : nthVal x₁ a'_0 = nthVal x₂ (Am (r + 1) - o2) + x₁ (Fin.last (r + 1)) := by
      have h := hdich_a'0.2.2.2
      have hstep : Am (r + 1) - 1 - o2 + 1 = Am (r + 1) - o2 := by
        clear * - hsub_o_lt; dsimp [o2]; omega
      rw [ha'1_succ, htc_a'1, hstep] at h
      exact h
    -- Exactness of closedNbhd (sumPrefix x₂ (Am(r+1) - o2)) = sumPrefix x₂ (Bm(r+1) - o2)
    have ha'0_pos : 1 ≤ a'_0 := by clear * - ha'1_succ; omega
    have ha'0_ub : a'_0 ≤ (Bm (r + 3) - o0) - a'_0 :=
      (self_le_harperCascade (r + 2) ha'0_le).trans hFa'0
    obtain ⟨_, _, _, _, _, _, hnb_Am_sub, _, _, _⟩ :=
      exact_prefix_slice_decomp hx₁ ha'0_pos ha'0_ub hua'0_le hnb_a'0
    have ha'0_sub_tc : a'_0 - topCount x₁ a'_0 = Bm (r + 1) - o2 := by
      have hAm2_eq : u0 (r + 2) = 2 * Am (r + 1) + harperH (r + 1) := by
        simpa only [show (r + 1) + 1 = r + 2 from rfl] using
          (algebraic_param_laws (r + 1) (by clear * -; omega)).2.2.2.2.2.1
      have h1 := hstA.1
      clear * - hAm2_eq h1 htc_a'0 hsub_o_lt
      dsimp [Bm, o2] at htc_a'0 ⊢
      omega
    have hnb_x2_A : closedNbhd (sumPrefix x₂ (Am (r + 1) - o2)) =
        sumPrefix x₂ (Bm (r + 1) - o2) := by
      change closedNbhd (sumPrefix x₂ (topCount x₁ a'_0)) ⊆
        sumPrefix x₂ (a'_0 - topCount x₁ a'_0) at hnb_Am_sub
      rw [ha'0_sub_tc, htc_a'0] at hnb_Am_sub
      apply eq_of_subset_of_card_le hnb_Am_sub
      calc #(sumPrefix x₂ (Bm (r + 1) - o2))
          = Bm (r + 1) - o2 := card_sumPrefix hx₂ hsub_Bm_le
        _ = harperCascade (r + 1) (Am (r + 1) - o2) := hsub_cas_A.symm
        _ = harperCascade (r + 1) #(sumPrefix x₂ (Am (r + 1) - o2)) := by
            rw [card_sumPrefix hx₂ (by clear * - hsub_Bm_le; dsimp [Bm] at hsub_Bm_le; omega)]
        _ ≤ #(closedNbhd (sumPrefix x₂ (Am (r + 1) - o2))) := harper_isoperimetric _
    -- Complement value formula for nthVal x (k0(r+3) + o0)
    have hv_k0_final : nthVal x (k0 (r + 3) + o0) = nthVal x₂ (u0 (r + 1) + o2) := by
      have hBmk3 := (algebraic_param_laws (r + 3) (by clear * -; omega)).2.2.2.1
      have hidx_k : 2 ^ (r + 3) + 1 - (Bm (r + 3) - o0) = k0 (r + 3) + o0 := by
        clear * - hBmk3 ho0_lt; dsimp [Bm] at hBmk3 ⊢; omega
      have hidx_u : 2 ^ (r + 1) + 1 - (Am (r + 1) - o2) = u0 (r + 1) + o2 := by
        clear * - huAm_r1 hsub_o_lt; dsimp [o2]; omega
      have hc3 := nthVal_compl hx (r := Bm (r + 3) - o0) (hAm0_1.trans hAB0) hBm0_le
      have hc1 := nthVal_compl hx₂ (r := Am (r + 1) - o2) hsub_Am1
        (by clear * - hsub_Bm_le; dsimp [Bm] at hsub_Bm_le; omega)
      rw [hidx_k] at hc3
      rw [hidx_u] at hc1
      have hsum_split : (∑ i : Fin (r + 3), x i) =
          (∑ i : Fin (r + 1), x₂ i) + x₁ (Fin.last (r + 1)) + x (Fin.last (r + 2)) := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        rfl
      rw [hc3, hc1, hsum_split, hv_B0, hv_A0_eq, hv_a'0]
      ring
    exact ⟨hnb_x2_k, hnb_x2_A, hv_k0_final, hv_k1_final⟩
  -- Deduce full HasCritCuts L (r + 1) x₂ (since L ≤ 2 forces e3_sub = 0)
  have hcrit_x2 : HasCritCuts L (r + 1) x₂ := by
    intro a b c hlo
    have hc0 : c = 0 := hlo.2.2.2.2 (by fast_omega)
    subst hc0
    obtain ⟨hk, hA, _, _⟩ := hcore a b hlo
    simpa only [Nat.mul_zero, Nat.add_zero] using And.intro hk hA
  refine ⟨hcrit_x2, fun e2 e3 hlo2 => ?_⟩
  dsimp only
  obtain ⟨_, _, hv0_eq, hv1_eq⟩ := hcore e2 e3 hlo2
  obtain ⟨_, hv_trans, _, _⟩ :=
    crit_cut_notMem_and_translate (L := L) (r := r) (by fast_omega) hL1 hx₂ hcrit_x2 hlo2
  simp only [Nat.mul_zero, Nat.add_zero] at hv_trans
  rw [hv0_eq, hv_trans]
  exact ⟨rfl, hv1_eq⟩

/-! ## End-Cut Gap Identities and the `k0 n + 5` Cascade Bound -/

set_option maxHeartbeats 400000 in
private theorem end_cut_Am2_setup {L r : ℕ} (hr : 1 ≤ r) (hL2 : 2 ≤ L) (hLm : 2 * L ≤ r + 3)
    {x : Fin (r + 3) → ℝ} (hx : StrictSubsetSumOrder (r + 3) x)
    (hcrit : HasCritCuts L (r + 3) x) :
    u0 (r + 2) + k0 (r + 2) = Am (r + 3) + 1 ∧
    topCount x (Am (r + 3) - 1) = k0 (r + 2) - 1 ∧
    topCount x (Am (r + 3) - 2) = k0 (r + 2) - 1 ∧
    topCount x (Am (r + 3) - 3) = k0 (r + 2) - 2 ∧
    Fin.last (r + 2) ∈ nthMask x (Am (r + 3) - 2) ∧
    topCount (init1 x) (Am (r + 2)) = k0 (r + 1) - 1 ∧
    topCount (init1 x) (Am (r + 2) + 1) = k0 (r + 1) ∧
    Am (r + 2) + 1 ≤ 2 ^ (r + 2) ∧
    closedNbhd (sumPrefix (init1 x) (k0 (r + 2) - 1)) = sumPrefix (init1 x) (u0 (r + 2) - 2) ∧
    closedNbhd (sumPrefix x (Am (r + 3) - 2)) = sumPrefix x (Bm (r + 3) - 3) := by
  let x₁ : Fin (r + 2) → ℝ := init1 x
  let x₂ : Fin (r + 1) → ℝ := init2 x
  have hx₁ : StrictSubsetSumOrder (r + 2) x₁ := hx.init
  have hx₂ : StrictSubsetSumOrder (r + 1) x₂ := hx₁.init
  have hlo000 : LevelOffset L 0 0 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun _ => rfl, fun _ => rfl⟩
  have hlo100 : LevelOffset L 1 0 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun _ => rfl, fun _ => rfl⟩
  have hlo010 : LevelOffset L 0 1 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun h => by fast_omega, fun _ => rfl⟩
  obtain ⟨hnb_k0, hnb_A0⟩ := hcrit 0 0 0 hlo000
  obtain ⟨hnb_k1, hnb_A1⟩ := hcrit 1 0 0 hlo100
  obtain ⟨_, hnb_A3⟩ := hcrit 0 1 0 hlo010
  simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.mul_one, Nat.zero_add] at hnb_k0 hnb_A0 hnb_k1 hnb_A1 hnb_A3
  obtain ⟨hk_pos, hAm_pos, huAm, hBmk, _, _, _, _⟩ := algebraic_param_laws (r + 3) (by fast_omega)
  obtain ⟨hk2_pos, hAm2_pos, huAm2, hBmk2, _, _, _, _⟩ := algebraic_param_laws (r + 2) (by fast_omega)
  obtain ⟨hk1_pos, hAm1_pos, huAm1, hBmk1, _, _, _, _⟩ := algebraic_param_laws (r + 1) (by fast_omega)
  have hv010 : ValidOffset (r + 3) 0 1 0 := hlo010.toValidOffset hLm
  obtain ⟨_, _, _, hAm3_1, h3_lt_Am, hBm3_le, _⟩ :=
    crit_cut_bounds_and_eval (m := r + 3) (by fast_omega) hv010
  have hv100 : ValidOffset (r + 3) 1 0 0 := hlo100.toValidOffset hLm
  obtain ⟨hk1_1, hu1_le, _, _, _, _, _⟩ := crit_cut_bounds_and_eval (m := r + 3) (by fast_omega) hv100
  have hv000 : ValidOffset (r + 3) 0 0 0 := hlo000.toValidOffset hLm
  obtain ⟨hk0_1, hu0_le, _, _, _, hBm0_le, _⟩ := crit_cut_bounds_and_eval (m := r + 3) (by fast_omega) hv000
  simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.mul_one, Nat.zero_add] at hAm3_1 h3_lt_Am hBm3_le hk1_1 hu1_le hk0_1 hu0_le hBm0_le
  have hAm_le_Bm : Am (r + 3) ≤ Bm (r + 3) := by dsimp [Bm]; fast_omega
  have hk2_ge2 : 2 ≤ k0 (r + 2) := two_le_k0 (by fast_omega)
  -- Step 1 at k0(r+3) and k0(r+3)+1 gives topCount at Am-1 and Am-2 via topCount_compl
  obtain ⟨hc0_le, ha0_le, hua0_le, _, _, _, _, hFc0, hnb_a0, hFa0⟩ :=
    exact_prefix_slice_decomp hx (s := k0 (r + 3)) (u := u0 (r + 3))
      hk0_1 (by dsimp [u0]; fast_omega) hu0_le hnb_k0
  obtain ⟨hc1_le, ha1_le, hua1_le, _, _, _, _, hFc1, hnb_a1, hFa1⟩ :=
    exact_prefix_slice_decomp hx (s := k0 (r + 3) + 1) (u := u0 (r + 3) + 1)
      hk1_1 (by dsimp [u0]; fast_omega) hu1_le hnb_k1
  have hst_k0 := step1_unique_k0 (m := r + 3)
    (a := k0 (r + 3) - topCount x (k0 (r + 3))) (c := topCount x (k0 (r + 3)))
    (by clear * -; omega) hv000
    (by simp only [Nat.mul_zero, Nat.add_zero]; clear * - hc0_le; omega)
    ha0_le hFc0
    (by simp only [Nat.mul_zero, Nat.add_zero]; exact hFa0)
  have hst_k1 := step1_unique_k0 (m := r + 3)
    (a := (k0 (r + 3) + 1) - topCount x (k0 (r + 3) + 1)) (c := topCount x (k0 (r + 3) + 1))
    (by clear * -; omega) hv100
    (by simp only [Nat.mul_zero, Nat.add_zero]; clear * - hc1_le; omega)
    ha1_le hFc1
    (by simp only [Nat.mul_zero, Nat.add_zero]; exact hFa1)
  change k0 (r + 3) - topCount x (k0 (r + 3)) = Am (r + 2) + 0 + 2 * 0 + 6 * 0 ∧
    topCount x (k0 (r + 3)) = c0 (r + 2) + 0 + 4 * 0 at hst_k0
  change (k0 (r + 3) + 1) - topCount x (k0 (r + 3) + 1) = Am (r + 2) + 1 + 2 * 0 + 6 * 0 ∧
    topCount x (k0 (r + 3) + 1) = c0 (r + 2) + 0 + 4 * 0 at hst_k1
  simp only [Nat.mul_zero, Nat.add_zero] at hst_k0 hst_k1
  -- Step 2 paired uniqueness on k0(r+3) and k0(r+3)+1
  change closedNbhd (sumPrefix x₁ _) = sumPrefix x₁ _ at hnb_a0 hnb_a1
  rw [hst_k0.1] at hnb_a0 hua0_le hFa0 ha0_le
  rw [hst_k1.1] at hnb_a1 hua1_le hFa1 ha1_le
  obtain ⟨ht1_0_le, ht0_0_le, _, hs0_0, _, _, _, hFt1_0, _, _⟩ :=
    exact_prefix_slice_decomp hx₁ (s := Am (r + 2)) (u := u0 (r + 3) - Am (r + 2))
      hAm2_pos ((self_le_harperCascade (r + 2) ha0_le).trans hFa0) hua0_le hnb_a0
  obtain ⟨ht1_1_le, ht0_1_le, _, hs0_1, _, _, _, _, _, hFt0_1⟩ :=
    exact_prefix_slice_decomp hx₁ (s := Am (r + 2) + 1) (u := (u0 (r + 3) + 1) - (Am (r + 2) + 1))
      (by clear * -; omega) ((self_le_harperCascade (r + 2) ha1_le).trans hFa1) hua1_le hnb_a1
  have ht0_mono : Am (r + 2) - topCount x₁ (Am (r + 2)) ≤
      (Am (r + 2) + 1) - topCount x₁ (Am (r + 2) + 1) := by
    have hcl := card_le_card (slice0_mono (sumPrefix_mono x₁ (show Am (r + 2) ≤ Am (r + 2) + 1 by clear * -; omega)))
    rw [hs0_0, hs0_1] at hcl
    change #(sumPrefix x₂ _) ≤ #(sumPrefix x₂ _) at hcl
    rw [card_sumPrefix hx₂ ht0_0_le, card_sumPrefix hx₂ ht0_1_le] at hcl
    exact hcl
  have hst2 := step2_paired_unique_k0 (m := r + 3) (by clear * - hr; omega) hv000
    (t0_0 := Am (r + 2) - topCount x₁ (Am (r + 2))) (t1_0 := topCount x₁ (Am (r + 2)))
    (t0_1 := (Am (r + 2) + 1) - topCount x₁ (Am (r + 2) + 1))
    (t1_1 := topCount x₁ (Am (r + 2) + 1))
    (by change _ + _ = Am (r + 2) + 2 * 0 + 6 * 0; clear * - ht1_0_le; omega)
    (by change _ + _ = Am (r + 2) + 1 + 2 * 0 + 6 * 0; clear * - ht1_1_le; omega)
    ht0_mono ht0_1_le hFt1_0
    (by
      change harperCascade (r + 1) _ ≤
        (u0 (r + 3) + (1 + 3 * 0 + 10 * 0) - (Am (r + 2) + 1 + 2 * 0 + 6 * 0)) - _
      simp only [Nat.mul_zero, Nat.add_zero]; exact hFt0_1)
  change Am (r + 2) - topCount x₁ (Am (r + 2)) = u0 (r + 1) + (0 + 3 * 0) ∧
    topCount x₁ (Am (r + 2)) = k0 (r + 1) - 1 + (0 + 3 * 0) ∧
    (Am (r + 2) + 1) - topCount x₁ (Am (r + 2) + 1) = u0 (r + 1) + (0 + 3 * 0) ∧
    topCount x₁ (Am (r + 2) + 1) = k0 (r + 1) + (0 + 3 * 0) at hst2
  simp only [Nat.mul_zero, Nat.add_zero] at hst2
  -- Step 1 at Am(r+3) (o=0) and Am(r+3) - 3 (o=3)
  obtain ⟨hcA0_le, haA0_le, _, _, _, hcu_Bm0, _, hFcA0, _, hFaA0⟩ :=
    exact_prefix_slice_decomp hx (s := Am (r + 3)) (u := Bm (r + 3))
      hAm_pos hAm_le_Bm hBm0_le hnb_A0
  have hstA0 := step1_unique_Am_even (m := r + 3)
    (a := Am (r + 3) - topCount x (Am (r + 3))) (c := topCount x (Am (r + 3)))
    (by clear * - hr; omega) hv000
    (by simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero]; clear * - hcA0_le; omega)
    haA0_le hFcA0
    (by simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero]; exact hFaA0)
  change Am (r + 3) - topCount x (Am (r + 3)) = u0 (r + 2) - (2 * 0 + 6 * 0) ∧
    topCount x (Am (r + 3)) = (k0 (r + 2) - 1) - (0 + 4 * 0) at hstA0
  simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at hstA0
  have hAB3 : Am (r + 3) - 3 ≤ Bm (r + 3) - 3 := by clear * -; dsimp [Bm]; omega
  obtain ⟨hcA3_le, haA3_le, _, hs0_A3, _, _, _, hFcA3, _, hFaA3⟩ :=
    exact_prefix_slice_decomp hx (s := Am (r + 3) - 3) (u := Bm (r + 3) - 3)
      hAm3_1 hAB3 hBm3_le hnb_A3
  have hstA3 := step1_unique_Am_even (m := r + 3)
    (a := (Am (r + 3) - 3) - topCount x (Am (r + 3) - 3))
    (c := topCount x (Am (r + 3) - 3))
    (by clear * - hr; omega) hv010
    (by simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]; clear * - hcA3_le; omega)
    haA3_le hFcA3
    (by simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]; exact hFaA3)
  change (Am (r + 3) - 3) - topCount x (Am (r + 3) - 3) = u0 (r + 2) - (2 * 1 + 6 * 0) ∧
    topCount x (Am (r + 3) - 3) = (k0 (r + 2) - 1) - (1 + 4 * 0) at hstA3
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hstA3
  -- Also Step 1 at Am(r+3) - 1 and Am(r+3) - 2 via topCount_compl from u0(r+3) and u0(r+3)+1
  have hcu_u0 : topCount x (u0 (r + 3)) = Am (r + 2) := by
    obtain ⟨_, _, _, _, _, hcu, _⟩ :=
      exact_prefix_slice_decomp hx (s := k0 (r + 3)) (u := u0 (r + 3))
        hk0_1 (by dsimp [u0]; fast_omega) hu0_le hnb_k0
    rw [hcu]; exact hst_k0.1
  have hcu_u1 : topCount x (u0 (r + 3) + 1) = Am (r + 2) + 1 := by
    obtain ⟨_, _, _, _, _, hcu, _⟩ :=
      exact_prefix_slice_decomp hx (s := k0 (r + 3) + 1) (u := u0 (r + 3) + 1)
        hk1_1 (by dsimp [u0]; fast_omega) hu1_le hnb_k1
    rw [hcu]; exact hst_k1.1
  have hAm2_eq : u0 (r + 2) + k0 (r + 2) = Am (r + 3) + 1 := by
    have h1 := hstA0.1
    have h2 := hstA0.2
    clear * - h1 h2 hcA0_le hk2_ge2
    fast_omega
  have hst2_1 : topCount x₁ (Am (r + 2)) = k0 (r + 1) - 1 := hst2.2.1
  have hst2_3 : topCount x₁ (Am (r + 2) + 1) = k0 (r + 1) := hst2.2.2.2
  have hstA3_1 : (Am (r + 3) - 3) - topCount x (Am (r + 3) - 3) = u0 (r + 2) - 2 := hstA3.1
  have htc_Am3 : topCount x (Am (r + 3) - 3) = k0 (r + 2) - 2 := by
    have h := hstA3.2
    clear * - h hk2_ge2
    fast_omega
  clear * - L r hr hL2 hLm x hx hcrit x₁ x₂ hx₁ hx₂
    hlo000 hlo100 hlo010 hv010 hv100 hv000
    hk_pos hAm_pos huAm hBmk hk2_pos hAm2_pos huAm2 hBmk2 hk1_pos hAm1_pos huAm1 hBmk1
    hk2_ge2 hAm_le_Bm
    hnb_k0 hnb_A0 hnb_k1 hnb_A1 hnb_A3
    hAm3_1 h3_lt_Am hBm3_le hk1_1 hu1_le hk0_1 hu0_le hBm0_le
    ha1_le hua1_le hnb_a1 hs0_A3 hcu_u0 hcu_u1 hAm2_eq hst2_1 hst2_3 hstA3_1 htc_Am3
  have hpow3 : 2 ^ (r + 3) = 2 * 2 ^ (r + 2) := by
    rw [show r + 3 = (r + 2) + 1 from rfl, pow_succ]; clear * -; fast_omega
  have htc_Am1 : topCount x (Am (r + 3) - 1) = k0 (r + 2) - 1 := by
    have hc := topCount_compl hx hu0_le
    have hsub_u : 2 ^ (r + 3) - u0 (r + 3) = Am (r + 3) - 1 := by
      clear * - huAm hAm_pos; fast_omega
    rw [hsub_u, hcu_u0] at hc
    clear * - hc huAm huAm2 hAm2_eq hpow3 hk2_ge2
    fast_omega
  have htc_Am2 : topCount x (Am (r + 3) - 2) = k0 (r + 2) - 1 := by
    have hc := topCount_compl hx hu1_le
    have hsub_u1 : 2 ^ (r + 3) - (u0 (r + 3) + 1) = Am (r + 3) - 2 := by
      clear * - huAm h3_lt_Am; fast_omega
    rw [hsub_u1, hcu_u1] at hc
    clear * - hc huAm huAm2 hAm2_eq hpow3 hk2_ge2
    fast_omega
  have hAm3_succ : (Am (r + 3) - 3) + 1 = Am (r + 3) - 2 := by
    clear * - h3_lt_Am; fast_omega
  have hlast_Am2 : Fin.last (r + 2) ∈ nthMask x (Am (r + 3) - 2) := by
    by_contra hnot
    have hlt3 : Am (r + 3) - 3 < 2 ^ (r + 3) := by clear * - h3_lt_Am hAm_le_Bm hBm0_le; omega
    have hd := (topCount_succ_dichotomy hx (s := Am (r + 3) - 3) hlt3).1
      (by rwa [hAm3_succ])
    have h := hd.1
    rw [hAm3_succ, htc_Am2, htc_Am3] at h
    clear * - h hk2_ge2; omega
  -- Exactness of closedNbhd (sumPrefix x₁ (k0(r+2) - 1)) = sumPrefix x₁ (u0(r+2) - 2)
  -- and hence closedNbhd (sumPrefix x (Am(r+3) - 2)) = sumPrefix x (Bm(r+3) - 3)
  have hu3_eq : u0 (r + 3) = 2 * Am (r + 2) + harperH (r + 2) := by
    simpa only [show (r + 2) + 1 = r + 3 from rfl] using
      (algebraic_param_laws (r + 2) (by clear * -; omega)).2.2.2.2.2.1
  have hcompl_x1 : closedNbhd (sumPrefix x₁ (k0 (r + 2) - 1)) ⊆
      sumPrefix x₁ (u0 (r + 2) - 2) := by
    have hsub1 : closedNbhd (sumPrefix x₁ (Am (r + 2) + 1)) ⊆
        sumPrefix x₁ ((u0 (r + 3) + 1) - (Am (r + 2) + 1)) := by
      rw [hnb_a1]
    have hc := (closedNbhd_subset_sumPrefix_compl_iff hx₁ ha1_le hua1_le).mp hsub1
    have he1 : 2 ^ (r + 2) - ((u0 (r + 3) + 1) - (Am (r + 2) + 1)) = k0 (r + 2) - 1 := by
      rw [hu3_eq]; clear * - huAm2 hk2_pos; dsimp [u0] at huAm2; omega
    have he2 : 2 ^ (r + 2) - (Am (r + 2) + 1) = u0 (r + 2) - 2 := by
      clear * - huAm2 ha1_le; omega
    rwa [he1, he2] at hc
  obtain ⟨hcas_pred, huniq_pred⟩ := step1_unique_k0_pred (d := r + 2)
    (a := (k0 (r + 2) - 1) - topCount x₁ (k0 (r + 2) - 1))
    (c := topCount x₁ (k0 (r + 2) - 1)) (by clear * - hr; omega)
  have hnb_pred_eq : closedNbhd (sumPrefix x₁ (k0 (r + 2) - 1)) =
      sumPrefix x₁ (u0 (r + 2) - 2) := by
    apply eq_of_subset_of_card_le hcompl_x1
    calc #(sumPrefix x₁ (u0 (r + 2) - 2))
        = u0 (r + 2) - 2 := card_sumPrefix hx₁ (by clear * - huAm2 hAm2_pos; omega)
      _ = harperCascade (r + 2) (k0 (r + 2) - 1) := hcas_pred.symm
      _ = harperCascade (r + 2) #(sumPrefix x₁ (k0 (r + 2) - 1)) := by
          rw [card_sumPrefix hx₁ (by clear * - huAm2 hAm2_pos; dsimp [u0] at huAm2; omega)]
      _ ≤ #(closedNbhd (sumPrefix x₁ (k0 (r + 2) - 1))) := harper_isoperimetric _
  have hnb_Am2_eq : closedNbhd (sumPrefix x (Am (r + 3) - 2)) = sumPrefix x (Bm (r + 3) - 3) := by
    rw [← hnb_A3]
    symm
    apply eq_of_subset_of_card_le
    · intro W hW
      rcases mem_closedNbhd.mp hW with ⟨Z, hZ, hWZ⟩
      exact mem_closedNbhd.mpr ⟨Z, sumPrefix_mono x (by clear * -; omega) hZ, hWZ⟩
    · obtain ⟨hs0_A2, hs1_A2, _⟩ := slice_is_sumPrefix hx (Am (r + 3) - 2)
      have hc0_A2 : #(slice0 (sumPrefix x (Am (r + 3) - 2))) = u0 (r + 2) - 2 := by
        have h := card_eq_card_slice0_add_card_slice1 (sumPrefix x (Am (r + 3) - 2))
        have hle : Am (r + 3) - 2 ≤ 2 ^ (r + 3) := by clear * - hAm_le_Bm hBm0_le; fast_omega
        rw [card_sumPrefix hx hle, card_slice1_sumPrefix_eq_topCount, htc_Am2] at h
        clear * - h hAm2_eq hk2_ge2 h3_lt_Am; fast_omega
      rw [hc0_A2] at hs0_A2
      change slice0 (sumPrefix x (Am (r + 3) - 2)) = sumPrefix x₁ (u0 (r + 2) - 2) at hs0_A2
      rw [card_slice1_sumPrefix_eq_topCount, htc_Am2] at hs1_A2
      change slice1 (sumPrefix x (Am (r + 3) - 2)) = sumPrefix x₁ (k0 (r + 2) - 1) at hs1_A2
      change slice0 (sumPrefix x (Am (r + 3) - 3)) = sumPrefix x₁ _ at hs0_A3
      rw [hstA3_1] at hs0_A3
      obtain ⟨hnb0_A2, hnb1_A2⟩ := slice_closedNbhd_sumPrefix hx (Am (r + 3) - 2)
      obtain ⟨hnb0_A3, hnb1_A3⟩ := slice_closedNbhd_sumPrefix hx (Am (r + 3) - 3)
      have h0_eq : slice0 (closedNbhd (sumPrefix x (Am (r + 3) - 2))) =
          slice0 (closedNbhd (sumPrefix x (Am (r + 3) - 3))) := by
        rw [hnb0_A2, hnb0_A3, hs0_A2, hs0_A3]
      have h1_sub : slice1 (closedNbhd (sumPrefix x (Am (r + 3) - 2))) ⊆
          slice1 (closedNbhd (sumPrefix x (Am (r + 3) - 3))) := by
        rw [hnb1_A2, hnb1_A3, hs0_A2, hs1_A2, hs0_A3, hnb_pred_eq, union_self]
        exact subset_union_right
      have ht2 := card_eq_card_slice0_add_card_slice1 (closedNbhd (sumPrefix x (Am (r + 3) - 2)))
      have ht3 := card_eq_card_slice0_add_card_slice1 (closedNbhd (sumPrefix x (Am (r + 3) - 3)))
      have hc1 := card_le_card h1_sub
      rw [h0_eq] at ht2
      fast_omega
  exact ⟨hAm2_eq, htc_Am1, htc_Am2, htc_Am3, hlast_Am2,
    hst2_1, hst2_3, ha1_le, hnb_pred_eq, hnb_Am2_eq⟩

set_option maxHeartbeats 400000 in
private theorem end_cut_gap1 {L r : ℕ} (hr : 1 ≤ r) (hL2 : 2 ≤ L) (hLm : 2 * L ≤ r + 3)
    {x : Fin (r + 3) → ℝ} (hx : StrictSubsetSumOrder (r + 3) x)
    (hcrit : HasCritCuts L (r + 3) x) :
    nthVal x (k0 (r + 3) + 2) - nthVal x (k0 (r + 3) + 1) =
      x (Fin.last (r + 2)) - x ((Fin.last (r + 1)).castSucc) := by
  let x₁ : Fin (r + 2) → ℝ := init1 x
  have hx₁ : StrictSubsetSumOrder (r + 2) x₁ := hx.init
  have hlo000 : LevelOffset L 0 0 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun _ => rfl, fun _ => rfl⟩
  have hlo100 : LevelOffset L 1 0 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun _ => rfl, fun _ => rfl⟩
  have hlo010 : LevelOffset L 0 1 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun h => by fast_omega, fun _ => rfl⟩
  obtain ⟨_, hnb_A1⟩ := hcrit 1 0 0 hlo100
  obtain ⟨_, hnb_A3⟩ := hcrit 0 1 0 hlo010
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add] at hnb_A1 hnb_A3
  obtain ⟨hk_pos, hAm_pos, huAm, hBmk, _, _, _, _⟩ := algebraic_param_laws (r + 3) (by fast_omega)
  obtain ⟨hk2_pos, hAm2_pos, huAm2, _, _, _, _, _⟩ := algebraic_param_laws (r + 2) (by fast_omega)
  obtain ⟨hk1_pos, hAm1_pos, huAm1, hBmk1, _, hu2_law, _, _⟩ := algebraic_param_laws (r + 1) (by fast_omega)
  have hv010 : ValidOffset (r + 3) 0 1 0 := hlo010.toValidOffset hLm
  obtain ⟨_, _, _, hAm3_1, h3_lt_Am, hBm3_le, _⟩ :=
    crit_cut_bounds_and_eval (m := r + 3) (by fast_omega) hv010
  have hv000 : ValidOffset (r + 3) 0 0 0 := hlo000.toValidOffset hLm
  obtain ⟨_, _, _, _, _, hBm0_le, _⟩ := crit_cut_bounds_and_eval (m := r + 3) (by fast_omega) hv000
  simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.mul_one, Nat.zero_add] at hAm3_1 h3_lt_Am hBm3_le hBm0_le
  have hAm_le_Bm : Am (r + 3) ≤ Bm (r + 3) := by dsimp [Bm]; fast_omega
  have hk2_ge2 : 2 ≤ k0 (r + 2) := two_le_k0 (by fast_omega)
  have hpow2 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by
    rw [show r + 2 = (r + 1) + 1 from rfl, pow_succ]; clear * -; omega
  have hAm1_eq : u0 (r + 1) + k0 (r + 1) = Am (r + 2) + 1 := by
    have hu2_law' : u0 (r + 2) = 2 * Am (r + 1) + harperH (r + 1) := by
      simpa only [show (r + 1) + 1 = r + 2 from rfl] using hu2_law
    clear * - huAm2 huAm1 hBmk1 hu2_law' hpow2
    dsimp [Bm] at hBmk1
    omega
  have hu2_pos : 3 ≤ u0 (r + 2) := by
    have hH2 : 2 ≤ harperH (r + 2) := by
      calc 2 = harperH 2 := harperH_two.symm
        _ ≤ harperH (r + 2) := harperH_mono (by clear * -; omega)
    clear * - hH2 hk2_pos; dsimp [u0]; omega
  have hH4 : 4 ≤ harperH (r + 3) := by
    calc 4 = harperH 3 := harperH_three.symm
      _ ≤ harperH (r + 3) := harperH_mono (by clear * -; omega)
  have hBm_ge4 : 4 ≤ Bm (r + 3) := by clear * - hH4; dsimp [Bm]; omega
  obtain ⟨hAm2_eq, htc_Am1, htc_Am2, htc_Am3, _, hst2_1, hst2_3, ha1_le, _, hnb_Am2_eq⟩ :=
    end_cut_Am2_setup hr hL2 hLm hx hcrit
  change topCount x₁ (Am (r + 2)) = k0 (r + 1) - 1 at hst2_1
  change topCount x₁ (Am (r + 2) + 1) = k0 (r + 1) at hst2_3
  -- Mask M := nthMask x (Am(r+3) - 1) omits Fin.last (r+2) and equals (nthMask x₁ (u0(r+2) - 1)).map castSucc
  have hAm2_succ : (Am (r + 3) - 2) + 1 = Am (r + 3) - 1 := by clear * - h3_lt_Am; omega
  have hAm2_lt : Am (r + 3) - 2 < 2 ^ (r + 3) := by clear * - h3_lt_Am hAm_le_Bm hBm0_le; omega
  have hnot_Am1 : Fin.last (r + 2) ∉ nthMask x (Am (r + 3) - 1) := by
    intro hmem
    have hd := (topCount_succ_dichotomy hx (s := Am (r + 3) - 2) hAm2_lt).2
      (by rwa [hAm2_succ])
    have h := hd.1; rw [hAm2_succ, htc_Am1, htc_Am2] at h; clear * - h; omega
  have hd_Am1 := (topCount_succ_dichotomy hx (s := Am (r + 3) - 2) hAm2_lt).1
    (by rwa [hAm2_succ])
  have ha_Am2 : (Am (r + 3) - 2) - topCount x (Am (r + 3) - 2) + 1 = u0 (r + 2) - 1 := by
    rw [htc_Am2]; clear * - hAm2_eq hu2_pos hk2_ge2; omega
  let M₁ := nthMask x₁ (u0 (r + 2) - 1)
  have hM_eq : nthMask x (Am (r + 3) - 1) = M₁.map Fin.castSuccEmb := by
    have h := hd_Am1.2.2.1; rwa [hAm2_succ, ha_Am2] at h
  -- On Fin (r + 2), M₁ = nthMask x₁ (u0(r+2) - 1) ALSO omits Fin.last (r + 1)!
  have hpow1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; clear * -; omega
  have hAm2_le : Am (r + 2) ≤ 2 ^ (r + 2) := by clear * - huAm2 hu2_pos; omega
  have htc_x1_u1 : topCount x₁ (u0 (r + 2) - 1) = Am (r + 1) - 1 := by
    have hc := topCount_compl hx₁ hAm2_le
    rw [show 2 ^ (r + 2) - Am (r + 2) = u0 (r + 2) - 1 by clear * - huAm2 hu2_pos; omega, hst2_1] at hc
    clear * - hc hAm1_eq huAm1 hpow1 hAm1_pos hk1_pos; omega
  have htc_x1_u2 : topCount x₁ (u0 (r + 2) - 2) = Am (r + 1) - 1 := by
    have hc := topCount_compl hx₁ ha1_le
    rw [show 2 ^ (r + 2) - (Am (r + 2) + 1) = u0 (r + 2) - 2 by clear * - huAm2 ha1_le; omega, hst2_3] at hc
    clear * - hc hAm1_eq huAm1 hpow1 hAm1_pos hk1_pos; omega
  have hu2_succ : (u0 (r + 2) - 2) + 1 = u0 (r + 2) - 1 := by clear * - hu2_pos; omega
  have hu2_lt : u0 (r + 2) - 2 < 2 ^ (r + 2) := by clear * - huAm2 hu2_pos; omega
  have hu2_1_pos : 1 ≤ u0 (r + 2) - 1 := by clear * - hu2_pos; omega
  have hu2_2_pos : 1 ≤ u0 (r + 2) - 2 := by clear * - hu2_pos; omega
  have hu2_1_le2 : u0 (r + 2) - 1 ≤ 2 ^ (r + 2) := by clear * - huAm2 hAm2_pos; omega
  have hu2_2_le2 : u0 (r + 2) - 2 ≤ 2 ^ (r + 2) := by clear * - huAm2 hAm2_pos; omega
  have hnot_M1 : Fin.last (r + 1) ∉ M₁ := by
    intro hmem
    have hd := (topCount_succ_dichotomy hx₁ (s := u0 (r + 2) - 2) hu2_lt).2
      (by dsimp [M₁] at hmem; rwa [hu2_succ])
    have h := hd.1; rw [hu2_succ, htc_x1_u1, htc_x1_u2] at h; clear * - h; omega
  -- Identify the two elements of N[P_{Am-1}] \ N[P_{Am-2}] = P_{Bm-1} \ P_{Bm-3}
  have hAm1_pos3 : 1 ≤ Am (r + 3) - 1 := by clear * - h3_lt_Am; omega
  have hAm2_pos3 : 1 ≤ Am (r + 3) - 2 := by clear * - h3_lt_Am; omega
  have hAB1_3 : Am (r + 3) - 1 ≤ Bm (r + 3) - 1 := by clear * - hAm_le_Bm; omega
  have hAB2_3 : Am (r + 3) - 2 ≤ Bm (r + 3) - 3 := by clear * - h3_lt_Am hH4; dsimp [Bm]; omega
  have hBm1_le3 : Bm (r + 3) - 1 ≤ 2 ^ (r + 3) := by clear * - hBm0_le; omega
  have hBm2_le3 : Bm (r + 3) - 2 ≤ 2 ^ (r + 3) := by clear * - hBm0_le; omega
  have hBm3_lt3 : Bm (r + 3) - 3 < 2 ^ (r + 3) := by clear * - hBm_ge4 hBm0_le; omega
  have hBm1_pos : 1 ≤ Bm (r + 3) - 1 := by clear * - hBm_ge4; omega
  have hBm2_pos : 1 ≤ Bm (r + 3) - 2 := by clear * - hBm_ge4; omega
  have hBm3_pos : 1 ≤ Bm (r + 3) - 3 := by clear * - hBm_ge4; omega
  have hcu_Bm1 : topCount x (Bm (r + 3) - 1) = u0 (r + 2) - 1 := by
    obtain ⟨_, _, _, _, _, hcu, _⟩ :=
      exact_prefix_slice_decomp hx (s := Am (r + 3) - 1) (u := Bm (r + 3) - 1)
        hAm1_pos3 hAB1_3 hBm1_le3 hnb_A1
    rw [hcu, htc_Am1]; clear * - hAm2_eq hu2_pos hk2_ge2; omega
  have hcu_Bm3 : topCount x (Bm (r + 3) - 3) = u0 (r + 2) - 2 := by
    obtain ⟨_, _, _, _, _, hcu, _⟩ :=
      exact_prefix_slice_decomp hx (s := Am (r + 3) - 3) (u := Bm (r + 3) - 3)
        hAm3_1 (by clear * - hAm_le_Bm; omega) hBm3_le hnb_A3
    rw [hcu, htc_Am3]; clear * - hAm2_eq hu2_pos hk2_ge2; omega
  -- Also slice0 of N[P_{Am-1}] and N[P_{Am-2}]:
  have hnb_x1_u1 : closedNbhd (sumPrefix x₁ (u0 (r + 2) - 1)) =
      sumPrefix x₁ ((Bm (r + 3) - 1) - (u0 (r + 2) - 1)) := by
    obtain ⟨_, _, _, _, _, _, _, _, hnb_a, _⟩ :=
      exact_prefix_slice_decomp hx (s := Am (r + 3) - 1) (u := Bm (r + 3) - 1)
        hAm1_pos3 hAB1_3 hBm1_le3 hnb_A1
    have ha_eq : (Am (r + 3) - 1) - topCount x (Am (r + 3) - 1) = u0 (r + 2) - 1 := by
      rw [htc_Am1]; clear * - hAm2_eq hu2_pos hk2_ge2; omega
    change closedNbhd (sumPrefix x₁ _) = sumPrefix x₁ _ at hnb_a
    rwa [ha_eq] at hnb_a
  have hnb_x1_u2 : closedNbhd (sumPrefix x₁ (u0 (r + 2) - 2)) =
      sumPrefix x₁ ((Bm (r + 3) - 3) - (u0 (r + 2) - 2)) := by
    obtain ⟨_, _, _, _, _, _, _, _, hnb_a, _⟩ :=
      exact_prefix_slice_decomp hx (s := Am (r + 3) - 2) (u := Bm (r + 3) - 3)
        hAm2_pos3 hAB2_3 hBm3_le hnb_Am2_eq
    have ha_eq : (Am (r + 3) - 2) - topCount x (Am (r + 3) - 2) = u0 (r + 2) - 2 := by
      rw [htc_Am2]; clear * - hAm2_eq hu2_pos hk2_ge2; omega
    change closedNbhd (sumPrefix x₁ _) = sumPrefix x₁ _ at hnb_a
    rwa [ha_eq] at hnb_a
  -- Consider W_a = nthMask x (Bm(r+3) - 2) and W_b = nthMask x (Bm(r+3) - 1)
  let W_a := nthMask x (Bm (r + 3) - 2)
  let W_b := nthMask x (Bm (r + 3) - 1)
  have hWa_in : W_a ∈ closedNbhd (sumPrefix x (Am (r + 3) - 1)) := by
    rw [hnb_A1]; exact (mem_sumPrefix_iff_le_nthVal hx hBm1_pos hBm1_le3).mpr
      (le_of_lt ((nthVal_lt_nthVal_iff hx hBm2_pos hBm2_le3 hBm1_pos hBm1_le3).mpr
        (by clear * - hBm_ge4; omega)))
  have hWb_in : W_b ∈ closedNbhd (sumPrefix x (Am (r + 3) - 1)) := by
    rw [hnb_A1]; exact (mem_sumPrefix_iff_le_nthVal hx hBm1_pos hBm1_le3).mpr le_rfl
  have hWa_not : W_a ∉ closedNbhd (sumPrefix x (Am (r + 3) - 2)) := by
    dsimp only [W_a]
    rw [hnb_Am2_eq, show Bm (r + 3) - 2 = (Bm (r + 3) - 3) + 1 by clear * - hBm_ge4; omega]
    exact nthMask_notMem_sumPrefix hx hBm3_lt3
  have hWb_not : W_b ∉ closedNbhd (sumPrefix x (Am (r + 3) - 2)) := by
    rw [hnb_Am2_eq]; intro hmem
    have hle := (mem_sumPrefix_iff_le_nthVal hx hBm3_pos hBm3_le).mp hmem
    have hlt := (nthVal_lt_nthVal_iff hx hBm3_pos hBm3_le hBm1_pos hBm1_le3).mpr
      (by clear * - hBm_ge4; omega : Bm (r + 3) - 3 < Bm (r + 3) - 1)
    dsimp [W_b, nthVal] at hle hlt; linarith
  -- Helper: any W ∈ N[P_{Am-1}] \ N[P_{Am-2}] has sum either subsetSum x M + x_last or subsetSum x M + x_{last-1}
  have hW_cases : ∀ W : Finset (Fin (r + 3)),
      W ∈ closedNbhd (sumPrefix x (Am (r + 3) - 1)) →
      W ∉ closedNbhd (sumPrefix x (Am (r + 3) - 2)) →
      (Fin.last (r + 2) ∈ W →
        subsetSum x W = subsetSum x (M₁.map Fin.castSuccEmb) + x (Fin.last (r + 2))) ∧
      (Fin.last (r + 2) ∉ W →
        subsetSum x W = subsetSum x (M₁.map Fin.castSuccEmb) + x ((Fin.last (r + 1)).castSucc)) := by
    intro W hWin hWnot
    constructor
    · intro hlastW
      rw [← hAm2_succ] at hWin
      have hB := (eq_insert_last_of_mem_closedNbhd_sdiff hx hAm2_lt hWin hWnot hlastW).2
      rw [hAm2_succ, hM_eq] at hB
      rw [hB, subsetSum_insert x (by simp), add_comm]
    · intro hnotW
      let B : Finset (Fin (r + 2)) := univ.filter (fun i => i.castSucc ∈ W)
      have hBmap : B.map Fin.castSuccEmb = W := by
        ext k
        simp only [B, mem_map, mem_filter, mem_univ, true_and, Fin.castSuccEmb_apply]
        refine ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hk => ?_⟩
        have hkl : k ≠ Fin.last (r + 2) := fun h => hnotW (h ▸ hk)
        exact ⟨k.castPred hkl, by simpa using hk, Fin.castSucc_castPred k hkl⟩
      have hBin0_1 : B ∈ slice0 (sumPrefix x (Bm (r + 3) - 1)) := by
        rw [← hnb_A1]; exact mem_slice0_iff.mpr (hBmap.symm ▸ hWin)
      have hBnot0_2 : B ∉ slice0 (sumPrefix x (Bm (r + 3) - 3)) := by
        rw [← hnb_Am2_eq]; intro h; exact hWnot (hBmap ▸ mem_slice0_iff.mp h)
      obtain ⟨hsl0_Bm1, _, _⟩ := slice_is_sumPrefix hx (Bm (r + 3) - 1)
      obtain ⟨hsl0_Bm3, _, _⟩ := slice_is_sumPrefix hx (Bm (r + 3) - 3)
      have hc_Bm1 : #(slice0 (sumPrefix x (Bm (r + 3) - 1))) =
          (Bm (r + 3) - 1) - (u0 (r + 2) - 1) := by
        have h := card_eq_card_slice0_add_card_slice1 (sumPrefix x (Bm (r + 3) - 1))
        rw [card_sumPrefix hx hBm1_le3, card_slice1_sumPrefix_eq_topCount, hcu_Bm1] at h
        clear * - h; omega
      have hc_Bm3 : #(slice0 (sumPrefix x (Bm (r + 3) - 3))) =
          (Bm (r + 3) - 3) - (u0 (r + 2) - 2) := by
        have h := card_eq_card_slice0_add_card_slice1 (sumPrefix x (Bm (r + 3) - 3))
        rw [card_sumPrefix hx hBm3_le, card_slice1_sumPrefix_eq_topCount, hcu_Bm3] at h
        clear * - h; omega
      rw [hc_Bm1] at hsl0_Bm1
      rw [hc_Bm3] at hsl0_Bm3
      change slice0 _ = sumPrefix x₁ _ at hsl0_Bm1 hsl0_Bm3
      rw [hsl0_Bm1, ← hnb_x1_u1, ← hu2_succ] at hBin0_1
      rw [hsl0_Bm3, ← hnb_x1_u2] at hBnot0_2
      let target : Finset (Fin (r + 2)) := insert (Fin.last (r + 1)) M₁
      have hM1_in : M₁ ∈ sumPrefix x₁ ((u0 (r + 2) - 2) + 1) := by
        rw [hu2_succ]; exact (mem_sumPrefix_iff_le_nthVal hx₁ hu2_1_pos hu2_1_le2).mpr le_rfl
      have htarg_in : target ∈ closedNbhd (sumPrefix x₁ ((u0 (r + 2) - 2) + 1)) := by
        refine mem_closedNbhd.mpr ⟨M₁, hM1_in, Or.inr ⟨Fin.last (r + 1), ?_⟩⟩
        simp [flipBit, hnot_M1, target]
      have hidx_succ : ((Bm (r + 3) - 3) - (u0 (r + 2) - 2)) + 1 =
          (Bm (r + 3) - 1) - (u0 (r + 2) - 1) := by
        clear * - hAm2_eq hk2_ge2 hAm_le_Bm hBm_ge4 hu2_pos; omega
      let q_idx := (Bm (r + 3) - 3) - (u0 (r + 2) - 2)
      have hq_lt : q_idx < 2 ^ (r + 2) := by
        have hq1 : q_idx + 1 ≤ 2 ^ (r + 2) := by
          rw [hidx_succ]
          obtain ⟨_, _, h, _⟩ := exact_prefix_slice_decomp hx
            (s := Am (r + 3) - 1) (u := Bm (r + 3) - 1)
            hAm1_pos3 hAB1_3 hBm1_le3 hnb_A1
          have ha_eq : (Am (r + 3) - 1) - topCount x (Am (r + 3) - 1) = u0 (r + 2) - 1 := by
            rw [htc_Am1]; clear * - hAm2_eq hu2_pos hk2_ge2; omega
          rwa [ha_eq] at h
        clear * - hq1; omega
      rw [hu2_succ, hnb_x1_u1, ← hidx_succ, sumPrefix_succ hx₁ hq_lt] at hBin0_1 htarg_in
      rw [hnb_x1_u2] at hBnot0_2
      have hBeq_q : B = nthMask x₁ (q_idx + 1) :=
        (mem_insert.mp hBin0_1).resolve_right hBnot0_2
      have htarg_not_q : target ∉ sumPrefix x₁ q_idx := by
        rw [← hnb_x1_u2]
        intro hmem
        have hle := subsetSum_le_nthVal_add_last_of_mem_closedNbhd hx₁ hu2_2_pos hu2_2_le2 hmem
        have htarg_sum : subsetSum x₁ target = nthVal x₁ (u0 (r + 2) - 1) + x₁ (Fin.last (r + 1)) := by
          dsimp [target, M₁, nthVal]; rw [subsetSum_insert x₁ hnot_M1, add_comm]
        have hlt_v := (nthVal_lt_nthVal_iff hx₁ hu2_2_pos hu2_2_le2 hu2_1_pos hu2_1_le2).mpr
          (by clear * - hu2_pos; omega : u0 (r + 2) - 2 < u0 (r + 2) - 1)
        linarith
      have htarg_eq_q : target = nthMask x₁ (q_idx + 1) :=
        (mem_insert.mp htarg_in).resolve_right htarg_not_q
      have hB_eq_targ : B = target := hBeq_q.trans htarg_eq_q.symm
      rw [← hBmap, hB_eq_targ]
      dsimp [target]
      rw [subsetSum_map_castSuccEmb, subsetSum_insert x₁ hnot_M1, ← subsetSum_map_castSuccEmb]
      dsimp [x₁, init1]; ring
  have hlt_top : x ((Fin.last (r + 1)).castSucc) < x (Fin.last (r + 2)) :=
    hx.strictMono (by simp [Fin.lt_def])
  have hWa_lt_Wb : subsetSum x W_a < subsetSum x W_b :=
    (nthVal_lt_nthVal_iff hx hBm2_pos hBm2_le3 hBm1_pos hBm1_le3).mpr
      (by clear * - hBm_ge4; omega)
  have hgap1 : nthVal x (k0 (r + 3) + 2) - nthVal x (k0 (r + 3) + 1) =
      x (Fin.last (r + 2)) - x ((Fin.last (r + 1)).castSucc) := by
    obtain ⟨hWa_1, hWa_0⟩ := hW_cases W_a hWa_in hWa_not
    obtain ⟨hWb_1, hWb_0⟩ := hW_cases W_b hWb_in hWb_not
    have hWa_sum : subsetSum x W_a =
        subsetSum x (M₁.map Fin.castSuccEmb) + x ((Fin.last (r + 1)).castSucc) := by
      by_cases h : Fin.last (r + 2) ∈ W_a
      · exfalso
        have s1 := hWa_1 h
        by_cases h2 : Fin.last (r + 2) ∈ W_b
        · have s2 := hWb_1 h2; linarith
        · have s2 := hWb_0 h2; linarith
      · exact hWa_0 h
    have hWb_sum : subsetSum x W_b =
        subsetSum x (M₁.map Fin.castSuccEmb) + x (Fin.last (r + 2)) := by
      by_cases h2 : Fin.last (r + 2) ∈ W_b
      · exact hWb_1 h2
      · exfalso; have s2 := hWb_0 h2; linarith
    have hc_a := nthVal_compl hx (r := Bm (r + 3) - 2)
      (by clear * - hBm_ge4; omega) (by clear * - hBm0_le; omega)
    have hc_b := nthVal_compl hx (r := Bm (r + 3) - 1)
      (by clear * - hBm_ge4; omega) (by clear * - hBm0_le; omega)
    rw [show 2 ^ (r + 3) + 1 - (Bm (r + 3) - 2) = k0 (r + 3) + 2 by
      clear * - hBmk hBm_ge4; omega] at hc_a
    rw [show 2 ^ (r + 3) + 1 - (Bm (r + 3) - 1) = k0 (r + 3) + 1 by
      clear * - hBmk hBm_ge4; omega] at hc_b
    change nthVal x (Bm (r + 3) - 2) = _ at hWa_sum
    change nthVal x (Bm (r + 3) - 1) = _ at hWb_sum
    rw [hc_a, hc_b, hWa_sum, hWb_sum]; ring
  exact hgap1

set_option maxHeartbeats 400000 in
/-- **End-Cut Gap Identities on `Q_{r+3}` (`1 ≤ r`)**: Under `HasCritCuts L (r + 3) x` (`2 ≤ L`),
1. `nthVal x (k0 (r + 3) + 2) - nthVal x (k0 (r + 3) + 1) = x (Fin.last (r + 2)) - x ((Fin.last (r + 1)).castSucc)`,
2. `x (Fin.last (r + 2)) - x ((Fin.last (r + 1)).castSucc) ≤ nthVal x (u0 (r + 3) + 3) - nthVal x (u0 (r + 3) + 2)`. -/
theorem end_cut_gap_identities {L r : ℕ} (hr : 1 ≤ r) (hL2 : 2 ≤ L) (hLm : 2 * L ≤ r + 3)
    {x : Fin (r + 3) → ℝ} (hx : StrictSubsetSumOrder (r + 3) x)
    (hcrit : HasCritCuts L (r + 3) x) :
    nthVal x (k0 (r + 3) + 2) - nthVal x (k0 (r + 3) + 1) =
      x (Fin.last (r + 2)) - x ((Fin.last (r + 1)).castSucc) ∧
    x (Fin.last (r + 2)) - x ((Fin.last (r + 1)).castSucc) ≤
      nthVal x (u0 (r + 3) + 3) - nthVal x (u0 (r + 3) + 2) := by
  let x₁ : Fin (r + 2) → ℝ := init1 x
  let x₂ : Fin (r + 1) → ℝ := init2 x
  have hx₁ : StrictSubsetSumOrder (r + 2) x₁ := hx.init
  have hx₂ : StrictSubsetSumOrder (r + 1) x₂ := hx₁.init
  have hlo100 : LevelOffset L 1 0 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun _ => rfl, fun _ => rfl⟩
  have hlo010 : LevelOffset L 0 1 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun h => by fast_omega, fun _ => rfl⟩
  obtain ⟨hk_pos, _, huAm, hBmk, _, _, _, _⟩ := algebraic_param_laws (r + 3) (by fast_omega)
  obtain ⟨hk2_pos, hAm2_pos, huAm2, _, _, _, _, _⟩ := algebraic_param_laws (r + 2) (by fast_omega)
  obtain ⟨hk1_pos, _, huAm1, _, _, _, _, _⟩ := algebraic_param_laws (r + 1) (by fast_omega)
  have hv010 : ValidOffset (r + 3) 0 1 0 := hlo010.toValidOffset hLm
  obtain ⟨_, hu3_le, _, hAm3_1, h3_lt_Am, hBm3_le, _⟩ :=
    crit_cut_bounds_and_eval (m := r + 3) (by fast_omega) hv010
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add] at hu3_le hAm3_1 h3_lt_Am hBm3_le
  have hk2_ge2 : 2 ≤ k0 (r + 2) := two_le_k0 (by fast_omega)
  have hAm1_ge2 : 2 ≤ Am (r + 1) := two_le_Am (by clear * - hr; omega)
  have hH2_ge2 : 2 ≤ harperH (r + 2) := by
    calc 2 = harperH 2 := harperH_two.symm
      _ ≤ harperH (r + 2) := harperH_mono (by clear * -; omega)
  obtain ⟨_, _, _, htc_Am3, hlast_Am2, _, _, _, hnb_pred_eq, _⟩ :=
    end_cut_Am2_setup hr hL2 hLm hx hcrit
  change closedNbhd (sumPrefix x₁ (k0 (r + 2) - 1)) = sumPrefix x₁ (u0 (r + 2) - 2) at hnb_pred_eq
  have hAm3_succ : (Am (r + 3) - 3) + 1 = Am (r + 3) - 2 := by clear * - h3_lt_Am; omega
  obtain ⟨_, huniq_pred⟩ := step1_unique_k0_pred (d := r + 2)
    (a := (k0 (r + 2) - 1) - topCount x₁ (k0 (r + 2) - 1))
    (c := topCount x₁ (k0 (r + 2) - 1)) (by clear * - hr; omega)
  have hgap1 := end_cut_gap1 hr hL2 hLm hx hcrit
  -- 2) Lower bound on nthVal x (u0(r+3) + 3) - nthVal x (u0(r + 3) + 2) via Am(r+3) - 2 vs Am(r+3) - 3
  have hgap2 : x (Fin.last (r + 2)) - x ((Fin.last (r + 1)).castSucc) ≤
      nthVal x (u0 (r + 3) + 3) - nthVal x (u0 (r + 3) + 2) := by
    have hAm3_lt3 : Am (r + 3) - 3 < 2 ^ (r + 3) := by
      clear * - huAm hk_pos h3_lt_Am; dsimp [u0] at huAm; omega
    have hu2_2_le2 : u0 (r + 2) - 2 ≤ 2 ^ (r + 2) := by
      clear * - huAm2 hAm2_pos; omega
    have hd_Am2 := (topCount_succ_dichotomy hx (s := Am (r + 3) - 3) hAm3_lt3).2
      (by rwa [hAm3_succ])
    have hv_Am2 : nthVal x (Am (r + 3) - 2) =
        nthVal x₁ (k0 (r + 2) - 1) + x (Fin.last (r + 2)) := by
      have h := hd_Am2.2.2.2
      rwa [hAm3_succ, htc_Am3, show k0 (r + 2) - 2 + 1 = k0 (r + 2) - 1 by clear * - hk2_ge2; omega] at h
    obtain ⟨hcp_le, ha_p_le, _, hs0_p, _, _, _, hFc_p, _, hFa_p⟩ :=
      exact_prefix_slice_decomp hx₁ (s := k0 (r + 2) - 1) (u := u0 (r + 2) - 2)
        (by clear * - hk2_ge2; omega)
        (by clear * - hk2_ge2 hH2_ge2; dsimp [u0]; omega)
        hu2_2_le2 hnb_pred_eq
    have hp_uniq := huniq_pred (by clear * - hcp_le; omega) ha_p_le hFc_p hFa_p
    change (k0 (r + 2) - 1) - topCount x₁ (k0 (r + 2) - 1) = Am (r + 1) - 1 ∧
      topCount x₁ (k0 (r + 2) - 1) = c0 (r + 1) at hp_uniq
    let M₂ := nthMask x₂ (Am (r + 1) - 1)
    have hAm1_1_le1 : Am (r + 1) - 1 ≤ 2 ^ (r + 1) := by
      clear * - huAm1 hk1_pos; dsimp [u0] at huAm1; omega
    have hM2_in_sl0 : M₂ ∈ slice0 (sumPrefix x₁ (k0 (r + 2) - 1)) := by
      change slice0 (sumPrefix x₁ (k0 (r + 2) - 1)) = sumPrefix x₂ _ at hs0_p
      rw [hs0_p, hp_uniq.1]
      exact (mem_sumPrefix_iff_le_nthVal hx₂ (by clear * - hAm1_ge2; omega) hAm1_1_le1).mpr le_rfl
    have hk2_1_le2 : k0 (r + 2) - 1 ≤ 2 ^ (r + 2) := by
      clear * - huAm2 hAm2_pos; dsimp [u0] at huAm2; omega
    have hM2_le : nthVal x₂ (Am (r + 1) - 1) ≤ nthVal x₁ (k0 (r + 2) - 1) := by
      have hmem : M₂.map Fin.castSuccEmb ∈ sumPrefix x₁ (k0 (r + 2) - 1) :=
        mem_slice0_iff.mp hM2_in_sl0
      have hle := (mem_sumPrefix_iff_le_nthVal hx₁ (by clear * - hk2_ge2; omega) hk2_1_le2).mp hmem
      rwa [subsetSum_map_castSuccEmb] at hle
    have hcrit2 : HasCritCuts (1 + 1) (r + 3) x := fun e1 e2 e3 h =>
      hcrit e1 e2 e3 ⟨h.1, h.2.1, h.2.2.1,
        fun hlt => absurd hlt (by clear * - hL2; omega),
        fun _ => h.2.2.2.2 (by clear * -; omega)⟩
    obtain ⟨hcrit_x2_1, hred1⟩ :=
      two_step_self_similar_reduction hr le_rfl (by clear * -; omega) (by clear * - hr; omega) hx hcrit2
    have hlo1_10 : LevelOffset 1 1 0 0 := ⟨by clear * -; omega, by clear * -; omega, by clear * -; omega, fun _ => rfl, fun _ => rfl⟩
    have hv_k3 := (hred1 1 0 hlo1_10).1
    obtain ⟨_, hv_u1_x2, _, _⟩ :=
      crit_cut_notMem_and_translate (L := 1) (r := r) (by clear * - hr; omega) le_rfl hx₂ hcrit_x2_1 hlo1_10
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hv_k3 hv_u1_x2
    have hk3_le3 : k0 (r + 3) + 3 ≤ 2 ^ (r + 3) := by
      clear * - hu3_le; dsimp [u0] at hu3_le; omega
    have hu1_1_le1 : u0 (r + 1) + 1 ≤ 2 ^ (r + 1) := by
      clear * - huAm1 hAm1_ge2; omega
    have hc_k3 := nthVal_compl hx (r := k0 (r + 3) + 3) (by clear * -; omega) hk3_le3
    have hc_u1 := nthVal_compl hx₂ (r := u0 (r + 1) + 1) (by clear * -; omega) hu1_1_le1
    rw [show 2 ^ (r + 3) + 1 - (k0 (r + 3) + 3) = Bm (r + 3) - 3 by
      clear * - hBmk h3_lt_Am; dsimp [Bm] at hBmk ⊢; omega] at hc_k3
    rw [show 2 ^ (r + 1) + 1 - (u0 (r + 1) + 1) = Am (r + 1) - 1 by
      clear * - huAm1 hAm1_ge2; omega] at hc_u1
    obtain ⟨_, _, _, hv_B3_A3⟩ :=
      crit_cut_notMem_and_translate (r := r + 2) hLm (by clear * - hL2; omega) hx hcrit hlo010
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add,
      show (r + 2) + 1 = r + 3 from rfl] at hv_B3_A3
    have hsum_split : (∑ i : Fin (r + 3), x i) =
        (∑ i : Fin (r + 1), x₂ i) + x ((Fin.last (r + 1)).castSucc) + x (Fin.last (r + 2)) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
    have hv_Am3 : nthVal x (Am (r + 3) - 3) =
        nthVal x₂ (Am (r + 1) - 1) + x ((Fin.last (r + 1)).castSucc) := by
      have : nthVal x (k0 (r + 3) + 3) = nthVal x₂ (u0 (r + 1) + 1) := by
        rw [hv_u1_x2]; exact hv_k3
      linarith
    have hAm3_le3 : Am (r + 3) - 3 ≤ 2 ^ (r + 3) := le_of_lt hAm3_lt3
    have hAm2_le3 : Am (r + 3) - 2 ≤ 2 ^ (r + 3) := hAm3_succ ▸ hAm3_lt3
    have hc_u3 := nthVal_compl hx (r := Am (r + 3) - 3) hAm3_1 hAm3_le3
    have hc_u2 := nthVal_compl hx (r := Am (r + 3) - 2) (by clear * - h3_lt_Am; omega) hAm2_le3
    rw [show 2 ^ (r + 3) + 1 - (Am (r + 3) - 3) = u0 (r + 3) + 3 by
      clear * - huAm h3_lt_Am; omega] at hc_u3
    rw [show 2 ^ (r + 3) + 1 - (Am (r + 3) - 2) = u0 (r + 3) + 2 by
      clear * - huAm h3_lt_Am; omega] at hc_u2
    linarith
  exact ⟨hgap1, hgap2⟩

/-- **Upper Bound on `nthVal x (k0 (r + 5) + 6)` via `s = k0 (r + 5) + 5`**:
Under `IsOneSeparatedPosTuple (r + 5) x` and `x_last < harperH (r + 5) + 1` (`1 ≤ r`),
`nthVal x (k0 (r + 5) + 6) ≤ nthVal (init2 x) (u0 (r + 3) + 2)`. -/
theorem nthVal_k0_add_six_le {r : ℕ} (hr : 1 ≤ r) {x : Fin (r + 5) → ℝ}
    (hsep : IsOneSeparatedPosTuple (r + 5) x) (hx : StrictSubsetSumOrder (r + 5) x)
    (hlt : x (Fin.last (r + 4)) < (harperH (r + 5) : ℝ) + 1)
    (_hcrit : HasCritCuts 3 (r + 5) x) :
    nthVal x (k0 (r + 5) + 6) ≤ nthVal (init2 x) (u0 (r + 3) + 2) := by
  let x₁ : Fin (r + 4) → ℝ := init1 x
  let x₂ : Fin (r + 3) → ℝ := init2 x
  have hx₁ : StrictSubsetSumOrder (r + 4) x₁ := hx.init
  have hx₂ : StrictSubsetSumOrder (r + 3) x₂ := hx₁.init
  have hv111 : ValidOffset (r + 5) 1 1 1 := ⟨by fast_omega, by fast_omega, by fast_omega, fun h => by fast_omega, fun h => by fast_omega⟩
  obtain ⟨hk14_1, hu14_le, _⟩ := crit_cut_bounds_and_eval (m := r + 5) (by fast_omega) hv111
  simp only [Nat.mul_one] at hk14_1 hu14_le
  have hs5_H : (k0 (r + 5) + 5) + harperH (r + 5) ≤ 2 ^ (r + 5) := by
    dsimp [u0] at hu14_le; fast_omega
  have hnb5_sub : closedNbhd (sumPrefix x (k0 (r + 5) + 5)) ⊆ sumPrefix x (u0 (r + 5) + 5) := by
    simpa [u0, Nat.add_right_comm] using
      closedNbhd_sumPrefix_subset_of_lt_succ hsep hx hlt (by fast_omega) hs5_H
  obtain ⟨hs0_5, hs1_5, _⟩ := slice_is_sumPrefix hx (k0 (r + 5) + 5)
  have hsum5 : k0 (r + 5) + 5 = #(slice0 (sumPrefix x (k0 (r + 5) + 5))) +
      topCount x (k0 (r + 5) + 5) := by
    have h := card_eq_card_slice0_add_card_slice1 (sumPrefix x (k0 (r + 5) + 5))
    rw [card_sumPrefix hx (by fast_omega), card_slice1_sumPrefix_eq_topCount] at h
    exact h
  let a_5 := #(slice0 (sumPrefix x (k0 (r + 5) + 5)))
  have hc0_law : c0 (r + 4) + Am (r + 4) = k0 (r + 5) := by
    simpa only [show (r + 4) + 1 = r + 5 from rfl] using
      (algebraic_param_laws (r + 4) (by fast_omega)).2.2.2.2.2.2.1
  have ha5_le_pow : a_5 ≤ 2 ^ (r + 4) := by
    calc a_5 ≤ #(univ : Finset (Finset (Fin (r + 4)))) := card_le_univ _
      _ = 2 ^ (r + 4) := by simp
  obtain ⟨_, hcas_step2⟩ := cascade_step_k0_add_five (n := r + 5) (by fast_omega)
  change harperCascade (r + 3) (u0 (r + 3) + 2) + (u0 (r + 3) + 2) = Bm (r + 4) + 3 at hcas_step2
  obtain ⟨hnb0_5, hnb1_5⟩ := slice_closedNbhd_sumPrefix hx (k0 (r + 5) + 5)
  have hnb5_card : #(closedNbhd (sumPrefix x (k0 (r + 5) + 5))) ≤ u0 (r + 5) + 5 := by
    calc #(closedNbhd (sumPrefix x (k0 (r + 5) + 5)))
        ≤ #(sumPrefix x (u0 (r + 5) + 5)) := card_le_card hnb5_sub
      _ = u0 (r + 5) + 5 := card_sumPrefix hx (by dsimp [u0]; fast_omega)
  have htot_nb5 := card_eq_card_slice0_add_card_slice1 (closedNbhd (sumPrefix x (k0 (r + 5) + 5)))
  have hsl0_nb5 : #(closedNbhd (sumPrefix x₁ a_5)) ≤
      #(slice0 (closedNbhd (sumPrefix x (k0 (r + 5) + 5)))) := by
    have hs0_5' : slice0 (sumPrefix x (k0 (r + 5) + 5)) = sumPrefix x₁ a_5 := hs0_5
    exact le_of_eq (congrArg Finset.card (by rw [hnb0_5, hs0_5']))
  have hsl1_nb5 : Am (r + 4) + 3 ≤ #(slice1 (closedNbhd (sumPrefix x (k0 (r + 5) + 5)))) := by
    by_cases ha5_ge : Am (r + 4) + 3 ≤ a_5
    · have hs0_5' : slice0 (sumPrefix x (k0 (r + 5) + 5)) = sumPrefix x₁ a_5 := hs0_5
      calc Am (r + 4) + 3
          ≤ a_5 := ha5_ge
        _ = #(sumPrefix x₁ a_5) := (card_sumPrefix hx₁ ha5_le_pow).symm
        _ ≤ #(slice1 (closedNbhd (sumPrefix x (k0 (r + 5) + 5)))) := by
            rw [hnb1_5, hs0_5']; exact card_le_card subset_union_right
    · let c_5 := topCount x (k0 (r + 5) + 5)
      rw [card_slice1_sumPrefix_eq_topCount] at hs1_5
      have hs1_5' : slice1 (sumPrefix x (k0 (r + 5) + 5)) = sumPrefix x₁ c_5 := hs1_5
      have hc5_ge3 : c0 (r + 4) + 3 ≤ c_5 := by
        dsimp only [a_5, c_5] at ha5_ge ⊢; fast_omega
      have hc5_le : c_5 ≤ 2 ^ (r + 4) := topCount_le_two_pow x (k0 (r + 5) + 5)
      calc Am (r + 4) + 3
          ≤ harperCascade (r + 4) (c0 (r + 4) + 3) :=
              Am_add_three_le_harperCascade_c0_add_three (by fast_omega)
        _ ≤ harperCascade (r + 4) c_5 := harperCascade_mono (r + 4) hc5_ge3
        _ = harperCascade (r + 4) #(sumPrefix x₁ c_5) := by rw [card_sumPrefix hx₁ hc5_le]
        _ ≤ #(closedNbhd (sumPrefix x₁ c_5)) := harper_isoperimetric _
        _ ≤ #(slice1 (closedNbhd (sumPrefix x (k0 (r + 5) + 5)))) := by
            rw [hnb1_5, hs1_5']; exact card_le_card subset_union_left
  have hu5_eq : u0 (r + 5) = 2 * Am (r + 4) + harperH (r + 4) := by
    simpa only [show (r + 4) + 1 = r + 5 from rfl] using
      (algebraic_param_laws (r + 4) (by fast_omega)).2.2.2.2.2.1
  have hnb_a5_ub : #(closedNbhd (sumPrefix x₁ a_5)) ≤ Bm (r + 4) + 2 := by
    dsimp [Bm]; fast_omega
  obtain ⟨hs0_a5, _, _⟩ := slice_is_sumPrefix hx₁ a_5
  obtain ⟨hnb0_a5, hnb1_a5⟩ := slice_closedNbhd_sumPrefix hx₁ a_5
  let t0_5 := #(slice0 (sumPrefix x₁ a_5))
  have ht0_5_le_pow : t0_5 ≤ 2 ^ (r + 3) := by
    calc t0_5 ≤ #(univ : Finset (Finset (Fin (r + 3)))) := card_le_univ _
      _ = 2 ^ (r + 3) := by simp
  have ht0_5_ub : t0_5 ≤ u0 (r + 3) + 1 := by
    by_contra hgt
    have ht_ge : u0 (r + 3) + 2 ≤ t0_5 := by fast_omega
    have htot_a5 := card_eq_card_slice0_add_card_slice1 (closedNbhd (sumPrefix x₁ a_5))
    have hc0_a5 : harperCascade (r + 3) (u0 (r + 3) + 2) ≤
        #(slice0 (closedNbhd (sumPrefix x₁ a_5))) := by
      change slice0 (sumPrefix x₁ a_5) = sumPrefix x₂ t0_5 at hs0_a5
      calc harperCascade (r + 3) (u0 (r + 3) + 2)
          ≤ harperCascade (r + 3) t0_5 := harperCascade_mono (r + 3) ht_ge
        _ = harperCascade (r + 3) #(sumPrefix x₂ t0_5) := by rw [card_sumPrefix hx₂ ht0_5_le_pow]
        _ ≤ #(closedNbhd (sumPrefix x₂ t0_5)) := harper_isoperimetric _
        _ ≤ #(slice0 (closedNbhd (sumPrefix x₁ a_5))) := by
            rw [← hs0_a5, hnb0_a5]
    have hc1_a5 : u0 (r + 3) + 2 ≤ #(slice1 (closedNbhd (sumPrefix x₁ a_5))) := by
      change slice0 (sumPrefix x₁ a_5) = sumPrefix x₂ t0_5 at hs0_a5
      calc u0 (r + 3) + 2 ≤ t0_5 := ht_ge
        _ = #(sumPrefix x₂ t0_5) := (card_sumPrefix hx₂ ht0_5_le_pow).symm
        _ ≤ #(slice1 (closedNbhd (sumPrefix x₁ a_5))) := by
            rw [← hs0_a5, hnb1_a5]; exact card_le_card subset_union_right
    fast_omega
  have hu3_2_le : u0 (r + 3) + 2 ≤ 2 ^ (r + 3) := by
    have hlo : ValidOffset (r + 3) 0 1 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun h => by fast_omega, fun _ => rfl⟩
    have h := (crit_cut_bounds_and_eval (m := r + 3) (by fast_omega) hlo).2.1
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h; fast_omega
  let W₂ := nthMask x₂ (u0 (r + 3) + 2)
  have hW2_not_t0 : W₂ ∉ sumPrefix x₂ t0_5 := by
    intro hmem
    have hle := (mem_sumPrefix_iff_sumRank_lt x₂ t0_5 W₂).mp hmem
    have hrk := sumRank_nthMask hx₂ (by dsimp [u0]; fast_omega) hu3_2_le
    dsimp [W₂] at hle; fast_omega
  have hW2_not_x : (W₂.map Fin.castSuccEmb).map Fin.castSuccEmb ∉
      sumPrefix x (k0 (r + 5) + 5) := by
    intro hmem
    have h1 : W₂.map Fin.castSuccEmb ∈ sumPrefix x₁ a_5 := by
      have hs0_5' : slice0 (sumPrefix x (k0 (r + 5) + 5)) = sumPrefix x₁ a_5 := hs0_5
      rw [← hs0_5']; exact mem_slice0_iff.mpr hmem
    have h2 : W₂ ∈ sumPrefix x₂ t0_5 := by
      have hs0_a5' : slice0 (sumPrefix x₁ a_5) = sumPrefix x₂ t0_5 := hs0_a5
      rw [← hs0_a5']; exact mem_slice0_iff.mpr h1
    exact hW2_not_t0 h2
  by_contra hgt
  rw [not_le] at hgt
  have hsum_lift : subsetSum x ((W₂.map Fin.castSuccEmb).map Fin.castSuccEmb) =
      nthVal x₂ (u0 (r + 3) + 2) := by
    simp [W₂, nthVal]; rfl
  have hrk_lt : sumRank x ((W₂.map Fin.castSuccEmb).map Fin.castSuccEmb) <
      sumRank x (nthMask x (k0 (r + 5) + 6)) :=
    (sumRank_lt_sumRank_iff hx).mpr (by rw [hsum_lift]; exact hgt)
  have hH_ge2 : 2 ≤ harperH (r + 5) := by
    calc 2 = harperH 2 := harperH_two.symm
      _ ≤ harperH (r + 5) := harperH_mono (by fast_omega)
  rw [sumRank_nthMask hx (by fast_omega) (by fast_omega)] at hrk_lt
  exact hW2_not_x ((mem_sumPrefix_iff_sumRank_lt x (k0 (r + 5) + 5) _).mpr (by fast_omega))

/-! ## Main Theorem: Resolution of Esther Notik's Conjecture for All `n ≥ 6` -/

/-- **Shift-Invariant Five-Pair Algebraic Contradiction**:
No real tuple `(a, b, c, d, e, δ)` can satisfy the eight shift-invariant inequalities `L1..L8`
together with `1`-separation of the five equal-cardinality subset differences. -/
private theorem shift_invariant_five_pair_contradiction {a b c d e δ : ℝ}
    (hL1 : 1 ≤ d - c)
    (hL2 : 1 ≤ e - d)
    (hL3 : 1 ≤ b + c - a - e)
    (hL4 : 2 ≤ a + δ - d)
    (_hL5 : 3 ≤ b - a)
    (hL6 : 10 ≤ δ)
    (hL7 : (b + d + δ) - (a + c) < 15)
    (hL8 : 1 ≤ c - b)
    (hP1 : 1 ≤ |(c + d) - (b + e)|)
    (hP2 : 1 ≤ |(d + e) - (δ + a + b)|)
    (hP3 : 1 ≤ |(c + e) - (δ + a + b)|)
    (hP4 : 1 ≤ |(c + d) - (δ + a + b)|)
    (hP5 : 1 ≤ |(d + e) - (δ + a + c)|) : False := by
  rcases le_abs.mp hP1 with h1 | h1 <;>
  rcases le_abs.mp hP2 with h2 | h2 <;>
  rcases le_abs.mp hP3 with h3 | h3 <;>
  rcases le_abs.mp hP4 with h4 | h4 <;>
  rcases le_abs.mp hP5 with h5 | h5 <;>
  linarith

set_option maxHeartbeats 400000 in
/-- **Esther Notik's Conjecture (`arXiv:2611.17360v1`, Section 7, Item 4)**:
For every `n ≥ 6` and every positive real `n`-tuple `x : Fin n → ℝ` with `1`-separated subset sums,
at least one coordinate satisfies `(harperH n + 1 : ℝ) ≤ x i`. -/
theorem notik_conjecture_real_aux {n : ℕ} (hn : 6 ≤ n) {x : Fin n → ℝ}
    (hx_sep : IsOneSeparatedPosTuple n x) :
    ∃ i : Fin n, ((harperH n + 1 : ℕ) : ℝ) ≤ x i := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 5 := ⟨n - 5, by fast_omega⟩
  have hr : 1 ≤ r := by fast_omega
  obtain ⟨σ, hstrict, hy_sep⟩ := exists_strictMono_perm_of_oneSeparated hx_sep
  let y : Fin (r + 5) → ℝ := x ∘ σ
  have hy : StrictSubsetSumOrder (r + 5) y := .of_oneSeparated hy_sep hstrict
  refine ⟨σ (Fin.last (r + 4)), ?_⟩
  change ((harperH (r + 5) + 1 : ℕ) : ℝ) ≤ y (Fin.last (r + 4))
  by_contra hlt
  rw [not_le] at hlt
  have hlt' : y (Fin.last (r + 4)) < (harperH (r + 5) : ℝ) + 1 := by
    push_cast at hlt; exact hlt
  have hcrit3 : HasCritCuts 3 (r + 5) y :=
    hasCritCuts_of_lt_succ (by fast_omega) (by fast_omega) hy_sep hy hlt'
  let y₂ : Fin (r + 3) → ℝ := init2 y
  let y₄ : Fin (r + 1) → ℝ := init2 y₂
  have hy₂ : StrictSubsetSumOrder (r + 3) y₂ := hy.init.init
  have hy₄ : StrictSubsetSumOrder (r + 1) y₄ := hy₂.init.init
  obtain ⟨hcrit2, hred_top⟩ :=
    two_step_self_similar_reduction (L := 2) (r := r + 2) (by fast_omega) (by fast_omega) (by fast_omega)
      (by fast_omega) hy hcrit3
  obtain ⟨hcrit1, hred_mid⟩ :=
    two_step_self_similar_reduction (L := 1) (r := r) hr (by fast_omega) (by fast_omega)
      (by fast_omega) hy₂ hcrit2
  let i_a : Fin (r + 5) := ((((Fin.last r).castSucc).castSucc).castSucc).castSucc
  let i_b : Fin (r + 5) := (((Fin.last (r + 1)).castSucc).castSucc).castSucc
  let i_c : Fin (r + 5) := ((Fin.last (r + 2)).castSucc).castSucc
  let i_d : Fin (r + 5) := (Fin.last (r + 3)).castSucc
  let i_e : Fin (r + 5) := Fin.last (r + 4)
  let a : ℝ := y i_a
  let b : ℝ := y i_b
  let c : ℝ := y i_c
  let d : ℝ := y i_d
  let e : ℝ := y i_e
  let V₀ : ℝ := nthVal y₄ (k0 (r + 1))
  let V₁ : ℝ := nthVal y₄ (k0 (r + 1) + 1)
  let δ : ℝ := V₁ - V₀
  let k : ℕ := k0 (r + 5)
  have hlo2_00 : LevelOffset 2 0 0 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun _ => rfl, fun _ => rfl⟩
  have hlo2_10 : LevelOffset 2 1 0 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun _ => rfl, fun _ => rfl⟩
  have hlo2_01 : LevelOffset 2 0 1 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun h => by fast_omega, fun _ => rfl⟩
  have hlo2_11 : LevelOffset 2 1 1 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun h => by fast_omega, fun _ => rfl⟩
  have hlo1_00 : LevelOffset 1 0 0 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun _ => rfl, fun _ => rfl⟩
  have hlo1_10 : LevelOffset 1 1 0 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨ht00_0, ht00_1⟩ := hred_top 0 0 hlo2_00
  obtain ⟨ht10_0, ht10_1⟩ := hred_top 1 0 hlo2_10
  obtain ⟨ht01_0, _⟩ := hred_top 0 1 hlo2_01
  obtain ⟨ht11_0, ht11_1⟩ := hred_top 1 1 hlo2_11
  obtain ⟨hm00_0, hm00_1⟩ := hred_mid 0 0 hlo1_00
  obtain ⟨hm10_0, hm10_1⟩ := hred_mid 1 0 hlo1_10
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add] at ht00_0 ht00_1 ht10_0 ht10_1 ht01_0 ht11_0 ht11_1 hm00_0 hm00_1 hm10_0 hm10_1
  obtain ⟨hgap_top1, _⟩ := end_cut_gap_identities (L := 3) (r := r + 2) (by fast_omega) (by fast_omega)
    (by fast_omega) hy hcrit3
  obtain ⟨_, hgap_mid2⟩ := end_cut_gap_identities (L := 2) (r := r) hr (by fast_omega)
    (by fast_omega) hy₂ hcrit2
  have hy2_a : y₂ ((Fin.last r).castSucc.castSucc) = a := rfl
  have hy2_b : y₂ ((Fin.last (r + 1)).castSucc) = b := rfl
  have hy2_c : y₂ (Fin.last (r + 2)) = c := rfl
  rw [hy2_a] at hm00_0 hm10_0
  rw [hy2_b] at hm00_1 hm10_1 hgap_mid2
  rw [hy2_c] at hgap_mid2
  change nthVal y k = nthVal y₂ (k0 (r + 3)) + c at ht00_0
  change nthVal y (k + 1) = nthVal y₂ (k0 (r + 3)) + d at ht00_1
  change nthVal y (k + 2) - nthVal y (k + 1) = e - d at hgap_top1
  change nthVal y (k + (1 + 3)) = _ at ht10_1
  change nthVal y (k + (1 + 13)) = _ at ht11_1
  rw [show k + (1 + 3) = k + 4 by fast_omega] at ht10_1
  rw [show k + (1 + 13) = k + 14 by fast_omega] at ht11_1
  rw [show k0 (r + 3) + (1 + 3) = k0 (r + 3) + 4 by fast_omega] at hm10_1
  have hvk0 : nthVal y k = V₀ + a + c := by rw [ht00_0, hm00_0]
  have hvk1 : nthVal y (k + 1) = V₀ + a + d := by rw [ht00_1, hm00_0]
  have hvk2 : nthVal y (k + 2) = V₀ + a + e := by linarith
  have hvk3 : nthVal y (k + 3) = V₀ + b + c := by
    change nthVal y (k + 3) = nthVal y₂ (k0 (r + 3) + 1) + c at ht10_0
    rw [ht10_0, hm00_1]
  have hvk4 : nthVal y (k + 4) = V₀ + b + d := by
    change nthVal y (k + 4) = nthVal y₂ (k0 (r + 3) + 1) + d at ht10_1
    rw [ht10_1, hm00_1]
  have hvk10 : nthVal y (k + 10) = V₁ + a + c := by
    change nthVal y (k + 10) = nthVal y₂ (k0 (r + 3) + 3) + c at ht01_0
    rw [ht01_0, hm10_0]
  have hvk13 : nthVal y (k + 13) = V₁ + b + c := by
    change nthVal y (k + 13) = nthVal y₂ (k0 (r + 3) + (1 + 3)) + c at ht11_0
    rw [show k0 (r + 3) + (1 + 3) = k0 (r + 3) + 4 by fast_omega] at ht11_0
    rw [ht11_0, hm10_1]
  have hvk14 : nthVal y (k + 14) = V₁ + b + d := by
    change nthVal y (k + 14) = nthVal y₂ (k0 (r + 3) + (1 + 3)) + d at ht11_1
    rw [show k0 (r + 3) + (1 + 3) = k0 (r + 3) + 4 by fast_omega] at ht11_1
    rw [ht11_1, hm10_1]
  have hv111 : ValidOffset (r + 5) 1 1 1 :=
    ⟨by fast_omega, by fast_omega, by fast_omega, fun h => by fast_omega, fun h => by fast_omega⟩
  obtain ⟨_, hu14_le, _⟩ := crit_cut_bounds_and_eval (m := r + 5) (by fast_omega) hv111
  simp only [Nat.mul_one] at hu14_le
  have hk_pos : 1 ≤ k := (algebraic_param_laws (r + 5) (by fast_omega)).1
  have hH_ge23 : 23 ≤ harperH (r + 5) := by
    calc 23 = harperH 6 := harperH_six.symm
      _ ≤ harperH (r + 5) := harperH_mono (by fast_omega)
  have hu_le : k + harperH (r + 5) ≤ 2 ^ (r + 5) := by
    dsimp [u0, k] at hu14_le ⊢; fast_omega
  have hL1 : 1 ≤ d - c := by
    have h := nat_sub_le_nthVal_sub hy_sep hy hk_pos (by fast_omega : k ≤ k + 1) (by fast_omega)
    have hs : ((k + 1 - k : ℕ) : ℝ) = 1 := by rw [show k + 1 - k = 1 by fast_omega]; norm_num
    rw [hs, hvk1, hvk0] at h; linarith
  have hL2 : 1 ≤ e - d := by
    have h := nat_sub_le_nthVal_sub hy_sep hy (by fast_omega : 1 ≤ k + 1) (by fast_omega : k + 1 ≤ k + 2) (by fast_omega)
    have hs : ((k + 2 - (k + 1) : ℕ) : ℝ) = 1 := by rw [show k + 2 - (k + 1) = 1 by fast_omega]; norm_num
    rw [hs, hvk2, hvk1] at h; linarith
  have hL3 : 1 ≤ b + c - a - e := by
    have h := nat_sub_le_nthVal_sub hy_sep hy (by fast_omega : 1 ≤ k + 2) (by fast_omega : k + 2 ≤ k + 3) (by fast_omega)
    have hs : ((k + 3 - (k + 2) : ℕ) : ℝ) = 1 := by rw [show k + 3 - (k + 2) = 1 by fast_omega]; norm_num
    rw [hs, hvk3, hvk2] at h; linarith
  have hL4 : 2 ≤ a + δ - d := by
    have h46 := nat_sub_le_nthVal_sub hy_sep hy (by fast_omega : 1 ≤ k + 4) (by fast_omega : k + 4 ≤ k + 6) (by fast_omega)
    have hs : ((k + 6 - (k + 4) : ℕ) : ℝ) = 2 := by rw [show k + 6 - (k + 4) = 2 by fast_omega]; norm_num
    rw [hs, hvk4] at h46
    have h6_le : nthVal y (k + 6) ≤ nthVal y₂ (u0 (r + 3) + 2) :=
      nthVal_k0_add_six_le hr hy_sep hy hlt' hcrit3
    have hlo2_01' : LevelOffset 2 0 1 0 := hlo2_01
    obtain ⟨_, hv_u3_mid, _, _⟩ :=
      crit_cut_notMem_and_translate (L := 2) (r := r + 2) (by fast_omega) (by fast_omega) hy₂ hcrit2 hlo2_01'
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add] at hv_u3_mid
    rw [hy2_c, hm10_0] at hv_u3_mid
    dsimp [δ]; linarith
  have hL5 : 3 ≤ b - a := by
    have h := nat_sub_le_nthVal_sub hy_sep hy (by fast_omega : 1 ≤ k + 10) (by fast_omega : k + 10 ≤ k + 13) (by fast_omega)
    have hs : ((k + 13 - (k + 10) : ℕ) : ℝ) = 3 := by rw [show k + 13 - (k + 10) = 3 by fast_omega]; norm_num
    rw [hs, hvk13, hvk10] at h; linarith
  have hL6 : 10 ≤ δ := by
    have h := nat_sub_le_nthVal_sub hy_sep hy hk_pos (by fast_omega : k ≤ k + 10) (by fast_omega)
    have hs : ((k + 10 - k : ℕ) : ℝ) = 10 := by rw [show k + 10 - k = 10 by fast_omega]; norm_num
    rw [hs, hvk10, hvk0] at h; dsimp [δ]; linarith
  have hL7 : (b + d + δ) - (a + c) < 15 := by
    have h := nat_sub_le_nthVal_sub hy_sep hy (by fast_omega : 1 ≤ k + 14)
      (by fast_omega : k + 14 ≤ k + harperH (r + 5)) hu_le
    have hs : ((k + harperH (r + 5) - (k + 14) : ℕ) : ℝ) = (harperH (r + 5) : ℝ) - 14 := by
      have heq : k + harperH (r + 5) - (k + 14) = harperH (r + 5) - 14 := by fast_omega
      rw [heq, Nat.cast_sub (by fast_omega : 14 ≤ harperH (r + 5))]; norm_num
    have hlo3_0 : LevelOffset 3 0 0 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun _ => rfl, fun _ => rfl⟩
    obtain ⟨_, hv_u0, _, _⟩ :=
      crit_cut_notMem_and_translate (L := 3) (r := r + 4) (by fast_omega) (by fast_omega) hy hcrit3 hlo3_0
    simp only [Nat.mul_zero, Nat.add_zero] at hv_u0
    change nthVal y (k + harperH (r + 5)) = nthVal y k + e at hv_u0
    rw [hs, hv_u0, hvk0, hvk14] at h
    dsimp [δ]; linarith
  have hL8 : 1 ≤ c - b := by
    have hlt_bc : b < c := hy.strictMono (by simp [i_b, i_c, Fin.lt_def])
    have hne : ({i_c} : Finset (Fin (r + 5))) ≠ {i_b} := by
      intro heq
      have : i_c = i_b := by simpa using Finset.ext_iff.mp heq i_c
      have := congrArg Fin.val this
      dsimp [i_b, i_c] at this; simp at this
    have hsep1 := hy_sep.2 {i_c} {i_b} hne
    simp only [subsetSum, sum_singleton] at hsep1
    change 1 ≤ |c - b| at hsep1
    rw [abs_of_pos (by linarith)] at hsep1
    exact hsep1
  let M₀ : Finset (Fin (r + 1)) := nthMask y₄ (k0 (r + 1))
  let M₁ : Finset (Fin (r + 1)) := nthMask y₄ (k0 (r + 1) + 1)
  have hnot_M0 : Fin.last r ∉ M₀ := by
    have h := (crit_cut_notMem_and_translate (L := 1) (r := r) (by fast_omega) le_rfl hy₄ hcrit1 hlo1_00).1
    simpa [M₀] using h
  have hnot_M1 : Fin.last r ∉ M₁ := by
    have hlo1_100 : LevelOffset 1 1 0 0 := ⟨by fast_omega, by fast_omega, by fast_omega, fun _ => rfl, fun _ => rfl⟩
    have h := (crit_cut_notMem_and_translate (L := 1) (r := r) (by fast_omega) le_rfl hy₄ hcrit1 hlo1_100).1
    simpa [M₁] using h
  have hval_ia : (i_a : ℕ) = r := by simp [i_a]
  have hval_ib : (i_b : ℕ) = r + 1 := by simp [i_b]
  have hval_ic : (i_c : ℕ) = r + 2 := by simp [i_c]
  have hval_id : (i_d : ℕ) = r + 3 := by simp [i_d]
  have hval_ie : (i_e : ℕ) = r + 4 := by simp [i_e]
  have hpair_sum : ∀ {M : Finset (Fin (r + 1))} (hnot : Fin.last r ∉ M)
      {p q : Fin (r + 5)}, r ≤ (p : ℕ) → (p : ℕ) < (q : ℕ) →
      subsetSum y (insert p (insert q (lift4 M))) =
        subsetSum y₄ M + y p + y q := by
    intro M hnot p q hp hpq
    have hq_not : q ∉ lift4 M := fun h => by
      have := val_lt_of_mem_lift4_notMem_last hnot h; fast_omega
    have hp_ne_q : p ≠ q := fun h => by rw [h] at hpq; fast_omega
    have hp_not_L : p ∉ lift4 M := fun h => by
      have := val_lt_of_mem_lift4_notMem_last hnot h; fast_omega
    have hp_not : p ∉ insert q (lift4 M) := by simp [hp_ne_q, hp_not_L]
    rw [subsetSum_insert y hp_not, subsetSum_insert y hq_not, subsetSum_lift4]
    change y p + (y q + subsetSum y₄ M) = _
    ring
  have hP1 : 1 ≤ |(c + d) - (b + e)| := by
    have hne_cd : i_c ≠ i_d := fun h => by have := congrArg Fin.val h; fast_omega
    have hne_be : i_b ≠ i_e := fun h => by have := congrArg Fin.val h; fast_omega
    have hne_set : ({i_c, i_d} : Finset (Fin (r + 5))) ≠ {i_b, i_e} := by
      intro heq
      have hmem : i_e ∈ ({i_c, i_d} : Finset (Fin (r + 5))) := by rw [heq]; simp
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h <;> (have := congrArg Fin.val h; fast_omega)
    have hsep1 := hy_sep.2 {i_c, i_d} {i_b, i_e} hne_set
    rw [subsetSum_insert y (by simp [hne_cd]), subsetSum_insert y (by simp [hne_be])] at hsep1
    simp only [subsetSum, sum_singleton] at hsep1
    exact hsep1
  have hP2 : 1 ≤ |(d + e) - (δ + a + b)| := by
    let S₁ := insert i_d (insert i_e (lift4 M₀))
    let S₂ := insert i_a (insert i_b (lift4 M₁))
    have hne : S₁ ≠ S₂ := by
      intro heq
      have hmem : i_e ∈ S₂ := by rw [← heq]; exact mem_insert_of_mem (mem_insert_self _ _)
      simp only [S₂, mem_insert] at hmem
      rcases hmem with h | h | h
      · have := congrArg Fin.val h; fast_omega
      · have := congrArg Fin.val h; fast_omega
      · have := val_lt_of_mem_lift4_notMem_last hnot_M1 h; fast_omega
    have hsep2 := hy_sep.2 S₁ S₂ hne
    rw [hpair_sum hnot_M0 (by fast_omega) (by fast_omega), hpair_sum hnot_M1 (by fast_omega) (by fast_omega)] at hsep2
    change 1 ≤ |(V₀ + d + e) - (V₁ + a + b)| at hsep2
    have heq : (V₀ + d + e) - (V₁ + a + b) = (d + e) - (δ + a + b) := by dsimp [δ]; ring
    rwa [heq] at hsep2
  have hP3 : 1 ≤ |(c + e) - (δ + a + b)| := by
    let S₁ := insert i_c (insert i_e (lift4 M₀))
    let S₂ := insert i_a (insert i_b (lift4 M₁))
    have hne : S₁ ≠ S₂ := by
      intro heq
      have hmem : i_e ∈ S₂ := by rw [← heq]; exact mem_insert_of_mem (mem_insert_self _ _)
      simp only [S₂, mem_insert] at hmem
      rcases hmem with h | h | h
      · have := congrArg Fin.val h; fast_omega
      · have := congrArg Fin.val h; fast_omega
      · have := val_lt_of_mem_lift4_notMem_last hnot_M1 h; fast_omega
    have hsep3 := hy_sep.2 S₁ S₂ hne
    rw [hpair_sum hnot_M0 (by fast_omega) (by fast_omega), hpair_sum hnot_M1 (by fast_omega) (by fast_omega)] at hsep3
    change 1 ≤ |(V₀ + c + e) - (V₁ + a + b)| at hsep3
    have heq : (V₀ + c + e) - (V₁ + a + b) = (c + e) - (δ + a + b) := by dsimp [δ]; ring
    rwa [heq] at hsep3
  have hP4 : 1 ≤ |(c + d) - (δ + a + b)| := by
    let S₁ := insert i_c (insert i_d (lift4 M₀))
    let S₂ := insert i_a (insert i_b (lift4 M₁))
    have hne : S₁ ≠ S₂ := by
      intro heq
      have hmem : i_d ∈ S₂ := by rw [← heq]; exact mem_insert_of_mem (mem_insert_self _ _)
      simp only [S₂, mem_insert] at hmem
      rcases hmem with h | h | h
      · have := congrArg Fin.val h; fast_omega
      · have := congrArg Fin.val h; fast_omega
      · have := val_lt_of_mem_lift4_notMem_last hnot_M1 h; fast_omega
    have hsep4 := hy_sep.2 S₁ S₂ hne
    rw [hpair_sum hnot_M0 (by fast_omega) (by fast_omega), hpair_sum hnot_M1 (by fast_omega) (by fast_omega)] at hsep4
    change 1 ≤ |(V₀ + c + d) - (V₁ + a + b)| at hsep4
    have heq : (V₀ + c + d) - (V₁ + a + b) = (c + d) - (δ + a + b) := by dsimp [δ]; ring
    rwa [heq] at hsep4
  have hP5 : 1 ≤ |(d + e) - (δ + a + c)| := by
    let S₁ := insert i_d (insert i_e (lift4 M₀))
    let S₂ := insert i_a (insert i_c (lift4 M₁))
    have hne : S₁ ≠ S₂ := by
      intro heq
      have hmem : i_e ∈ S₂ := by rw [← heq]; exact mem_insert_of_mem (mem_insert_self _ _)
      simp only [S₂, mem_insert] at hmem
      rcases hmem with h | h | h
      · have := congrArg Fin.val h; fast_omega
      · have := congrArg Fin.val h; fast_omega
      · have := val_lt_of_mem_lift4_notMem_last hnot_M1 h; fast_omega
    have hsep5 := hy_sep.2 S₁ S₂ hne
    rw [hpair_sum hnot_M0 (by fast_omega) (by fast_omega), hpair_sum hnot_M1 (by fast_omega) (by fast_omega)] at hsep5
    change 1 ≤ |(V₀ + d + e) - (V₁ + a + c)| at hsep5
    have heq : (V₀ + d + e) - (V₁ + a + c) = (d + e) - (δ + a + c) := by dsimp [δ]; ring
    rwa [heq] at hsep5
  exact shift_invariant_five_pair_contradiction
    hL1 hL2 hL3 hL4 hL5 hL6 hL7 hL8 hP1 hP2 hP3 hP4 hP5

/-- **Esther Notik's Conjecture (Infimum Formulation)**:
`((harperH n + 1 : ℕ) : ℝ) ≤ realSeparatedThreshold n` for every `n ≥ 6`. -/
theorem notik_conjecture_realSeparatedThreshold_aux {n : ℕ} (hn : 6 ≤ n) :
    ((harperH n + 1 : ℕ) : ℝ) ≤ realSeparatedThreshold n :=
  le_realSeparatedThreshold_of_forall (fun _ hx => notik_conjecture_real_aux hn hx) (by fast_omega)

/-- **Erdős Problem #1 / OEIS A276661 Strict Harper `+ 1` Lower Bound**:
For every `n ≥ 6` and every positive integer `n`-tuple `a : Fin n → ℕ` with pairwise distinct
subset sums, at least one entry satisfies `harperH n + 1 ≤ a i`. -/
theorem erdos_distinct_subset_sums_harper_plus_one_aux {n : ℕ} (hn : 6 ≤ n) {a : Fin n → ℕ}
    (ha : IsDistinctSubsetSumPosIntTuple n a) :
    ∃ i : Fin n, harperH n + 1 ≤ a i := by
  obtain ⟨i, hi⟩ := notik_conjecture_real_aux hn (isOneSeparatedPosTuple_of_distinctInt ha)
  exact ⟨i, by exact_mod_cast hi⟩

/-- **Extremal Function Formulation for Erdős Problem #1**:
`harperH n + 1 ≤ intDistinctSubsetSumMin n` for every `n ≥ 6`. -/
theorem harperH_succ_le_intDistinctSubsetSumMin_aux {n : ℕ} (hn : 6 ≤ n) :
    harperH n + 1 ≤ intDistinctSubsetSumMin n :=
  le_intDistinctSubsetSumMin_of_forall (fun _ ha => erdos_distinct_subset_sums_harper_plus_one_aux hn ha)

/-- **Exact Sharpness Dichotomy for `f_ℝ(n)`**:
For every `n ≥ 1`, `realSeparatedThreshold n = harperH n` holds if and only if `n ≤ 5`. -/
theorem realSeparatedThreshold_eq_harperH_iff_aux {n : ℕ} (hn : 1 ≤ n) :
    realSeparatedThreshold n = (harperH n : ℝ) ↔ n ≤ 5 := by
  constructor
  · intro heq
    by_contra hgt
    have hge := notik_conjecture_realSeparatedThreshold_aux (n := n) (by fast_omega)
    rw [heq] at hge
    push_cast at hge
    linarith
  · exact realSeparatedThreshold_eq_harperH_of_le_five hn

/-- **Exact Sharpness Dichotomy for `f_ℤ(n)` (OEIS A276661)**:
For every `n ≥ 1`, `intDistinctSubsetSumMin n = harperH n` holds if and only if `n ≤ 5`. -/
theorem intDistinctSubsetSumMin_eq_harperH_iff_aux {n : ℕ} (hn : 1 ≤ n) :
    intDistinctSubsetSumMin n = harperH n ↔ n ≤ 5 := by
  constructor
  · intro heq
    by_contra hgt
    have hge := harperH_succ_le_intDistinctSubsetSumMin_aux (n := n) (by fast_omega)
    fast_omega
  · exact intDistinctSubsetSumMin_eq_harperH_of_le_five hn

end TruthMines.Results.SeparatedSubsetSumsHarperBound
