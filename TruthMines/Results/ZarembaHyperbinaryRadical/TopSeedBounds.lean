module

public import Mathlib.Tactic.IntervalCases
public import TruthMines.Results.ZarembaHyperbinaryRadical.FoldingEngine


set_option autoImplicit false

/-!
# Closed-Form Top-Seed Bounds and Prefix-Tree Closure Across All Thresholds `M ≥ 3`

This module proves:
1. `exists_foldableCF_topSeedCost`: for every `m ≥ 5` with `m ≠ 6`, an explicit closed-form
   continued-fraction word `w ∈ S₁(topSeedCost m)` with `cfDen w = m`, achieving factor-of-`2`,
   `4`, and `8` reductions over Shulga's `m - 1` across congruence classes modulo `8`.
2. Finite prefix-tree closures for `seed ∈ {2, 3, 4, 6}` at `M = 3`, `M = 4`, `M = 5`, and
   closed-form exit witnesses for all `M ≥ 6`.
3. `zarembaBounded_of_dyadicTower`: the universal dyadic-tower Zaremba theorem covering every
   `seed ≥ 2`, every bound `M ≥ topSeedCost seed`, and every multiplier list `1 ≤ d ≤ M + 1`.
-/

@[expose] public section

namespace TruthMines.Results.ZarembaHyperbinaryRadical

theorem three_le_topSeedCost (m : ℕ) : 3 ≤ topSeedCost m := by
  unfold topSeedCost
  split_ifs <;> omega

theorem topSeedCost_le_pred_of_ge_five {m : ℕ} (hm5 : 5 ≤ m) :
    topSeedCost m ≤ m - 1 := by
  unfold topSeedCost
  split_ifs <;> omega

theorem cfDen_pair (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    cfDen [a, b] = a * b + 1 := by
  have hpos : ∀ c ∈ [a, b], 1 ≤ c := by
    intro c hc; simp at hc; rcases hc with rfl | rfl <;> assumption
  suffices h : ((cfDen [a, b] : ℕ) : ℤ) = ((a * b + 1 : ℕ) : ℤ) by exact_mod_cast h
  rw [cfDen_coe_of_pos hpos]
  simp [elemMat, Mat2.mul, Mat2.one]

theorem cfDen_triple (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    cfDen [a, b, c] = a * (b * c + 1) + c := by
  have hpos : ∀ x ∈ [a, b, c], 1 ≤ x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
  suffices h : ((cfDen [a, b, c] : ℕ) : ℤ) = ((a * (b * c + 1) + c : ℕ) : ℤ) by exact_mod_cast h
  rw [cfDen_coe_of_pos hpos]
  simp [elemMat, Mat2.mul, Mat2.one]

theorem cfDen_quad (a b c d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    cfDen [a, b, c, d] = a * (b * (c * d + 1) + d) + (c * d + 1) := by
  have hpos : ∀ x ∈ [a, b, c, d], 1 ≤ x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
  suffices h : ((cfDen [a, b, c, d] : ℕ) : ℤ) =
      ((a * (b * (c * d + 1) + d) + (c * d + 1) : ℕ) : ℤ) by exact_mod_cast h
  rw [cfDen_coe_of_pos hpos]
  simp [elemMat, Mat2.mul, Mat2.one]

theorem isFoldableCF_pair {M a b : ℕ}
    (ha2 : 2 ≤ a) (haM : a + 1 ≤ M) (hb2 : 2 ≤ b) (hbM : b + 1 ≤ M) :
    IsFoldableCF M [a, b] := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc; simp at hc; rcases hc with rfl | rfl <;> omega
  · simpa [List.headD] using ha2
  · simpa [List.headD] using haM
  · simpa [List.getLastD] using hb2
  · simpa [List.getLastD] using hbM

theorem isFoldableCF_triple {M a b c : ℕ}
    (ha2 : 2 ≤ a) (haM : a + 1 ≤ M) (hb1 : 1 ≤ b) (hbM : b ≤ M)
    (hc2 : 2 ≤ c) (hcM : c + 1 ≤ M) :
    IsFoldableCF M [a, b, c] := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega
  · simpa [List.headD] using ha2
  · simpa [List.headD] using haM
  · simpa [List.getLastD] using hc2
  · simpa [List.getLastD] using hcM

theorem isFoldableCF_quad {M a b c d : ℕ}
    (ha2 : 2 ≤ a) (haM : a + 1 ≤ M) (hb1 : 1 ≤ b) (hbM : b ≤ M)
    (hc1 : 1 ≤ c) (hcM : c ≤ M) (hd2 : 2 ≤ d) (hdM : d + 1 ≤ M) :
    IsFoldableCF M [a, b, c, d] := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega
  · simpa [List.headD] using ha2
  · simpa [List.headD] using haM
  · simpa [List.getLastD] using hd2
  · simpa [List.getLastD] using hdM

/-- **Closed-Form Top-Seed Residue Theorem**: every integer `m ≥ 5` with `m ≠ 6` admits an explicit
foldable continued-fraction witness `w ∈ S₁(topSeedCost m)` with denominator `m`. -/
theorem exists_foldableCF_topSeedCost {m : ℕ} (hm5 : 5 ≤ m) (hne6 : m ≠ 6) :
    ∃ w : List ℕ, IsFoldableCF (topSeedCost m) w ∧ cfDen w = m := by
  have hm_not_le4 : ¬ m ≤ 4 := by omega
  by_cases hodd : m % 2 = 1
  · set k := m / 2
    have hk2 : 2 ≤ k := by omega
    have hm_eq : k * 2 + 1 = m := by omega
    have hcost : topSeedCost m = k + 1 := by
      simp only [topSeedCost, hm_not_le4, hne6, hodd, ↓reduceIte]
      omega
    refine ⟨[k, 2], ?_, ?_⟩
    · rw [hcost]; exact isFoldableCF_pair hk2 le_rfl le_rfl (by omega)
    · rw [cfDen_pair k 2 (by omega) (by omega), hm_eq]
  · by_cases hmod4 : m % 4 = 0
    · set k := m / 4
      have hk2 : 2 ≤ k := by omega
      have hcost : topSeedCost m = max 3 (k - 1) := by
        simp only [topSeedCost, hm_not_le4, hne6, hodd, hmod4, ↓reduceIte]; rfl
      refine ⟨[2, k - 1, 2], ?_, ?_⟩
      · rw [hcost]
        exact isFoldableCF_triple le_rfl (by omega) (by omega) (le_max_right ..) le_rfl (by omega)
      · rw [cfDen_triple 2 (k - 1) 2 (by omega) (by omega) (by omega)]; omega
    · by_cases hm10 : m = 10
      · subst hm10
        exact ⟨[3, 3], by decide, by decide⟩
      · by_cases hmod8 : m % 8 = 6
        · set j := (m - 6) / 8
          have hj1 : 1 ≤ j := by omega
          have hcost : topSeedCost m = max 5 j := by
            simp only [topSeedCost, hm_not_le4, hne6, hodd, hmod4, hm10, hmod8, ↓reduceIte]; rfl
          refine ⟨[4, j, 2], ?_, ?_⟩
          · rw [hcost]
            exact isFoldableCF_triple (by omega) (by omega) hj1 (le_max_right ..) le_rfl (by omega)
          · rw [cfDen_triple 4 j 2 (by omega) hj1 (by omega)]; omega
        · set j := (m - 10) / 8
          have hj1 : 1 ≤ j := by omega
          have hm_eq : 3 * (1 * (j * 2 + 1) + 2) + (j * 2 + 1) = m := by omega
          have hcost : topSeedCost m = max 4 j := by
            simp only [topSeedCost, hm_not_le4, hne6, hodd, hmod4, hm10, hmod8, ↓reduceIte]; rfl
          refine ⟨[3, 1, j, 2], ?_, ?_⟩
          · rw [hcost]
            exact isFoldableCF_quad (by omega) (by omega) le_rfl (by omega)
              hj1 (le_max_right ..) le_rfl (by omega)
          · rw [cfDen_quad 3 1 j 2 (by omega) le_rfl hj1 (by omega), hm_eq]

/-! ### Top-Down Tower Traversal and Prefix-Tree Closure -/

/-- Top-down dyadic tower evaluation along `[d_{N-1}, …, d₀]`. -/
def towerFromTop : ℕ → List ℕ → ℕ
  | acc, [] => acc
  | acc, d :: rest => towerFromTop (d * acc ^ 2) rest

theorem towerFromTop_append (acc : ℕ) (u v : List ℕ) :
    towerFromTop acc (u ++ v) = towerFromTop (towerFromTop acc u) v := by
  induction u generalizing acc with
  | nil => rfl
  | cons d ds ih => exact ih (d * acc ^ 2)

theorem towerFromTop_eq_dyadicTowerVal (acc : ℕ) (steps : List ℕ) :
    towerFromTop acc steps = dyadicTowerVal steps.reverse acc := by
  induction steps generalizing acc with
  | nil => rfl
  | cons d rest ih =>
    simp only [towerFromTop, List.reverse_cons, ih]
    clear ih
    induction rest.reverse with
    | nil => rfl
    | cons x xs ih2 =>
      simp only [List.cons_append, dyadicTowerVal, ih2]

theorem dyadicTowerVal_eq_towerFromTop (ds : List ℕ) (seed : ℕ) :
    dyadicTowerVal ds seed = towerFromTop seed ds.reverse := by
  rw [towerFromTop_eq_dyadicTowerVal, List.reverse_reverse]

private theorem hit_foldable {M acc : ℕ} {steps : List ℕ} (w : List ℕ)
    (hf : IsFoldableCF M w) (hden : cfDen w = acc)
    (hsteps : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ M + 1) :
    ZarembaBounded (towerFromTop acc steps) M := by
  rw [towerFromTop_eq_dyadicTowerVal]
  exact zarembaBounded_dyadicTower_of_foldableSeed hf hden
    (fun d hd => hsteps d (List.mem_reverse.mp hd))

private theorem hit_direct {M acc : ℕ} (w : List ℕ)
    (hcan : IsCanonicalCF w) (hden : cfDen w = acc) (hbnd : ∀ c ∈ w, c ≤ M) :
    ZarembaBounded (towerFromTop acc []) M :=
  zarembaBounded_of_canonicalCF hcan hden hbnd

/-! #### Prefix-Tree Closure at `M = 3` (`{1, 2, 3, 4}`-tree, `11` internal nodes) -/

private theorem tower3_162 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 4) :
    ZarembaBounded (towerFromTop 162 steps) 3 := by
  cases steps with
  | nil => exact hit_direct [3, 1, 3, 3, 3] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd4⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 4 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact hit_foldable [2, 1, 3, 3, 1, 1, 2, 1, 1, 3, 2, 1, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 3, 2, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 2, 1, 2, 3, 1, 2, 1, 1, 2, 2, 1, 1, 2, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 3, 1, 3, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2] (by decide) (by decide) hrest

private theorem tower3_324 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 4) :
    ZarembaBounded (towerFromTop 324 steps) 3 := by
  cases steps with
  | nil => exact hit_direct [3, 1, 1, 1, 3, 1, 1, 3] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd4⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 4 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact hit_foldable [2, 1, 3, 1, 3, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 3, 1, 2, 1, 1, 2, 1, 1, 2, 1, 3, 1, 3, 1, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 1, 1, 3, 3, 1, 3, 2, 3, 1, 1, 2, 1, 1, 2, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 3, 1, 3, 2, 1, 1, 2, 1, 3, 3, 1, 2, 2, 1, 2] (by decide) (by decide) hrest

private theorem tower3_9 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 4) :
    ZarembaBounded (towerFromTop 9 steps) 3 := by
  cases steps with
  | nil => exact hit_direct [1, 3, 2] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd4⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 4 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact hit_foldable [2, 1, 1, 1, 1, 2, 2] (by decide) (by decide) hrest
    · exact tower3_162 hrest
    · exact hit_foldable [2, 1, 1, 1, 3, 1, 2, 2] (by decide) (by decide) hrest
    · exact tower3_324 hrest

private theorem tower3_18 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 4) :
    ZarembaBounded (towerFromTop 18 steps) 3 := by
  cases steps with
  | nil => exact hit_direct [3, 1, 1, 2] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd4⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 4 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact tower3_324 hrest
    · exact hit_foldable [2, 1, 1, 2, 1, 1, 3, 1, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 1, 2, 1, 2, 3, 1, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 1, 2, 1, 3, 3, 1, 1, 2] (by decide) (by decide) hrest

private theorem tower3_27 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 4) :
    ZarembaBounded (towerFromTop 27 steps) 3 := by
  cases steps with
  | nil => exact hit_direct [3, 2, 1, 2] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd4⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 4 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact hit_foldable [2, 1, 1, 2, 1, 3, 1, 3, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 2, 1, 1, 1, 3, 2, 2, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 2, 2, 1, 2, 3, 2, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 3, 1, 3, 2, 1, 1, 1, 2, 2] (by decide) (by decide) hrest

private theorem tower3_36 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 4) :
    ZarembaBounded (towerFromTop 36 steps) 3 := by
  cases steps with
  | nil => exact hit_direct [3, 3, 1, 2] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd4⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 4 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact hit_foldable [2, 1, 1, 2, 1, 3, 3, 1, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 3, 2, 1, 1, 3, 3, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 3, 2, 1, 2, 3, 3, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 3, 1, 2, 1, 2, 2, 2, 1, 1, 2] (by decide) (by decide) hrest

private theorem tower3_32 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 4) :
    ZarembaBounded (towerFromTop 32 steps) 3 := by
  cases steps with
  | nil => exact hit_direct [1, 3, 1, 1, 3] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd4⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 4 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact hit_foldable [2, 1, 3, 1, 3, 3, 1, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 1, 2, 3, 3, 1, 1, 2, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 2, 1, 1, 1, 1, 3, 1, 2, 3, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 3, 1, 1, 1, 3, 1, 1, 3, 1, 2] (by decide) (by decide) hrest

private theorem tower3_48 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 4) :
    ZarembaBounded (towerFromTop 48 steps) 3 := by
  cases steps with
  | nil => exact hit_direct [1, 3, 2, 1, 3] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd4⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 4 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact hit_foldable [2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 1, 1, 3, 1, 1, 1, 1, 3, 3, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 3, 1, 1, 2, 1, 3, 2, 1, 2, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 2] (by decide) (by decide) hrest

private theorem tower3_3 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 4) :
    ZarembaBounded (towerFromTop 3 steps) 3 := by
  cases steps with
  | nil => exact hit_direct [3] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd4⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 4 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact tower3_9 hrest
    · exact tower3_18 hrest
    · exact tower3_27 hrest
    · exact tower3_36 hrest

private theorem tower3_4 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 4) :
    ZarembaBounded (towerFromTop 4 steps) 3 := by
  cases steps with
  | nil => exact hit_direct [1, 3] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd4⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 4 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact hit_foldable [2, 3, 2] (by decide) (by decide) hrest
    · exact tower3_32 hrest
    · exact tower3_48 hrest
    · exact hit_foldable [2, 1, 3, 1, 1, 2] (by decide) (by decide) hrest

private theorem tower3_2 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 4) :
    ZarembaBounded (towerFromTop 2 steps) 3 := by
  cases steps with
  | nil => exact hit_direct [2] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd4⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 4 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact tower3_4 hrest
    · exact hit_foldable [2, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 2, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 3, 2] (by decide) (by decide) hrest

/-! #### Prefix-Tree Closure at `M = 4` (`{1, 2, 3, 4, 5}`-tree, `5` internal nodes) -/

private theorem tower4_9 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 5) :
    ZarembaBounded (towerFromTop 9 steps) 4 := by
  cases steps with
  | nil => exact hit_direct [4, 2] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd5⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 5 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact hit_foldable [2, 1, 1, 1, 1, 2, 2] (by decide) (by decide) hrest
    · exact hit_foldable [3, 1, 3, 3, 3] (by decide) (by decide) hrest
    · exact hit_foldable [3, 1, 2, 1, 4, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [3, 1, 1, 1, 3, 1, 1, 3] (by decide) (by decide) hrest
    · exact hit_foldable [3, 1, 4, 1, 1, 2, 1, 2] (by decide) (by decide) hrest

private theorem tower4_32 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 5) :
    ZarembaBounded (towerFromTop 32 steps) 4 := by
  cases steps with
  | nil => exact hit_direct [4, 1, 1, 3] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd5⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 5 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact hit_foldable [3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 3] (by decide) (by decide) hrest
    · exact hit_foldable [3, 1, 4, 1, 4, 2, 2, 3] (by decide) (by decide) hrest
    · exact hit_foldable [3, 1, 4, 1, 2, 1, 3, 1, 1, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [3, 1, 4, 3, 1, 2, 2, 3, 2] (by decide) (by decide) hrest
    · exact hit_foldable [3, 1, 3, 1, 1, 1, 2, 1, 2, 4, 2] (by decide) (by decide) hrest

private theorem tower4_3 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 5) :
    ZarembaBounded (towerFromTop 3 steps) 4 := by
  cases steps with
  | nil => exact hit_direct [3] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd5⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 5 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact tower4_9 hrest
    · exact hit_foldable [3, 1, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [3, 2, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [3, 3, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [3, 4, 1, 2] (by decide) (by decide) hrest

private theorem tower4_4 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 5) :
    ZarembaBounded (towerFromTop 4 steps) 4 := by
  cases steps with
  | nil => exact hit_direct [4] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd5⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 5 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact hit_foldable [2, 3, 2] (by decide) (by decide) hrest
    · exact tower4_32 hrest
    · exact hit_foldable [2, 1, 4, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [3, 2, 1, 2, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 1, 1, 2, 1, 1, 2] (by decide) (by decide) hrest

private theorem tower4_2 {steps : List ℕ} (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ 5) :
    ZarembaBounded (towerFromTop 2 steps) 4 := by
  cases steps with
  | nil => exact hit_direct [2] (by decide) (by decide) (by decide)
  | cons d rest =>
    have ⟨hd1, hd5⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ 5 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    interval_cases d
    · exact tower4_4 hrest
    · exact hit_foldable [2, 1, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 2, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 3, 2] (by decide) (by decide) hrest
    · exact hit_foldable [2, 4, 2] (by decide) (by decide) hrest

/-! #### Prefix-Tree Closure at `M ≥ 5` (`seed ∈ {2, 3, 4, 6}`, All Bounds `M ≥ 5`) -/

private theorem hit_foldable5_mono {M acc : ℕ} {steps : List ℕ} (hM : 5 ≤ M) (w : List ℕ)
    (hf : IsFoldableCF 5 w) (hden : cfDen w = acc)
    (hsteps : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ M + 1) :
    ZarembaBounded (towerFromTop acc steps) M :=
  hit_foldable w (hf.mono hM) hden hsteps

private theorem tower_ge5_3 {M : ℕ} (hM : 5 ≤ M) {steps : List ℕ}
    (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ M + 1) :
    ZarembaBounded (towerFromTop 3 steps) M := by
  cases steps with
  | nil =>
    exact (hit_direct [3] (by decide) (by decide) (by decide : ∀ c ∈ [3], c ≤ 5)).mono hM
  | cons d rest =>
    have ⟨hd1, hdM⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ M + 1 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    by_cases hd6 : d ≤ 6
    · interval_cases d
      · exact hit_foldable5_mono hM [4, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [3, 1, 1, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [3, 2, 1, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [3, 3, 1, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [3, 4, 1, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [3, 5, 1, 2] (by decide) (by decide) hrest
    · have hd7 : 7 ≤ d := by omega
      have hf : IsFoldableCF M [3, d - 1, 1, 2] :=
        isFoldableCF_quad (by omega) (by omega) (by omega) (by omega)
          le_rfl (by omega) le_rfl (by omega)
      have hden : cfDen [3, d - 1, 1, 2] = d * 3 ^ 2 := by
        rw [cfDen_quad 3 (d - 1) 1 2 (by omega) (by omega) le_rfl (by omega)]; omega
      exact hit_foldable [3, d - 1, 1, 2] hf hden hrest

private theorem tower_ge5_4 {M : ℕ} (hM : 5 ≤ M) {steps : List ℕ}
    (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ M + 1) :
    ZarembaBounded (towerFromTop 4 steps) M := by
  cases steps with
  | nil =>
    exact (hit_direct [4] (by decide) (by decide) (by decide : ∀ c ∈ [4], c ≤ 5)).mono hM
  | cons d rest =>
    have ⟨hd1, hdM⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ M + 1 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    by_cases hd6 : d ≤ 6
    · interval_cases d
      · exact hit_foldable5_mono hM [2, 3, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [4, 1, 1, 3] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [4, 2, 1, 3] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [4, 3, 1, 3] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [4, 1, 2, 2, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [4, 5, 1, 3] (by decide) (by decide) hrest
    · have hd7 : 7 ≤ d := by omega
      have hf : IsFoldableCF M [4, d - 1, 1, 3] :=
        isFoldableCF_quad (by omega) (by omega) (by omega) (by omega)
          le_rfl (by omega) (by omega) (by omega)
      have hden : cfDen [4, d - 1, 1, 3] = d * 4 ^ 2 := by
        rw [cfDen_quad 4 (d - 1) 1 3 (by omega) (by omega) le_rfl (by omega)]; omega
      exact hit_foldable [4, d - 1, 1, 3] hf hden hrest

private theorem tower_ge5_6 {M : ℕ} (hM : 5 ≤ M) {steps : List ℕ}
    (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ M + 1) :
    ZarembaBounded (towerFromTop 6 steps) M := by
  cases steps with
  | nil =>
    exact (hit_direct [1, 5] (by decide) (by decide) (by decide : ∀ c ∈ [1, 5], c ≤ 5)).mono hM
  | cons d rest =>
    have ⟨hd1, hdM⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ M + 1 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    by_cases hd7 : d ≤ 7
    · interval_cases d
      · exact hit_foldable5_mono hM [3, 3, 1, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [4, 4, 4] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [4, 1, 2, 3, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [4, 1, 1, 1, 4, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [4, 2, 1, 1, 3, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [4, 2, 2, 4, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [3, 1, 1, 4, 1, 1, 3] (by decide) (by decide) hrest
    · have hd8 : 8 ≤ d := by omega
      have hf : IsFoldableCF M [6, d - 1, 1, 5] :=
        isFoldableCF_quad (by omega) (by omega) (by omega) (by omega)
          le_rfl (by omega) (by omega) (by omega)
      have hden : cfDen [6, d - 1, 1, 5] = d * 6 ^ 2 := by
        rw [cfDen_quad 6 (d - 1) 1 5 (by omega) (by omega) le_rfl (by omega)]; omega
      exact hit_foldable [6, d - 1, 1, 5] hf hden hrest

private theorem tower_ge5_2 {M : ℕ} (hM : 5 ≤ M) {steps : List ℕ}
    (hs : ∀ d ∈ steps, 1 ≤ d ∧ d ≤ M + 1) :
    ZarembaBounded (towerFromTop 2 steps) M := by
  cases steps with
  | nil =>
    exact (hit_direct [2] (by decide) (by decide) (by decide : ∀ c ∈ [2], c ≤ 5)).mono hM
  | cons d rest =>
    have ⟨hd1, hdM⟩ := hs d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ M + 1 := fun x hx => hs x (List.mem_cons_of_mem d hx)
    simp only [towerFromTop]
    by_cases hd6 : d ≤ 6
    · interval_cases d
      · exact tower_ge5_4 hM hrest
      · exact hit_foldable5_mono hM [2, 1, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [2, 2, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [2, 3, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [2, 4, 2] (by decide) (by decide) hrest
      · exact hit_foldable5_mono hM [4, 1, 4] (by decide) (by decide) hrest
    · have hd7 : 7 ≤ d := by omega
      have hf : IsFoldableCF M [2, d - 1, 2] :=
        isFoldableCF_triple le_rfl (by omega) (by omega) (by omega) le_rfl (by omega)
      have hden : cfDen [2, d - 1, 2] = d * 2 ^ 2 := by
        rw [cfDen_triple 2 (d - 1) 2 (by omega) (by omega) (by omega)]; omega
      exact hit_foldable [2, d - 1, 2] hf hden hrest

/-- **Universal Dyadic-Tower Zaremba Theorem**: for every `seed ≥ 2`, every bound
`M ≥ topSeedCost seed`, and every multiplier list `ds` with `1 ≤ d ≤ M + 1`,
`ZarembaBounded (dyadicTowerVal ds seed) M`. -/
theorem zarembaBounded_of_dyadicTower {M seed : ℕ} {ds : List ℕ}
    (hseed : 2 ≤ seed) (hcost : topSeedCost seed ≤ M)
    (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ M + 1) :
    ZarembaBounded (dyadicTowerVal ds seed) M := by
  have hM3 : 3 ≤ M := le_trans (three_le_topSeedCost seed) hcost
  by_cases hgen : 5 ≤ seed ∧ seed ≠ 6
  · obtain ⟨w, hf, hden⟩ := exists_foldableCF_topSeedCost hgen.1 hgen.2
    exact zarembaBounded_dyadicTower_of_foldableSeed (hf.mono hcost) hden hds
  · rw [dyadicTowerVal_eq_towerFromTop]
    have hrev : ∀ d ∈ ds.reverse, 1 ≤ d ∧ d ≤ M + 1 :=
      fun d hd => hds d (List.mem_reverse.mp hd)
    have hcases : seed = 2 ∨ seed = 3 ∨ seed = 4 ∨ seed = 6 := by omega
    by_cases hM5 : 5 ≤ M
    · rcases hcases with rfl | rfl | rfl | rfl
      · exact tower_ge5_2 hM5 hrev
      · exact tower_ge5_3 hM5 hrev
      · exact tower_ge5_4 hM5 hrev
      · exact tower_ge5_6 hM5 hrev
    · have hseed_ne6 : seed ≠ 6 := by
        intro h6; subst h6; simp [topSeedCost] at hcost; omega
      have hM34 : M = 3 ∨ M = 4 := by omega
      rcases hM34 with rfl | rfl
      · rcases hcases with rfl | rfl | rfl | rfl
        · exact tower3_2 hrev
        · exact tower3_3 hrev
        · exact tower3_4 hrev
        · exact absurd rfl hseed_ne6
      · rcases hcases with rfl | rfl | rfl | rfl
        · exact tower4_2 hrev
        · exact tower4_3 hrev
        · exact tower4_4 hrev
        · exact absurd rfl hseed_ne6

end TruthMines.Results.ZarembaHyperbinaryRadical
