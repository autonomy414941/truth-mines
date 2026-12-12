import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Arbitrary-`h ≥ 2` Deduction `ThreeSets → ManyTerms` and Exact 2-to-1 Collapse of `ErdosSzemeredi.Statement`

Reconstructs the verbatim definitions and target propositions of Levent Alpöge's
`ErdosSzemeredi.lean` (December 7, 2026 release of 41 Lean 4 statements) and proves:

1. **Structural Algebra of `sums h A` and `prods h A`**:
   - Pointwise recurrence `sums (k + 1) A = A + sums k A` and `prods (k + 1) A = A * prods k A`,
     nonemptiness, zero-freeness of `prods k A'` when `0 ∉ A'`, monotonicity `#(sums k A') ≤ #(sums h A')`
     and `#(prods k A') ≤ #(prods h A')` for `1 ≤ k ≤ h`, and trivial upper bounds
     `#(sums h A') ≤ (#A') ^ h` and `#(prods h A') ≤ (#A') ^ h`.

2. **Two-Dimensional `(k, l)` Grid-Walk Theorem (`sumProductWith_grid_walk`)**:
   - Under `SumProductWith N₀`, starting at `(k, l) = (1, 1)` on a zero-free nonempty set `A'`
     and applying `SumProductWith N₀` to `(A', sums k A', prods l A', N)` whenever `k < h ∧ l < h`
     advances either `k` or `l` at each step until `k = h` or `l = h`, yielding
     `(#A' : ℝ) ^ h * (N : ℝ) ^ (-((h - 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) ≤
       max (#(sums h A') : ℝ) (#(prods h A') : ℝ)`.

3. **Arbitrary-Schedule Deduction (`sumProductWith_implies_manyFoldWith`)**:
   - Choosing `m = h ^ 2 * (n + 1) - 1` (`m + 1 = h ^ 2 * (n + 1)`) and exploiting
     `max (#(sums h A')) (#(prods h A')) ≤ (#A') ^ h` proves for **every** schedule
     `N₀ : ℕ → ℕ → ℕ` and **all** `h ≥ 2` that `SumProductWith N₀` unconditionally implies
     `ManyFoldWith (manyFoldFromSumProduct N₀)` where
     `manyFoldFromSumProduct N₀ h d n = 2 ^ h * (max 2 (N₀ d (h ^ 2 * (n + 1) - 1))) ^ h`.

4. **Height-9 Tower Dominance & Exact Non-Weakening 2-to-1 Collapse
   (`threeSets_implies_manyTerms`, `erdosSzemerediStatement_iff_threeSets`)**:
   - Proves `2 ^ h * (max 2 (tower 9 X)) ^ h ≤ tower 9 (X + 1)` whenever `2 ≤ h ≤ X`, deduces
     `ThreeSets → ManyTerms` across all `h ≥ 2`, `d, n : ℕ`, and collapses
     `ErdosSzemerediStatement ↔ ThreeSets` without weakening any quantifier or constant.

5. **Exponential-in-`h` Lower Bound on `ManyFoldWith` Schedules (`manyFoldWith_const_lower_bound`)**:
   - Evaluating `A = {0, 1} ⊂ ℚ` (`#(sums h A) = h + 1`, `#(prods h A) = 2`) proves that every
     schedule `c` satisfying `ManyFoldWith c` must obey
     `(2 : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (c h d n : ℝ) * ((h : ℝ) + 1)` for all
     `2 ≤ h`, `1 ≤ d`, and `n : ℕ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.SumProductAndPolynomialSectorCollapses

open Finset Module
open scoped Pointwise Classical

/-! ## Verbatim definitions from `ErdosSzemeredi.lean` -/

noncomputable section

/-- `ErdosSzemeredi.Corollaries.SumProduct.sums`: `h`-fold sumset of `A`. -/
def sums {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

/-- `ErdosSzemeredi.Corollaries.SumProduct.prods`: `h`-fold product set of `A`. -/
def prods {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

end

/-- `ErdosSzemeredi.AbcStatement.tower`: iterated base-2 exponential tower. -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

noncomputable section

/-- `ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.SumProductWith` (verbatim). -/
def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty →
      (0 : F) ∉ A → (0 : F) ∉ C →
      #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
      (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) < (#(A + B) : ℝ) ∨
        (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) < (#(A * C) : ℝ)

/-- `ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyFoldWith` (verbatim). -/
def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
      (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤
        (c h d n : ℝ) * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)

/-- `ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets` (verbatim). -/
def ThreeSets : Prop :=
  SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)

/-- `ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms` (verbatim). -/
def ManyTerms : Prop :=
  ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

/-- `ErdosSzemeredi.Statement` (verbatim). -/
def ErdosSzemerediStatement : Prop :=
  ThreeSets ∧ ManyTerms

/-! ## Section 1: Structural identities and monotonicity for `sums` and `prods` -/

lemma sums_one_eq {F : Type} [AddCommMonoid F] (A : Finset F) : sums 1 A = A := by
  ext z
  simp only [sums, mem_image, Fintype.mem_piFinset, Fin.forall_fin_one, Fin.sum_univ_one]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    exact ⟨fun _ => z, hz, rfl⟩

lemma prods_one_eq {F : Type} [CommMonoid F] (A : Finset F) : prods 1 A = A := by
  ext z
  simp only [prods, mem_image, Fintype.mem_piFinset, Fin.forall_fin_one, Fin.prod_univ_one]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    exact ⟨fun _ => z, hz, rfl⟩

lemma sums_succ_eq_add {F : Type} [AddCommMonoid F] (k : ℕ) (A : Finset F) :
    sums (k + 1) A = A + sums k A := by
  ext z
  simp only [sums, mem_add, mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x 0, hx 0, ∑ j : Fin k, x j.succ, ⟨fun j => x j.succ, fun j => hx j.succ, rfl⟩, ?_⟩
    rw [Fin.sum_univ_succ]
  · rintro ⟨a, ha, s, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨Fin.cons a y, ?_, ?_⟩
    · intro i
      exact Fin.cases ha hy i
    · simp [Fin.sum_univ_succ]

lemma prods_succ_eq_mul {F : Type} [CommMonoid F] (k : ℕ) (A : Finset F) :
    prods (k + 1) A = A * prods k A := by
  ext z
  simp only [prods, mem_mul, mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x 0, hx 0, ∏ j : Fin k, x j.succ, ⟨fun j => x j.succ, fun j => hx j.succ, rfl⟩, ?_⟩
    rw [Fin.prod_univ_succ]
  · rintro ⟨a, ha, p, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨Fin.cons a y, ?_, ?_⟩
    · intro i
      exact Fin.cases ha hy i
    · simp [Fin.prod_univ_succ]

lemma sums_nonempty {F : Type} [AddCommMonoid F] (k : ℕ) {A : Finset F} (hA : A.Nonempty) :
    (sums k A).Nonempty := by
  rcases hA with ⟨a₀, ha₀⟩
  refine ⟨∑ _ : Fin k, a₀, mem_image.mpr ⟨fun _ => a₀, ?_, rfl⟩⟩
  rw [Fintype.mem_piFinset]
  intro _
  exact ha₀

lemma prods_nonempty {F : Type} [CommMonoid F] (k : ℕ) {A : Finset F} (hA : A.Nonempty) :
    (prods k A).Nonempty := by
  rcases hA with ⟨a₀, ha₀⟩
  refine ⟨∏ _ : Fin k, a₀, mem_image.mpr ⟨fun _ => a₀, ?_, rfl⟩⟩
  rw [Fintype.mem_piFinset]
  intro _
  exact ha₀

lemma sums_subset_sums {F : Type} [AddCommMonoid F] (k : ℕ) {A' A : Finset F} (hsub : A' ⊆ A) :
    sums k A' ⊆ sums k A := by
  intro z hz
  rcases mem_image.mp hz with ⟨x, hx, rfl⟩
  rw [Fintype.mem_piFinset] at hx
  exact mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr (fun i => hsub (hx i)), rfl⟩

lemma prods_subset_prods {F : Type} [CommMonoid F] (k : ℕ) {A' A : Finset F} (hsub : A' ⊆ A) :
    prods k A' ⊆ prods k A := by
  intro z hz
  rcases mem_image.mp hz with ⟨x, hx, rfl⟩
  rw [Fintype.mem_piFinset] at hx
  exact mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr (fun i => hsub (hx i)), rfl⟩

lemma zero_notMem_prods {F : Type} [Field F] (k : ℕ) {A : Finset F} (h0 : (0 : F) ∉ A) :
    (0 : F) ∉ prods k A := by
  intro hmem
  rcases mem_image.mp hmem with ⟨x, hx, hprod⟩
  rw [Fintype.mem_piFinset] at hx
  rcases Finset.prod_eq_zero_iff.mp hprod with ⟨i, -, hxi⟩
  exact h0 (hxi ▸ hx i)

lemma card_sums_le_succ {F : Type} [AddCancelCommMonoid F] (k : ℕ) {A : Finset F}
    (hA : A.Nonempty) : #(sums k A) ≤ #(sums (k + 1) A) := by
  rcases hA with ⟨a₀, ha₀⟩
  rw [sums_succ_eq_add]
  refine Finset.card_le_card_of_injOn (fun s => a₀ + s) ?_ ?_
  · intro s hs
    exact Finset.add_mem_add ha₀ hs
  · intro s₁ _ s₂ _ hEq
    exact add_left_cancel hEq

lemma card_prods_le_succ {F : Type} [Field F] (k : ℕ) {A : Finset F}
    (hA : A.Nonempty) (h0 : (0 : F) ∉ A) : #(prods k A) ≤ #(prods (k + 1) A) := by
  rcases hA with ⟨a₀, ha₀⟩
  have ha₀_ne : a₀ ≠ 0 := fun h => h0 (h ▸ ha₀)
  rw [prods_succ_eq_mul]
  refine Finset.card_le_card_of_injOn (fun p => a₀ * p) ?_ ?_
  · intro p hp
    exact Finset.mul_mem_mul ha₀ hp
  · intro p₁ _ p₂ _ hEq
    exact mul_left_cancel₀ ha₀_ne hEq

lemma card_sums_mono_left {F : Type} [AddCancelCommMonoid F] {k h : ℕ} (hkh : k ≤ h)
    {A : Finset F} (hA : A.Nonempty) : #(sums k A) ≤ #(sums h A) := by
  induction hkh with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (card_sums_le_succ m hA)

lemma card_prods_mono_left {F : Type} [Field F] {k h : ℕ} (hkh : k ≤ h)
    {A : Finset F} (hA : A.Nonempty) (h0 : (0 : F) ∉ A) : #(prods k A) ≤ #(prods h A) := by
  induction hkh with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (card_prods_le_succ m hA h0)

lemma card_sums_le_pow {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) :
    #(sums h A) ≤ #A ^ h := by
  calc
    #(sums h A) ≤ #(Fintype.piFinset fun _ : Fin h => A) := Finset.card_image_le
    _ = #A ^ h := by simp [Fintype.card_piFinset]

lemma card_prods_le_pow {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) :
    #(prods h A) ≤ #A ^ h := by
  calc
    #(prods h A) ≤ #(Fintype.piFinset fun _ : Fin h => A) := Finset.card_image_le
    _ = #A ^ h := by simp [Fintype.card_piFinset]

/-! ## Section 2: Two-dimensional `(k, l)` grid-walk theorem -/

private lemma sumProductWith_grid_walk_aux {N₀ : ℕ → ℕ → ℕ} (hSP : SumProductWith N₀)
    {d m h N : ℕ} {F : Type} [Field F] [NumberField F] (hd : finrank ℚ F ≤ d)
    {A' : Finset F} (hA' : A'.Nonempty) (h0 : (0 : F) ∉ A')
    (hN₀ : N₀ d m ≤ N) (hSumsN : #(sums h A') ≤ N) (hProdsN : #(prods h A') ≤ N) :
    ∀ (fuel k l : ℕ), (h - k) + (h - l) = fuel →
      1 ≤ k → k ≤ h → 1 ≤ l → l ≤ h →
      (#A' : ℝ) * ((#A' : ℝ) * (N : ℝ) ^ (-(1 / ((m : ℝ) + 1)))) ^ (k - 1) ≤
        (#(sums k A') : ℝ) →
      (#A' : ℝ) * ((#A' : ℝ) * (N : ℝ) ^ (-(1 / ((m : ℝ) + 1)))) ^ (l - 1) ≤
        (#(prods l A') : ℝ) →
      (#A' : ℝ) * ((#A' : ℝ) * (N : ℝ) ^ (-(1 / ((m : ℝ) + 1)))) ^ (h - 1) ≤
        max (#(sums h A') : ℝ) (#(prods h A') : ℝ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k l hfuel _ hkh _ hlh hBk _
    have hk_eq : k = h := by omega
    subst hk_eq
    exact hBk.trans (le_max_left _ _)
  | succ fuel ih =>
    intro k l hfuel hk1 hkh hl1 hlh hBk hCl
    by_cases hkh_eq : k = h
    · subst hkh_eq
      exact hBk.trans (le_max_left _ _)
    · by_cases hlh_eq : l = h
      · subst hlh_eq
        exact hCl.trans (le_max_right _ _)
      · have hk_lt : k < h := Nat.lt_of_le_of_ne hkh hkh_eq
        have hl_lt : l < h := Nat.lt_of_le_of_ne hlh hlh_eq
        have hA'_le_N : #A' ≤ N := by
          have h1 : #A' = #(sums 1 A') := (sums_one_eq A').symm ▸ rfl
          rw [h1]
          exact (card_sums_mono_left (by omega : 1 ≤ h) hA').trans hSumsN
        have hBk_le_N : #(sums k A') ≤ N := (card_sums_mono_left hkh hA').trans hSumsN
        have hCl_le_N : #(prods l A') ≤ N := (card_prods_mono_left hlh hA' h0).trans hProdsN
        have hStep := hSP d m F hd A' (sums k A') (prods l A') N hA'
          (sums_nonempty k hA') (prods_nonempty l hA') h0 (zero_notMem_prods l h0)
          hA'_le_N hBk_le_N hCl_le_N hN₀
        set q : ℝ := (#A' : ℝ) * (N : ℝ) ^ (-(1 / ((m : ℝ) + 1)))
        have hq_nonneg : 0 ≤ q := by positivity
        rcases hStep with hLeft | hRight
        · rw [← sums_succ_eq_add] at hLeft
          have hNext : (#A' : ℝ) * q ^ ((k + 1) - 1) ≤ (#(sums (k + 1) A') : ℝ) := by
            have hk_sub : (k + 1) - 1 = (k - 1) + 1 := by omega
            rw [hk_sub, pow_succ, ← mul_assoc]
            have hmul := mul_le_mul_of_nonneg_right hBk hq_nonneg
            have hEq : (#(sums k A') : ℝ) * q =
                (#A' * #(sums k A') : ℝ) * (N : ℝ) ^ (-(1 / ((m : ℝ) + 1))) := by
              dsimp [q]
              ring
            exact (hmul.trans_eq hEq).trans (le_of_lt hLeft)
          exact ih (k + 1) l (by omega) (by omega) (by omega) hl1 hlh hNext hCl
        · rw [← prods_succ_eq_mul] at hRight
          have hNext : (#A' : ℝ) * q ^ ((l + 1) - 1) ≤ (#(prods (l + 1) A') : ℝ) := by
            have hl_sub : (l + 1) - 1 = (l - 1) + 1 := by omega
            rw [hl_sub, pow_succ, ← mul_assoc]
            have hmul := mul_le_mul_of_nonneg_right hCl hq_nonneg
            have hEq : (#(prods l A') : ℝ) * q =
                (#A' * #(prods l A') : ℝ) * (N : ℝ) ^ (-(1 / ((m : ℝ) + 1))) := by
              dsimp [q]
              ring
            exact (hmul.trans_eq hEq).trans (le_of_lt hRight)
          exact ih k (l + 1) (by omega) hk1 hkh (by omega) (by omega) hBk hNext

/-- **Two-Dimensional `(k, l)` Grid-Walk Theorem**:
Under `SumProductWith N₀`, for every `1 ≤ h`, zero-free nonempty `A' : Finset F` (`finrank ℚ F ≤ d`),
and `N ≥ N₀ d m` bounding both `#(sums h A')` and `#(prods h A')`,
`(#A' : ℝ) ^ h * (N : ℝ) ^ (-((h - 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) ≤
  max (#(sums h A') : ℝ) (#(prods h A') : ℝ)`. -/
theorem sumProductWith_grid_walk {N₀ : ℕ → ℕ → ℕ} (hSP : SumProductWith N₀)
    {d m h N : ℕ} (hh : 1 ≤ h) {F : Type} [Field F] [NumberField F] (hd : finrank ℚ F ≤ d)
    {A' : Finset F} (hA' : A'.Nonempty) (h0 : (0 : F) ∉ A')
    (hN₀ : N₀ d m ≤ N) (hSumsN : #(sums h A') ≤ N) (hProdsN : #(prods h A') ≤ N) :
    (#A' : ℝ) ^ h * (N : ℝ) ^ (-(((h - 1 : ℕ) : ℝ) / ((m : ℝ) + 1))) ≤
      max (#(sums h A') : ℝ) (#(prods h A') : ℝ) := by
  have hN_pos : 0 < (N : ℝ) := by
    have hA'_pos : 0 < #A' := hA'.card_pos
    have hA'_le_N : #A' ≤ N := by
      have h1 : #A' = #(sums 1 A') := (sums_one_eq A').symm ▸ rfl
      rw [h1]
      exact (card_sums_mono_left hh hA').trans hSumsN
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hA'_pos hA'_le_N)
  have hWalk := sumProductWith_grid_walk_aux hSP hd hA' h0 hN₀ hSumsN hProdsN
    ((h - 1) + (h - 1)) 1 1 rfl le_rfl hh le_rfl hh
    (by simp [sums_one_eq]) (by simp [prods_one_eq])
  refine le_trans ?_ hWalk
  rw [mul_pow, ← mul_assoc, ← pow_succ']
  have hh_eq : (h - 1) + 1 = h := by omega
  rw [hh_eq, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / ((m : ℝ) + 1)))) (h - 1),
    ← Real.rpow_mul (le_of_lt hN_pos)]
  have hexp : -(1 / ((m : ℝ) + 1)) * ((h - 1 : ℕ) : ℝ) =
      -(((h - 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) := by ring
  rw [hexp]

/-! ## Section 3: Arbitrary-schedule deduction `SumProductWith → ManyFoldWith` -/

/-- Explicit schedule mapping a 3-set `SumProductWith` threshold `N₀` to an all-`h ≥ 2`
`ManyFoldWith` constant schedule. -/
def manyFoldFromSumProduct (N₀ : ℕ → ℕ → ℕ) (h d n : ℕ) : ℕ :=
  2 ^ h * (max 2 (N₀ d (h ^ 2 * (n + 1) - 1))) ^ h

/-- **Unconditional All-`h ≥ 2` Deduction `SumProductWith N₀ → ManyFoldWith`**:
For every threshold schedule `N₀ : ℕ → ℕ → ℕ`, `SumProductWith N₀` unconditionally implies
`ManyFoldWith (manyFoldFromSumProduct N₀)` across all `2 ≤ h`, `d, n : ℕ`, number fields `F`
with `finrank ℚ F ≤ d`, and nonempty `A : Finset F` (including sets containing `0`). -/
theorem sumProductWith_implies_manyFoldWith {N₀ : ℕ → ℕ → ℕ} (hSP : SumProductWith N₀) :
    ManyFoldWith (manyFoldFromSumProduct N₀) := by
  intro h d n hh F _ _ hd A hA
  set m : ℕ := h ^ 2 * (n + 1) - 1
  have hm_pos : 1 ≤ h ^ 2 * (n + 1) := by
    have hh2 : 1 ≤ h ^ 2 := by nlinarith
    exact Nat.mul_pos hh2 (Nat.succ_pos n)
  have hm_succ : (m : ℝ) + 1 = (h : ℝ) ^ 2 * ((n : ℝ) + 1) := by
    have hm_nat : m + 1 = h ^ 2 * (n + 1) := Nat.sub_add_cancel hm_pos
    exact_mod_cast hm_nat
  set A' : Finset F := A.erase 0
  have hsub : A' ⊆ A := Finset.erase_subset 0 A
  have h0_notMem : (0 : F) ∉ A' := Finset.notMem_erase 0 A
  have hMax_pos : (1 : ℝ) ≤ max (#(sums h A) : ℝ) (#(prods h A) : ℝ) := by
    have hs_pos : 1 ≤ #(sums h A) := (sums_nonempty h hA).card_pos
    exact le_trans (by exact_mod_cast hs_pos) (le_max_left _ _)
  have hexp_le_h : (h : ℝ) - 1 / ((n : ℝ) + 1) ≤ (h : ℝ) := by
    have hdiv_pos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hA_card_ge_one : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA.card_pos
  by_cases hSmall : #A ≤ 2
  · have hPow : (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (2 : ℝ) ^ h := by
      calc
        (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (#A : ℝ) ^ (h : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA_card_ge_one hexp_le_h
        _ = (#A : ℝ) ^ h := Real.rpow_natCast (#A : ℝ) h
        _ ≤ (2 : ℝ) ^ h := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSmall) h
    have hC_ge : (2 : ℝ) ^ h ≤ (manyFoldFromSumProduct N₀ h d n : ℝ) := by
      have hbase_pos : 1 ≤ (max 2 (N₀ d m)) ^ h :=
        Nat.one_le_pow h _ (lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _))
      have hnat : 2 ^ h ≤ manyFoldFromSumProduct N₀ h d n := by
        dsimp [manyFoldFromSumProduct]
        exact Nat.le_mul_of_pos_right _ hbase_pos
      exact_mod_cast hnat
    calc
      (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (2 : ℝ) ^ h := hPow
      _ ≤ (manyFoldFromSumProduct N₀ h d n : ℝ) * 1 := by linarith
      _ ≤ (manyFoldFromSumProduct N₀ h d n : ℝ) *
            max (#(sums h A) : ℝ) (#(prods h A) : ℝ) :=
          mul_le_mul_of_nonneg_left hMax_pos (Nat.cast_nonneg _)
  · push Not at hSmall
    have hA'_card_ge : #A - 1 ≤ #A' := Finset.pred_card_le_card_erase
    have hA'_two : 2 ≤ #A' := by omega
    have hA'_nonempty : A'.Nonempty := Finset.card_pos.mp (by omega)
    have hA_le_two_A' : (#A : ℝ) ≤ 2 * (#A' : ℝ) := by
      have hnat : #A ≤ 2 * #A' := by omega
      exact_mod_cast hnat
    set M : ℕ := max (#(sums h A')) (#(prods h A'))
    have hM_real : (M : ℝ) = max (#(sums h A') : ℝ) (#(prods h A') : ℝ) := by
      simp [M]
    have hM_le_maxA : (M : ℝ) ≤ max (#(sums h A) : ℝ) (#(prods h A) : ℝ) := by
      rw [hM_real]
      exact max_le_max
        (by exact_mod_cast Finset.card_le_card (sums_subset_sums h hsub))
        (by exact_mod_cast Finset.card_le_card (prods_subset_prods h hsub))
    by_cases hM_lt : M < N₀ d m
    · have hA'_le_M : #A' ≤ M := by
        have h1 : #A' = #(sums 1 A') := (sums_one_eq A').symm ▸ rfl
        have h2 : #(sums 1 A') ≤ #(sums h A') :=
          card_sums_mono_left (by omega : 1 ≤ h) hA'_nonempty
        exact (h1.trans_le h2).trans (le_max_left _ _)
      have hA'_le_N₀ : #A' ≤ max 2 (N₀ d m) :=
        (hA'_le_M.trans (le_of_lt hM_lt)).trans (le_max_right _ _)
      have hA_le_prod : (#A : ℝ) ≤ 2 * (max 2 (N₀ d m) : ℝ) :=
        hA_le_two_A'.trans (by exact_mod_cast Nat.mul_le_mul_left 2 hA'_le_N₀)
      have hPow : (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤
          (manyFoldFromSumProduct N₀ h d n : ℝ) := by
        calc
          (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (#A : ℝ) ^ (h : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hA_card_ge_one hexp_le_h
          _ = (#A : ℝ) ^ h := Real.rpow_natCast (#A : ℝ) h
          _ ≤ (2 * (max 2 (N₀ d m) : ℝ)) ^ h :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le_prod h
          _ = (manyFoldFromSumProduct N₀ h d n : ℝ) := by
            dsimp [manyFoldFromSumProduct]
            push_cast
            rw [mul_pow]
      calc
        (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤
            (manyFoldFromSumProduct N₀ h d n : ℝ) * 1 := by linarith
        _ ≤ (manyFoldFromSumProduct N₀ h d n : ℝ) *
              max (#(sums h A) : ℝ) (#(prods h A) : ℝ) :=
            mul_le_mul_of_nonneg_left hMax_pos (Nat.cast_nonneg _)
    · push Not at hM_lt
      have hWalk := sumProductWith_grid_walk hSP (by omega : 1 ≤ h) hd hA'_nonempty h0_notMem
        hM_lt (le_max_left _ _) (le_max_right _ _)
      rw [← hM_real] at hWalk
      have hM_pos : 0 < (M : ℝ) := by
        have hA'_le_M : #A' ≤ M := by
          have h1 : #A' = #(sums 1 A') := (sums_one_eq A').symm ▸ rfl
          exact (h1.trans_le (card_sums_mono_left (by omega : 1 ≤ h) hA'_nonempty)).trans
            (le_max_left _ _)
        exact Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < #A') hA'_le_M)
      have hM_le_pow : M ≤ #A' ^ h := max_le (card_sums_le_pow h A') (card_prods_le_pow h A')
      set δ : ℝ := ((h - 1 : ℕ) : ℝ) / ((m : ℝ) + 1)
      have hδ_nonneg : 0 ≤ δ := by positivity
      have hMul := mul_le_mul_of_nonneg_right hWalk (Real.rpow_nonneg (le_of_lt hM_pos) δ)
      have hCancel : (M : ℝ) ^ (-δ) * (M : ℝ) ^ δ = 1 := by
        rw [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero]
      rw [mul_assoc, hCancel, mul_one] at hMul
      have hM_pow_le : (M : ℝ) ^ δ ≤ (#A' : ℝ) ^ ((h : ℝ) * δ) := by
        calc
          (M : ℝ) ^ δ ≤ (((#A' ^ h : ℕ) : ℝ)) ^ δ :=
            Real.rpow_le_rpow (le_of_lt hM_pos) (by exact_mod_cast hM_le_pow) hδ_nonneg
          _ = ((#A' : ℝ) ^ (h : ℝ)) ^ δ := by rw [Nat.cast_pow, Real.rpow_natCast]
          _ = (#A' : ℝ) ^ ((h : ℝ) * δ) :=
            (Real.rpow_mul (Nat.cast_nonneg _) (h : ℝ) δ).symm
      have hA'_pow_le : (#A' : ℝ) ^ (h : ℝ) ≤ (M : ℝ) * (#A' : ℝ) ^ ((h : ℝ) * δ) := by
        rw [Real.rpow_natCast]
        exact hMul.trans (mul_le_mul_of_nonneg_left hM_pow_le (le_of_lt hM_pos))
      have hA'_pos : 0 < (#A' : ℝ) := Nat.cast_pos.mpr (by omega)
      have hA'_one : (1 : ℝ) ≤ (#A' : ℝ) := by exact_mod_cast (by omega : 1 ≤ #A')
      have hA'_sub_le_M : (#A' : ℝ) ^ ((h : ℝ) - (h : ℝ) * δ) ≤ (M : ℝ) := by
        have hpos_rpow : 0 < (#A' : ℝ) ^ ((h : ℝ) * δ) := Real.rpow_pos_of_pos hA'_pos _
        rw [sub_eq_add_neg, Real.rpow_add hA'_pos, Real.rpow_neg (le_of_lt hA'_pos)]
        exact (mul_inv_le_iff₀ hpos_rpow).mpr (by linarith)
      have hexp_cmp : (h : ℝ) - 1 / ((n : ℝ) + 1) ≤ (h : ℝ) - (h : ℝ) * δ := by
        have hprod_le : (h : ℝ) * δ ≤ 1 / ((n : ℝ) + 1) := by
          dsimp [δ]
          rw [hm_succ]
          have hh_sub : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
          rw [hh_sub]
          have hden_pos : 0 < (h : ℝ) ^ 2 * ((n : ℝ) + 1) := by positivity
          have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_le_div_iff₀ hden_pos hn1_pos]
          nlinarith
        linarith
      have hA'_target : (#A' : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (M : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hA'_one hexp_cmp).trans hA'_sub_le_M
      have hexp_nonneg : 0 ≤ (h : ℝ) - 1 / ((n : ℝ) + 1) := by
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have hh_real : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        linarith
      have hTwo_pow : (2 : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (2 : ℝ) ^ h := by
        calc
          (2 : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (2 : ℝ) ^ (h : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le_h
          _ = (2 : ℝ) ^ h := Real.rpow_natCast 2 h
      have hC_ge : (2 : ℝ) ^ h ≤ (manyFoldFromSumProduct N₀ h d n : ℝ) := by
        have hbase_pos : 1 ≤ (max 2 (N₀ d m)) ^ h :=
          Nat.one_le_pow h _ (lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _))
        have hnat : 2 ^ h ≤ manyFoldFromSumProduct N₀ h d n := by
          dsimp [manyFoldFromSumProduct]
          exact Nat.le_mul_of_pos_right _ hbase_pos
        exact_mod_cast hnat
      calc
        (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤
            (2 * (#A' : ℝ)) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le_two_A' hexp_nonneg
        _ = (2 : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) *
              (#A' : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
        _ ≤ (2 : ℝ) ^ h * (M : ℝ) :=
          mul_le_mul hTwo_pow hA'_target (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ ≤ (manyFoldFromSumProduct N₀ h d n : ℝ) *
              max (#(sums h A) : ℝ) (#(prods h A) : ℝ) :=
          mul_le_mul hC_ge hM_le_maxA (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-! ## Section 4: Height-9 tower dominance and exact 2-to-1 collapse of `ErdosSzemeredi.Statement` -/

lemma lt_tower_succ (t x : ℕ) : x < tower (t + 1) x := by
  induction t with
  | zero =>
    dsimp [tower]
    exact Nat.lt_two_pow_self
  | succ t ih =>
    dsimp [tower]
    exact lt_trans ih Nat.lt_two_pow_self

lemma two_le_tower_succ {x : ℕ} (hx : 1 ≤ x) (t : ℕ) : 2 ≤ tower (t + 1) x := by
  have hlt := lt_tower_succ t x
  omega

lemma two_mul_tower_le_tower_succ_arg :
    ∀ t x : ℕ, 1 ≤ t → 2 * tower t x ≤ tower t (x + 1)
  | 0, _, ht => by omega
  | 1, x, _ => by
    dsimp [tower]
    rw [Nat.pow_succ, Nat.mul_comm]
  | t + 2, x, _ => by
    have ih := two_mul_tower_le_tower_succ_arg (t + 1) x (by omega)
    dsimp [tower]
    have hpow : (2 ^ tower (t + 1) x) ^ 2 ≤ 2 ^ tower (t + 1) (x + 1) := by
      rw [← Nat.pow_mul, Nat.mul_comm _ 2]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) ih
    have htwo : 2 ≤ 2 ^ tower (t + 1) x := by
      have hpos : 1 ≤ tower (t + 1) x := by
        rcases t with _ | t'
        · dsimp [tower]
          exact Nat.one_le_two_pow
        · dsimp [tower]
          exact Nat.one_le_two_pow
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ tower (t + 1) x := Nat.pow_le_pow_right (by decide : 0 < 2) hpos
    calc
      2 * 2 ^ tower (t + 1) x ≤ 2 ^ tower (t + 1) x * 2 ^ tower (t + 1) x :=
        Nat.mul_le_mul_right _ htwo
      _ = (2 ^ tower (t + 1) x) ^ 2 := (sq _).symm
      _ ≤ 2 ^ tower (t + 1) (x + 1) := hpow

lemma sq_tower_le_tower_succ_arg (t x : ℕ) :
    (tower (t + 2) x) ^ 2 ≤ tower (t + 2) (x + 1) := by
  have h2 := two_mul_tower_le_tower_succ_arg (t + 1) x (by omega)
  change (2 ^ tower (t + 1) x) ^ 2 ≤ 2 ^ tower (t + 1) (x + 1)
  rw [← Nat.pow_mul, Nat.mul_comm _ 2]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h2

/-- For every `2 ≤ h ≤ X`, `2 ^ h * (max 2 (tower 9 X)) ^ h ≤ tower 9 (X + 1)`. -/
theorem two_pow_mul_tower_nine_pow_le_succ {h X : ℕ} (hh : 2 ≤ h) (hX : h ≤ X) :
    2 ^ h * (max 2 (tower 9 X)) ^ h ≤ tower 9 (X + 1) := by
  have hX1 : 1 ≤ X := by omega
  have hmax : max 2 (tower 9 X) = tower 9 X :=
    max_eq_right (two_le_tower_succ hX1 8)
  rw [hmax]
  have hpow_le : 2 ^ h * (tower 9 X) ^ h ≤ (tower 9 X) ^ (h + 1) := by
    have ht9_le_pow : 2 ^ h ≤ tower 9 X := by
      have hlt7 : X < tower 7 X := lt_tower_succ 6 X
      have h_le7 : h ≤ tower 7 X := by omega
      calc
        2 ^ h ≤ 2 ^ tower 7 X := Nat.pow_le_pow_right (by decide : 0 < 2) h_le7
        _ = tower 8 X := rfl
        _ ≤ 2 ^ tower 8 X := le_of_lt Nat.lt_two_pow_self
        _ = tower 9 X := rfl
    calc
      2 ^ h * (tower 9 X) ^ h ≤ tower 9 X * (tower 9 X) ^ h :=
        Nat.mul_le_mul_right _ ht9_le_pow
      _ = (tower 9 X) ^ (h + 1) := Nat.pow_succ'.symm
  refine hpow_le.trans ?_
  change (2 ^ tower 8 X) ^ (h + 1) ≤ 2 ^ tower 8 (X + 1)
  rw [← Nat.pow_mul]
  refine Nat.pow_le_pow_right (by decide : 0 < 2) ?_
  have hh1_le_t8 : h + 1 ≤ tower 8 X := by
    have hlt8 : X < tower 8 X := lt_tower_succ 7 X
    omega
  calc
    tower 8 X * (h + 1) ≤ tower 8 X * tower 8 X := Nat.mul_le_mul_left _ hh1_le_t8
    _ = (tower 8 X) ^ 2 := (sq _).symm
    _ ≤ tower 8 (X + 1) := sq_tower_le_tower_succ_arg 6 X

/-- **Unconditional All-`h ≥ 2` Deduction `ThreeSets → ManyTerms`**:
Alpöge's 3-set number-field sum-product conjecture `ThreeSets` unconditionally implies the
`h`-fold sum-product conjecture `ManyTerms` across all `h ≥ 2`, `d : ℕ`, and `n : ℕ`. -/
theorem threeSets_implies_manyTerms (hThree : ThreeSets) : ManyTerms := by
  have hGen := sumProductWith_implies_manyFoldWith hThree
  intro h d n hh F _ _ hd A hA
  have hBase := hGen h d n hh F hd A hA
  have hm_pos : 1 ≤ h ^ 2 * (n + 1) := by
    have hh2 : 1 ≤ h ^ 2 := by nlinarith
    exact Nat.mul_pos hh2 (Nat.succ_pos n)
  have hm_eq : (h ^ 2 * (n + 1) - 1) + 1 = h ^ 2 * (n + 1) := Nat.sub_add_cancel hm_pos
  have hsq_eq : ((h ^ 2 * (n + 1) - 1) + 1) ^ 2 = h ^ 4 * (n + 1) ^ 2 := by
    rw [hm_eq]
    ring
  set X : ℕ := 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d
  have hh_le_X : h ≤ X := by
    have h10 : 1 ≤ 10 ^ 9 := Nat.one_le_pow 9 10 (by decide)
    have hn1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
    have hh4 : h ≤ h ^ 4 := by
      calc
        h = h ^ 1 := (pow_one h).symm
        _ ≤ h ^ 4 := Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 1 ≤ 4)
    have hprod : h ≤ 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 := by
      calc
        h ≤ 1 * h ^ 4 * 1 := by simpa using hh4
        _ ≤ 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right (h ^ 4) h10) hn1
    exact hprod.trans (Nat.le_add_right _ d)
  have hConst : manyFoldFromSumProduct (fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)) h d n ≤
      tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) := by
    change 2 ^ h * (max 2 (tower 9 (10 ^ 9 * ((h ^ 2 * (n + 1) - 1) + 1) ^ 2 + d))) ^ h ≤
      tower 9 (X + 1)
    rw [hsq_eq]
    have hX_assoc : 10 ^ 9 * (h ^ 4 * (n + 1) ^ 2) + d = X := by
      dsimp [X]
      ring
    rw [hX_assoc]
    exact two_pow_mul_tower_nine_pow_le_succ hh hh_le_X
  have hMax_nonneg : 0 ≤ max (#(sums h A) : ℝ) (#(prods h A) : ℝ) :=
    le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  exact hBase.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hConst) hMax_nonneg)

/-- **Exact Non-Weakening 2-to-1 Collapse of `ErdosSzemeredi.Statement`**:
`ErdosSzemerediStatement` (`ThreeSets ∧ ManyTerms`) is logically equivalent to `ThreeSets` alone. -/
theorem erdosSzemerediStatement_iff_threeSets :
    ErdosSzemerediStatement ↔ ThreeSets :=
  ⟨fun h => h.1, fun h => ⟨h, threeSets_implies_manyTerms h⟩⟩

/-! ## Section 5: Exponential-in-`h` lower bound on valid `ManyFoldWith` schedules -/

lemma sums_zero_one_subset_range (h : ℕ) :
    sums h ({0, 1} : Finset ℚ) ⊆ (Finset.range (h + 1)).image (Nat.cast : ℕ → ℚ) := by
  intro z hz
  simp only [sums, mem_image, Fintype.mem_piFinset] at hz
  rcases hz with ⟨x, hx, rfl⟩
  let ones : Finset (Fin h) := Finset.univ.filter fun i => x i = 1
  have hsum : (∑ i : Fin h, x i) = (ones.card : ℚ) := by
    have hsplit : ∀ i : Fin h, x i = if x i = 1 then (1 : ℚ) else 0 := by
      intro i
      rcases Finset.mem_insert.mp (hx i) with h0 | h1
      · simp [h0]
      · rw [Finset.mem_singleton.mp h1]
        simp
    calc
      (∑ i : Fin h, x i) = ∑ i : Fin h, (if x i = 1 then (1 : ℚ) else 0) :=
        Finset.sum_congr rfl fun i _ => hsplit i
      _ = ∑ _ ∈ ones, (1 : ℚ) := by
        rw [Finset.sum_filter]
      _ = (ones.card : ℚ) := by simp
  rw [hsum]
  simp only [mem_image, Finset.mem_range]
  refine ⟨ones.card, ?_, rfl⟩
  have hle : ones.card ≤ Fintype.card (Fin h) := Finset.card_le_univ ones
  simpa using Nat.lt_succ_of_le hle

lemma prods_zero_one_subset (h : ℕ) :
    prods h ({0, 1} : Finset ℚ) ⊆ ({0, 1} : Finset ℚ) := by
  intro z hz
  simp only [prods, mem_image, Fintype.mem_piFinset] at hz
  rcases hz with ⟨x, hx, rfl⟩
  by_cases hall : ∀ i : Fin h, x i = 1
  · have hp : (∏ i : Fin h, x i) = 1 := Finset.prod_eq_one fun i _ => hall i
    rw [hp]
    simp
  · push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    have h0 : x i₀ = 0 := by
      rcases Finset.mem_insert.mp (hx i₀) with h0 | h1
      · exact h0
      · exact False.elim (hi₀ (Finset.mem_singleton.mp h1))
    have hp : (∏ i : Fin h, x i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) h0
    rw [hp]
    simp

/-- **Exponential-in-`h` Lower Bound on `ManyFoldWith` Constant Schedules**:
Evaluating `A = {0, 1} ⊂ ℚ` (`finrank ℚ ℚ = 1 ≤ d`, `#(sums h A) ≤ h + 1`, `#(prods h A) ≤ 2`)
forces every schedule `c : ℕ → ℕ → ℕ → ℕ` satisfying `ManyFoldWith c` to grow at least as fast
as `2 ^ (h - 1 / (n + 1)) / (h + 1)` across all `2 ≤ h`, `1 ≤ d`, and `n : ℕ`. -/
theorem manyFoldWith_const_lower_bound {c : ℕ → ℕ → ℕ → ℕ} (hMF : ManyFoldWith c)
    {h d : ℕ} (hh : 2 ≤ h) (hd : 1 ≤ d) (n : ℕ) :
    (2 : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (c h d n : ℝ) * ((h : ℝ) + 1) := by
  let A : Finset ℚ := {0, 1}
  have hA_ne : A.Nonempty := ⟨0, by simp [A]⟩
  have hA_card : #A = 2 := by simp [A]
  have hfd : finrank ℚ ℚ ≤ d := by simpa [Module.finrank_self] using hd
  have hApp := hMF h d n hh ℚ hfd A hA_ne
  rw [hA_card, Nat.cast_ofNat] at hApp
  have hSums : #(sums h A) ≤ h + 1 := by
    calc
      #(sums h A) ≤ #((Finset.range (h + 1)).image (Nat.cast : ℕ → ℚ)) :=
        Finset.card_le_card (sums_zero_one_subset_range h)
      _ ≤ #(Finset.range (h + 1)) := Finset.card_image_le
      _ = h + 1 := Finset.card_range (h + 1)
  have hProds : #(prods h A) ≤ h + 1 := by
    calc
      #(prods h A) ≤ #A := Finset.card_le_card (prods_zero_one_subset h)
      _ = 2 := hA_card
      _ ≤ h + 1 := by omega
  have hMax : max (#(sums h A) : ℝ) (#(prods h A) : ℝ) ≤ (h : ℝ) + 1 :=
    max_le (by exact_mod_cast hSums) (by exact_mod_cast hProds)
  exact hApp.trans (mul_le_mul_of_nonneg_left hMax (Nat.cast_nonneg _))

end

end TruthMines.SumProductAndPolynomialSectorCollapses
