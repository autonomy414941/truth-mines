/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.ZMod.Basic
import TruthMines.SymmetricDesign81163.PrimeSpectrum

set_option autoImplicit false

/-!
# Cyclic `6 × 6` Orbit Matrix Reduction for Order-`13` Automorphisms

Given a putative symmetric `2-(81, 16, 3)` design `D` admitting an order-`13` automorphism `α`,
`card_fixedPoints_eq_three_of_order_thirteen` yields `3` fixed points and `3` fixed blocks with
every fixed block containing all `3` fixed points. Each fixed block therefore consists of the `3`
fixed points together with a single point `13`-orbit, and dually each fixed point lies on the `3`
fixed blocks together with a single block `13`-orbit. The remaining `39` non-fixed points and `39`
non-fixed blocks decompose into `3` point `13`-orbits and `3` block `13`-orbits.

Recording the relative cyclic shifts between the `6` block `13`-orbits and `6` point `13`-orbits
produces a `6 × 6` matrix `S : Fin 6 → Fin 6 → Finset (ZMod 13)` satisfying `IsOrder13OrbitMatrix`:

* Top-left `3 × 3` cell sizes are `2`, top-right `3 × 3` and bottom-left `3 × 3` cell sizes are `3`,
  and bottom-right `3 × 3` cell sizes normalize uniquely to `((4, 3, 0), (0, 4, 3), (3, 0, 4))`.
* Row and column cyclic self-difference and cross-difference counts satisfy exact identities over
  `ZMod 13`.
* Row translations, column translations, `(ZMod 13)ˣ` generator scaling, and `S₃` permutations of
  the first three columns preserve `IsOrder13OrbitMatrix`.
-/

namespace TruthMines.SymmetricDesign81163

open scoped BigOperators

private theorem dite_pos' {α : Sort*} {P : Prop} [hdec : Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) : dite P a b = a h := by
  cases hdec with
  | isTrue h' => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem dite_neg' {α : Sort*} {P : Prop} [hdec : Decidable P] (h : ¬ P)
    (a : P → α) (b : ¬ P → α) : dite P a b = b h := by
  cases hdec with
  | isTrue hp => exact False.elim (h hp)
  | isFalse h' => rfl

private theorem perm_apply_inv {X : Type*} (σ : Equiv.Perm X) (x : X) :
    σ (σ⁻¹ x) = x := by
  change (σ * σ⁻¹) x = x
  rw [mul_inv_cancel]
  rfl

/-- Cyclic difference multiplicity `|{a ∈ A : a - d ∈ B}|` over `ZMod 13`. -/
def diffCount (A B : Finset (ZMod 13)) (d : ZMod 13) : Nat :=
  (A.filter (fun a => a - d ∈ B)).card

/-- Exact combinatorial and cyclic-difference constraints satisfied by the `6 × 6` `ZMod 13`
orbit matrix extracted from an order-`13` automorphism of a symmetric `2-(81, 16, 3)` design. -/
structure IsOrder13OrbitMatrix (S : Fin 6 → Fin 6 → Finset (ZMod 13)) : Prop where
  top_left_card : ∀ i j : Fin 6, i.val < 3 → j.val < 3 → (S i j).card = 2
  top_right_card : ∀ i j : Fin 6, i.val < 3 → 3 ≤ j.val → (S i j).card = 3
  bot_left_card : ∀ i j : Fin 6, 3 ≤ i.val → j.val < 3 → (S i j).card = 3
  bot_right_row3 : (S 3 3).card = 4 ∧ (S 3 4).card = 3 ∧ (S 3 5).card = 0
  bot_right_row4 : (S 4 3).card = 0 ∧ (S 4 4).card = 4 ∧ (S 4 5).card = 3
  bot_right_row5 : (S 5 3).card = 3 ∧ (S 5 4).card = 0 ∧ (S 5 5).card = 4
  row_self_top : ∀ i : Fin 6, i.val < 3 → ∀ d : ZMod 13, d ≠ 0 →
    (∑ j : Fin 6, diffCount (S i j) (S i j) d) = 2
  row_self_bot : ∀ i : Fin 6, 3 ≤ i.val → ∀ d : ZMod 13, d ≠ 0 →
    (∑ j : Fin 6, diffCount (S i j) (S i j) d) = 3
  row_cross : ∀ i i' : Fin 6, i ≠ i' → ∀ d : ZMod 13,
    (∑ j : Fin 6, diffCount (S i j) (S i' j) d) = 3
  col_self_left : ∀ j : Fin 6, j.val < 3 → ∀ d : ZMod 13, d ≠ 0 →
    (∑ i : Fin 6, diffCount (S i j) (S i j) d) = 2
  col_self_right : ∀ j : Fin 6, 3 ≤ j.val → ∀ d : ZMod 13, d ≠ 0 →
    (∑ i : Fin 6, diffCount (S i j) (S i j) d) = 3
  col_cross : ∀ j j' : Fin 6, j ≠ j' → ∀ d : ZMod 13,
    (∑ i : Fin 6, diffCount (S i j) (S i j') d) = 3

section OrbitMatrixSymmetries

/-- Translate a subset of `ZMod 13` by `+ c`. -/
def shiftFinset (A : Finset (ZMod 13)) (c : ZMod 13) : Finset (ZMod 13) :=
  A.image (fun x => x + c)

theorem card_shiftFinset (A : Finset (ZMod 13)) (c : ZMod 13) :
    (shiftFinset A c).card = A.card := by
  unfold shiftFinset
  exact Finset.card_image_of_injective A (fun _ _ h => add_right_cancel h)

theorem mem_shiftFinset_iff {A : Finset (ZMod 13)} {c y : ZMod 13} :
    y ∈ shiftFinset A c ↔ y - c ∈ A := by
  unfold shiftFinset
  constructor
  · intro hy
    rcases Finset.mem_image.1 hy with ⟨a, ha, rfl⟩
    simpa [add_sub_cancel_right] using ha
  · intro hy
    exact Finset.mem_image.2 ⟨y - c, hy, sub_add_cancel y c⟩

theorem diffCount_shiftFinset (A B : Finset (ZMod 13)) (c₁ c₂ d : ZMod 13) :
    diffCount (shiftFinset A c₁) (shiftFinset B c₂) d = diffCount A B (d - c₁ + c₂) := by
  unfold diffCount
  have himg :
      (shiftFinset A c₁).filter (fun y => y - d ∈ shiftFinset B c₂) =
        (A.filter (fun a => a - (d - c₁ + c₂) ∈ B)).image (fun a => a + c₁) := by
    ext y
    simp only [Finset.mem_filter, mem_shiftFinset_iff, Finset.mem_image]
    constructor
    · rintro ⟨hyA, hyB⟩
      refine ⟨y - c₁, ⟨hyA, ?_⟩, sub_add_cancel y c₁⟩
      have heq : y - c₁ - (d - c₁ + c₂) = y - d - c₂ := by ring
      rw [heq]
      exact hyB
    · rintro ⟨a, ⟨haA, haB⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa [add_sub_cancel_right] using haA
      · have heq : a + c₁ - d - c₂ = a - (d - c₁ + c₂) := by ring
        rw [heq]
        exact haB
  rw [himg]
  exact Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)

/-- Scale a subset of `ZMod 13` by a unit `u : (ZMod 13)ˣ`. -/
def scaleFinset (A : Finset (ZMod 13)) (u : (ZMod 13)ˣ) : Finset (ZMod 13) :=
  A.image (fun x => (u : ZMod 13) * x)

private theorem units_mul_left_injective (u : (ZMod 13)ˣ) :
    Function.Injective (fun x : ZMod 13 => (u : ZMod 13) * x) := by
  intro x y h
  have h2 := congrArg (fun z : ZMod 13 => (↑u⁻¹ : ZMod 13) * z) h
  simpa [← mul_assoc] using h2

theorem card_scaleFinset (A : Finset (ZMod 13)) (u : (ZMod 13)ˣ) :
    (scaleFinset A u).card = A.card :=
  Finset.card_image_of_injective A (units_mul_left_injective u)

theorem mem_scaleFinset_iff {A : Finset (ZMod 13)} {u : (ZMod 13)ˣ} {y : ZMod 13} :
    y ∈ scaleFinset A u ↔ (↑u⁻¹ : ZMod 13) * y ∈ A := by
  unfold scaleFinset
  constructor
  · intro hy
    rcases Finset.mem_image.1 hy with ⟨a, ha, rfl⟩
    simpa [← mul_assoc] using ha
  · intro hy
    refine Finset.mem_image.2 ⟨(↑u⁻¹ : ZMod 13) * y, hy, ?_⟩
    simp [← mul_assoc]

theorem diffCount_scaleFinset (A B : Finset (ZMod 13)) (u : (ZMod 13)ˣ) (d : ZMod 13) :
    diffCount (scaleFinset A u) (scaleFinset B u) d = diffCount A B ((↑u⁻¹ : ZMod 13) * d) := by
  unfold diffCount
  have himg :
      (scaleFinset A u).filter (fun y => y - d ∈ scaleFinset B u) =
        (A.filter (fun a => a - (↑u⁻¹ : ZMod 13) * d ∈ B)).image (fun a => (u : ZMod 13) * a) := by
    ext y
    simp only [Finset.mem_filter, mem_scaleFinset_iff, Finset.mem_image]
    constructor
    · rintro ⟨hyA, hyB⟩
      refine ⟨(↑u⁻¹ : ZMod 13) * y, ⟨hyA, ?_⟩, by simp [← mul_assoc]⟩
      have heq : (↑u⁻¹ : ZMod 13) * y - (↑u⁻¹ : ZMod 13) * d = (↑u⁻¹ : ZMod 13) * (y - d) := by
        ring
      rw [heq]
      exact hyB
    · rintro ⟨a, ⟨haA, haB⟩, rfl⟩
      refine ⟨by simpa [← mul_assoc] using haA, ?_⟩
      have heq : (↑u⁻¹ : ZMod 13) * ((u : ZMod 13) * a - d) = a - (↑u⁻¹ : ZMod 13) * d := by
        rw [mul_sub, ← mul_assoc]
        simp
      rw [heq]
      exact haB
  rw [himg]
  exact Finset.card_image_of_injective _ (units_mul_left_injective u)

/-- Translate all 6 columns simultaneously by `c : Fin 6 → ZMod 13`. -/
def colTranslateAll (S : Fin 6 → Fin 6 → Finset (ZMod 13)) (c : Fin 6 → ZMod 13) :
    Fin 6 → Fin 6 → Finset (ZMod 13) :=
  fun i j => shiftFinset (S i j) (c j)

/-- Translate all 6 rows simultaneously by `r : Fin 6 → ZMod 13`. -/
def rowTranslateAll (S : Fin 6 → Fin 6 → Finset (ZMod 13)) (r : Fin 6 → ZMod 13) :
    Fin 6 → Fin 6 → Finset (ZMod 13) :=
  fun i j => shiftFinset (S i j) (r i)

/-- Scale every cell of `S` by `u : (ZMod 13)ˣ`. -/
def scaleMatrix (S : Fin 6 → Fin 6 → Finset (ZMod 13)) (u : (ZMod 13)ˣ) :
    Fin 6 → Fin 6 → Finset (ZMod 13) :=
  fun i j => scaleFinset (S i j) u

/-- Extend a permutation `π : Equiv.Perm (Fin 3)` to `Fin 6` acting on `{0, 1, 2}` and fixing
`{3, 4, 5}`. -/
def liftLeftPerm (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 6) where
  toFun j :=
    if hj : j.val < 3 then
      ⟨(π ⟨j.val, hj⟩).val, Nat.lt_trans (π ⟨j.val, hj⟩).isLt (by decide)⟩
    else j
  invFun j :=
    if hj : j.val < 3 then
      ⟨(π.symm ⟨j.val, hj⟩).val, Nat.lt_trans (π.symm ⟨j.val, hj⟩).isLt (by decide)⟩
    else j
  left_inv j := by
    by_cases hj : j.val < 3
    · have hj' : (π ⟨j.val, hj⟩).val < 3 := (π ⟨j.val, hj⟩).isLt
      simp [hj, hj']
    · simp [hj]
  right_inv j := by
    by_cases hj : j.val < 3
    · have hj' : (π.symm ⟨j.val, hj⟩).val < 3 := (π.symm ⟨j.val, hj⟩).isLt
      simp [hj, hj']
    · simp [hj]

/-- Permute columns `{0, 1, 2}` of `S` by `π : Equiv.Perm (Fin 3)`. -/
def permLeftCols (S : Fin 6 → Fin 6 → Finset (ZMod 13)) (π : Equiv.Perm (Fin 3)) :
    Fin 6 → Fin 6 → Finset (ZMod 13) :=
  fun i j => S i (liftLeftPerm π j)

theorem IsOrder13OrbitMatrix.colTranslateAll {S : Fin 6 → Fin 6 → Finset (ZMod 13)}
    (hS : IsOrder13OrbitMatrix S) (c : Fin 6 → ZMod 13) :
    IsOrder13OrbitMatrix (TruthMines.SymmetricDesign81163.colTranslateAll S c) where
  top_left_card i j hi hj := by rw [TruthMines.SymmetricDesign81163.colTranslateAll, card_shiftFinset]; exact hS.top_left_card i j hi hj
  top_right_card i j hi hj := by rw [TruthMines.SymmetricDesign81163.colTranslateAll, card_shiftFinset]; exact hS.top_right_card i j hi hj
  bot_left_card i j hi hj := by rw [TruthMines.SymmetricDesign81163.colTranslateAll, card_shiftFinset]; exact hS.bot_left_card i j hi hj
  bot_right_row3 := by
    simp only [TruthMines.SymmetricDesign81163.colTranslateAll, card_shiftFinset]
    exact hS.bot_right_row3
  bot_right_row4 := by
    simp only [TruthMines.SymmetricDesign81163.colTranslateAll, card_shiftFinset]
    exact hS.bot_right_row4
  bot_right_row5 := by
    simp only [TruthMines.SymmetricDesign81163.colTranslateAll, card_shiftFinset]
    exact hS.bot_right_row5
  row_self_top i hi d hd := by
    simp only [TruthMines.SymmetricDesign81163.colTranslateAll, diffCount_shiftFinset, sub_add_cancel]
    exact hS.row_self_top i hi d hd
  row_self_bot i hi d hd := by
    simp only [TruthMines.SymmetricDesign81163.colTranslateAll, diffCount_shiftFinset, sub_add_cancel]
    exact hS.row_self_bot i hi d hd
  row_cross i i' hii' d := by
    simp only [TruthMines.SymmetricDesign81163.colTranslateAll, diffCount_shiftFinset, sub_add_cancel]
    exact hS.row_cross i i' hii' d
  col_self_left j hj d hd := by
    simp only [TruthMines.SymmetricDesign81163.colTranslateAll, diffCount_shiftFinset, sub_add_cancel]
    exact hS.col_self_left j hj d hd
  col_self_right j hj d hd := by
    simp only [TruthMines.SymmetricDesign81163.colTranslateAll, diffCount_shiftFinset, sub_add_cancel]
    exact hS.col_self_right j hj d hd
  col_cross j j' hjj' d := by
    simp only [TruthMines.SymmetricDesign81163.colTranslateAll, diffCount_shiftFinset]
    exact hS.col_cross j j' hjj' (d - c j + c j')

theorem IsOrder13OrbitMatrix.rowTranslateAll {S : Fin 6 → Fin 6 → Finset (ZMod 13)}
    (hS : IsOrder13OrbitMatrix S) (r : Fin 6 → ZMod 13) :
    IsOrder13OrbitMatrix (TruthMines.SymmetricDesign81163.rowTranslateAll S r) where
  top_left_card i j hi hj := by rw [TruthMines.SymmetricDesign81163.rowTranslateAll, card_shiftFinset]; exact hS.top_left_card i j hi hj
  top_right_card i j hi hj := by rw [TruthMines.SymmetricDesign81163.rowTranslateAll, card_shiftFinset]; exact hS.top_right_card i j hi hj
  bot_left_card i j hi hj := by rw [TruthMines.SymmetricDesign81163.rowTranslateAll, card_shiftFinset]; exact hS.bot_left_card i j hi hj
  bot_right_row3 := by
    simp only [TruthMines.SymmetricDesign81163.rowTranslateAll, card_shiftFinset]
    exact hS.bot_right_row3
  bot_right_row4 := by
    simp only [TruthMines.SymmetricDesign81163.rowTranslateAll, card_shiftFinset]
    exact hS.bot_right_row4
  bot_right_row5 := by
    simp only [TruthMines.SymmetricDesign81163.rowTranslateAll, card_shiftFinset]
    exact hS.bot_right_row5
  row_self_top i hi d hd := by
    simp only [TruthMines.SymmetricDesign81163.rowTranslateAll, diffCount_shiftFinset, sub_add_cancel]
    exact hS.row_self_top i hi d hd
  row_self_bot i hi d hd := by
    simp only [TruthMines.SymmetricDesign81163.rowTranslateAll, diffCount_shiftFinset, sub_add_cancel]
    exact hS.row_self_bot i hi d hd
  row_cross i i' hii' d := by
    simp only [TruthMines.SymmetricDesign81163.rowTranslateAll, diffCount_shiftFinset]
    exact hS.row_cross i i' hii' (d - r i + r i')
  col_self_left j hj d hd := by
    simp only [TruthMines.SymmetricDesign81163.rowTranslateAll, diffCount_shiftFinset, sub_add_cancel]
    exact hS.col_self_left j hj d hd
  col_self_right j hj d hd := by
    simp only [TruthMines.SymmetricDesign81163.rowTranslateAll, diffCount_shiftFinset, sub_add_cancel]
    exact hS.col_self_right j hj d hd
  col_cross j j' hjj' d := by
    simp only [TruthMines.SymmetricDesign81163.rowTranslateAll, diffCount_shiftFinset, sub_add_cancel]
    exact hS.col_cross j j' hjj' d

theorem IsOrder13OrbitMatrix.scaleMatrix {S : Fin 6 → Fin 6 → Finset (ZMod 13)}
    (hS : IsOrder13OrbitMatrix S) (u : (ZMod 13)ˣ) :
    IsOrder13OrbitMatrix (TruthMines.SymmetricDesign81163.scaleMatrix S u) := by
  have hd_ne : ∀ {d : ZMod 13}, d ≠ 0 → (↑u⁻¹ : ZMod 13) * d ≠ 0 := by
    intro d hd h0
    apply hd
    have h2 := congrArg (fun z : ZMod 13 => (u : ZMod 13) * z) h0
    simpa [← mul_assoc] using h2
  refine
    { top_left_card := fun i j hi hj => by
        rw [TruthMines.SymmetricDesign81163.scaleMatrix, card_scaleFinset]
        exact hS.top_left_card i j hi hj
      top_right_card := fun i j hi hj => by
        rw [TruthMines.SymmetricDesign81163.scaleMatrix, card_scaleFinset]
        exact hS.top_right_card i j hi hj
      bot_left_card := fun i j hi hj => by
        rw [TruthMines.SymmetricDesign81163.scaleMatrix, card_scaleFinset]
        exact hS.bot_left_card i j hi hj
      bot_right_row3 := by
        simp only [TruthMines.SymmetricDesign81163.scaleMatrix, card_scaleFinset]
        exact hS.bot_right_row3
      bot_right_row4 := by
        simp only [TruthMines.SymmetricDesign81163.scaleMatrix, card_scaleFinset]
        exact hS.bot_right_row4
      bot_right_row5 := by
        simp only [TruthMines.SymmetricDesign81163.scaleMatrix, card_scaleFinset]
        exact hS.bot_right_row5
      row_self_top := fun i hi d hd => by
        simp only [TruthMines.SymmetricDesign81163.scaleMatrix, diffCount_scaleFinset]
        exact hS.row_self_top i hi _ (hd_ne hd)
      row_self_bot := fun i hi d hd => by
        simp only [TruthMines.SymmetricDesign81163.scaleMatrix, diffCount_scaleFinset]
        exact hS.row_self_bot i hi _ (hd_ne hd)
      row_cross := fun i i' hii' d => by
        simp only [TruthMines.SymmetricDesign81163.scaleMatrix, diffCount_scaleFinset]
        exact hS.row_cross i i' hii' _
      col_self_left := fun j hj d hd => by
        simp only [TruthMines.SymmetricDesign81163.scaleMatrix, diffCount_scaleFinset]
        exact hS.col_self_left j hj _ (hd_ne hd)
      col_self_right := fun j hj d hd => by
        simp only [TruthMines.SymmetricDesign81163.scaleMatrix, diffCount_scaleFinset]
        exact hS.col_self_right j hj _ (hd_ne hd)
      col_cross := fun j j' hjj' d => by
        simp only [TruthMines.SymmetricDesign81163.scaleMatrix, diffCount_scaleFinset]
        exact hS.col_cross j j' hjj' _ }

theorem IsOrder13OrbitMatrix.permLeftCols {S : Fin 6 → Fin 6 → Finset (ZMod 13)}
    (hS : IsOrder13OrbitMatrix S) (π : Equiv.Perm (Fin 3)) :
    IsOrder13OrbitMatrix (TruthMines.SymmetricDesign81163.permLeftCols S π) := by
  have hlt : ∀ j : Fin 6, j.val < 3 → (liftLeftPerm π j).val < 3 := by
    intro j hj
    dsimp [liftLeftPerm]
    rw [dite_pos' hj]
    exact (π ⟨j.val, hj⟩).isLt
  have hge : ∀ j : Fin 6, 3 ≤ j.val → liftLeftPerm π j = j := by
    intro j hj
    dsimp [liftLeftPerm]
    have hnot : ¬ j.val < 3 := by omega
    rw [dite_neg' hnot]
  refine
    { top_left_card := fun i j hi hj => hS.top_left_card i _ hi (hlt j hj)
      top_right_card := fun i j hi hj => by
        dsimp [TruthMines.SymmetricDesign81163.permLeftCols]
        rw [hge j hj]
        exact hS.top_right_card i j hi hj
      bot_left_card := fun i j hi hj => hS.bot_left_card i _ hi (hlt j hj)
      bot_right_row3 := by
        dsimp [TruthMines.SymmetricDesign81163.permLeftCols]
        rw [hge 3 (by decide), hge 4 (by decide), hge 5 (by decide)]
        exact hS.bot_right_row3
      bot_right_row4 := by
        dsimp [TruthMines.SymmetricDesign81163.permLeftCols]
        rw [hge 3 (by decide), hge 4 (by decide), hge 5 (by decide)]
        exact hS.bot_right_row4
      bot_right_row5 := by
        dsimp [TruthMines.SymmetricDesign81163.permLeftCols]
        rw [hge 3 (by decide), hge 4 (by decide), hge 5 (by decide)]
        exact hS.bot_right_row5
      row_self_top := fun i hi d hd => by
        dsimp [TruthMines.SymmetricDesign81163.permLeftCols]
        rw [Equiv.sum_comp (liftLeftPerm π) (fun j => diffCount (S i j) (S i j) d)]
        exact hS.row_self_top i hi d hd
      row_self_bot := fun i hi d hd => by
        dsimp [TruthMines.SymmetricDesign81163.permLeftCols]
        rw [Equiv.sum_comp (liftLeftPerm π) (fun j => diffCount (S i j) (S i j) d)]
        exact hS.row_self_bot i hi d hd
      row_cross := fun i i' hii' d => by
        dsimp [TruthMines.SymmetricDesign81163.permLeftCols]
        rw [Equiv.sum_comp (liftLeftPerm π) (fun j => diffCount (S i j) (S i' j) d)]
        exact hS.row_cross i i' hii' d
      col_self_left := fun j hj d hd => hS.col_self_left _ (hlt j hj) d hd
      col_self_right := fun j hj d hd => by
        dsimp [TruthMines.SymmetricDesign81163.permLeftCols]
        rw [hge j hj]
        exact hS.col_self_right j hj d hd
      col_cross := fun j j' hjj' d =>
        hS.col_cross _ _ (fun h => hjj' ((liftLeftPerm π).injective h)) d }

end OrbitMatrixSymmetries

section OrbitDecompositionHelpers

private theorem finset_card_three_enum {X : Type*} [DecidableEq X] {F : Finset X}
    (hF : F.card = 3) :
    ∃ f : Fin 3 → X, Function.Injective f ∧ F = {f 0, f 1, f 2} := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < F.card)
  have hc1 : (F.erase x₀).card = 2 := by
    rw [Finset.card_erase_of_mem hx₀]; omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.1 (by omega : 0 < (F.erase x₀).card)
  have hc2 : ((F.erase x₀).erase x₁).card = 1 := by
    rw [Finset.card_erase_of_mem hx₁]; omega
  obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.1 hc2
  have hx₁_ne₀ : x₁ ≠ x₀ := Finset.ne_of_mem_erase hx₁
  have hx₁_mem : x₁ ∈ F := Finset.mem_of_mem_erase hx₁
  have hx₂_in : x₂ ∈ (F.erase x₀).erase x₁ := by rw [hx₂]; exact Finset.mem_singleton_self x₂
  have hx₂_ne₁ : x₂ ≠ x₁ := Finset.ne_of_mem_erase hx₂_in
  have hx₂_in1 : x₂ ∈ F.erase x₀ := Finset.mem_of_mem_erase hx₂_in
  have hx₂_ne₀ : x₂ ≠ x₀ := Finset.ne_of_mem_erase hx₂_in1
  have hx₂_mem : x₂ ∈ F := Finset.mem_of_mem_erase hx₂_in1
  let f : Fin 3 → X := fun u =>
    if u.val = 0 then x₀ else if u.val = 1 then x₁ else x₂
  have hf0 : f 0 = x₀ := rfl
  have hf1 : f 1 = x₁ := rfl
  have hf2 : f 2 = x₂ := rfl
  have hinj : Function.Injective f := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ huv
    match u, v with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 2, 2 => rfl
    | 0, 1 => exact False.elim (hx₁_ne₀ huv.symm)
    | 1, 0 => exact False.elim (hx₁_ne₀ huv)
    | 0, 2 => exact False.elim (hx₂_ne₀ huv.symm)
    | 2, 0 => exact False.elim (hx₂_ne₀ huv)
    | 1, 2 => exact False.elim (hx₂_ne₁ huv.symm)
    | 2, 1 => exact False.elim (hx₂_ne₁ huv)
    | n + 3, _ => omega
    | _, m + 3 => omega
  refine ⟨f, hinj, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, hf0, hf1, hf2] at hz
    rcases hz with rfl | rfl | rfl
    · exact hx₀
    · exact hx₁_mem
    · exact hx₂_mem
  · rw [hF, hf0, hf1, hf2]
    have hnot0 : x₀ ∉ ({x₁, x₂} : Finset X) := by
      simp [hx₁_ne₀.symm, hx₂_ne₀.symm]
    have hnot1 : x₁ ∉ ({x₂} : Finset X) := by
      simp [hx₂_ne₁.symm]
    rw [Finset.card_insert_of_notMem hnot0, Finset.card_insert_of_notMem hnot1,
      Finset.card_singleton]

private theorem primeOrb_subset_of_inv {X : Type*} [DecidableEq X] {σ : Equiv.Perm X}
    {p : Nat} {S : Finset X} (hinv : ∀ x ∈ S, σ x ∈ S) {r : X} (hr : r ∈ S) :
    primeOrb σ p r ⊆ S := by
  have hpow_mem : ∀ k : Nat, (σ ^ k) r ∈ S := by
    intro k
    induction k with
    | zero => simpa using hr
    | succ k ih =>
        rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
        exact hinv _ ih
  intro y hy
  rcases Finset.mem_image.1 hy with ⟨k, _, rfl⟩
  exact hpow_mem k

private theorem sdiff_primeOrb13_inv {X : Type*} [DecidableEq X] {σ : Equiv.Perm X}
    (hpow : σ ^ 13 = 1) {S : Finset X} (hinv : ∀ x ∈ S, σ x ∈ S) (r : X) :
    ∀ y ∈ S \ primeOrb σ 13 r, σ y ∈ S \ primeOrb σ 13 r := by
  intro y hy
  rcases Finset.mem_sdiff.1 hy with ⟨hyS, hyNot⟩
  refine Finset.mem_sdiff.2 ⟨hinv y hyS, ?_⟩
  intro hσy
  have heq := primeOrb_eq_of_mem (by decide) hpow hσy
  apply hyNot
  rw [← heq]
  refine Finset.mem_image.2 ⟨12, Finset.mem_range.2 (by decide), ?_⟩
  have h13 : (σ ^ 12) (σ y) = (σ ^ 13) y := by
    change ((σ ^ 12) * σ) y = (σ ^ (12 + 1)) y
    rw [← pow_succ]
  rw [h13, hpow]
  rfl

private theorem three_orbits_of_card_thirtynine {X : Type*} [DecidableEq X] {σ : Equiv.Perm X}
    (hpow : σ ^ 13 = 1) {U : Finset X} (hU_card : U.card = 39)
    (hU_inv : ∀ x ∈ U, σ x ∈ U) (hU_mov : ∀ x ∈ U, σ x ≠ x) :
    ∃ r : Fin 3 → X,
      (∀ u, r u ∈ U) ∧
      (∀ u, (primeOrb σ 13 (r u)).card = 13) ∧
      (∀ u v, u ≠ v → Disjoint (primeOrb σ 13 (r u)) (primeOrb σ 13 (r v))) ∧
      U = primeOrb σ 13 (r 0) ∪ primeOrb σ 13 (r 1) ∪ primeOrb σ 13 (r 2) := by
  have hp13 : Nat.Prime 13 := by decide
  obtain ⟨r₀, hr₀⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
  let O₀ := primeOrb σ 13 r₀
  have hO₀_sub : O₀ ⊆ U := primeOrb_subset_of_inv hU_inv hr₀
  have hO₀_card : O₀.card = 13 := card_primeOrb_eq hp13 hpow (hU_mov r₀ hr₀)
  let U₁ := U \ O₀
  have hU₁_card : U₁.card = 26 := by
    dsimp [U₁]; rw [Finset.card_sdiff_of_subset hO₀_sub]; omega
  have hU₁_inv : ∀ y ∈ U₁, σ y ∈ U₁ := sdiff_primeOrb13_inv hpow hU_inv r₀
  obtain ⟨r₁, hr₁⟩ := Finset.card_pos.1 (by omega : 0 < U₁.card)
  have hr₁U : r₁ ∈ U := (Finset.mem_sdiff.1 hr₁).1
  let O₁ := primeOrb σ 13 r₁
  have hO₁_sub : O₁ ⊆ U₁ := primeOrb_subset_of_inv hU₁_inv hr₁
  have hO₁_card : O₁.card = 13 := card_primeOrb_eq hp13 hpow (hU_mov r₁ hr₁U)
  let U₂ := U₁ \ O₁
  have hU₂_card : U₂.card = 13 := by
    dsimp [U₂]; rw [Finset.card_sdiff_of_subset hO₁_sub]; omega
  have hU₂_inv : ∀ y ∈ U₂, σ y ∈ U₂ := sdiff_primeOrb13_inv hpow hU₁_inv r₁
  obtain ⟨r₂, hr₂⟩ := Finset.card_pos.1 (by omega : 0 < U₂.card)
  have hr₂U₁ : r₂ ∈ U₁ := (Finset.mem_sdiff.1 hr₂).1
  have hr₂U : r₂ ∈ U := (Finset.mem_sdiff.1 hr₂U₁).1
  let O₂ := primeOrb σ 13 r₂
  have hO₂_sub : O₂ ⊆ U₂ := primeOrb_subset_of_inv hU₂_inv hr₂
  have hO₂_card : O₂.card = 13 := card_primeOrb_eq hp13 hpow (hU_mov r₂ hr₂U)
  have hO₂_eq : O₂ = U₂ := Finset.eq_of_subset_of_card_le hO₂_sub (by omega)
  have hdisj01 : Disjoint O₀ O₁ := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    exact (Finset.mem_sdiff.1 (hO₁_sub hz1)).2 hz0
  have hdisj12 : Disjoint O₁ O₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact (Finset.mem_sdiff.1 (hO₂_sub hz2)).2 hz1
  have hdisj02 : Disjoint O₀ O₂ := by
    rw [Finset.disjoint_left]
    intro z hz0 hz2
    exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (hO₂_sub hz2)).1).2 hz0
  let r : Fin 3 → X := fun u =>
    if u.val = 0 then r₀ else if u.val = 1 then r₁ else r₂
  have hr_eq0 : r 0 = r₀ := rfl
  have hr_eq1 : r 1 = r₁ := rfl
  have hr_eq2 : r 2 = r₂ := rfl
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro ⟨u, hu⟩
    match u with
    | 0 => exact hr₀
    | 1 => exact hr₁U
    | 2 => exact hr₂U
    | n + 3 => omega
  · intro ⟨u, hu⟩
    match u with
    | 0 => exact hO₀_card
    | 1 => exact hO₁_card
    | 2 => exact hO₂_card
    | n + 3 => omega
  · intro ⟨u, hu⟩ ⟨v, hv⟩ huv
    match u, v with
    | 0, 0 => exact False.elim (huv rfl)
    | 1, 1 => exact False.elim (huv rfl)
    | 2, 2 => exact False.elim (huv rfl)
    | 0, 1 => exact hdisj01
    | 1, 0 => exact hdisj01.symm
    | 0, 2 => exact hdisj02
    | 2, 0 => exact hdisj02.symm
    | 1, 2 => exact hdisj12
    | 2, 1 => exact hdisj12.symm
    | n + 3, _ => omega
    | _, m + 3 => omega
  · rw [hr_eq0, hr_eq1, hr_eq2]
    change U = O₀ ∪ O₁ ∪ O₂
    rw [hO₂_eq]
    ext z
    simp only [U₂, U₁, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hzU
      by_cases h0 : z ∈ O₀
      · exact Or.inl (Or.inl h0)
      · by_cases h1 : z ∈ O₁
        · exact Or.inl (Or.inr h1)
        · exact Or.inr ⟨⟨hzU, h0⟩, h1⟩
    · rintro ((h0 | h1) | ⟨⟨hzU, _⟩, _⟩)
      · exact hO₀_sub h0
      · exact (Finset.mem_sdiff.1 (hO₁_sub h1)).1
      · exact hzU

/-- Parametrize a `13`-orbit of `σ` by `ZMod 13`. -/
def orbMap {X : Type*} (σ : Equiv.Perm X) (x : X) (t : ZMod 13) : X :=
  (σ ^ t.val) x

private theorem image_univ_orbMap {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) (x : X) :
    (Finset.univ : Finset (ZMod 13)).image (orbMap σ x) = primeOrb σ 13 x := by
  ext y
  simp only [orbMap, primeOrb, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.val, t.isLt, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(k : ZMod 13), ?_⟩
    have hval : ((k : ZMod 13)).val = k := Nat.mod_eq_of_lt hk
    rw [hval]

private theorem orbMap_injective {X : Type*} [DecidableEq X] {σ : Equiv.Perm X}
    (hpow : σ ^ 13 = 1) {x : X} (hmov : σ x ≠ x) :
    Function.Injective (orbMap σ x) := by
  have himg : ((Finset.univ : Finset (ZMod 13)).image (orbMap σ x)).card =
      (Finset.univ : Finset (ZMod 13)).card := by
    rw [image_univ_orbMap, card_primeOrb_eq (by decide) hpow hmov,
      Finset.card_univ, ZMod.card 13]
  have hinjOn := Finset.card_image_iff.1 himg
  intro a b hab
  exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab

private theorem pow_thirteen_mul_apply {X : Type*} {σ : Equiv.Perm X}
    (hpow : σ ^ 13 = 1) (x : X) : ∀ q : Nat, (σ ^ (13 * q)) x = x
  | 0 => rfl
  | q + 1 => by
      rw [Nat.mul_succ, pow_add, Equiv.Perm.coe_mul, Function.comp_apply,
        hpow, Equiv.Perm.coe_one, id_eq, pow_thirteen_mul_apply hpow x q]

private theorem orbMap_pow_add {X : Type*} {σ : Equiv.Perm X} (hpow : σ ^ 13 = 1)
    (x : X) (s t : ZMod 13) :
    (σ ^ s.val) (orbMap σ x t) = orbMap σ x (s + t) := by
  dsimp [orbMap]
  have h1 : (σ ^ s.val) ((σ ^ t.val) x) = (σ ^ (s.val + t.val)) x := by
    rw [pow_add]; rfl
  rw [h1, ZMod.val_add]
  have hdiv : (s.val + t.val) % 13 + 13 * ((s.val + t.val) / 13) = s.val + t.val := by
    rw [add_comm]; exact Nat.div_add_mod (s.val + t.val) 13
  conv_lhs => rw [← hdiv]
  rw [pow_add, Equiv.Perm.coe_mul, Function.comp_apply, pow_thirteen_mul_apply hpow x]

private theorem orbMap_pow_inv_sub {X : Type*} {σ : Equiv.Perm X} (hpow : σ ^ 13 = 1)
    (x : X) (s t : ZMod 13) :
    ((σ ^ s.val)⁻¹) (orbMap σ x t) = orbMap σ x (t - s) := by
  apply (σ ^ s.val).injective
  rw [perm_apply_inv, orbMap_pow_add hpow, add_sub_cancel]

end OrbitDecompositionHelpers

section BottomRightSizeNormalization

private theorem row_perm_430_fin :
    ∀ a b c : Fin 8,
      a.val + b.val + c.val = 7 →
      a.val * (a.val - 1) + b.val * (b.val - 1) + c.val * (c.val - 1) = 18 →
      (a.val = 4 ∧ b.val = 3 ∧ c.val = 0) ∨ (a.val = 4 ∧ b.val = 0 ∧ c.val = 3) ∨
        (a.val = 3 ∧ b.val = 4 ∧ c.val = 0) ∨ (a.val = 3 ∧ b.val = 0 ∧ c.val = 4) ∨
        (a.val = 0 ∧ b.val = 4 ∧ c.val = 3) ∨ (a.val = 0 ∧ b.val = 3 ∧ c.val = 4) := by
  decide

private theorem row_perm_430 {x y z : Nat} (h1 : x + y + z = 7)
    (h2 : x * (x - 1) + y * (y - 1) + z * (z - 1) = 18) :
    (x = 4 ∧ y = 3 ∧ z = 0) ∨ (x = 4 ∧ y = 0 ∧ z = 3) ∨
      (x = 3 ∧ y = 4 ∧ z = 0) ∨ (x = 3 ∧ y = 0 ∧ z = 4) ∨
      (x = 0 ∧ y = 4 ∧ z = 3) ∨ (x = 0 ∧ y = 3 ∧ z = 4) :=
  row_perm_430_fin ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨z, by omega⟩ h1 h2

private theorem mem_034_of_row_perm {x y z : Nat} (h1 : x + y + z = 7)
    (h2 : x * (x - 1) + y * (y - 1) + z * (z - 1) = 18) :
    (x = 0 ∨ x = 3 ∨ x = 4) ∧ (y = 0 ∨ y = 3 ∨ y = 4) ∧ (z = 0 ∨ z = 3 ∨ z = 4) := by
  rcases row_perm_430 h1 h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

private theorem sum_fin3_eq {f : Fin 3 → Nat} :
    (∑ j : Fin 3, f j) = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Nat.add_assoc]

private theorem normalize_bottom_right_sizes (M : Fin 3 → Fin 3 → Nat)
    (hrow : ∀ i : Fin 3, M i 0 + M i 1 + M i 2 = 7)
    (hcol : ∀ j : Fin 3, M 0 j + M 1 j + M 2 j = 7)
    (hquad : ∀ i : Fin 3,
      M i 0 * (M i 0 - 1) + M i 1 * (M i 1 - 1) + M i 2 * (M i 2 - 1) = 18) :
    ∃ (σ_row σ_col : Equiv.Perm (Fin 3)),
      (M (σ_row 0) (σ_col 0) = 4 ∧ M (σ_row 0) (σ_col 1) = 3 ∧ M (σ_row 0) (σ_col 2) = 0) ∧
      (M (σ_row 1) (σ_col 0) = 0 ∧ M (σ_row 1) (σ_col 1) = 4 ∧ M (σ_row 1) (σ_col 2) = 3) ∧
      (M (σ_row 2) (σ_col 0) = 3 ∧ M (σ_row 2) (σ_col 1) = 0 ∧ M (σ_row 2) (σ_col 2) = 4) := by
  let p304 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  let p043 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  have hcol0 : ∃ σ_col : Equiv.Perm (Fin 3),
      M 0 (σ_col 0) = 4 ∧ M 0 (σ_col 1) = 3 ∧ M 0 (σ_col 2) = 0 := by
    rcases row_perm_430 (hrow 0) (hquad 0) with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact ⟨1, h0, h1, h2⟩
    · refine ⟨Equiv.swap 1 2, ?_, ?_, ?_⟩
      · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from by decide]; exact h0
      · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 from by decide]; exact h2
      · rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 from by decide]; exact h1
    · refine ⟨Equiv.swap 0 1, ?_, ?_, ?_⟩
      · rw [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 from by decide]; exact h1
      · rw [show (Equiv.swap (0 : Fin 3) 1) 1 = 0 from by decide]; exact h0
      · rw [show (Equiv.swap (0 : Fin 3) 1) 2 = 2 from by decide]; exact h2
    · refine ⟨p304, ?_, ?_, ?_⟩
      · rw [show p304 0 = 2 from by decide]; exact h2
      · rw [show p304 1 = 0 from by decide]; exact h0
      · rw [show p304 2 = 1 from by decide]; exact h1
    · refine ⟨p043, ?_, ?_, ?_⟩
      · rw [show p043 0 = 1 from by decide]; exact h1
      · rw [show p043 1 = 2 from by decide]; exact h2
      · rw [show p043 2 = 0 from by decide]; exact h0
    · refine ⟨Equiv.swap 0 2, ?_, ?_, ?_⟩
      · rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 from by decide]; exact h2
      · rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 from by decide]; exact h1
      · rw [show (Equiv.swap (0 : Fin 3) 2) 2 = 0 from by decide]; exact h0
  obtain ⟨σ_col, hc0, hc1, hc2⟩ := hcol0
  let N : Fin 3 → Fin 3 → Nat := fun i j => M i (σ_col j)
  have hN_row : ∀ i : Fin 3, N i 0 + N i 1 + N i 2 = 7 := by
    intro i
    rw [← sum_fin3_eq (f := fun j => N i j)]
    dsimp [N]
    rw [Equiv.sum_comp σ_col (fun j => M i j), sum_fin3_eq]
    exact hrow i
  have hN_quad : ∀ i : Fin 3,
      N i 0 * (N i 0 - 1) + N i 1 * (N i 1 - 1) + N i 2 * (N i 2 - 1) = 18 := by
    intro i
    rw [← sum_fin3_eq (f := fun j => N i j * (N i j - 1))]
    dsimp [N]
    rw [Equiv.sum_comp σ_col (fun j => M i j * (M i j - 1)), sum_fin3_eq]
    exact hquad i
  have hN_col : ∀ j : Fin 3, N 0 j + N 1 j + N 2 j = 7 := fun j => hcol (σ_col j)
  have hN0 : N 0 0 = 4 ∧ N 0 1 = 3 ∧ N 0 2 = 0 := ⟨hc0, hc1, hc2⟩
  have hmem1 := mem_034_of_row_perm (hN_row 1) (hN_quad 1)
  have hmem2 := mem_034_of_row_perm (hN_row 2) (hN_quad 2)
  have hcol0_sum := hN_col 0
  have hcol1_sum := hN_col 1
  have hcol2_sum := hN_col 2
  have h10_cases : (N 1 0 = 0 ∧ N 2 0 = 3) ∨ (N 1 0 = 3 ∧ N 2 0 = 0) := by omega
  rcases h10_cases with ⟨h10, h20⟩ | ⟨h10, h20⟩
  · have h11_12 : N 1 1 = 4 ∧ N 1 2 = 3 := by
      rcases row_perm_430 (hN_row 1) (hN_quad 1) with
        ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, h11, h12⟩ | ⟨_, h11, h12⟩ <;>
        omega
    have h21_22 : N 2 1 = 0 ∧ N 2 2 = 4 := by omega
    refine ⟨(1 : Equiv.Perm (Fin 3)), σ_col, ⟨hc0, hc1, hc2⟩, ⟨h10, h11_12.1, h11_12.2⟩,
      ⟨h20, h21_22.1, h21_22.2⟩⟩
  · have h21_22 : N 2 1 = 4 ∧ N 2 2 = 3 := by
      rcases row_perm_430 (hN_row 2) (hN_quad 2) with
        ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, h21, h22⟩ | ⟨_, h21, h22⟩ <;>
        omega
    have h11_12 : N 1 1 = 0 ∧ N 1 2 = 4 := by omega
    let sw12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hsw0 : sw12 0 = 0 := by decide
    have hsw1 : sw12 1 = 2 := by decide
    have hsw2 : sw12 2 = 1 := by decide
    refine ⟨sw12, σ_col, ?_, ?_, ?_⟩
    · rw [hsw0]; exact ⟨hc0, hc1, hc2⟩
    · rw [hsw1]; exact ⟨h20, h21_22.1, h21_22.2⟩
    · rw [hsw2]; exact ⟨h10, h11_12.1, h11_12.2⟩

end BottomRightSizeNormalization

section SixOrbitDecomposition

private theorem sum_nonzero_diffCount_self (A : Finset (ZMod 13)) :
    (∑ d ∈ (Finset.univ : Finset (ZMod 13)).erase 0, diffCount A A d) =
      A.card * (A.card - 1) := by
  have h1 : ∀ d : ZMod 13,
      diffCount A A d = ∑ a ∈ A, (if a - d ∈ A then (1 : Nat) else 0) := by
    intro d
    unfold diffCount
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl (fun d _ => h1 d), Finset.sum_comm]
  have h2 : ∀ a ∈ A,
      (∑ d ∈ (Finset.univ : Finset (ZMod 13)).erase 0,
        (if a - d ∈ A then (1 : Nat) else 0)) = A.card - 1 := by
    intro a ha
    rw [← Finset.card_filter]
    have himg :
        (((Finset.univ : Finset (ZMod 13)).erase 0).filter (fun d => a - d ∈ A)).image
          (fun d => a - d) = A.erase a := by
      ext b
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true]
      constructor
      · rintro ⟨d, ⟨hd0, hmem⟩, rfl⟩
        refine ⟨?_, hmem⟩
        intro heq
        exact hd0 (sub_eq_self.1 heq)
      · rintro ⟨hne, hbA⟩
        refine ⟨a - b, ⟨?_, ?_⟩, sub_sub_cancel a b⟩
        · intro h0
          exact hne (sub_eq_zero.1 h0).symm
        · simpa [sub_sub_cancel] using hbA
    have hinj : Function.Injective (fun d : ZMod 13 => a - d) := by
      intro d₁ d₂ h
      have h' := congrArg (fun z => a - z) h
      simpa [sub_sub_cancel] using h'
    rw [← Finset.card_image_of_injective _ hinj, himg, Finset.card_erase_of_mem ha]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Nat.nsmul_eq_mul]

private theorem sum_fin6_split {f : Fin 6 → Nat} :
    (∑ j : Fin 6, f j) = (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) := by
  have huniv : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  omega

private theorem card_union_four_disjoint {X : Type*} [DecidableEq X]
    {A B C D : Finset X}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    (A ∪ B ∪ C ∪ D).card = A.card + B.card + C.card + D.card := by
  have hABC_D : Disjoint (A ∪ B ∪ C) D := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨hAD, hBD⟩, hCD⟩
  have hAB_C : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_union_left]
    exact ⟨hAC, hBC⟩
  rw [Finset.card_union_of_disjoint hABC_D, Finset.card_union_of_disjoint hAB_C,
    Finset.card_union_of_disjoint hAB]

/-- Generic decomposition of an `81`-element set `X` under `σ : Equiv.Perm X` (`σ ^ 13 = 1`)
with `3` fixed elements `F` and three `σ`-invariant `16`-subsets `L 0, L 1, L 2` pairwise
intersecting in `F`. -/
private theorem six_orbit_decomposition {X : Type*} [Fintype X] [DecidableEq X]
    (hcardX : Fintype.card X = 81)
    {σ : Equiv.Perm X} (hpow : σ ^ 13 = 1)
    {F : Finset X} (hF_iff : ∀ x, x ∈ F ↔ σ x = x) (hF_card : F.card = 3)
    (L : Fin 3 → Finset X)
    (hL_card : ∀ u, (L u).card = 16)
    (hL_sub : ∀ u, F ⊆ L u)
    (hL_inv : ∀ u, ∀ x ∈ L u, σ x ∈ L u)
    (hL_inter : ∀ u v, u ≠ v → (L u ∩ L v).card = 3) :
    ∃ (rLeft rRight : Fin 3 → X),
      (∀ u, σ (rLeft u) ≠ rLeft u) ∧
      (∀ u, σ (rRight u) ≠ rRight u) ∧
      (∀ u, primeOrb σ 13 (rLeft u) = L u \ F) ∧
      (∀ τ : Equiv.Perm (Fin 3),
        let rep : Fin 6 → X := fun j =>
          if hj : j.val < 3 then rLeft ⟨j.val, hj⟩
          else rRight (τ ⟨j.val - 3, by omega⟩)
        (∀ j, σ (rep j) ≠ rep j) ∧
        (∀ j, Disjoint (primeOrb σ 13 (rep j)) F) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (primeOrb σ 13 (rep j₁)) (primeOrb σ 13 (rep j₂))) ∧
        (∀ u : Fin 3, L u = F ∪ primeOrb σ 13 (rep ⟨u.val, by omega⟩)) ∧
        (∀ T : Finset X,
          T.card = (T ∩ F).card + ∑ j : Fin 6, (T ∩ primeOrb σ 13 (rep j)).card)) := by
  have hp13 : Nat.Prime 13 := by decide
  have hLF_card : ∀ u : Fin 3, (L u \ F).card = 13 := by
    intro u
    rw [Finset.card_sdiff_of_subset (hL_sub u), hL_card u, hF_card]
  have hLF_mov : ∀ u : Fin 3, ∀ x ∈ L u \ F, σ x ≠ x := by
    intro u x hx hfix
    have hxF : x ∈ F := by
      exact (hF_iff x).2 hfix
    exact (Finset.mem_sdiff.1 hx).2 hxF
  have hLF_inv : ∀ u : Fin 3, ∀ x ∈ L u \ F, σ x ∈ L u \ F := by
    intro u x hx
    rcases Finset.mem_sdiff.1 hx with ⟨hxL, hxNotF⟩
    refine Finset.mem_sdiff.2 ⟨hL_inv u x hxL, ?_⟩
    intro hσF
    have hfix : σ (σ x) = σ x := (hF_iff (σ x)).1 hσF
    exact hxNotF ((hF_iff x).2 (σ.injective hfix))
  have hexL : ∀ u : Fin 3, ∃ r : X, r ∈ L u \ F ∧ primeOrb σ 13 r = L u \ F := by
    intro u
    obtain ⟨r, hr⟩ := Finset.card_pos.1 (by rw [hLF_card u]; decide)
    have hsub : primeOrb σ 13 r ⊆ L u \ F := primeOrb_subset_of_inv (hLF_inv u) hr
    have hcard : (primeOrb σ 13 r).card = 13 := card_primeOrb_eq hp13 hpow (hLF_mov u r hr)
    exact ⟨r, hr, Finset.eq_of_subset_of_card_le hsub (by rw [hLF_card u, hcard])⟩
  obtain ⟨r0, hr0_mem, hr0_eq⟩ := hexL 0
  obtain ⟨r1, hr1_mem, hr1_eq⟩ := hexL 1
  obtain ⟨r2, hr2_mem, hr2_eq⟩ := hexL 2
  let rLeft : Fin 3 → X := fun u =>
    if u.val = 0 then r0 else if u.val = 1 then r1 else r2
  have hrLeft_mem : ∀ u : Fin 3, rLeft u ∈ L u \ F := by
    intro ⟨u, hu⟩
    match u with
    | 0 => exact hr0_mem
    | 1 => exact hr1_mem
    | 2 => exact hr2_mem
    | _ + 3 => omega
  have hrLeft_orb : ∀ u : Fin 3, primeOrb σ 13 (rLeft u) = L u \ F := by
    intro ⟨u, hu⟩
    match u with
    | 0 => exact hr0_eq
    | 1 => exact hr1_eq
    | 2 => exact hr2_eq
    | _ + 3 => omega
  have hrLeft_mov : ∀ u : Fin 3, σ (rLeft u) ≠ rLeft u :=
    fun u => hLF_mov u (rLeft u) (hrLeft_mem u)
  have hLF_disj : ∀ u v : Fin 3, u ≠ v → Disjoint (L u \ F) (L v \ F) := by
    intro u v huv
    have hinter_eq : L u ∩ L v = F := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.subset_inter (hL_sub u) (hL_sub v)
      · rw [hL_inter u v huv, hF_card]
    rw [Finset.disjoint_left]
    intro x hxu hxv
    have hxF : x ∈ F := by
      rw [← hinter_eq]
      exact Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hxu).1, (Finset.mem_sdiff.1 hxv).1⟩
    exact (Finset.mem_sdiff.1 hxu).2 hxF
  have hF_disj_LF : ∀ u : Fin 3, Disjoint F (L u \ F) := fun _ => disjoint_sdiff_self_right
  let W := F ∪ (L 0 \ F) ∪ (L 1 \ F) ∪ (L 2 \ F)
  have hW_card : W.card = 42 := by
    dsimp [W]
    rw [card_union_four_disjoint (hF_disj_LF 0) (hF_disj_LF 1) (hF_disj_LF 2)
      (hLF_disj 0 1 (by decide)) (hLF_disj 0 2 (by decide)) (hLF_disj 1 2 (by decide)),
      hF_card, hLF_card 0, hLF_card 1, hLF_card 2]
  let U := (Finset.univ : Finset X) \ W
  have hU_card : U.card = 39 := by
    dsimp [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ, hcardX, hW_card]
  have hU_mov : ∀ x ∈ U, σ x ≠ x := by
    intro x hx hfix
    have hxF : x ∈ F := by
      exact (hF_iff x).2 hfix
    have hxW : x ∈ W := by
      dsimp [W]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hxF))
    exact (Finset.mem_sdiff.1 hx).2 hxW
  have hU_inv : ∀ x ∈ U, σ x ∈ U := by
    intro x hx
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
    intro hσW
    have hnot : x ∉ W := (Finset.mem_sdiff.1 hx).2
    apply hnot
    dsimp [W] at hσW ⊢
    simp only [Finset.mem_union] at hσW ⊢
    rcases hσW with ((hF0 | h0) | h1) | h2
    · left; left; left
      exact (hF_iff x).2 (σ.injective ((hF_iff (σ x)).1 hF0))
    · left; left; right
      rw [← hrLeft_orb 0] at h0 ⊢
      have heq := primeOrb_eq_of_mem (by decide) hpow h0
      rw [← heq]
      refine Finset.mem_image.2 ⟨12, Finset.mem_range.2 (by decide), ?_⟩
      have h13 : (σ ^ 12) (σ x) = (σ ^ 13) x := by
        change ((σ ^ 12) * σ) x = (σ ^ (12 + 1)) x
        rw [← pow_succ]
      rw [h13, hpow]; rfl
    · left; right
      rw [← hrLeft_orb 1] at h1 ⊢
      have heq := primeOrb_eq_of_mem (by decide) hpow h1
      rw [← heq]
      refine Finset.mem_image.2 ⟨12, Finset.mem_range.2 (by decide), ?_⟩
      have h13 : (σ ^ 12) (σ x) = (σ ^ 13) x := by
        change ((σ ^ 12) * σ) x = (σ ^ (12 + 1)) x
        rw [← pow_succ]
      rw [h13, hpow]; rfl
    · right
      rw [← hrLeft_orb 2] at h2 ⊢
      have heq := primeOrb_eq_of_mem (by decide) hpow h2
      rw [← heq]
      refine Finset.mem_image.2 ⟨12, Finset.mem_range.2 (by decide), ?_⟩
      have h13 : (σ ^ 12) (σ x) = (σ ^ 13) x := by
        change ((σ ^ 12) * σ) x = (σ ^ (12 + 1)) x
        rw [← pow_succ]
      rw [h13, hpow]; rfl
  obtain ⟨rRight, hrRight_mem, _, hrRight_disj, hU_eq⟩ :=
    three_orbits_of_card_thirtynine hpow hU_card hU_inv hU_mov
  have hrRight_sub : ∀ u : Fin 3, primeOrb σ 13 (rRight u) ⊆ U :=
    fun u => primeOrb_subset_of_inv hU_inv (hrRight_mem u)
  have hrRight_mov : ∀ u : Fin 3, σ (rRight u) ≠ rRight u :=
    fun u => hU_mov (rRight u) (hrRight_mem u)
  refine ⟨rLeft, rRight, hrLeft_mov, hrRight_mov, hrLeft_orb, ?_⟩
  intro τ
  let rep : Fin 6 → X := fun j =>
    if hj : j.val < 3 then rLeft ⟨j.val, hj⟩
    else rRight (τ ⟨j.val - 3, by omega⟩)
  have hrep_mov : ∀ j : Fin 6, σ (rep j) ≠ rep j := by
    intro j
    dsimp [rep]
    by_cases hj : j.val < 3
    · rw [dite_pos' hj]; exact hrLeft_mov _
    · rw [dite_neg' hj]; exact hrRight_mov _
  have hrep_disj_F : ∀ j : Fin 6, Disjoint (primeOrb σ 13 (rep j)) F := by
    intro j
    dsimp [rep]
    by_cases hj : j.val < 3
    · rw [dite_pos' hj, hrLeft_orb]; exact disjoint_sdiff_self_left
    · rw [dite_neg' hj]
      rw [Finset.disjoint_left]
      intro x hx hxF
      have hxU : x ∈ U := hrRight_sub _ hx
      have hxW : x ∈ W :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hxF))
      exact (Finset.mem_sdiff.1 hxU).2 hxW
  have hrep_disj : ∀ j₁ j₂ : Fin 6, j₁ ≠ j₂ →
      Disjoint (primeOrb σ 13 (rep j₁)) (primeOrb σ 13 (rep j₂)) := by
    intro j₁ j₂ hne
    dsimp [rep]
    by_cases h1 : j₁.val < 3 <;> by_cases h2 : j₂.val < 3
    · rw [dite_pos' h1, dite_pos' h2, hrLeft_orb, hrLeft_orb]
      apply hLF_disj
      intro heq
      apply hne
      have hv : j₁.val = j₂.val := congrArg (Fin.val : Fin 3 → Nat) heq
      exact Fin.ext hv
    · rw [dite_pos' h1, dite_neg' h2, hrLeft_orb]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxU : x ∈ U := hrRight_sub _ hx2
      have hxW : x ∈ W := by
        dsimp [W]
        rcases j₁ with ⟨v1, hv1⟩
        match v1 with
        | 0 => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx1))
        | 1 => exact Finset.mem_union_left _ (Finset.mem_union_right _ hx1)
        | 2 => exact Finset.mem_union_right _ hx1
        | _ + 3 => simp at h1
      exact (Finset.mem_sdiff.1 hxU).2 hxW
    · rw [dite_neg' h1, dite_pos' h2, hrLeft_orb]
      rw [Finset.disjoint_right]
      intro x hx2 hx1
      have hxU : x ∈ U := hrRight_sub _ hx1
      have hxW : x ∈ W := by
        dsimp [W]
        rcases j₂ with ⟨v2, hv2⟩
        match v2 with
        | 0 => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx2))
        | 1 => exact Finset.mem_union_left _ (Finset.mem_union_right _ hx2)
        | 2 => exact Finset.mem_union_right _ hx2
        | _ + 3 => simp at h2
      exact (Finset.mem_sdiff.1 hxU).2 hxW
    · rw [dite_neg' h1, dite_neg' h2]
      apply hrRight_disj
      intro heq
      have heq' := τ.injective heq
      have hv : j₁.val - 3 = j₂.val - 3 := congrArg Fin.val heq'
      exact hne (Fin.ext (by omega))
  have hrep_lt : ∀ (j : Fin 6) (hj : j.val < 3), rep j = rLeft ⟨j.val, hj⟩ :=
    fun j hj => dite_pos' hj _ _
  have hrep_ge : ∀ (j : Fin 6) (hj : ¬ j.val < 3),
      rep j = rRight (τ ⟨j.val - 3, by omega⟩) :=
    fun j hj => dite_neg' hj _ _
  have hrep_L : ∀ u : Fin 3, L u = F ∪ primeOrb σ 13 (rep ⟨u.val, by omega⟩) := by
    intro u
    rw [hrep_lt ⟨u.val, by omega⟩ u.isLt,
      show (⟨u.val, u.isLt⟩ : Fin 3) = u from Fin.ext rfl, hrLeft_orb u,
      Finset.union_sdiff_of_subset (hL_sub u)]
  have huniv_cover : ∀ x : X,
      x ∈ F ∨ ∃ j : Fin 6, x ∈ primeOrb σ 13 (rep j) := by
    intro x
    by_cases hxW : x ∈ W
    · dsimp [W] at hxW
      simp only [Finset.mem_union] at hxW
      rcases hxW with ((hxF | hx0) | hx1) | hx2
      · exact Or.inl hxF
      · right; refine ⟨0, ?_⟩
        rw [hrep_lt 0 (by decide)]
        change x ∈ primeOrb σ 13 (rLeft 0)
        rw [hrLeft_orb 0]; exact hx0
      · right; refine ⟨1, ?_⟩
        rw [hrep_lt 1 (by decide)]
        change x ∈ primeOrb σ 13 (rLeft 1)
        rw [hrLeft_orb 1]; exact hx1
      · right; refine ⟨2, ?_⟩
        rw [hrep_lt 2 (by decide)]
        change x ∈ primeOrb σ 13 (rLeft 2)
        rw [hrLeft_orb 2]; exact hx2
    · right
      have hxU : x ∈ U := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxW⟩
      rw [hU_eq] at hxU
      simp only [Finset.mem_union] at hxU
      have hcov_r : ∀ w : Fin 3, x ∈ primeOrb σ 13 (rRight w) →
          ∃ j : Fin 6, x ∈ primeOrb σ 13 (rep j) := by
        intro w hxw
        let u := τ.symm w
        let j : Fin 6 := ⟨u.val + 3, by omega⟩
        have hnot : ¬ j.val < 3 := by dsimp [j]; omega
        refine ⟨j, ?_⟩
        rw [hrep_ge j hnot]
        have hsub : (⟨j.val - 3, by omega⟩ : Fin 3) = u := Fin.ext (by dsimp [j]; omega)
        rw [hsub, Equiv.apply_symm_apply]
        exact hxw
      rcases hxU with (hx0 | hx1) | hx2
      · exact hcov_r 0 hx0
      · exact hcov_r 1 hx1
      · exact hcov_r 2 hx2
  refine ⟨hrep_mov, hrep_disj_F, hrep_disj, hrep_L, ?_⟩
  intro T
  have hbiUnion_disj :
      Disjoint (T ∩ F) ((Finset.univ : Finset (Fin 6)).biUnion
        (fun j => T ∩ primeOrb σ 13 (rep j))) := by
    rw [Finset.disjoint_left]
    intro x hxF hxB
    rcases Finset.mem_biUnion.1 hxB with ⟨j, _, hxj⟩
    exact Finset.disjoint_left.1 (hrep_disj_F j) (Finset.mem_inter.1 hxj).2
      (Finset.mem_inter.1 hxF).2
  have hT_eq :
      T = (T ∩ F) ∪ (Finset.univ : Finset (Fin 6)).biUnion
        (fun j => T ∩ primeOrb σ 13 (rep j)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hxT
      rcases huniv_cover x with hxF | ⟨j, hxj⟩
      · exact Or.inl ⟨hxT, hxF⟩
      · exact Or.inr ⟨j, hxT, hxj⟩
    · rintro (⟨hxT, _⟩ | ⟨_, hxT, _⟩) <;> exact hxT
  conv_lhs => rw [hT_eq]
  rw [Finset.card_union_of_disjoint hbiUnion_disj, Finset.card_biUnion]
  intro j₁ _ j₂ _ hne
  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hrep_disj j₁ j₂ hne)

end SixOrbitDecomposition

section OrbitMatrixExtraction

private theorem pow_mem_inc_iff {V B : Type*} [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B] {D : Triplane81163 V B}
    (α : DesignAutomorphism D) (k : Nat) (x : V) (b : B) :
    x ∈ D.inc ((α.blockPerm ^ k) b) ↔ ((α.pointPerm ^ k)⁻¹) x ∈ D.inc b := by
  have hp : (α ^ k).pointPerm = α.pointPerm ^ k := (DesignAutomorphism.pointHom D).map_pow α k
  have hb : (α ^ k).blockPerm = α.blockPerm ^ k := (DesignAutomorphism.blockHom D).map_pow α k
  have h := (α ^ k).mem_iff (((α.pointPerm ^ k)⁻¹) x) b
  rw [hp, hb, perm_apply_inv] at h
  exact h

private theorem fix_pow_apply {X : Type*} {σ : Equiv.Perm X} {x : X} (hx : σ x = x) :
    ∀ k : Nat, (σ ^ k) x = x
  | 0 => rfl
  | k + 1 => by
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, fix_pow_apply hx k, hx]

/-- Every order-`13` automorphism of a symmetric `2-(81, 16, 3)` design induces a `6 × 6`
`ZMod 13` subset matrix satisfying `IsOrder13OrbitMatrix`. -/
theorem exists_order13OrbitMatrix_of_order_thirteen
    {V B : Type*} [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]
    (D : Triplane81163 V B) (α : DesignAutomorphism D) (hord : orderOf α = 13) :
    ∃ S : Fin 6 → Fin 6 → Finset (ZMod 13), IsOrder13OrbitMatrix S := by
  have hα13 : α ^ 13 = 1 := by rw [← hord]; exact pow_orderOf_eq_one α
  have hp13 : α.pointPerm ^ 13 = 1 := by
    change (DesignAutomorphism.pointHom D) α ^ 13 = 1
    rw [← (DesignAutomorphism.pointHom D).map_pow, hα13, map_one]
  have hb13 : α.blockPerm ^ 13 = 1 := by
    change (DesignAutomorphism.blockHom D) α ^ 13 = 1
    rw [← (DesignAutomorphism.blockHom D).map_pow, hα13, map_one]
  obtain ⟨hfp3, hfb3, hfix_sub⟩ := card_fixedPoints_eq_three_of_order_thirteen D α hord
  obtain ⟨P, hP_inj, hP_eq⟩ := finset_card_three_enum hfp3
  obtain ⟨FB, hFB_inj, hFB_eq⟩ := finset_card_three_enum hfb3
  have hP_mem : ∀ u : Fin 3, P u ∈ α.fixedPoints := by
    intro ⟨u, hu⟩
    rw [hP_eq]
    match u with
    | 0 => exact Finset.mem_insert_self _ _
    | 1 => exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    | 2 => exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    | _ + 3 => omega
  have hFB_mem : ∀ u : Fin 3, FB u ∈ α.fixedBlocks := by
    intro ⟨u, hu⟩
    rw [hFB_eq]
    match u with
    | 0 => exact Finset.mem_insert_self _ _
    | 1 => exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    | 2 => exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    | _ + 3 => omega
  have hFB_inv : ∀ u : Fin 3, ∀ x ∈ D.inc (FB u), α.pointPerm x ∈ D.inc (FB u) := by
    intro u x hx
    rw [α.apply_mem_inc_iff]
    have hfix : α.blockPerm (FB u) = FB u := (α.mem_fixedBlocks (FB u)).1 (hFB_mem u)
    have hinv : α.blockPerm⁻¹ (FB u) = FB u :=
      α.blockPerm.injective (by rw [perm_apply_inv, hfix])
    simpa [hinv] using hx
  have hP_sub : ∀ u : Fin 3, α.fixedBlocks ⊆ D.blocksThrough (P u) := by
    intro u b hb
    rw [D.mem_blocksThrough]
    exact hfix_sub b hb (hP_mem u)
  have hP_inv : ∀ u : Fin 3, ∀ b ∈ D.blocksThrough (P u), α.blockPerm b ∈ D.blocksThrough (P u) := by
    intro u b hb
    rw [D.mem_blocksThrough] at hb ⊢
    have hfix : α.pointPerm (P u) = P u := (α.mem_fixedPoints (P u)).1 (hP_mem u)
    have hiff := α.mem_iff (P u) b
    rw [hfix] at hiff
    exact hiff.2 hb
  have hP_inter : ∀ u v : Fin 3, u ≠ v →
      (D.blocksThrough (P u) ∩ D.blocksThrough (P v)).card = 3 := by
    intro u v huv
    have hflt :
        D.blocksThrough (P u) ∩ D.blocksThrough (P v) =
          Finset.univ.filter (fun b : B => P u ∈ D.inc b ∧ P v ∈ D.inc b) := by
      ext b; simp [SymmetricDesign.blocksThrough]
    rw [hflt]
    exact D.codegree_card (P u) (P v) (fun h => huv (hP_inj h))
  obtain ⟨pLeft, pRight, _, _, hpLeft_orb, hp_decomp⟩ :=
    six_orbit_decomposition D.card_points hp13 α.mem_fixedPoints hfp3
      (fun u => D.inc (FB u)) (fun u => D.block_card (FB u))
      (fun u => hfix_sub (FB u) (hFB_mem u)) hFB_inv
      (fun u v huv => D.inter_card (FB u) (FB v) (fun h => huv (hFB_inj h)))
  obtain ⟨bTop, bBot, _, _, hbTop_orb, hb_decomp⟩ :=
    six_orbit_decomposition D.card_blocks hb13 α.mem_fixedBlocks hfb3
      (fun u => D.blocksThrough (P u)) (fun u => D.point_degree_sixteen (P u))
      hP_sub hP_inv hP_inter
  -- Uniform orbit matrix constructor parametrized by bottom-row and right-column permutations
  let mkP (τ_col : Equiv.Perm (Fin 3)) : Fin 6 → V := fun j =>
    if hj : j.val < 3 then pLeft ⟨j.val, hj⟩ else pRight (τ_col ⟨j.val - 3, by omega⟩)
  let mkB (τ_row : Equiv.Perm (Fin 3)) : Fin 6 → B := fun i =>
    if hi : i.val < 3 then bTop ⟨i.val, hi⟩ else bBot (τ_row ⟨i.val - 3, by omega⟩)
  let mkS (τ_row τ_col : Equiv.Perm (Fin 3)) : Fin 6 → Fin 6 → Finset (ZMod 13) := fun i j =>
    Finset.univ.filter (fun t : ZMod 13 => orbMap α.pointPerm (mkP τ_col j) t ∈ D.inc (mkB τ_row i))
  have horb_inc_iff : ∀ (p : V) (b : B) (s t : ZMod 13),
      orbMap α.pointPerm p t ∈ D.inc (orbMap α.blockPerm b s) ↔
        orbMap α.pointPerm p (t - s) ∈ D.inc b := by
    intro p b s t
    dsimp [orbMap]
    rw [pow_mem_inc_iff]
    change ((α.pointPerm ^ s.val)⁻¹) (orbMap α.pointPerm p t) ∈ D.inc b ↔
      orbMap α.pointPerm p (t - s) ∈ D.inc b
    rw [orbMap_pow_inv_sub hp13]
  -- Fixed points in `D.inc (orbMap α.blockPerm (mkB τ_row i) s)`
  have hfix_in_blk : ∀ (τ_row : Equiv.Perm (Fin 3)) (i : Fin 6) (s : ZMod 13),
      D.inc (orbMap α.blockPerm (mkB τ_row i) s) ∩ α.fixedPoints =
        if hi : i.val < 3 then {P ⟨i.val, hi⟩} else ∅ := by
    intro τ_row i s
    obtain ⟨hb_mov, hb_disjF, hb_disj, _, _⟩ := hb_decomp τ_row
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hx_inc, hx_fix⟩
      have hx_eq : ((α.pointPerm ^ s.val)⁻¹) x = x := by
        apply (α.pointPerm ^ s.val).injective
        rw [perm_apply_inv, fix_pow_apply ((α.mem_fixedPoints x).1 hx_fix)]
      have hx0 : x ∈ D.inc (mkB τ_row i) := by
        dsimp [orbMap] at hx_inc
        rw [pow_mem_inc_iff, hx_eq] at hx_inc
        exact hx_inc
      rw [hP_eq] at hx_fix
      have hex_u : ∃ u : Fin 3, x = P u := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_fix
        rcases hx_fix with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      obtain ⟨u, rfl⟩ := hex_u
      have hb_notF : mkB τ_row i ∉ α.fixedBlocks := by
        intro hmem
        exact Finset.disjoint_left.1 (hb_disjF i)
          (mem_primeOrb_self α.blockPerm (by decide) _) hmem
      have hb_in_orb_u : mkB τ_row i ∈ primeOrb α.blockPerm 13 (mkB τ_row ⟨u.val, by omega⟩) := by
        have h1 : mkB τ_row ⟨u.val, by omega⟩ = bTop u := by
          change dite _ _ _ = bTop u
          rw [dite_pos' u.isLt]
        rw [h1, hbTop_orb u]
        exact Finset.mem_sdiff.2 ⟨(D.mem_blocksThrough (P u) _).2 hx0, hb_notF⟩
      have hi_eq_u : i = ⟨u.val, by omega⟩ := by
        by_contra hne
        exact Finset.disjoint_left.1 (hb_disj i ⟨u.val, by omega⟩ hne)
          (mem_primeOrb_self α.blockPerm (by decide) _) hb_in_orb_u
      subst hi_eq_u
      rw [dite_pos' u.isLt]
      exact Finset.mem_singleton_self (P u)
    · intro hmem
      by_cases hi : i.val < 3
      · rw [dite_pos' hi, Finset.mem_singleton] at hmem
        subst hmem
        refine ⟨?_, hP_mem ⟨i.val, hi⟩⟩
        dsimp [orbMap]
        rw [pow_mem_inc_iff]
        have hx_eq : ((α.pointPerm ^ s.val)⁻¹) (P ⟨i.val, hi⟩) = P ⟨i.val, hi⟩ := by
          apply (α.pointPerm ^ s.val).injective
          rw [perm_apply_inv,
            fix_pow_apply ((α.mem_fixedPoints _).1 (hP_mem ⟨i.val, hi⟩))]
        rw [hx_eq]
        have hb_eq : mkB τ_row i = bTop ⟨i.val, hi⟩ := dite_pos' hi _ _
        rw [hb_eq]
        have hmem_top : bTop ⟨i.val, hi⟩ ∈ D.blocksThrough (P ⟨i.val, hi⟩) \ α.fixedBlocks := by
          rw [← hbTop_orb]; exact mem_primeOrb_self α.blockPerm (by decide) _
        exact (D.mem_blocksThrough _ _).1 (Finset.mem_sdiff.1 hmem_top).1
      · rw [dite_neg' hi] at hmem
        exact False.elim (Finset.notMem_empty x hmem)
  -- Fixed blocks in `D.blocksThrough (orbMap α.pointPerm (mkP τ_col j) t)`
  have hfix_in_pt : ∀ (τ_col : Equiv.Perm (Fin 3)) (j : Fin 6) (t : ZMod 13),
      D.blocksThrough (orbMap α.pointPerm (mkP τ_col j) t) ∩ α.fixedBlocks =
        if hj : j.val < 3 then {FB ⟨j.val, hj⟩} else ∅ := by
    intro τ_col j t
    obtain ⟨hp_mov, hp_disjF, hp_disj, _, _⟩ := hp_decomp τ_col
    ext b
    simp only [Finset.mem_inter, SymmetricDesign.mem_blocksThrough]
    constructor
    · rintro ⟨hb_inc, hb_fix⟩
      have hb_eq : (α.blockPerm ^ t.val) b = b :=
        fix_pow_apply ((α.mem_fixedBlocks b).1 hb_fix) t.val
      have hx0 : mkP τ_col j ∈ D.inc b := by
        dsimp [orbMap] at hb_inc
        have hiff := ((α ^ t.val).mem_iff (mkP τ_col j) b)
        have hp_pow : (α ^ t.val).pointPerm = α.pointPerm ^ t.val :=
          (DesignAutomorphism.pointHom D).map_pow α t.val
        have hb_pow : (α ^ t.val).blockPerm = α.blockPerm ^ t.val :=
          (DesignAutomorphism.blockHom D).map_pow α t.val
        rw [hp_pow, hb_pow, hb_eq] at hiff
        exact hiff.1 hb_inc
      rw [hFB_eq] at hb_fix
      have hex_u : ∃ u : Fin 3, b = FB u := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_fix
        rcases hb_fix with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      obtain ⟨u, rfl⟩ := hex_u
      have hp_notF : mkP τ_col j ∉ α.fixedPoints := by
        intro hmem
        exact Finset.disjoint_left.1 (hp_disjF j)
          (mem_primeOrb_self α.pointPerm (by decide) _) hmem
      have hp_in_orb_u : mkP τ_col j ∈ primeOrb α.pointPerm 13 (mkP τ_col ⟨u.val, by omega⟩) := by
        have h1 : mkP τ_col ⟨u.val, by omega⟩ = pLeft u := by
          change dite _ _ _ = pLeft u
          rw [dite_pos' u.isLt]
        rw [h1, hpLeft_orb u]
        exact Finset.mem_sdiff.2 ⟨hx0, hp_notF⟩
      have hj_eq_u : j = ⟨u.val, by omega⟩ := by
        by_contra hne
        exact Finset.disjoint_left.1 (hp_disj j ⟨u.val, by omega⟩ hne)
          (mem_primeOrb_self α.pointPerm (by decide) _) hp_in_orb_u
      subst hj_eq_u
      rw [dite_pos' u.isLt]
      exact Finset.mem_singleton_self (FB u)
    · intro hmem
      by_cases hj : j.val < 3
      · rw [dite_pos' hj, Finset.mem_singleton] at hmem
        subst hmem
        refine ⟨?_, hFB_mem ⟨j.val, hj⟩⟩
        have hb_eq : (α.blockPerm ^ t.val) (FB ⟨j.val, hj⟩) = FB ⟨j.val, hj⟩ :=
          fix_pow_apply ((α.mem_fixedBlocks _).1 (hFB_mem ⟨j.val, hj⟩)) t.val
        dsimp [orbMap]
        have hiff := ((α ^ t.val).mem_iff (mkP τ_col j) (FB ⟨j.val, hj⟩))
        have hp_pow : (α ^ t.val).pointPerm = α.pointPerm ^ t.val :=
          (DesignAutomorphism.pointHom D).map_pow α t.val
        have hb_pow : (α ^ t.val).blockPerm = α.blockPerm ^ t.val :=
          (DesignAutomorphism.blockHom D).map_pow α t.val
        rw [hp_pow, hb_pow, hb_eq] at hiff
        apply hiff.2
        have hp_eq : mkP τ_col j = pLeft ⟨j.val, hj⟩ := dite_pos' hj _ _
        rw [hp_eq]
        have hmem_left : pLeft ⟨j.val, hj⟩ ∈ D.inc (FB ⟨j.val, hj⟩) \ α.fixedPoints := by
          rw [← hpLeft_orb]; exact mem_primeOrb_self α.pointPerm (by decide) _
        exact (Finset.mem_sdiff.1 hmem_left).1
      · rw [dite_neg' hj] at hmem
        exact False.elim (Finset.notMem_empty b hmem)
  -- Uniform cardinality and difference properties for `mkS τ_row τ_col`
  have hS_props : ∀ (τ_row τ_col : Equiv.Perm (Fin 3)),
      let S := mkS τ_row τ_col
      (∀ i j : Fin 6, i.val < 3 → j.val < 3 → (S i j).card = 2) ∧
      (∀ i j : Fin 6, i.val < 3 → 3 ≤ j.val → (S i j).card = 3) ∧
      (∀ i j : Fin 6, 3 ≤ i.val → j.val < 3 → (S i j).card = 3) ∧
      (∀ i : Fin 6, 3 ≤ i.val → (S i 3).card + (S i 4).card + (S i 5).card = 7) ∧
      (∀ j : Fin 6, 3 ≤ j.val → (S 3 j).card + (S 4 j).card + (S 5 j).card = 7) ∧
      (∀ i : Fin 6, i.val < 3 → ∀ d : ZMod 13, d ≠ 0 →
        (∑ j : Fin 6, diffCount (S i j) (S i j) d) = 2) ∧
      (∀ i : Fin 6, 3 ≤ i.val → ∀ d : ZMod 13, d ≠ 0 →
        (∑ j : Fin 6, diffCount (S i j) (S i j) d) = 3) ∧
      (∀ i i' : Fin 6, i ≠ i' → ∀ d : ZMod 13,
        (∑ j : Fin 6, diffCount (S i j) (S i' j) d) = 3) ∧
      (∀ j : Fin 6, j.val < 3 → ∀ d : ZMod 13, d ≠ 0 →
        (∑ i : Fin 6, diffCount (S i j) (S i j) d) = 2) ∧
      (∀ j : Fin 6, 3 ≤ j.val → ∀ d : ZMod 13, d ≠ 0 →
        (∑ i : Fin 6, diffCount (S i j) (S i j) d) = 3) ∧
      (∀ j j' : Fin 6, j ≠ j' → ∀ d : ZMod 13,
        (∑ i : Fin 6, diffCount (S i j) (S i j') d) = 3) := by
    intro τ_row τ_col
    dsimp only
    obtain ⟨hp_mov, hp_disjF, hp_disj, hp_L, hp_part⟩ := hp_decomp τ_col
    obtain ⟨hb_mov, hb_disjF, hb_disj, hb_L, hb_part⟩ := hb_decomp τ_row
    have hcell_pt : ∀ (i j : Fin 6),
        (D.inc (mkB τ_row i) ∩ primeOrb α.pointPerm 13 (mkP τ_col j)).card =
          (mkS τ_row τ_col i j).card := by
      intro i j
      have himg : (mkS τ_row τ_col i j).image (orbMap α.pointPerm (mkP τ_col j)) =
          D.inc (mkB τ_row i) ∩ primeOrb α.pointPerm 13 (mkP τ_col j) := by
        ext x
        rw [← image_univ_orbMap]
        simp only [mkS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨ht, ⟨t, rfl⟩⟩
        · rintro ⟨hx, ⟨t, rfl⟩⟩
          exact ⟨t, hx, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (orbMap_injective hp13 (hp_mov j))]
    have hcell_blk : ∀ (i j : Fin 6),
        (D.blocksThrough (mkP τ_col j) ∩ primeOrb α.blockPerm 13 (mkB τ_row i)).card =
          (mkS τ_row τ_col i j).card := by
      intro i j
      let negOrb : ZMod 13 → B := fun s => orbMap α.blockPerm (mkB τ_row i) (-s)
      have hneg_inj : Function.Injective negOrb := by
        intro s₁ s₂ h
        exact neg_inj.1 (orbMap_injective hb13 (hb_mov i) h)
      have himg : (mkS τ_row τ_col i j).image negOrb =
          D.blocksThrough (mkP τ_col j) ∩ primeOrb α.blockPerm 13 (mkB τ_row i) := by
        ext b
        rw [← image_univ_orbMap]
        simp only [mkS, negOrb, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, SymmetricDesign.mem_blocksThrough]
        constructor
        · rintro ⟨s, hs, rfl⟩
          refine ⟨?_, ⟨-s, rfl⟩⟩
          have h0 : mkP τ_col j = orbMap α.pointPerm (mkP τ_col j) 0 := rfl
          rw [h0, horb_inc_iff]
          simpa using hs
        · rintro ⟨hb_inc, ⟨s, rfl⟩⟩
          refine ⟨-s, ?_, by simp⟩
          have h0 : mkP τ_col j = orbMap α.pointPerm (mkP τ_col j) 0 := rfl
          rw [h0, horb_inc_iff] at hb_inc
          simpa using hb_inc
      rw [← himg, Finset.card_image_of_injective _ hneg_inj]
    have hdiff_pt : ∀ (i i' j : Fin 6) (d : ZMod 13),
        ((D.inc (mkB τ_row i) ∩ D.inc (orbMap α.blockPerm (mkB τ_row i') d)) ∩
          primeOrb α.pointPerm 13 (mkP τ_col j)).card =
          diffCount (mkS τ_row τ_col i j) (mkS τ_row τ_col i' j) d := by
      intro i i' j d
      unfold diffCount
      have himg :
          ((mkS τ_row τ_col i j).filter (fun t => t - d ∈ mkS τ_row τ_col i' j)).image
            (orbMap α.pointPerm (mkP τ_col j)) =
          (D.inc (mkB τ_row i) ∩ D.inc (orbMap α.blockPerm (mkB τ_row i') d)) ∩
            primeOrb α.pointPerm 13 (mkP τ_col j) := by
        ext x
        rw [← image_univ_orbMap]
        simp only [mkS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter]
        constructor
        · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
          exact ⟨⟨ht1, (horb_inc_iff _ _ d t).2 ht2⟩, ⟨t, rfl⟩⟩
        · rintro ⟨⟨hx1, hx2⟩, ⟨t, rfl⟩⟩
          exact ⟨t, ⟨hx1, (horb_inc_iff _ _ d t).1 hx2⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (orbMap_injective hp13 (hp_mov j))]
    have hdiff_blk : ∀ (i j j' : Fin 6) (d : ZMod 13),
        ((D.blocksThrough (mkP τ_col j) ∩
            D.blocksThrough (orbMap α.pointPerm (mkP τ_col j') (-d))) ∩
          primeOrb α.blockPerm 13 (mkB τ_row i)).card =
          diffCount (mkS τ_row τ_col i j) (mkS τ_row τ_col i j') d := by
      intro i j j' d
      unfold diffCount
      let negOrb : ZMod 13 → B := fun s => orbMap α.blockPerm (mkB τ_row i) (-s)
      have hneg_inj : Function.Injective negOrb :=
        fun _ _ h => neg_inj.1 (orbMap_injective hb13 (hb_mov i) h)
      have himg :
          ((mkS τ_row τ_col i j).filter (fun s => s - d ∈ mkS τ_row τ_col i j')).image negOrb =
          (D.blocksThrough (mkP τ_col j) ∩
              D.blocksThrough (orbMap α.pointPerm (mkP τ_col j') (-d))) ∩
            primeOrb α.blockPerm 13 (mkB τ_row i) := by
        ext b
        rw [← image_univ_orbMap]
        simp only [mkS, negOrb, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, SymmetricDesign.mem_blocksThrough]
        constructor
        · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
          refine ⟨⟨?_, ?_⟩, ⟨-s, rfl⟩⟩
          · have h0 : mkP τ_col j = orbMap α.pointPerm (mkP τ_col j) 0 := rfl
            rw [h0, horb_inc_iff]; simpa using hs1
          · rw [horb_inc_iff]
            have heq : -d - -s = s - d := by ring
            rw [heq]; exact hs2
        · rintro ⟨⟨hb1, hb2⟩, ⟨s, rfl⟩⟩
          refine ⟨-s, ⟨?_, ?_⟩, by simp⟩
          · have h0 : mkP τ_col j = orbMap α.pointPerm (mkP τ_col j) 0 := rfl
            rw [h0, horb_inc_iff] at hb1; simpa using hb1
          · rw [horb_inc_iff] at hb2
            have heq : -s - d = -d - s := by ring
            rw [heq]; exact hb2
      rw [← himg, Finset.card_image_of_injective _ hneg_inj]
    -- Card of `(mkS τ_row τ_col i j)` for `j < 3` via `D.inter_card (mkB τ_row i) (FB j)`
    have hleft_cards :
        (∀ i j : Fin 6, i.val < 3 → j.val < 3 → (mkS τ_row τ_col i j).card = 2) ∧
        (∀ i j : Fin 6, 3 ≤ i.val → j.val < 3 → (mkS τ_row τ_col i j).card = 3) := by
      have hmain : ∀ (i : Fin 6) (u : Fin 3),
          (D.inc (mkB τ_row i) ∩ α.fixedPoints).card +
            (mkS τ_row τ_col i ⟨u.val, by omega⟩).card = 3 := by
        intro i u
        have hne : mkB τ_row i ≠ FB u := by
          intro heq
          have hmem : mkB τ_row i ∈ α.fixedBlocks := heq ▸ hFB_mem u
          exact Finset.disjoint_left.1 (hb_disjF i)
            (mem_primeOrb_self α.blockPerm (by decide) _) hmem
        have h3 := D.inter_card (mkB τ_row i) (FB u) hne
        rw [hp_L u, Finset.inter_union_distrib_left] at h3
        have hdisj : Disjoint (D.inc (mkB τ_row i) ∩ α.fixedPoints)
            (D.inc (mkB τ_row i) ∩ primeOrb α.pointPerm 13 (mkP τ_col ⟨u.val, by omega⟩)) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
            (hp_disjF ⟨u.val, by omega⟩).symm
        rw [Finset.card_union_of_disjoint hdisj, hcell_pt] at h3
        exact h3
      constructor
      · intro i j hi hj
        have hm := hmain i ⟨j.val, hj⟩
        have h0 : mkB τ_row i = orbMap α.blockPerm (mkB τ_row i) 0 := rfl
        have hf := hfix_in_blk τ_row i 0
        rw [← h0, dite_pos' hi] at hf
        rw [hf, Finset.card_singleton, show (⟨j.val, by omega⟩ : Fin 6) = j from Fin.ext rfl] at hm
        omega
      · intro i j hi hj
        have hm := hmain i ⟨j.val, hj⟩
        have h0 : mkB τ_row i = orbMap α.blockPerm (mkB τ_row i) 0 := rfl
        have hf := hfix_in_blk τ_row i 0
        have hnot : ¬ i.val < 3 := by omega
        rw [← h0, dite_neg' hnot] at hf
        rw [hf, Finset.card_empty, show (⟨j.val, by omega⟩ : Fin 6) = j from Fin.ext rfl] at hm
        omega
    -- Card of `(mkS τ_row τ_col i j)` for `i < 3, 3 ≤ j` via `D.codegree_card (mkP τ_col j) (P i)`
    have htop_right : ∀ i j : Fin 6, i.val < 3 → 3 ≤ j.val → (mkS τ_row τ_col i j).card = 3 := by
      intro i j hi hj
      let u : Fin 3 := ⟨i.val, hi⟩
      have hne : mkP τ_col j ≠ P u := by
        intro heq
        have hmem : mkP τ_col j ∈ α.fixedPoints := heq ▸ hP_mem u
        exact Finset.disjoint_left.1 (hp_disjF j)
          (mem_primeOrb_self α.pointPerm (by decide) _) hmem
      have h3 : (D.blocksThrough (mkP τ_col j) ∩ D.blocksThrough (P u)).card = 3 := by
        have hflt : D.blocksThrough (mkP τ_col j) ∩ D.blocksThrough (P u) =
            Finset.univ.filter (fun b => mkP τ_col j ∈ D.inc b ∧ P u ∈ D.inc b) := by
          ext b; simp [SymmetricDesign.blocksThrough]
        rw [hflt]; exact D.codegree_card _ _ hne
      rw [hb_L u, Finset.inter_union_distrib_left] at h3
      have hdisj : Disjoint (D.blocksThrough (mkP τ_col j) ∩ α.fixedBlocks)
          (D.blocksThrough (mkP τ_col j) ∩ primeOrb α.blockPerm 13 (mkB τ_row ⟨u.val, by omega⟩)) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
          (hb_disjF ⟨u.val, by omega⟩).symm
      rw [Finset.card_union_of_disjoint hdisj, hcell_blk] at h3
      have h0 : mkP τ_col j = orbMap α.pointPerm (mkP τ_col j) 0 := rfl
      have hf := hfix_in_pt τ_col j 0
      have hnot : ¬ j.val < 3 := by omega
      rw [← h0, dite_neg' hnot] at hf
      rw [hf, Finset.card_empty, show (⟨u.val, by omega⟩ : Fin 6) = i from Fin.ext rfl] at h3
      omega
    -- Row sum = 7 for `3 ≤ i` and col sum = 7 for `3 ≤ j`
    have hbot_row_sum : ∀ i : Fin 6, 3 ≤ i.val →
        (mkS τ_row τ_col i 3).card + (mkS τ_row τ_col i 4).card + (mkS τ_row τ_col i 5).card = 7 := by
      intro i hi
      have hp := hp_part (D.inc (mkB τ_row i))
      rw [D.block_card (mkB τ_row i)] at hp
      have h0 : mkB τ_row i = orbMap α.blockPerm (mkB τ_row i) 0 := rfl
      have hf := hfix_in_blk τ_row i 0
      have hnot : ¬ i.val < 3 := by omega
      rw [← h0, dite_neg' hnot] at hf
      rw [hf, Finset.card_empty,
        Finset.sum_congr rfl (fun j _ => hcell_pt i j), sum_fin6_split,
        hleft_cards.2 i 0 hi (by decide), hleft_cards.2 i 1 hi (by decide),
        hleft_cards.2 i 2 hi (by decide)] at hp
      omega
    have hbot_col_sum : ∀ j : Fin 6, 3 ≤ j.val →
        (mkS τ_row τ_col 3 j).card + (mkS τ_row τ_col 4 j).card + (mkS τ_row τ_col 5 j).card = 7 := by
      intro j hj
      have hb := hb_part (D.blocksThrough (mkP τ_col j))
      rw [D.point_degree_sixteen (mkP τ_col j)] at hb
      have h0 : mkP τ_col j = orbMap α.pointPerm (mkP τ_col j) 0 := rfl
      have hf := hfix_in_pt τ_col j 0
      have hnot : ¬ j.val < 3 := by omega
      rw [← h0, dite_neg' hnot] at hf
      rw [hf, Finset.card_empty,
        Finset.sum_congr rfl (fun i _ => hcell_blk i j), sum_fin6_split,
        htop_right 0 j (by decide) hj, htop_right 1 j (by decide) hj,
        htop_right 2 j (by decide) hj] at hb
      omega
    -- Row difference identities
    have hrow_diffs :
        (∀ i : Fin 6, i.val < 3 → ∀ d : ZMod 13, d ≠ 0 →
          (∑ j : Fin 6, diffCount (mkS τ_row τ_col i j) (mkS τ_row τ_col i j) d) = 2) ∧
        (∀ i : Fin 6, 3 ≤ i.val → ∀ d : ZMod 13, d ≠ 0 →
          (∑ j : Fin 6, diffCount (mkS τ_row τ_col i j) (mkS τ_row τ_col i j) d) = 3) ∧
        (∀ i i' : Fin 6, i ≠ i' → ∀ d : ZMod 13,
          (∑ j : Fin 6, diffCount (mkS τ_row τ_col i j) (mkS τ_row τ_col i' j) d) = 3) := by
      have hbase : ∀ (i i' : Fin 6) (d : ZMod 13),
          mkB τ_row i ≠ orbMap α.blockPerm (mkB τ_row i') d →
          ((D.inc (mkB τ_row i) ∩ α.fixedPoints) ∩
              (D.inc (orbMap α.blockPerm (mkB τ_row i') d) ∩ α.fixedPoints)).card +
            ∑ j : Fin 6, diffCount (mkS τ_row τ_col i j) (mkS τ_row τ_col i' j) d = 3 := by
        intro i i' d hne
        have hp := hp_part (D.inc (mkB τ_row i) ∩ D.inc (orbMap α.blockPerm (mkB τ_row i') d))
        rw [D.inter_card _ _ hne,
          Finset.sum_congr rfl (fun j _ => hdiff_pt i i' j d)] at hp
        have hinter_assoc :
            (D.inc (mkB τ_row i) ∩ D.inc (orbMap α.blockPerm (mkB τ_row i') d)) ∩ α.fixedPoints =
              (D.inc (mkB τ_row i) ∩ α.fixedPoints) ∩
                (D.inc (orbMap α.blockPerm (mkB τ_row i') d) ∩ α.fixedPoints) := by
          ext x; simp only [Finset.mem_inter]; tauto
        rw [hinter_assoc] at hp
        exact hp.symm
      refine ⟨?_, ?_, ?_⟩
      · intro i hi d hd
        have hne : mkB τ_row i ≠ orbMap α.blockPerm (mkB τ_row i) d := by
          intro h
          have h0 : mkB τ_row i = orbMap α.blockPerm (mkB τ_row i) 0 := rfl
          rw [h0] at h
          exact hd (orbMap_injective hb13 (hb_mov i) h).symm
        have hb := hbase i i d hne
        have h0 := hfix_in_blk τ_row i 0
        have hd_f := hfix_in_blk τ_row i d
        change D.inc (mkB τ_row i) ∩ α.fixedPoints = _ at h0
        rw [h0, hd_f, dite_pos' hi, Finset.inter_self, Finset.card_singleton] at hb
        omega
      · intro i hi d hd
        have hne : mkB τ_row i ≠ orbMap α.blockPerm (mkB τ_row i) d := by
          intro h
          have h0 : mkB τ_row i = orbMap α.blockPerm (mkB τ_row i) 0 := rfl
          rw [h0] at h
          exact hd (orbMap_injective hb13 (hb_mov i) h).symm
        have hb := hbase i i d hne
        have h0 := hfix_in_blk τ_row i 0
        have hd_f := hfix_in_blk τ_row i d
        have hnot : ¬ i.val < 3 := by omega
        change D.inc (mkB τ_row i) ∩ α.fixedPoints = _ at h0
        rw [h0, hd_f, dite_neg' hnot, Finset.inter_self, Finset.card_empty] at hb
        omega
      · intro i i' hii' d
        have hne : mkB τ_row i ≠ orbMap α.blockPerm (mkB τ_row i') d := by
          intro h
          have hmem1 : mkB τ_row i ∈ primeOrb α.blockPerm 13 (mkB τ_row i) :=
            mem_primeOrb_self α.blockPerm (by decide) _
          have hmem2 : orbMap α.blockPerm (mkB τ_row i') d ∈
              primeOrb α.blockPerm 13 (mkB τ_row i') := by
            rw [← image_univ_orbMap]; exact Finset.mem_image.2 ⟨d, Finset.mem_univ d, rfl⟩
          rw [← h] at hmem2
          exact Finset.disjoint_left.1 (hb_disj i i' hii') hmem1 hmem2
        have hb := hbase i i' d hne
        have h0 := hfix_in_blk τ_row i 0
        have hd_f := hfix_in_blk τ_row i' d
        change D.inc (mkB τ_row i) ∩ α.fixedPoints = _ at h0
        rw [h0, hd_f] at hb
        have hempty :
            ((if hi : i.val < 3 then ({P ⟨i.val, hi⟩} : Finset V) else ∅) ∩
              (if hi' : i'.val < 3 then ({P ⟨i'.val, hi'⟩} : Finset V) else ∅)).card = 0 := by
          by_cases hi : i.val < 3 <;> by_cases hi' : i'.val < 3
          · rw [dite_pos' hi, dite_pos' hi']
            have hP_ne : P ⟨i.val, hi⟩ ≠ P ⟨i'.val, hi'⟩ := by
              intro h; exact hii' (Fin.ext (congrArg (Fin.val : Fin 3 → Nat) (hP_inj h)))
            simp [hP_ne]
          · rw [dite_pos' hi, dite_neg' hi']; simp
          · rw [dite_neg' hi, dite_pos' hi']; simp
          · rw [dite_neg' hi, dite_neg' hi']; simp
        rw [hempty] at hb
        omega
    -- Column difference identities
    have hcol_diffs :
        (∀ j : Fin 6, j.val < 3 → ∀ d : ZMod 13, d ≠ 0 →
          (∑ i : Fin 6, diffCount (mkS τ_row τ_col i j) (mkS τ_row τ_col i j) d) = 2) ∧
        (∀ j : Fin 6, 3 ≤ j.val → ∀ d : ZMod 13, d ≠ 0 →
          (∑ i : Fin 6, diffCount (mkS τ_row τ_col i j) (mkS τ_row τ_col i j) d) = 3) ∧
        (∀ j j' : Fin 6, j ≠ j' → ∀ d : ZMod 13,
          (∑ i : Fin 6, diffCount (mkS τ_row τ_col i j) (mkS τ_row τ_col i j') d) = 3) := by
      have hbase : ∀ (j j' : Fin 6) (d : ZMod 13),
          mkP τ_col j ≠ orbMap α.pointPerm (mkP τ_col j') (-d) →
          ((D.blocksThrough (mkP τ_col j) ∩ α.fixedBlocks) ∩
              (D.blocksThrough (orbMap α.pointPerm (mkP τ_col j') (-d)) ∩ α.fixedBlocks)).card +
            ∑ i : Fin 6, diffCount (mkS τ_row τ_col i j) (mkS τ_row τ_col i j') d = 3 := by
        intro j j' d hne
        have hb := hb_part
          (D.blocksThrough (mkP τ_col j) ∩
            D.blocksThrough (orbMap α.pointPerm (mkP τ_col j') (-d)))
        have h3 :
            (D.blocksThrough (mkP τ_col j) ∩
              D.blocksThrough (orbMap α.pointPerm (mkP τ_col j') (-d))).card = 3 := by
          have hflt :
              D.blocksThrough (mkP τ_col j) ∩
                D.blocksThrough (orbMap α.pointPerm (mkP τ_col j') (-d)) =
              Finset.univ.filter (fun b =>
                mkP τ_col j ∈ D.inc b ∧ orbMap α.pointPerm (mkP τ_col j') (-d) ∈ D.inc b) := by
            ext b; simp [SymmetricDesign.blocksThrough]
          rw [hflt]; exact D.codegree_card _ _ hne
        rw [h3, Finset.sum_congr rfl (fun i _ => hdiff_blk i j j' d)] at hb
        have hinter_assoc :
            (D.blocksThrough (mkP τ_col j) ∩
                D.blocksThrough (orbMap α.pointPerm (mkP τ_col j') (-d))) ∩ α.fixedBlocks =
              (D.blocksThrough (mkP τ_col j) ∩ α.fixedBlocks) ∩
                (D.blocksThrough (orbMap α.pointPerm (mkP τ_col j') (-d)) ∩ α.fixedBlocks) := by
          ext b; simp only [Finset.mem_inter]; tauto
        rw [hinter_assoc] at hb
        exact hb.symm
      refine ⟨?_, ?_, ?_⟩
      · intro j hj d hd
        have hne : mkP τ_col j ≠ orbMap α.pointPerm (mkP τ_col j) (-d) := by
          intro h
          have h0 : mkP τ_col j = orbMap α.pointPerm (mkP τ_col j) 0 := rfl
          rw [h0] at h
          have hneg0 : -d = 0 := (orbMap_injective hp13 (hp_mov j) h).symm
          exact hd (neg_eq_zero.1 hneg0)
        have hb := hbase j j d hne
        have h0 := hfix_in_pt τ_col j 0
        have hd_f := hfix_in_pt τ_col j (-d)
        change D.blocksThrough (mkP τ_col j) ∩ α.fixedBlocks = _ at h0
        rw [h0, hd_f, dite_pos' hj, Finset.inter_self, Finset.card_singleton] at hb
        omega
      · intro j hj d hd
        have hne : mkP τ_col j ≠ orbMap α.pointPerm (mkP τ_col j) (-d) := by
          intro h
          have h0 : mkP τ_col j = orbMap α.pointPerm (mkP τ_col j) 0 := rfl
          rw [h0] at h
          have hneg0 : -d = 0 := (orbMap_injective hp13 (hp_mov j) h).symm
          exact hd (neg_eq_zero.1 hneg0)
        have hb := hbase j j d hne
        have h0 := hfix_in_pt τ_col j 0
        have hd_f := hfix_in_pt τ_col j (-d)
        have hnot : ¬ j.val < 3 := by omega
        change D.blocksThrough (mkP τ_col j) ∩ α.fixedBlocks = _ at h0
        rw [h0, hd_f, dite_neg' hnot, Finset.inter_self, Finset.card_empty] at hb
        omega
      · intro j j' hjj' d
        have hne : mkP τ_col j ≠ orbMap α.pointPerm (mkP τ_col j') (-d) := by
          intro h
          have hmem1 : mkP τ_col j ∈ primeOrb α.pointPerm 13 (mkP τ_col j) :=
            mem_primeOrb_self α.pointPerm (by decide) _
          have hmem2 : orbMap α.pointPerm (mkP τ_col j') (-d) ∈
              primeOrb α.pointPerm 13 (mkP τ_col j') := by
            rw [← image_univ_orbMap]; exact Finset.mem_image.2 ⟨-d, Finset.mem_univ (-d), rfl⟩
          rw [← h] at hmem2
          exact Finset.disjoint_left.1 (hp_disj j j' hjj') hmem1 hmem2
        have hb := hbase j j' d hne
        have h0 := hfix_in_pt τ_col j 0
        have hd_f := hfix_in_pt τ_col j' (-d)
        change D.blocksThrough (mkP τ_col j) ∩ α.fixedBlocks = _ at h0
        rw [h0, hd_f] at hb
        have hempty :
            ((if hj : j.val < 3 then ({FB ⟨j.val, hj⟩} : Finset B) else ∅) ∩
              (if hj' : j'.val < 3 then ({FB ⟨j'.val, hj'⟩} : Finset B) else ∅)).card = 0 := by
          by_cases hj : j.val < 3 <;> by_cases hj' : j'.val < 3
          · rw [dite_pos' hj, dite_pos' hj']
            have hFB_ne : FB ⟨j.val, hj⟩ ≠ FB ⟨j'.val, hj'⟩ := by
              intro h; exact hjj' (Fin.ext (congrArg (Fin.val : Fin 3 → Nat) (hFB_inj h)))
            simp [hFB_ne]
          · rw [dite_pos' hj, dite_neg' hj']; simp
          · rw [dite_neg' hj, dite_pos' hj']; simp
          · rw [dite_neg' hj, dite_neg' hj']; simp
        rw [hempty] at hb
        omega
    exact ⟨hleft_cards.1, htop_right, hleft_cards.2, hbot_row_sum, hbot_col_sum,
      hrow_diffs.1, hrow_diffs.2.1, hrow_diffs.2.2,
      hcol_diffs.1, hcol_diffs.2.1, hcol_diffs.2.2⟩
  -- Normalize the bottom-right `3 × 3` cell sizes using `S₀ := mkS 1 1`
  let S₀ := mkS 1 1
  obtain ⟨_, _, hS₀_bl, hS₀_rs, hS₀_cs, _, hS₀_rb, _, _, _, _⟩ := hS_props 1 1
  let M : Fin 3 → Fin 3 → Nat := fun u w =>
    (S₀ ⟨u.val + 3, by omega⟩ ⟨w.val + 3, by omega⟩).card
  have hM_row : ∀ u : Fin 3, M u 0 + M u 1 + M u 2 = 7 := by
    intro u
    exact hS₀_rs ⟨u.val + 3, by omega⟩ (by dsimp; omega)
  have hM_col : ∀ w : Fin 3, M 0 w + M 1 w + M 2 w = 7 := by
    intro w
    exact hS₀_cs ⟨w.val + 3, by omega⟩ (by dsimp; omega)
  have hM_quad : ∀ u : Fin 3,
      M u 0 * (M u 0 - 1) + M u 1 * (M u 1 - 1) + M u 2 * (M u 2 - 1) = 18 := by
    intro u
    let i : Fin 6 := ⟨u.val + 3, by omega⟩
    have hi : 3 ≤ i.val := by dsimp [i]; omega
    let nz : Finset (ZMod 13) := (Finset.univ : Finset (ZMod 13)).erase 0
    have hnz_card : nz.card = 12 := by
      dsimp [nz]
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card 13]
    have hsum36 : (∑ d ∈ nz, ∑ j : Fin 6, diffCount (S₀ i j) (S₀ i j) d) = 36 := by
      have hcongr : ∀ d ∈ nz, (∑ j : Fin 6, diffCount (S₀ i j) (S₀ i j) d) = 3 :=
        fun d hd => hS₀_rb i hi d (Finset.ne_of_mem_erase hd)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hnz_card]; rfl
    rw [Finset.sum_comm] at hsum36
    have heval : ∀ j : Fin 6,
        (∑ d ∈ nz, diffCount (S₀ i j) (S₀ i j) d) = (S₀ i j).card * ((S₀ i j).card - 1) :=
      fun j => sum_nonzero_diffCount_self (S₀ i j)
    rw [Finset.sum_congr rfl (fun j _ => heval j), sum_fin6_split,
      hS₀_bl i 0 hi (by decide), hS₀_bl i 1 hi (by decide), hS₀_bl i 2 hi (by decide)] at hsum36
    dsimp [M, i] at hsum36 ⊢
    omega
  obtain ⟨σ_row, σ_col, hbr3, hbr4, hbr5⟩ :=
    normalize_bottom_right_sizes M hM_row hM_col hM_quad
  obtain ⟨htl, htr, hbl, _, _, hrst, hrsb, hrc, hcsl, hcsr, hcc⟩ := hS_props σ_row σ_col
  have hmkB_ge : ∀ (τ : Equiv.Perm (Fin 3)) (u : Fin 3),
      mkB τ ⟨u.val + 3, by omega⟩ = bBot (τ u) := by
    intro τ u
    let idx : Fin 6 := ⟨u.val + 3, by omega⟩
    have hn : ¬ idx.val < 3 := by dsimp [idx]; omega
    change dite (idx.val < 3) _ _ = bBot (τ u)
    rw [dite_neg' hn]
    have hsub : (⟨idx.val - 3, by omega⟩ : Fin 3) = u := Fin.ext (by dsimp [idx]; omega)
    rw [hsub]
  have hmkP_ge : ∀ (τ : Equiv.Perm (Fin 3)) (w : Fin 3),
      mkP τ ⟨w.val + 3, by omega⟩ = pRight (τ w) := by
    intro τ w
    let idx : Fin 6 := ⟨w.val + 3, by omega⟩
    have hn : ¬ idx.val < 3 := by dsimp [idx]; omega
    change dite (idx.val < 3) _ _ = pRight (τ w)
    rw [dite_neg' hn]
    have hsub : (⟨idx.val - 3, by omega⟩ : Fin 3) = w := Fin.ext (by dsimp [idx]; omega)
    rw [hsub]
  have hmkS_br : ∀ (u w : Fin 3),
      (mkS σ_row σ_col ⟨u.val + 3, by omega⟩ ⟨w.val + 3, by omega⟩).card =
        M (σ_row u) (σ_col w) := by
    intro u w
    dsimp [M, S₀, mkS]
    rw [hmkB_ge σ_row u, hmkB_ge 1 (σ_row u), hmkP_ge σ_col w, hmkP_ge 1 (σ_col w)]
    rfl
  refine ⟨mkS σ_row σ_col,
    { top_left_card := htl
      top_right_card := htr
      bot_left_card := hbl
      bot_right_row3 := by
        have h00 := hmkS_br 0 0
        have h01 := hmkS_br 0 1
        have h02 := hmkS_br 0 2
        change (mkS σ_row σ_col 3 3).card = _ at h00
        change (mkS σ_row σ_col 3 4).card = _ at h01
        change (mkS σ_row σ_col 3 5).card = _ at h02
        rw [h00, h01, h02]
        exact hbr3
      bot_right_row4 := by
        have h10 := hmkS_br 1 0
        have h11 := hmkS_br 1 1
        have h12 := hmkS_br 1 2
        change (mkS σ_row σ_col 4 3).card = _ at h10
        change (mkS σ_row σ_col 4 4).card = _ at h11
        change (mkS σ_row σ_col 4 5).card = _ at h12
        rw [h10, h11, h12]
        exact hbr4
      bot_right_row5 := by
        have h20 := hmkS_br 2 0
        have h21 := hmkS_br 2 1
        have h22 := hmkS_br 2 2
        change (mkS σ_row σ_col 5 3).card = _ at h20
        change (mkS σ_row σ_col 5 4).card = _ at h21
        change (mkS σ_row σ_col 5 5).card = _ at h22
        rw [h20, h21, h22]
        exact hbr5
      row_self_top := hrst
      row_self_bot := hrsb
      row_cross := hrc
      col_self_left := hcsl
      col_self_right := hcsr
      col_cross := hcc }⟩

end OrbitMatrixExtraction

end TruthMines.SymmetricDesign81163
