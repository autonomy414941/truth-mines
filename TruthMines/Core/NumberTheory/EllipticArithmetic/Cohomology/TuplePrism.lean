/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Fin.SuccPred

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {X Y : Type u} (f g : X → Y)

/-- The ordinary simplex prism: apply f before the repeated vertex, and g after it. -/
def tuplePrism {n : ℕ} (i : Fin (n+1)) (v : Fin (n+1) → X) (j : Fin (n+2)) : Y :=
  if j ≤ i.castSucc then f (v (i.predAbove j)) else g (v (i.predAbove j))

private theorem succAbove_val {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val+1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]

private theorem predAbove_val {n : ℕ} (i : Fin n) (j : Fin (n+1)) :
    (i.predAbove j).val = if j.val ≤ i.val then j.val else j.val-1 := by
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
    Fin.val_pred, Fin.coe_castPred, dite_eq_ite]
  split_ifs <;> omega

theorem tuplePrism_face_zero {n : ℕ} (v : Fin (n+1) → X) :
    tuplePrism f g 0 v ∘ (0 : Fin (n+2)).succAbove = g ∘ v := by
  funext a
  have hi : (0 : Fin (n+1)).predAbove ((0 : Fin (n+2)).succAbove a) = a := by
    apply Fin.ext
    simp
  have hs : ¬ (0 : Fin (n+2)).succAbove a ≤ (0 : Fin (n+1)).castSucc := by
    simp
  simp only [Function.comp_apply, tuplePrism, ite_eq_right hs, hi]

theorem tuplePrism_face_last {n : ℕ} (v : Fin (n+1) → X) :
    tuplePrism f g (Fin.last n) v ∘ (Fin.last (n+1)).succAbove = f ∘ v := by
  funext a
  have hi : (Fin.last n).predAbove ((Fin.last (n+1)).succAbove a) = a := by
    apply Fin.ext
    simp only [predAbove_val, succAbove_val, Fin.val_last]
    split_ifs <;> omega
  have hs : (Fin.last (n+1)).succAbove a ≤ (Fin.last n).castSucc := by
    simp only [Fin.le_def, Fin.val_castSucc, succAbove_val, Fin.val_last]
    split_ifs <;> omega
  simp only [Function.comp_apply, tuplePrism, ite_eq_left hs, hi]

theorem tuplePrism_face_before {n : ℕ} (v : Fin (n+2) → X)
    (i : Fin (n+2)) (j : Fin (n+1)) (h : i ≤ j.castSucc) :
    tuplePrism f g j.succ v ∘ i.castSucc.succAbove =
      tuplePrism f g j (v ∘ i.succAbove) := by
  funext a
  have hi : j.succ.predAbove (i.castSucc.succAbove a) =
      i.succAbove (j.predAbove a) := by
    apply Fin.ext
    simp only [predAbove_val, succAbove_val, Fin.val_succ, Fin.val_castSucc, Fin.le_def] at *
    split_ifs <;> omega
  have hs : i.castSucc.succAbove a ≤ j.succ.castSucc ↔ a ≤ j.castSucc := by
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, succAbove_val] at *
    split_ifs <;> omega
  simp only [Function.comp_apply, tuplePrism, hs, hi]

theorem tuplePrism_face_middle {n : ℕ} (v : Fin (n+2) → X) (j : Fin (n+1)) :
    tuplePrism f g j.succ v ∘ j.castSucc.succ.succAbove =
      tuplePrism f g j.castSucc v ∘ j.castSucc.succ.succAbove := by
  funext a
  have hi : j.succ.predAbove (j.castSucc.succ.succAbove a) =
      j.castSucc.predAbove (j.castSucc.succ.succAbove a) := by
    apply Fin.ext
    simp only [predAbove_val, succAbove_val, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  have hs : j.castSucc.succ.succAbove a ≤ j.succ.castSucc ↔
      j.castSucc.succ.succAbove a ≤ j.castSucc.castSucc := by
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, succAbove_val]
    split_ifs <;> omega
  simp only [Function.comp_apply, tuplePrism, hs, hi]

theorem tuplePrism_face_after {n : ℕ} (v : Fin (n+2) → X)
    (i : Fin (n+2)) (j : Fin (n+1)) (h : j.castSucc < i) :
    tuplePrism f g j.castSucc v ∘ i.succ.succAbove =
      tuplePrism f g j (v ∘ i.succAbove) := by
  funext a
  have hi : j.castSucc.predAbove (i.succ.succAbove a) =
      i.succAbove (j.predAbove a) := by
    apply Fin.ext
    simp only [predAbove_val, succAbove_val, Fin.val_succ, Fin.val_castSucc, Fin.lt_def] at *
    split_ifs <;> omega
  have hs : i.succ.succAbove a ≤ j.castSucc.castSucc ↔ a ≤ j.castSucc := by
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, succAbove_val, Fin.lt_def] at *
    split_ifs <;> omega
  simp only [Function.comp_apply, tuplePrism, hs, hi]

theorem tuplePrism_degeneracy_before {n : ℕ} (v : Fin (n+1) → X)
    (i j : Fin (n+1)) (h : i ≤ j) :
    tuplePrism f g j v ∘ i.castSucc.predAbove =
      tuplePrism f g j.succ (v ∘ i.predAbove) := by
  funext a
  have hi : j.predAbove (i.castSucc.predAbove a) =
      i.predAbove (j.succ.predAbove a) := by
    apply Fin.ext
    simp only [predAbove_val, Fin.val_succ, Fin.val_castSucc, Fin.le_def] at *
    split_ifs <;> omega
  have hs : i.castSucc.predAbove a ≤ j.castSucc ↔ a ≤ j.succ.castSucc := by
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, predAbove_val] at *
    split_ifs <;> omega
  simp only [Function.comp_apply, tuplePrism, hs, hi]

theorem tuplePrism_degeneracy_after {n : ℕ} (v : Fin (n+1) → X)
    (i j : Fin (n+1)) (h : j ≤ i) :
    tuplePrism f g j v ∘ i.succ.predAbove =
      tuplePrism f g j.castSucc (v ∘ i.predAbove) := by
  funext a
  have hi : j.predAbove (i.succ.predAbove a) =
      i.predAbove (j.castSucc.predAbove a) := by
    apply Fin.ext
    simp only [predAbove_val, Fin.val_succ, Fin.val_castSucc, Fin.le_def] at *
    split_ifs <;> omega
  have hs : i.succ.predAbove a ≤ j.castSucc ↔ a ≤ j.castSucc.castSucc := by
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, predAbove_val] at *
    split_ifs <;> omega
  simp only [Function.comp_apply, tuplePrism, hs, hi]

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
