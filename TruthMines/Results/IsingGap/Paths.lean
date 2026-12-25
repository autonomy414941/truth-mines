module

public import TruthMines.Results.IsingGap.Interaction
public import TruthMines.Results.IsingGap.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A potential on edge histories

The weight of a simple path is the site weight at its last vertex times
the product of the edge factors along the path. Each edge of a history
gets a unit bonus. The potential is the sum of these weights including
the empty path. We compute it recursively, keeping only unvisited vertices
in the set R. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [DecidableEq V]

abbrev History (V : Type*) := Finset (V × V)

def linked (E : History V) (x y : V) : Prop := (x, y) ∈ E ∨ (y, x) ∈ E

def factor (J : Bonds V) (E : History V) (x y : V) :=
  36 * strength J x y + (if linked E x y then 1 else 0 : ℝ)

def paths (J : Bonds V) (w : V → ℝ) (E : History V) : ℕ → Finset V → V → ℝ
  | 0, _, x => w x
  | n + 1, R, x => w x + ∑ y ∈ R, factor J E x y * paths J w E n (R.erase y) y

variable {J : Bonds V} {w : V → ℝ} {E : History V} {x y : V}

omit [DecidableEq V] in
theorem factor_lower (hJ : Ferromagnetic J) (E : History V) (x y : V) :
    0 ≤ factor J E x y := by
  have := hJ.strength_nonneg x y
  unfold factor
  split <;> positivity

omit [DecidableEq V] in
theorem factor_marked (hJ : Ferromagnetic J) (h : linked E x y) :
    1 ≤ factor J E x y := by
  simp only [factor, ite_eq_left h]
  linarith [hJ.strength_nonneg x y]

omit [DecidableEq V] in
theorem factor_unmarked (J : Bonds V) (E : History V) (x y : V) :
    36 * strength J x y ≤ factor J E x y := by
  unfold factor
  split <;> linarith

theorem paths_lower (hJ : Ferromagnetic J) (hw : ∀ i, 0 < w i)
    (E : History V) (n : ℕ) (R : Finset V) (x : V) :
    w x ≤ paths J w E n R x := by
  induction n generalizing R x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [paths]
    exact le_add_of_nonneg_right (sum_nonneg fun y _ =>
      mul_nonneg (factor_lower hJ ..) ((hw y).le.trans (ih _ _)))

theorem paths_pos (hJ : Ferromagnetic J) (hw : ∀ i, 0 < w i)
    (E : History V) (n : ℕ) (R : Finset V) (x : V) :
    0 < paths J w E n R x := (hw x).trans_le (paths_lower hJ hw ..)

/-- An edge to a visited vertex cannot be used again. -/
theorem paths_ignore (J : Bonds V) (w : V → ℝ) (E : History V)
    (n : ℕ) (R : Finset V) (x i j : V) (hi : i ≠ x) (hR : i ∉ R) :
    paths J w (insert (i, j) E) n R x = paths J w E n R x ∧
    paths J w (insert (j, i) E) n R x = paths J w E n R x := by
  induction n generalizing R x with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    constructor <;> rw [paths, paths] <;> congr 1 <;> apply sum_congr rfl <;> intro y hy
    all_goals
      have hiy : i ≠ y := by rintro rfl; contradiction
      have ⟨ha, hb⟩ := ih (R.erase y) y hiy (fun h => hR (mem_of_mem_erase h))
      simp [factor, linked, Ne.symm hi, Ne.symm hiy, ha, hb]
      left; congr

variable [Fintype V]

theorem paths_empty (hJ : Ferromagnetic J) (hw : ∀ i, 0 < w i)
    (hflow : ∀ i, (∑ j, strength J i j * w j) ≤ 1 / 128 * w i)
    (n : ℕ) (R : Finset V) (x : V) : paths J w ∅ n R x ≤ 7 / 5 * w x := by
  induction n generalizing R x with
  | zero => rw [paths]; linarith [hw x]
  | succ n ih =>
    have hh : ∑ y ∈ R, factor J ∅ x y * paths J w ∅ n (R.erase y) y ≤
        ∑ y, 36 * (7 / 5) * (strength J x y * w y) := by
      refine le_trans (sum_le_sum (g := fun y => 36 * (7 / 5) * (strength J x y * w y)) ?_)
        (sum_le_sum_of_subset_of_nonneg (subset_univ R) ?_)
      · intro y _
        refine (mul_le_mul_of_nonneg_left (ih (R.erase y) y) (factor_lower hJ ..)).trans_eq ?_
        simp [factor, linked]; ring
      · intro y _ _
        have := hJ.strength_nonneg x y
        have := hw y
        positivity
    rw [← mul_sum] at hh
    rw [paths]
    linarith [hflow x, hw x]

end TruthMines.Results.IsingGap
