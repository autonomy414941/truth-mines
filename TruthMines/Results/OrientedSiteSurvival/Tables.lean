module

public import TruthMines.Results.OrientedSiteSurvival.Statement
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Half-line transfers for oriented site percolation

A column is finitely supported. Outside the corner both transfers are the
same three-point stencil. The uncorrected form has kernel g(min(i,j)).
Every other form changes a finite corner and a band of diagonals.
-/

@[expose] public section

namespace TruthMines.Results.OrientedSiteSurvival

noncomputable section

open Finset

@[simp] lemma lin_e {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f : ℕ → M) (i : ℕ) : Finsupp.linearCombination ℝ f (e i) = f i := by
  simp [e]

lemma col_induction {P : Col → Prop} (x : Col)
    (hz : P 0) (he : ∀ i, P (e i))
    (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (c : ℝ) x, P x → P (c • x)) : P x := by
  refine Finsupp.induction_linear x hz ha ?_
  intro i c
  simpa [e, Finsupp.smul_single] using hs c _ (he i)

@[simp] lemma mass_e (i : ℕ) : mass (e i) = 1 := lin_e _ _

namespace Table

variable (d : Table)

@[simp] lemma moment_e (i : ℕ) : d.moment (e i) = d.g i := lin_e _ _

lemma T_corner (b : Bool) {j : ℕ} (hj : j < 7) :
    d.T b (e j) = ∑ i ∈ range 8, d.column b j i • e i := by
  simp [T, hj]

lemma T_tail (b : Bool) {j : ℕ} (hj : 7 ≤ j) :
    d.T b (e j) = d.stencil j := by simp [T, not_lt.mpr hj]

@[simp] lemma D_e (tag : Tag) (i j : ℕ) :
    d.D tag (e i) (e j) = d.kernel tag i j := by simp [D]

end Table

end

end TruthMines.Results.OrientedSiteSurvival
