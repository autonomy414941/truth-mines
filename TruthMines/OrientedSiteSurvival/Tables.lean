module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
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

namespace TruthMines.OrientedSiteSurvival

noncomputable section

open Finset

abbrev Col := ℕ →₀ ℝ
abbrev Pairing := Col →ₗ[ℝ] Col →ₗ[ℝ] ℝ
abbrev Tag := Option (Bool × Bool × Bool)

def e (i : ℕ) : Col := Finsupp.single i 1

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

def mass : Col →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun _ => 1)

@[simp] lemma mass_e (i : ℕ) : mass (e i) = 1 := lin_e _ _

structure Table where
  step : ℝ
  column : Bool → ℕ → ℕ → ℝ
  height : ℕ → ℝ
  corner : Bool × Bool × Bool → ℕ → ℕ → ℝ
  diag : ℤ → ℝ

namespace Table

variable (d : Table)

def g (i : ℕ) : ℝ := if i < 7 then d.height i else d.height 7 + (i : ℝ) - 7

def moment : Col →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ d.g

@[simp] lemma moment_e (i : ℕ) : d.moment (e i) = d.g i := lin_e _ _

def stencil (j : ℕ) : Col :=
  d.step • e (j - 1) + (1 - 2 * d.step) • e j + d.step • e (j + 1)

def T (b : Bool) : Col →ₗ[ℝ] Col := Finsupp.linearCombination ℝ fun j =>
  if j < 7 then ∑ i ∈ range 8, d.column b j i • e i else d.stencil j

lemma T_corner (b : Bool) {j : ℕ} (hj : j < 7) :
    d.T b (e j) = ∑ i ∈ range 8, d.column b j i • e i := by
  simp [T, hj]

lemma T_tail (b : Bool) {j : ℕ} (hj : 7 ≤ j) :
    d.T b (e j) = d.stencil j := by simp [T, not_lt.mpr hj]

def kernel (tag : Tag) (i j : ℕ) : ℝ :=
  match tag with
  | none => d.g (min i j)
  | some a =>
    if i < 7 ∧ j < 7 then d.corner a i j
    else d.g (min i j) + if i + 3 < j ∨ j + 3 < i then 0 else d.diag (j - (i : ℤ))

def D (tag : Tag) : Pairing :=
  Finsupp.linearCombination ℝ fun i => Finsupp.linearCombination ℝ (d.kernel tag i)

@[simp] lemma D_e (tag : Tag) (i j : ℕ) :
    d.D tag (e i) (e j) = d.kernel tag i j := by simp [D]

/-- At the two ends of a padded input there is no intermediate wet bit. -/
def edge : Tag := some (false, false, false)

structure Boundary : Prop where
  pos : 0 < d.g 0
  dry : d.T false (e 0) = e 0
  wet : mass (d.T true (e 0)) ≤ 1 / 2
  total : ∀ i, i < 7 → mass (d.T false (e i)) = 1
  left : ∀ i, i < 7 → d.kernel edge 0 i = d.g 0
  right : ∀ i, i < 7 → d.kernel edge i 0 = d.g 0
  height : ∀ b i, i ≤ 7 → d.moment (d.T b (e i)) = d.g i
  symmetric : ∀ b i j, i < 12 → j < 12 →
    d.D none (d.T b (e i)) (e j) = d.D none (e i) (d.T b (e j))

end Table

end

end TruthMines.OrientedSiteSurvival
