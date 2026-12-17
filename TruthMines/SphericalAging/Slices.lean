module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-!
# Nested projections for the causal tree representation
-/

@[expose] public section

open Filter Set Real Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalAging


/-!
Use an increasing resolution of the identity indexed by the last noise label.
The label can be reparametrized to the unit interval. The root of a graft
has the largest label of all its children. We will use the resulting inner
product identities only for the vectors in the response frame.
-/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m : ℕ} {a b s t : ℝ} {x y g j : H}

/-- Increasing family of orthogonal projections with continuous accumulated mass. -/
structure Grading (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  cut : ℝ → H → H
  start : ∀ x, cut 0 x = 0
  stop : ∀ x, cut 1 x = x
  nested : ∀ s t x, cut s (cut t x) = cut (min s t) x
  adj : ∀ s x y, ⟪cut s x, y⟫ = ⟪x, cut s y⟫
  mass : ∀ x, Continuous (fun t => ‖cut t x‖)

namespace Grading

instance : CoeFun (Grading H) (fun _ => ℝ → H → H) := ⟨Grading.cut⟩

variable (P : Grading H)

theorem left (h : s ≤ t) (x y : H) :
    ⟪P s x, P t y⟫ = ⟪P s x, y⟫ := by
  rw [P.adj s, P.nested, min_eq_left h, P.adj]

theorem right (h : s ≤ t) (x y : H) :
    ⟪P t x, P s y⟫ = ⟪P s x, y⟫ := by
  rw [P.adj t, P.nested, min_eq_right h, P.adj s]

theorem sq (s : ℝ) (x : H) : ⟪P s x, x⟫ = ‖P s x‖ ^ 2 := by
  rw [← P.left le_rfl, real_inner_self_eq_norm_sq]

/-- Difference between two nested projections. -/
def strip (a b : ℝ) (x : H) := P b x - P a x

theorem strip_inner (h : a ≤ b) (x y : H) :
    ⟪P.strip a b x, P.strip a b y⟫ = ⟪P b x, y⟫ - ⟪P a x, y⟫ := by
  simp only [strip, inner_sub_left, inner_sub_right, P.left h, P.right h, P.left le_rfl]
  ring

theorem strip_norm (h : a ≤ b) (x : H) :
    ‖P.strip a b x‖ ^ 2 = ‖P b x‖ ^ 2 - ‖P a x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, P.strip_inner h, P.sq, P.sq]

theorem mono (x : H) : Monotone (fun s => ‖P s x‖) := by
  intro a b hab
  have h := P.strip_norm hab x
  dsimp
  nlinarith [sq_nonneg ‖P.strip a b x‖, norm_nonneg (P a x), norm_nonneg (P b x)]

theorem norm_le (s : ℝ) (x : H) : ‖P s x‖ ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm (P s x) x
  rw [P.sq, abs_of_nonneg (sq_nonneg _)] at h
  nlinarith [norm_nonneg (P s x), norm_nonneg x]

theorem exists_cut {h : ℝ} (hh : 0 ≤ h) (hle : h ≤ ‖x‖) :
    ∃ s ∈ Icc (0 : ℝ) 1, ‖P s x‖ = h := by
  exact intermediate_value_Icc zero_le_one (P.mass x).continuousOn
    (show h ∈ Icc ‖P 0 x‖ ‖P 1 x‖ by simpa [P.start, P.stop] using And.intro hh hle)

/-- The prefix covariance of two states is nonnegative on every strip. -/
def Positive (x y : H) : Prop := Monotone (fun a => ⟪P a x, y⟫)

theorem overlap_nonneg (h : P.Positive x y) (ha : 0 ≤ a) : 0 ≤ ⟪P a x, y⟫ := by
  simpa [P.start] using h ha

theorem overlap_le (h : P.Positive x y) (ha : a ≤ 1) : ⟪P a x, y⟫ ≤ ⟪x, y⟫ := by
  simpa [P.stop] using h ha

/-- Prefix Gram identity of a state and its ordered tensor power. -/
def Power (m : ℕ) (x g : H) : Prop :=
  ∀ a, ‖P a g‖ ^ 2 = (‖P a x‖ ^ 2) ^ m

/-- Mixed prefix identity for a pair of tensor powers. -/
def Mixed (m : ℕ) (x g y j : H) : Prop :=
  ∀ a, ⟪P a g, j⟫ = ⟪P a x, y⟫ ^ m

theorem power_cut (h : P.Power m x g) (s : ℝ) : P.Power m (P s x) (P s g) := by
  intro a
  rw [P.nested, P.nested, h]

theorem mixed_cut (h : P.Mixed m x g y j) (s : ℝ) :
    P.Mixed m x g (P s y) (P s j) := by
  intro a
  rw [← P.adj s, ← P.adj s, P.nested, P.nested, h]

theorem pos_cut (h : P.Positive x y) (s : ℝ) : P.Positive x (P s y) := by
  intro a b hab
  dsimp
  rw [← P.adj s, ← P.adj s, P.nested, P.nested]
  exact h (min_le_min_left s hab)
