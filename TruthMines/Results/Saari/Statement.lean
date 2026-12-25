module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Statement for Planar Saari Rigidity in Two Complex Modes

Defines polar inertia `inertia`, Newton's planar gravitational equation `newton`,
centered collision-free solutions `Solution`, and the headline claim
`Claim.saari_planar_rank_two`.
-/

@[expose] public noncomputable section

open Finset

namespace TruthMines.Results.Saari

/-- Polar inertia about zero. -/
def inertia {B : Type*} [Fintype B] (m : B → ℝ) (p : B → ℂ) : ℝ :=
  ∑ b, m b * ‖p b‖ ^ 2

/-- Newton's law in units where the gravitational constant is one. -/
def newton {B : Type*} [Fintype B] [DecidableEq B] (m : B → ℝ) (p a : B → ℂ) : Prop :=
  ∀ i, a i = ∑ j ∈ univ.erase i,
    (m j : ℂ) * (p j - p i) / (↑‖p j - p i‖ : ℂ) ^ 3

/-- A collision-free solution with center of mass at zero, on an open interval. -/
structure Solution {B : Type*} [Fintype B] [DecidableEq B]
    (m : B → ℝ) (s : Set ℝ) (q v a : ℝ → B → ℂ) : Prop where
  positive : ∀ i, 0 < m i
  domain : IsOpen s
  interval : Convex ℝ s
  position : ∀ t ∈ s, ∀ i, HasDerivAt (fun r => q r i) (v t i) t
  velocity : ∀ t ∈ s, ∀ i, HasDerivAt (fun r => v r i) (a t i) t
  centered : ∀ t ∈ s, ∑ i, (m i : ℂ) * q t i = 0
  regular : ∀ t ∈ s, Function.Injective (q t)
  equation : ∀ t ∈ s, newton m (q t) (a t)

/-! ## Claims -/

/-- Every solution of constant inertia whose positions span at most two
complex dimensions rotates uniformly, with no bound on the number of bodies. -/
def Claim.saari_planar_rank_two.{u} : Prop :=
  ∀ {B : Type u} [Fintype B] [DecidableEq B] [Nontrivial B]
    {m : B → ℝ} {s : Set ℝ} {q v a : ℝ → B → ℂ},
    Solution m s q v a →
    (∀ t ∈ s, ∀ r ∈ s, inertia m (q t) = inertia m (q r)) →
    Module.finrank ℂ (Submodule.span ℂ (q '' s)) ≤ 2 →
    ∃ ω : ℝ, ∀ t ∈ s, ∀ r ∈ s, ∀ i,
      q t i = Complex.exp ((ω : ℂ) * Complex.I * ((t : ℂ) - (r : ℂ))) * q r i

end TruthMines.Results.Saari
