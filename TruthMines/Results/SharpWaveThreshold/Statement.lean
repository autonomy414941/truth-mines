/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp failure of sideways continuation at a totally geodesic timelike torus

The model has two compact tangential coordinates x,y. The time variable is y.
All entries of the solution and of the Hermitian potential have the indicated
angular regularity. The principal part is fixed and real analytic.
-/

@[expose] public section
noncomputable section
open scoped ContDiff ComplexConjugate
namespace TruthMines.Results.SharpWaveThreshold

abbrev Point := ℝ × ℝ × ℝ
abbrev Field := Point → ℂ

/-- An analytic wave operator with both null rulings in the initial torus. -/
def wave (u : Field) (p : Point) : ℂ :=
  iteratedDeriv 2 (fun r => u (r,p.2.1,p.2.2)) p.1 +
  iteratedDeriv 2 (fun x => u (p.1,x,p.2.2)) p.2.1 -
  (1+(p.1:ℂ)^2) * iteratedDeriv 2 (fun y => u (p.1,p.2.1,y)) p.2.2

/-- A smooth periodic field supported in r ≥ 0 with uniform angular derivative bounds. -/
def regular (β D : ℝ) (f : Field) : Prop :=
  ContDiff ℝ ∞ f ∧
  (∀ r x y : ℝ, f (r,x+1,y) = f (r,x,y)) ∧
  (∀ r x y : ℝ, f (r,x,y+1) = f (r,x,y)) ∧
  (∀ p : Point, p.1 ≤ 0 → f p = 0) ∧
  (∀ (r x y : ℝ) (k : ℕ), 1 ≤ k →
    ‖iteratedDeriv k (fun t => f (r,x,t)) y‖ ≤
      (D * (k:ℝ) * (Real.log (k+2:ℝ))^β)^k)

/-- For every exponent above 3/2 there is an invisible solution of a
two-component system with Hermitian zero-order potential. Taking real and
imaginary parts gives four real components and a real symmetric potential. -/
def Claim.invisible : Prop :=
  ∀ β : ℝ, 3/2 < β → ∃ (D R : ℝ) (u : Bool → Field) (V : Bool → Bool → Field),
    0 < D ∧ 0 < R ∧ (∀ i, regular β D (u i)) ∧ (∀ i j, regular β D (V i j)) ∧
    (∀ i j p, V i j p = conj (V j i p)) ∧
    ∀ p : Point, 0 < p.1 → p.1 < R →
      (∃ i, u i p ≠ 0) ∧
      ∀ i, wave (u i) p = V i i p * u i p + V i (!i) p * u (!i) p

end TruthMines.Results.SharpWaveThreshold
