/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.CubicNullContinuation.Statement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A frequency obstruction to the emergence of waves across a timelike torus

A smooth wave–transport system can have arbitrary normal variation of its symbol.
An upper bound on the angular frequency in terms of the vanishing mass rules out
a nonzero solution supported on one side. Only the wave variables enter this bound.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.LogarithmicWaveContinuation
open CubicNullContinuation Real

/-- The squared L² norm of a list of fields on a transverse torus. -/
def mass {n : ℕ} (u : Fin n → Profile) (r : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ∑ i, ((u i).val (r,x,y))^2

def density (u : Profile) (p : Point) : ℝ :=
  (u.val p)^2 + ((dr u).val p)^2 + ((dx u).val p)^2 + ((dy u).val p)^2

/-- The logarithmic angular frequency scale squared, including a zero-mass convention. -/
def allowance (H : ℝ) : ℝ := H * (-log H)^2 * (log (-log H))^3

/-- A smooth system on a collar, supported on the nonnegative side.
The positive tangential direction is x. Both y and r may enter every coefficient. -/
def supported {n l : ℕ} (g : Matrix2) (v w : Profile)
    (u : Fin n → Profile) (z : Fin l → Profile) (R δ C : ℝ) : Prop :=
  0 < R ∧ 0 < δ ∧ 0 < C ∧
  (∀ p : Point, 0 < p.1 → p.1 ≤ R → δ ≤ g.a.val p) ∧
  (∀ p : Point, 0 < p.1 → p.1 ≤ R →
    (∑ i, ((wave g (u i)).val p)^2) + (∑ j, ((transport v w (z j)).val p)^2) ≤
      C * ((∑ i, density (u i) p) + ∑ j, ((z j).val p)^2)) ∧
  (∀ p : Point, p.1 ≤ 0 → (∀ i, (u i).val p = 0) ∧ (∀ j, (z j).val p = 0))

/-- An angular Rayleigh quotient condition at positive small masses.
There is no convexity or partial analyticity hypothesis on the operator. -/
def Claim.continuation : Prop :=
  ∀ (n l : ℕ) (g : Matrix2) (v w : Profile)
    (u : Fin n → Profile) (z : Fin l → Profile) (R δ C D : ℝ),
    supported g v w u z R δ C → 0 < D →
    (∀ r : ℝ, 0 < r → r ≤ R → 0 < mass u r → mass u r ≤ exp (-16) →
      mass (dy ∘ u) r ≤ D * allowance (mass u r)) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Point, p.1 ≤ ε →
      (∀ i, (u i).val p = 0) ∧ (∀ j, (z j).val p = 0)

/-- In particular one may prescribe the nonquasianalytic derivative scale
(k log(k+2)^(3/2))^k in y alone. The norms here are squared. -/
def Claim.ultradifferentiable : Prop :=
  ∀ (n l : ℕ) (g : Matrix2) (v w : Profile)
    (u : Fin n → Profile) (z : Fin l → Profile) (R δ C D : ℝ),
    supported g v w u z R δ C → 0 < D →
    (∀ r : ℝ, 0 < r → r ≤ R → ∀ k : ℕ, 1 ≤ k →
      mass (dy^[k] ∘ u) r ≤ (D * (k:ℝ)^2 * (log (k+2:ℝ))^3)^k) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Point, p.1 ≤ ε →
      (∀ i, (u i).val p = 0) ∧ (∀ j, (z j).val p = 0)

end TruthMines.Results.LogarithmicWaveContinuation
