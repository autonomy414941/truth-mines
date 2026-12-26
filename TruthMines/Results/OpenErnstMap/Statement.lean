module

public import TruthMines.Results.StationaryPrehorizonClosure.Statement

/-! # Local openness of the stationary Ernst map at a critical point

A smooth stationary vacuum chart with T = ∂t. At a null point of T
some spatial coordinate can be labeled and oriented so g₀₃ > 0.
We work on an arbitrary constant-time section. The four-form relation
uses the volume density to specify any local primitive of the twist.
-/

@[expose] public section

open Set
open scoped ContDiff
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.OpenErnstMap

/-- At a simultaneous critical point on the stationary limit off local
Killing prehorizons, the image of every sufficiently small spatial ball
contains a ball about the central value with a polynomial radius.
No regularity of the stationary limit or finite order is assumed. -/
def Claim.critical_ernst_open : Prop :=
  ∀ (g : Sym2Field4) (U : Set Vec4) (ψ : Vec4 → ℝ),
    SatisfiesEinsteinVacuum4 g U → IsKillingField4 timeField g U →
    ContDiffOn ℝ ∞ ψ U →
    (∀ p ∈ U, ∀ i, Real.sqrt (-(g p).det) * pderiv4 i ψ p =
      papapetrouFourForm4 timeField (fun _ => basisVec4 i) timeField g p) →
    ∀ p ∈ U, 0 < g p 0 3 → g p 0 0 = 0 →
    (∀ i, pderiv4 i (fun x => g x 0 0) p = 0 ∧ pderiv4 i ψ p = 0) →
    ¬ PrehorizonAt g U p →
    ∃ (N : ℕ) (c R : ℝ), 0 < N ∧ 0 < c ∧ 0 < R ∧
      ∀ r : ℝ, 0 < r → r < R → ∀ b a : ℝ, |b| + |a - ψ p| < c * r ^ N →
      ∃ q ∈ U, q 0 = p 0 ∧ dist q p < r ∧ g q 0 0 = b ∧ ψ q = a

end TruthMines.Results.OpenErnstMap
