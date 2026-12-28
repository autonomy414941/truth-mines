module

public import TruthMines.Results.StationaryPrehorizonClosure.Statement

/-! # Critical fibers of the stationary Ernst potential

Use an arbitrary smooth four-dimensional stationary vacuum chart with
Killing field ∂t. At any null point one can label and orient a transverse
coordinate as z so that g₀₃ > 0. The twist is locally exact in vacuum.
The twist equation below evaluates T♭ ∧ (∂ᵢ)♭ ∧ dT♭ on the coordinate
volume, with (∂ᵢ)♭ denoting the metric dual of the i-th basis vector.

In each constant time section, for *every* twist value, the fiber where
the Killing norm is zero is covered by countably many smooth curves
away from local Killing prehorizons. This includes points where both
differentials vanish, with no prescribed vanishing order.
-/

@[expose] public section

open Set
open scoped ContDiff
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-- Countable smooth covering, without an exceptional set. -/
def CurveCovered (S : Set Vec4) : Prop :=
  ∃ (γ : ℕ → ℝ → Vec4) (D : ℕ → Set ℝ),
    (∀ n, IsOpen (D n) ∧ ContDiffOn ℝ ∞ (γ n) (D n)) ∧
    S ⊆ ⋃ n, γ n '' D n

/-- No sheet of constant twist at the stationary limit, except on local
Killing prehorizons. No regular value or second symmetry is assumed. -/
def Claim.null_ernst_fibers : Prop :=
  ∀ (g : Sym2Field4) (U : Set Vec4) (ψ : Vec4 → ℝ),
    SatisfiesEinsteinVacuum4 g U → IsKillingField4 timeField g U →
    ContDiffOn ℝ ∞ ψ U →
    (∀ p ∈ U, ∀ i, Real.sqrt (-(g p).det) * pderiv4 i ψ p =
      papapetrouFourForm4 timeField (fun _ => basisVec4 i) timeField g p) →
    ∀ t a : ℝ, CurveCovered {p ∈ U | p 0 = t ∧ 0 < g p 0 3 ∧
      g p 0 0 = 0 ∧ ψ p = a ∧ ¬ PrehorizonAt g U p}

end TruthMines.Results.ErnstFiberRigidity
