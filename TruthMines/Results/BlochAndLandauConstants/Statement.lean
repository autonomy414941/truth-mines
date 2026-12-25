module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Statements for Bloch's and Landau's Constants

Defines the classical **Bloch constant** `blochConstant`, the **univalent Bloch–Landau constant**
`univalentBlochConstant`, the **locally univalent Bloch constant** `locallyUnivalentBlochConstant`,
and **Landau's constant** `landauConstant` on the open unit disk `Metric.ball (0 : ℂ) 1`, together
with the settled certified lower-bound claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BlochAndLandauConstants

open Metric Set

/-- The **Bloch constant** `ℬ` is the supremum of radii `B` such that every holomorphic function
`f` on the open unit disk with `deriv f 0 = 1` maps some open subdomain `S ⊆ ball 0 1` injectively
onto an open disk of radius `B`. -/
noncomputable def blochConstant : ℝ :=
  sSup {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S}

/-- The **univalent Bloch–Landau constant** `ℬ_u` is the supremum of radii `B` such that every
injective holomorphic function `f` on the open unit disk with `deriv f 0 = 1` maps some open
subdomain `S ⊆ ball 0 1` injectively onto an open disk of radius `B`. -/
noncomputable def univalentBlochConstant : ℝ :=
  sSup {B : ℝ | ∀ f : ℂ → ℂ, InjOn f (ball 0 1) → DifferentiableOn ℂ f (ball 0 1) →
    deriv f 0 = 1 → ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S}

/-- The **locally univalent Bloch constant** `ℬ_∞` is the supremum of radii `B` such that every
locally univalent holomorphic function `f` on `ball 0 1` (`deriv f z ≠ 0` on `ball 0 1`) with
`deriv f 0 = 1` admits a holomorphic right inverse `g : ball w B → ball 0 1`. -/
noncomputable def locallyUnivalentBlochConstant : ℝ :=
  sSup {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    (∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0) →
    ∃ (w : ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball w B) ∧
      MapsTo g (ball w B) (ball 0 1) ∧ ∀ ζ ∈ ball w B, f (g ζ) = ζ}

/-- **Landau's constant** `ℒ` is the supremum of radii `B` such that every holomorphic function
`f` on the open unit disk with `deriv f 0 = 1` contains an open disk of radius `B` in
`f '' ball 0 1`. -/
noncomputable def landauConstant : ℝ :=
  sSup {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    ∃ x, ball x B ⊆ f '' ball 0 1}

/-- **Chen–Gauthier Bloch Constant Lower Bound (`FormalConjectures/Wikipedia/Bloch.lean`)**:
`ℬ ≥ √3 / 4 + 2 * 10^(-4)`. -/
def Claim.blochConstantChenGauthierBound : Prop :=
  Real.sqrt 3 / 4 + 2 * (10 : ℝ) ^ (-4 : ℤ) ≤ blochConstant

/-- **Improved Radical Bloch Constant Lower Bound (`√3 / 4 + 77 / 5000`)**:
`ℬ ≥ √3 / 4 + 77 / 5000 = √3 / 4 + 0.0154`, strictly exceeding Wikström's 2026 bound. -/
def Claim.blochConstantImprovedRadicalBound : Prop :=
  Real.sqrt 3 / 4 + (77 : ℝ) / 5000 ≤ blochConstant

/-- **Certified Rational Bloch Constant Lower Bound (`44841271 / 100000000`)**:
`ℬ ≥ 44841271 / 100000000 = 0.44841271`. -/
def Claim.blochConstantCertifiedRationalBound : Prop :=
  (44841271 : ℝ) / 100000000 ≤ blochConstant

/-- **Certified Rational Locally Univalent Bloch Constant Lower Bound (`44841271 / 100000000`)**. -/
def Claim.locallyUnivalentBlochConstantCertifiedRationalBound : Prop :=
  (44841271 : ℝ) / 100000000 ≤ locallyUnivalentBlochConstant

/-- **Certified Rational Univalent Bloch–Landau Constant Lower Bound (`44841271 / 100000000`)**. -/
def Claim.univalentBlochConstantCertifiedRationalBound : Prop :=
  (44841271 : ℝ) / 100000000 ≤ univalentBlochConstant

/-- **Certified Rational Landau Constant Lower Bound (`44841271 / 100000000`)**. -/
def Claim.landauConstantCertifiedRationalBound : Prop :=
  (44841271 : ℝ) / 100000000 ≤ landauConstant

end TruthMines.Results.BlochAndLandauConstants
