/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Support
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.SimpleRootCoordinates

/-!
# Whittaker families and geometric output coefficients

The Whittaker functions may vary on the whole inducing torus. They
are not assumed constant on any of its circles. Use the actual simple
root character on the core upper unipotent groups.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open Matrix Topology Filter MeasureTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Results.SelfDualConverseSharpness

structure Whittaker (D : InducingData) (ε : K) (n : ℕ) where
  val : C(Label × G n, ℂ)
  equivariant : ∀ p (u : Gn.N n K) (g : G n),
    val (p,u.val * g) = D.ψ (ε * globalSimpleRootSum u) * val (p,g)
  smooth : ∀ᶠ k in 𝓝 (1 : G n), ∀ p g, val (p,g*k) = val (p,g)

/-- Determinant coefficient in the frame of (6.2.4) in arXiv:2608.09446v2,
prior to restriction at t = λc₁ in (5.2.5) in arXiv:2503.21648v3.
Here the second integration is over U₂ ∖ GL₂ using a group lift, so
the weight is |det y|⁻¹ᐟ² in place of the mirabolic weight. -/
def shell {U : Type} [TopologicalSpace U] (D : InducingData)
    (A : Whittaker D 1 4) (B : Whittaker D (-1) 2) (h : SectionLift U)
    (p : Label) (L : ℤ) (t : Kˣ) (u : U) : ℂ :=
  ∫ z : Lift,
    if ordInt ground (GeneralLinearGroup.det z.2) = L then
      h.val (z,u) * A.val (p,argument z.2 t * z.1) * B.val (p,z.2) /
        ((‖(t : K)‖ * Real.sqrt ‖(GeneralLinearGroup.det z.2 : K)‖ : ℝ) : ℂ)
    else 0 ∂Measure.haar

end TruthMines.Results.TripleProductFiberObstruction.Chart
