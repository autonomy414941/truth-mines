module

public import TruthMines.Results.VacuumBlackLensNonexistence.Statement.Spacetime
public import TruthMines.Results.WeylBlackLens.Statement

/-!
# Smooth Five-Dimensional Pure-Vacuum Black Lens Non-Existence

Formal specification of smooth (`C^∞`) five-dimensional asymptotically flat stationary
bi-axisymmetric pure-vacuum (`Ric(g) = 0`) black-lens non-existence (`p ≥ 2`), connecting
the manifold-level spacetime hypotheses (`SmoothVacuumBlackHoleExterior`) and the
cohomogeneity-one `T²` horizon cross-section topology (`CohomogeneityOneTorusHorizon`) to
the merged chart-level Weyl exclusion `TruthMines.Results.WeylBlackLens.Claim.vacuumLens`.

* `Target.vacuumBlackLensNonexistence` records the full unconditional flagship manifold
  theorem (to be promoted to `Claim.vacuumBlackLensNonexistence` once the `B1`/`B2`
  manifold-to-Weyl reduction modules discharge `WeylReduction` unconditionally).
* `Claim.weylLensExclusion` establishes the `B3` cohomogeneity-one `T²` solid-torus gluing
  and lens-exclusion bridge from `TruthMines.Results.WeylBlackLens.VacuumExterior` (and
  `WeylReduction`), proving that every admitted horizon cross-section is homeomorphic to
  `S³` or `S¹ × S²` and cannot be homeomorphic to any lens space `L(p, q)` with `p ≥ 2`
  and `gcd(p, q) = 1`.
* `Claim.nonvacuousWitnesses` establishes joint satisfiability (non-vacuity) of the full
  `SmoothVacuumBlackHoleExterior` specification in both the nondegenerate (`κ > 0`,
  5D Schwarzschild–Tangherlini) and degenerate (`κ = 0`, 5D extremal equal-spin
  Myers–Perry) regimes.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-- Smooth manifold-to-Weyl reduction linking a 5D pure-vacuum black hole exterior `S`
to a Weyl chart exterior `WeylBlackLens.VacuumExterior w e`:
the horizon length vanishes iff `S` is degenerate (`e.h = 0 ↔ S.κ = 0`, where the
degenerate horizon collapses to `(0, 0)` and is resolved in polar coordinates
`(R, t) = (√(x² + y²), x / R)`), and the horizon-adjacent primitive axis lattice vectors
match `(S.v_L, S.v_R)` up to sign. -/
structure WeylReduction (S : SmoothVacuumBlackHoleExterior)
    (w : WeylBlackLens.Weyl) (e : WeylBlackLens.Pattern) : Prop where
  exterior : WeylBlackLens.VacuumExterior w e
  degenerate_iff : e.h = 0 ↔ S.κ = 0
  left_axis : e.left.rod e.h = S.v_L ∨ e.left.rod e.h = (-S.v_L.1, -S.v_L.2)
  right_axis : e.right.rod e.h = S.v_R ∨ e.right.rod e.h = (-S.v_R.1, -S.v_R.2)

/-- Flagship target proposition for unconditional smooth 5D pure-vacuum black-lens
non-existence: every smooth 5D asymptotically flat stationary bi-axisymmetric pure-vacuum
black hole exterior has horizon cross-section homeomorphic to `S³` or `S¹ × S²`, and
never homeomorphic to a nontrivial lens space `L(p, q)` (`p ≥ 2`, `gcd(p, q) = 1`). -/
def Target.vacuumBlackLensNonexistence : Prop :=
  ∀ S : SmoothVacuumBlackHoleExterior,
    (Nonempty (S.H ≃ₜ S3) ∨ Nonempty (S.H ≃ₜ S1xS2)) ∧
    ∀ (p q : ℕ) [NeZero p], 2 ≤ p → Nat.Coprime p q →
      ¬ Nonempty (S.H ≃ₜ LensSpace p q)

/-- `B3` cohomogeneity-one `T²` gluing and Weyl lens-exclusion bridge:
every smooth 5D pure-vacuum black hole exterior `S` admitting a `WeylReduction` into
`WeylBlackLens.VacuumExterior` has horizon lattice determinant `|det(v_L, v_R)| ∈ {0, 1}`,
horizon cross-section homeomorphic to `S³` (when `|det| = 1`) or `S¹ × S²` (when `det = 0`),
and cannot have horizon cross-section homeomorphic to any lens space `L(p, q)` with `p ≥ 2`
and `gcd(p, q) = 1`. -/
def Claim.weylLensExclusion : Prop :=
  ∀ (S : SmoothVacuumBlackHoleExterior)
    (w : WeylBlackLens.Weyl) (e : WeylBlackLens.Pattern),
    WeylReduction S w e →
      ((latticeDet S.v_L S.v_R).natAbs = 1 ∧ Nonempty (S.H ≃ₜ S3) ∨
       latticeDet S.v_L S.v_R = 0 ∧ Nonempty (S.H ≃ₜ S1xS2)) ∧
      ∀ (p q : ℕ) [NeZero p], 2 ≤ p → Nat.Coprime p q →
        ¬ Nonempty (S.H ≃ₜ LensSpace p q)

/-- Non-vacuity of the flagship `SmoothVacuumBlackHoleExterior` specification across both
surface-gravity regimes: there exist explicit smooth 5D pure-vacuum witnesses with
`κ > 0` (5D Schwarzschild–Tangherlini) and with `κ = 0` (5D extremal equal-spin
Myers–Perry), both with `S³` horizon cross-section. -/
def Claim.nonvacuousWitnesses : Prop :=
  (∃ S : SmoothVacuumBlackHoleExterior, 0 < S.κ ∧ Nonempty (S.H ≃ₜ S3)) ∧
  (∃ S : SmoothVacuumBlackHoleExterior, S.κ = 0 ∧ Nonempty (S.H ≃ₜ S3))

end

end TruthMines.Results.VacuumBlackLensNonexistence
