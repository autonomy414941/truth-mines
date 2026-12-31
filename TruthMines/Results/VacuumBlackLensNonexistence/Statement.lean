module

public import TruthMines.Results.VacuumBlackLensNonexistence.Statement.Spacetime

/-!
# Smooth Five-Dimensional Pure-Vacuum Black Lens Non-Existence

Formal specification of smooth (`C^∞`) five-dimensional asymptotically flat stationary
bi-axisymmetric pure-vacuum (`Ric(g) = 0`) black-lens non-existence (`p ≥ 2`) under the
explicit geometric hypotheses of `SmoothVacuumBlackHoleExterior` (in particular simply
connected globally hyperbolic exterior, regular-orbit Gram signature, finite torus fixed
points on a transverse spacelike section and its smooth horizon collar).

`Claim.vacuumBlackLensNonexistence` is stated purely at the smooth Lorentzian manifold level
(`SmoothVacuumBlackHoleExterior`, without Weyl coordinates, rod diagrams, spectral data, or
uncoupled horizon gluing labels) and combines:

* non-vacuity in the nondegenerate surface-gravity regime (`κ > 0`, realized by 5D
  Schwarzschild–Tangherlini with horizon cross-section `H ≃ₜ S³`);
* non-vacuity in the degenerate surface-gravity regime (`κ = 0`, realized by 5D extremal
  equal-spin Myers–Perry with horizon cross-section `H ≃ₜ S³`);
* unconditional horizon topology classification and nontrivial lens-space exclusion for every
  `S : SmoothVacuumBlackHoleExterior`: `H` is homeomorphic to `S³` or `S¹ × S²`, and cannot
  be homeomorphic to any lens space `L(p, q)` with `p ≥ 2` and `gcd(p, q) = 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-- Smooth five-dimensional pure-vacuum black-lens non-existence within the explicitly
specified `SmoothVacuumBlackHoleExterior` class, with built-in non-vacuity witnesses in
both surface-gravity regimes (`κ > 0` and `κ = 0`). No chart-level reduction is assumed.

Every smooth five-dimensional asymptotically flat stationary bi-axisymmetric pure-vacuum
(`Ric(g) = 0`) single-horizon black hole exterior `S` (satisfying the Hollands–Yazadjiev /
Chruściel Def. 4.1 hypotheses in `SmoothVacuumBlackHoleExterior`) has compact connected
horizon cross-section `S.H` homeomorphic to `S³` or `S¹ × S²`, and never homeomorphic to any
nontrivial lens space `L(p, q)` (`p ≥ 2`, `Nat.Coprime p q`). Both surface-gravity regimes
are realized (`κ > 0` and `κ = 0`, each with `S.H ≃ₜ S³`). -/
def Claim.vacuumBlackLensNonexistence : Prop :=
  (∃ S : SmoothVacuumBlackHoleExterior, 0 < S.κ ∧ Nonempty (S.H ≃ₜ S3)) ∧
  (∃ S : SmoothVacuumBlackHoleExterior, S.κ = 0 ∧ Nonempty (S.H ≃ₜ S3)) ∧
  ∀ S : SmoothVacuumBlackHoleExterior,
    (Nonempty (S.H ≃ₜ S3) ∨ Nonempty (S.H ≃ₜ S1xS2)) ∧
    ∀ (p q : ℕ) [NeZero p], 2 ≤ p → Nat.Coprime p q →
      ¬ Nonempty (S.H ≃ₜ LensSpace p q)

end

end TruthMines.Results.VacuumBlackLensNonexistence
