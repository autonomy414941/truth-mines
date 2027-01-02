module

public import TruthMines.Results.VacuumBlackLensNonexistence.Statement.Spacetime

/-!
# Smooth Five-Dimensional Pure-Vacuum Black Lens Non-Existence

Formal specification of smooth (`C^∞`) five-dimensional asymptotically flat stationary
bi-axisymmetric pure-vacuum (`Ric(g) = 0`) black-lens non-existence (`p ≥ 2`) under the
geometric boundary and causality hypotheses of `SmoothVacuumBlackHoleExterior` (globally
hyperbolic exterior, asymptotically flat end, connected Killing horizon, and a transverse
spacelike section with compact core and smooth equivariant horizon collar).

`Claim.vacuumBlackLensNonexistence` is stated purely at the smooth Lorentzian manifold level
(`SmoothVacuumBlackHoleExterior`, without Weyl coordinates, rod diagrams, spectral data, or
uncoupled horizon gluing labels) and combines:

* non-vacuity in the nondegenerate surface-gravity regime (`κ > 0`, realized by 5D
  Schwarzschild–Tangherlini with horizon cross-section `H ≃ₜ S³`);
* non-vacuity in the degenerate surface-gravity regime (`κ = 0`, realized by 5D extremal
  equal-spin Myers–Perry with horizon cross-section `H ≃ₜ S³`);
* horizon topology and slice torus fixed-point classification: a spherical horizon has no
  ordinary exterior corners and a ring horizon has exactly one;
* exclusion of every lens space `L(p, q)` with `p ≥ 2` and `gcd(p, q) = 1`.

Exterior simple connectedness (`SmoothVacuumBlackHoleExterior.exterior_simplyConnected`),
regular-orbit Killing Gram signature (`SmoothVacuumBlackHoleExterior.regular_orbit_gram`),
absence of discrete cyclic isotropy on regular orbits, and finiteness of slice torus fixed
points (`Reduction.OrbitManifold.axisCorners_finite`) are derived internally from the
remaining fields of `SmoothVacuumBlackHoleExterior` and `Ric(g) = 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-- Smooth five-dimensional pure-vacuum black-lens non-existence within the explicitly
specified `SmoothVacuumBlackHoleExterior` class, with built-in non-vacuity witnesses in
both surface-gravity regimes (`κ > 0` and `κ = 0`). The witnesses are spherical in both cases. Ring existence within
this class is outside the formalized claim.

Every smooth five-dimensional asymptotically flat stationary bi-axisymmetric pure-vacuum
(`Ric(g) = 0`) single-horizon black hole exterior `S` satisfying the explicit fields of
`SmoothVacuumBlackHoleExterior` has compact connected
horizon cross-section `S.H` homeomorphic to `S³` with no torus fixed points on the slice, or
to `S¹ × S²` with exactly one torus fixed point on the slice. Nontrivial lens spaces
`L(p, q)` (`p ≥ 2`, `Nat.Coprime p q`) are excluded. Both surface-gravity regimes are realized
(`κ > 0` and `κ = 0`, each with `S.H ≃ₜ S³`). -/
def Claim.vacuumBlackLensNonexistence : Prop :=
  (∃ S : SmoothVacuumBlackHoleExterior, 0 < S.κ ∧ Nonempty (S.H ≃ₜ S3)) ∧
  (∃ S : SmoothVacuumBlackHoleExterior, S.κ = 0 ∧ Nonempty (S.H ≃ₜ S3)) ∧
  ∀ S : SmoothVacuumBlackHoleExterior,
    (let corners : Set S.M := {p ∈ S.slice | S.Φ₁ p = 0 ∧ S.Φ₂ p = 0}
     (Nonempty (S.H ≃ₜ S3) ∧ Nat.card corners = 0) ∨
       (Nonempty (S.H ≃ₜ S1xS2) ∧ Nat.card corners = 1)) ∧
    ∀ (p q : ℕ) [NeZero p], 2 ≤ p → Nat.Coprime p q →
      ¬ Nonempty (S.H ≃ₜ LensSpace p q)

end

end TruthMines.Results.VacuumBlackLensNonexistence
