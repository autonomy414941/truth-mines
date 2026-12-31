/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.Statement

/-!
# Entry geometry for the periodic Gaussian-null identities

The first nine geometric and vacuum requirements of the frozen
specification, separated from the calibration and subsonic bound.
This is needed to derive the horizon lapse from the two lower-order
matching conditions in the Myers–Perry specialization, without using
the lapse calibration to prove itself.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Matrix TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

structure GaussianNullVacuumData4 (S : HorizonShell4) (Ω : ℝ) (g : MetricField) : Prop where
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (S.collar S.r₀)
  symmetric : ∀ x ∈ S.collar S.r₀, (g x).IsSymm
  section_spacelike : ∀ x ∈ S.collar S.r₀, ∀ w : E4,
    dot4 (S.gradR (proj4 x)) w = 0 → w ≠ 0 → 0 < form (g x) (embed4 0 w) (embed4 0 w)
  stationary_isometry : ∀ s, ∀ x ∈ S.collar S.r₀, ∀ u v,
    form (g (S.stationaryFlow Ω s x))
      (fderiv ℝ (S.stationaryFlow Ω s) x u) (fderiv ℝ (S.stationaryFlow Ω s) x v) = form (g x) u v
  vacuum : ∀ x ∈ S.collar S.r₀, ∀ i j,
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D g)) x i j = 0
  gaussian_null : ∀ x ∈ S.collar S.r₀, ∀ u, form (g x) (S.radialDir x) u = u 0
  horizon_null : ∀ x ∈ S.horizon, g x 0 0 = 0
  horizon_orthog : ∀ x ∈ S.horizon, ∀ w : E4,
    dot4 (S.gradR (proj4 x)) w = 0 → form (g x) (e 0) (embed4 0 w) = 0
  zero_surface_gravity : ∀ x ∈ S.horizon, S.radialDeriv (fun y => g y 0 0) x = 0

theorem SubsonicExtremalCollarVacuum.toGaussianNullVacuumData4
    {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) :
    GaussianNullVacuumData4 S Ω g :=
  ⟨hg.smooth, hg.symmetric, hg.section_spacelike, hg.stationary_isometry,
    hg.vacuum, hg.gaussian_null, hg.horizon_null, hg.horizon_orthog, hg.zero_surface_gravity⟩

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
