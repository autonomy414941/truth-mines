module

public import TruthMines.Core.Geometry.SphericalBesselProfiles
public import TruthMines.Results.UnitDistanceDensity5D.Statement
public import TruthMines.Results.UnitDistanceDensity5D.SphericalProfiles

/-!
# Rotational Averaging and Bochner Positivity in `ℝ⁵`

Specializes the `O(5)`-invariant planar rotation frame from
`TruthMines.Core.Geometry.SphericalRotationalAverage` and Bochner positive semidefiniteness from
`TruthMines.Core.Geometry.SphericalBesselProfiles` to `omega5`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity5D

noncomputable section

open MeasureTheory Set Topology TruthMines.Core

/-- **Bochner Positive Semidefiniteness of `Ω₅(r · dist(·, ·))` on `ℝ⁵`**:
for any frequency scale `r ≥ 0`, finite point configuration `pts : Fin m → Space5`, and real
weights `z : Fin m → ℝ`,
`0 ≤ ∑ i, ∑ j, z i * z j * omega5 (r * dist (pts i) (pts j))`. -/
theorem omega5_matrix_posSemidef {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (pts : Fin m → Space5) (z : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, z i * z j * omega5 (r * dist (pts i) (pts j)) := by
  simp_rw [omega5_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalBesselProfiles.sphericalOmega_matrix_posSemidef (d := 5) (by omega) hr pts z

def rotDomain : Set (Space5 × Space5) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotDomain 5

def rotUnitFirst (p : Space5 × Space5) : Space5 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitFirst p

def rotUnitSecond (p : Space5 × Space5) : Space5 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitSecond p

def rot2D (p : Space5 × Space5) (x0 x1 : ℝ) : Space5 :=
  x0 • rotUnitFirst p + x1 • rotUnitSecond p

theorem measurableSet_rotDomain : MeasurableSet rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_rotDomain 5

theorem measurable_rot2D (x0 x1 : ℝ) : Measurable (fun p : Space5 × Space5 => rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_rot2D 5 x0 x1

theorem volume_rotDomain_lt_top : volume rotDomain < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_lt_top 5

theorem volume_rotDomain_toReal_pos : 0 < (volume rotDomain).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_toReal_pos (by decide : 2 ≤ 5)

theorem norm_rot2D {p : Space5 × Space5} (hp : p ∈ rotDomain) (x0 x1 : ℝ) :
    ‖rot2D p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_rot2D hp x0 x1

theorem setIntegral_rotDomain_cos_inner (ξ : Space5) (x0 x1 : ℝ) :
    (∫ p in rotDomain, Real.cos (inner ℝ ξ (rot2D p x0 x1))) =
      omega5 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal := by
  rw [omega5_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_rotDomain_cos_inner (by decide : 2 ≤ 5) ξ x0 x1

end

end TruthMines.Results.UnitDistanceDensity5D
