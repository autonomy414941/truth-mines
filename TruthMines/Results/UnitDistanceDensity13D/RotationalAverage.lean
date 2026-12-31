module

public import TruthMines.Core.Geometry.SphericalBesselProfiles
public import TruthMines.Results.UnitDistanceDensity13D.Statement
public import TruthMines.Results.UnitDistanceDensity13D.SphericalProfiles

/-!
# Rotational Averaging and Bochner Positivity in `ℝ¹³`

Specializes the `O(13)`-invariant planar rotation frame from
`TruthMines.Core.Geometry.SphericalRotationalAverage` and Bochner positive semidefiniteness from
`TruthMines.Core.Geometry.SphericalBesselProfiles` to `omega13`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity13D

noncomputable section

open MeasureTheory Set Topology TruthMines.Core

/-- Standard basis vector `e₀ = (1, 0, ..., 0) ∈ ℝ¹³`. -/
def eZero : Space13 := EuclideanSpace.single 0 (1 : ℝ)

/-- Standard basis vector `e₁ = (0, 1, 0, ..., 0) ∈ ℝ¹³`. -/
def eOne : Space13 := EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem eZero_zero : eZero 0 = 1 := by simp [eZero]
@[simp] theorem eZero_one : eZero 1 = 0 := by simp [eZero]
@[simp] theorem eOne_one : eOne 1 = 1 := by simp [eOne]

theorem norm_eZero : ‖eZero‖ = 1 := by
  simp [eZero, PiLp.norm_single]

theorem norm_eOne : ‖eOne‖ = 1 := by
  simp [eOne, PiLp.norm_single]

theorem inner_eZero (y : Space13) : inner ℝ eZero y = y 0 := by
  simp [eZero, EuclideanSpace.inner_single_left]

theorem inner_eOne (y : Space13) : inner ℝ eOne y = y 1 := by
  simp [eOne, EuclideanSpace.inner_single_left]

/-- **Bochner Positive Semidefiniteness of `Ω₁₃(r · dist(·, ·))` on `ℝ¹³`**:
for any frequency scale `r ≥ 0`, finite point configuration `pts : Fin m → Space13`, and real
weights `z : Fin m → ℝ`,
`0 ≤ ∑ i, ∑ j, z i * z j * omega13 (r * dist (pts i) (pts j))`. -/
theorem omega13_matrix_posSemidef {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (pts : Fin m → Space13) (z : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, z i * z j * omega13 (r * dist (pts i) (pts j)) := by
  simp_rw [omega13_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalBesselProfiles.sphericalOmega_matrix_posSemidef (d := 13) (by omega) hr pts z

def rotDomain : Set (Space13 × Space13) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotDomain 13

def rotUnitFirst (p : Space13 × Space13) : Space13 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitFirst p

def rotUnitSecond (p : Space13 × Space13) : Space13 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitSecond p

def rotTwoDim (p : Space13 × Space13) (x0 x1 : ℝ) : Space13 :=
  x0 • rotUnitFirst p + x1 • rotUnitSecond p

theorem measurableSet_rotDomain : MeasurableSet rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_rotDomain 13

theorem measurable_rotTwoDim (x0 x1 : ℝ) :
    Measurable (fun p : Space13 × Space13 => rotTwoDim p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_rot2D 13 x0 x1

theorem volume_rotDomain_lt_top : volume rotDomain < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_lt_top 13

theorem volume_rotDomain_toReal_pos : 0 < (volume rotDomain).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_toReal_pos (by decide : 2 ≤ 13)

theorem norm_rotTwoDim {p : Space13 × Space13} (hp : p ∈ rotDomain) (x0 x1 : ℝ) :
    ‖rotTwoDim p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_rot2D hp x0 x1

theorem setIntegral_rotDomain_cos_inner (ξ : Space13) (x0 x1 : ℝ) :
    (∫ p in rotDomain, Real.cos (inner ℝ ξ (rotTwoDim p x0 x1))) =
      omega13 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal := by
  rw [omega13_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_rotDomain_cos_inner (by decide : 2 ≤ 13) ξ x0 x1

end

end TruthMines.Results.UnitDistanceDensity13D
