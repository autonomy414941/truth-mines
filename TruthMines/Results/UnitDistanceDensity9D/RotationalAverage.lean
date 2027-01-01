module

public import TruthMines.Core.Geometry.SphericalBesselProfiles
public import TruthMines.Results.UnitDistanceDensity9D.Statement
public import TruthMines.Results.UnitDistanceDensity9D.SphericalProfiles

/-!
# Rotational Averaging and Bochner Positivity in `ℝ⁹`

Specializes the `O(9)`-invariant planar rotation frame from
`TruthMines.Core.Geometry.SphericalRotationalAverage` and Bochner positive semidefiniteness from
`TruthMines.Core.Geometry.SphericalBesselProfiles` to `omega9`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity9D

noncomputable section

open MeasureTheory Set Topology TruthMines.Core

/-- Standard basis vector `e₀ = (1, 0, ..., 0) ∈ ℝ⁹`. -/
def e0 : Space9 := EuclideanSpace.single 0 (1 : ℝ)

/-- Standard basis vector `e₁ = (0, 1, 0, ..., 0) ∈ ℝ⁹`. -/
def e1 : Space9 := EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem e0_zero : e0 0 = 1 := by simp [e0]
@[simp] theorem e0_one : e0 1 = 0 := by simp [e0]
@[simp] theorem e1_one : e1 1 = 1 := by simp [e1]

theorem norm_e0 : ‖e0‖ = 1 := by
  simp [e0, PiLp.norm_single]

theorem norm_e1 : ‖e1‖ = 1 := by
  simp [e1, PiLp.norm_single]

theorem inner_e0 (y : Space9) : inner ℝ e0 y = y 0 := by
  simp [e0, EuclideanSpace.inner_single_left]

theorem inner_e1 (y : Space9) : inner ℝ e1 y = y 1 := by
  simp [e1, EuclideanSpace.inner_single_left]

/-- **Bochner Positive Semidefiniteness of `Ω₉(r · dist(·, ·))` on `ℝ⁹`**:
for any frequency scale `r ≥ 0`, finite point configuration `pts : Fin m → Space9`, and real
weights `z : Fin m → ℝ`,
`0 ≤ ∑ i, ∑ j, z i * z j * omega9 (r * dist (pts i) (pts j))`. -/
theorem omega9_matrix_posSemidef {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (pts : Fin m → Space9) (z : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, z i * z j * omega9 (r * dist (pts i) (pts j)) := by
  simp_rw [omega9_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalBesselProfiles.sphericalOmega_matrix_posSemidef (d := 9) (by omega) hr pts z

def rotDomain : Set (Space9 × Space9) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotDomain 9

def rotUnitFirst (p : Space9 × Space9) : Space9 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitFirst p

def rotUnitSecond (p : Space9 × Space9) : Space9 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitSecond p

def rot2D (p : Space9 × Space9) (x0 x1 : ℝ) : Space9 :=
  x0 • rotUnitFirst p + x1 • rotUnitSecond p

theorem measurableSet_rotDomain : MeasurableSet rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_rotDomain 9

theorem measurable_rot2D (x0 x1 : ℝ) : Measurable (fun p : Space9 × Space9 => rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_rot2D 9 x0 x1

theorem volume_rotDomain_lt_top : volume rotDomain < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_lt_top 9

theorem volume_rotDomain_toReal_pos : 0 < (volume rotDomain).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_toReal_pos (by decide : 2 ≤ 9)

theorem norm_rot2D {p : Space9 × Space9} (hp : p ∈ rotDomain) (x0 x1 : ℝ) :
    ‖rot2D p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_rot2D hp x0 x1

theorem setIntegral_rotDomain_cos_inner (ξ : Space9) (x0 x1 : ℝ) :
    (∫ p in rotDomain, Real.cos (inner ℝ ξ (rot2D p x0 x1))) =
      omega9 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal := by
  rw [omega9_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_rotDomain_cos_inner (by decide : 2 ≤ 9) ξ x0 x1

end

end TruthMines.Results.UnitDistanceDensity9D
