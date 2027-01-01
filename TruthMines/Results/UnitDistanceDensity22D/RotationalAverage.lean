module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Results.UnitDistanceDensity22D.Statement
public import TruthMines.Results.UnitDistanceDensity24D.Spherical22DProfile

/-!
# Rotational averaging in dimension 22

Specializes the `O(22)`-invariant planar rotation frame from `TruthMines.Core.Geometry.SphericalRotationalAverage`
and identifies `TruthMines.UnitDistanceDensity24D.omega22` with `sphericalOmega 22`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity22D

noncomputable section

open MeasureTheory Set Topology TruthMines.Core
open TruthMines.Core.Geometry.SphericalRotationalAverage
  (wallisIntegral wallisIntegral_zero wallisIntegral_succ_succ sphericalOmega)
open TruthMines.UnitDistanceDensity24D (omega22 omega22_eq_integral)

theorem wallisIntegral_20 : wallisIntegral 20 = 46189 * Real.pi / 262144 := by
  simp only [wallisIntegral_succ_succ, wallisIntegral_zero]
  ring

theorem omega22_eq_sphericalOmega (x : ℝ) : omega22 x = sphericalOmega 22 x := by
  rw [omega22_eq_integral, sphericalOmega]
  rw [wallisIntegral_20]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

def rotDomain : Set (Space22 × Space22) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotDomain 22

def rotUnitFirst (p : Space22 × Space22) : Space22 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitFirst p

def rotUnitSecond (p : Space22 × Space22) : Space22 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitSecond p

def rot2D (p : Space22 × Space22) (x0 x1 : ℝ) : Space22 :=
  x0 • rotUnitFirst p + x1 • rotUnitSecond p

theorem measurableSet_rotDomain : MeasurableSet rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_rotDomain 22

theorem measurable_rot2D (x0 x1 : ℝ) : Measurable (fun p : Space22 × Space22 => rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_rot2D 22 x0 x1

theorem volume_rotDomain_lt_top : volume rotDomain < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_lt_top 22

theorem volume_rotDomain_toReal_pos : 0 < (volume rotDomain).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_toReal_pos (by decide : 2 ≤ 22)

theorem norm_rot2D {p : Space22 × Space22} (hp : p ∈ rotDomain) (x0 x1 : ℝ) :
    ‖rot2D p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_rot2D hp x0 x1

theorem setIntegral_rotDomain_cos_inner (ξ : Space22) (x0 x1 : ℝ) :
    (∫ p in rotDomain, Real.cos (inner ℝ ξ (rot2D p x0 x1))) =
      omega22 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal := by
  rw [omega22_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_rotDomain_cos_inner (by decide : 2 ≤ 22) ξ x0 x1

end

end TruthMines.UnitDistanceDensity22D
