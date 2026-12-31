module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Results.UnitDistanceDensity11D.Statement
public import TruthMines.Results.UnitDistanceDensity11D.SphericalProfiles

/-!
# Rotational Averaging in `ℝ¹¹`

Specializes the `O(11)`-invariant planar rotation frame from
`TruthMines.Core.Geometry.SphericalRotationalAverage` to `omega11`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity11D

noncomputable section

open MeasureTheory Set Topology TruthMines.Core

def rotDomain : Set (Space11 × Space11) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotDomain 11

def rotUnitFirst (p : Space11 × Space11) : Space11 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitFirst p

def rotUnitSecond (p : Space11 × Space11) : Space11 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.rotUnitSecond p

def rot2D (p : Space11 × Space11) (x0 x1 : ℝ) : Space11 :=
  x0 • rotUnitFirst p + x1 • rotUnitSecond p

theorem measurableSet_rotDomain : MeasurableSet rotDomain :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_rotDomain 11

theorem measurable_rot2D (x0 x1 : ℝ) : Measurable (fun p : Space11 × Space11 => rot2D p x0 x1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurable_rot2D 11 x0 x1

theorem volume_rotDomain_lt_top : volume rotDomain < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_lt_top 11

theorem volume_rotDomain_toReal_pos : 0 < (volume rotDomain).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_rotDomain_toReal_pos (by decide : 2 ≤ 11)

theorem norm_rot2D {p : Space11 × Space11} (hp : p ∈ rotDomain) (x0 x1 : ℝ) :
    ‖rot2D p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.norm_rot2D hp x0 x1

theorem setIntegral_rotDomain_cos_inner (ξ : Space11) (x0 x1 : ℝ) :
    (∫ p in rotDomain, Real.cos (inner ℝ ξ (rot2D p x0 x1))) =
      omega11 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal := by
  rw [omega11_eq_sphericalOmega]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_rotDomain_cos_inner (by decide : 2 ≤ 11) ξ x0 x1

end

end TruthMines.Results.UnitDistanceDensity11D
