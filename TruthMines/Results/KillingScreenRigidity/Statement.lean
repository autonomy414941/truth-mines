module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.Statement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # A two-dimensional test for a local Killing prehorizon

The metric and the Killing field are arbitrary in a smooth vacuum chart.
All test data are on a single spacelike disk. The radial curves have unit
speed and are orthogonal to the Killing field and to the angular curves.
For example take the exponential image of a small disk in a spacelike
two-plane orthogonal to the null Killing vector at its center. The Gauss
lemma and conservation of Killing momentum give the radial conditions.
No sign of the norm off the disk, rotational symmetry, or nontrapping
hypothesis is used.
-/

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.KillingScreenRigidity

abbrev Plane := ℝ × ℝ
abbrev Surface := Plane → Vec4

def ray (θ : ℝ) : Plane := (cos (θ - π), sin (θ - π))

def tangent (θ : ℝ) : Plane := (-sin (θ - π), cos (θ - π))

def point (d : Surface) (r θ : ℝ) : Vec4 := d (r • ray θ)

def radial (d : Surface) (r θ : ℝ) : Vec4 :=
  fderiv ℝ d (r • ray θ) (ray θ)

/-- Angular velocity divided by radius, defined also at the center. -/
def angular (d : Surface) (r θ : ℝ) : Vec4 :=
  fderiv ℝ d (r • ray θ) (tangent θ)

def width (g : Sym2Field4) (d : Surface) (r θ : ℝ) : ℝ :=
  √(quadForm4 (g (point d r θ)) (angular d r θ))

def pairing (g : Sym2Field4) (T : VecField4) (d : Surface) (r θ : ℝ) : ℝ :=
  bilinForm4 (g (point d r θ)) (T (point d r θ)) (angular d r θ)

/-- Geodesic polar coordinates on the induced Riemannian disk with radial
Killing momentum zero. The assumptions only concern a neighborhood of zero. -/
def ScreenDisk (g : Sym2Field4) (T : VecField4) (U : Set Vec4) (d : Surface) : Prop :=
  (∀ᶠ a in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ d a) ∧
  ∀ᶠ r in 𝓝 (0 : ℝ), ∀ θ : ℝ,
    point d r θ ∈ U ∧
    quadForm4 (g (point d r θ)) (radial d r θ) = 1 ∧
    0 < quadForm4 (g (point d r θ)) (angular d r θ) ∧
    bilinForm4 (g (point d r θ)) (radial d r θ) (angular d r θ) = 0 ∧
    bilinForm4 (g (point d r θ)) (T (point d r θ)) (radial d r θ) = 0

/-- Arclength integral of twice the positive part of the Killing norm
minus the squared norm of the tangential projection. We cancel the common
radius factor in the two integrals. In particular this condition holds
whenever the Killing field is causal on the disk alone. -/
def CircleBound (g : Sym2Field4) (T : VecField4) (d : Surface) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ),
    (∫ θ in (0 : ℝ)..2 * π, (2 * width g d r θ *
      max (killingNorm4 T g (point d r θ)) 0 - pairing g T d r θ ^ 2 / width g d r θ)) ≤ 0

/-- The entire disk germ is orthogonal to the Killing field, which is
null and nonzero there. Its local Killing flow thus sweeps out a null
hypersurface with this field as normal. -/
def Claim.screen_disk_rigidity : Prop :=
  ∀ (g : Sym2Field4) (T : VecField4) (U : Set Vec4) (d : Surface),
    SatisfiesEinsteinVacuum4 g U → IsKillingField4 T g U →
    T (d 0) ≠ 0 → killingNorm4 T g (d 0) = 0 →
    ScreenDisk g T U d → CircleBound g T d →
    ∀ᶠ a in 𝓝 (0 : Plane), T (d a) ≠ 0 ∧ killingNorm4 T g (d a) = 0 ∧
      ∀ v : Plane, bilinForm4 (g (d a)) (T (d a)) (fderiv ℝ d a v) = 0

end TruthMines.Results.KillingScreenRigidity
end
