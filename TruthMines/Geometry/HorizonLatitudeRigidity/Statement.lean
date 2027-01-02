/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A uniform latitude estimate from the Einstein–Maxwell horizon stability form

See Gabach Clément and Reiris, arXiv:1306.1019, Theorems 4 and 5, and
Gabach Clément, Jaramillo and Reiris, arXiv:1207.6761. We work directly with
the reduced variational problem, in units where the area is 4π. No ambient
spacetime reconstruction or axial symmetry away from the surface is asserted.
-/

@[expose] public section
open Set
open scoped ContDiff
namespace TruthMines.Geometry.HorizonLatitudeRigidity

/-- In area latitude x the metric is dx²/F + F dφ². The rotation one-form
has axial part F rot dφ. The electromagnetic potentials E and B are in the
centered gauge. J is the centered cumulative total angular momentum, with
J(1) = 8π J_phys / Area. Primes denote derivatives in area latitude. -/
structure Data where
  F : ℝ → ℝ
  p : ℝ → ℝ
  rot : ℝ → ℝ
  E : ℝ → ℝ
  B : ℝ → ℝ
  J : ℝ → ℝ
  regF : ContDiff ℝ ∞ F
  regp : ContDiff ℝ ∞ p
  regrot : ContDiff ℝ ∞ rot
  regE : ContDiff ℝ ∞ E
  regB : ContDiff ℝ ∞ B
  regJ : ContDiff ℝ ∞ J
  pos : ∀ x ∈ Ioo (-1) 1, 0 < F x
  metric : ∀ x ∈ Icc (-1) 1, HasDerivAt F (2 * p x) x
  momentum : ∀ x ∈ Icc (-1) 1, HasDerivAt J
    (F x * rot x + B x * deriv E x - E x * deriv B x) x
  axis : F (-1) = 0 ∧ F 1 = 0 ∧ p (-1) = 1 ∧ p 1 = -1
  centered : E (-1) = -E 1 ∧ B (-1) = -B 1 ∧ J (-1) = -J 1

/-- The curvature is −p', and the normal electromagnetic energy is E'²+B'². -/
noncomputable def energy (m : Data) (u : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, m.F x * deriv u x ^ 2 -
    (deriv m.p x + m.F x * m.rot x ^ 2 + deriv m.E x ^ 2 + deriv m.B x ^ 2) * u x ^ 2

/-- Symmetrized stability on continuous, piecewise C¹ radial tests. -/
def Stable (m : Data) : Prop :=
  ∀ c ∈ Ioo (-1:ℝ) 1, ∀ u v : ℝ → ℝ, ContDiff ℝ 1 u → ContDiff ℝ 1 v → u c = v c →
    0 ≤ energy m u (-1) c + energy m v c 1

/-- All three squared deviations are controlled at the scale of the local
orbit, including arbitrarily close to either axis. The right hand side
vanishes at the extreme Kerr–Newman area. -/
def Claim.latitude_rigidity : Prop :=
  ∀ m : Data, Stable m → ∀ x ∈ Ioo (-1:ℝ) 1,
    let t := (1 - x ^ 2) / (1 + x ^ 2)
    let k := 2 * x / (1 + x ^ 2)
    let e := m.E 1
    let b := m.B 1
    let q := e ^ 2 + b ^ 2
    let j := m.J 1
    let H := 1 + t * q
    let X := m.F x + (m.E x - k * e) ^ 2 + (m.B x - k * b) ^ 2 + t ^ 2 * q
    let I := e * m.B x - b * m.E x
    H * ((X - 2 * t) ^ 2 + 4 * (m.J x - k * (j - I)) ^ 2) +
      4 * t * ((H * m.E x - k * e + t * j * b) ^ 2 +
        (H * m.B x - k * b - t * j * e) ^ 2) ≤
      4 * t ^ 2 * (1 - j ^ 2 - q ^ 2)

end TruthMines.Geometry.HorizonLatitudeRigidity
