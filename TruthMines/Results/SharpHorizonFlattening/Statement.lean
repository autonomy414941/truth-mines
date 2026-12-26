/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimal flattening from horizon stability

Gabach Clément and Reiris, *On the shape of rotating black-holes*,
arXiv:1306.1019, question after Theorem 2. We optimize over the smooth
intrinsic metrics allowed by the stability inequality (6), including smooth
nonzero rotational data for the sharpness direction. This is a statement about the force
of the stability inequality, without a stationary spacetime realization.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace TruthMines.Results.SharpHorizonFlattening

/-- Signed arclength measured from a reference parallel. -/
noncomputable def arc (h : ℝ → ℝ) (p x : ℝ) : ℝ := ∫ t in p..x, h t

/-- A smooth pole has odd signed radius in arclength. The unit slope
condition is imposed separately in the meridian data. -/
def RegularPole (r h : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g 0 ∧ (∀ t, g (-t) = -g t) ∧
    ∀ᶠ x in 𝓝 p, r x = g (arc h p x)

/-- A rotational two-sphere in arbitrary meridional coordinate, with metric
`h² dx² + r² dφ²` and azimuth of period 2π. `p` is the arclength derivative
of the orbit radius. Thus the curvature times the area density is `-p'`. -/
structure Meridian where
  a : ℝ
  b : ℝ
  lt : a < b
  h : ℝ → ℝ
  r : ℝ → ℝ
  p : ℝ → ℝ
  smooth_h : ContDiff ℝ ∞ h
  smooth_r : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ r x
  smooth_p : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ p x
  speed : ∀ x ∈ Icc a b, 0 < h x
  radius : ∀ x ∈ Ioo a b, 0 < r x
  slope : ∀ x ∈ Icc a b, HasDerivAt r (h x * p x) x
  north : r a = 0 ∧ p a = 1 ∧ RegularPole r h a
  south : r b = 0 ∧ p b = -1 ∧ RegularPole r h b

/-- The radial quadratic form of −Δ + K − |S|², divided by 2π,
for the axial one-form S = j r² dφ (equations (3)–(4) of the source). -/
noncomputable def energy (m : Meridian) (j u : ℝ → ℝ) (l d : ℝ) : ℝ :=
  ∫ x in l..d, (m.r x / m.h x * deriv u x ^ 2 - (deriv m.p x + m.h x * m.r x ^ 3 * j x ^ 2) * u x ^ 2)

/-- Intrinsic stability, tested on continuous probes piecewise C¹ with
one possible break. Such probes are in H¹, even at a pole. -/
def Stable (m : Meridian) (j : ℝ → ℝ) : Prop :=
  ∀ c ∈ Ioo m.a m.b, ∀ u v : ℝ → ℝ,
    (∀ x ∈ Icc m.a c, DifferentiableAt ℝ u x) → ContinuousOn (deriv u) (Icc m.a c) →
    (∀ x ∈ Icc c m.b, DifferentiableAt ℝ v x) → ContinuousOn (deriv v) (Icc c m.b) →
    u c = v c → 0 ≤ energy m j u m.a c + energy m j v c m.b

/-- The ratio of a parallel's circumference to twice the meridian length.
Taking all parallels is equivalent to taking the largest one on each sphere. -/
def ratios : Set ℝ :=
  {q | ∃ m : Meridian, Stable m (fun _ => 0) ∧ ∃ x ∈ Ioo m.a m.b,
    q = Real.pi * m.r x / arc m.h m.a m.b}

/-- For sharpness take a smooth one-form supported away from both axes.
A nonnegative coefficient positive at an interior parallel makes the
Komar integral, proportional to ∫ j h r³ dx, strictly positive. -/
def rotatingRatios : Set ℝ :=
  {q | ∃ (m : Meridian) (j : ℝ → ℝ), ContDiff ℝ ∞ j ∧
    (∀ᶠ x in 𝓝 m.a, j x = 0) ∧ (∀ᶠ x in 𝓝 m.b, j x = 0) ∧
    (∀ x, 0 ≤ j x) ∧ Stable m j ∧ ∃ x ∈ Ioo m.a m.b, 0 < j x ∧
    q = Real.pi * m.r x / arc m.h m.a m.b}

/-- The universal bound from intrinsic stability is optimal even if the
examples approaching it must carry nonzero angular momentum. -/
def Claim.sharp_horizon_flattening : Prop :=
  let C := Real.pi * (4 : ℝ) ^ (1 / 3 : ℝ) / 2
  C ∈ upperBounds ratios ∧ ∀ b < C, ∃ q ∈ rotatingRatios, b < q

end TruthMines.Results.SharpHorizonFlattening
