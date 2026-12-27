module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.HorizonModel

/-! # The actual area and warped metrics on the marked orbit chart

The horizontal coordinate pair is the orbit plane of the cosmological
Einstein reduction. The third coordinate is the local auxiliary circle
coordinate; no common period smoothing the two horizons is stipulated.
All differential operators below apply to fields, not independent jets. -/
@[expose] public noncomputable section

open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates

abbrev Fields := Routhian.VacuumFields

/-- Squared base conformal scale in the area metric. -/
def areaScale (F : Fields) (p : OrbitPlane) : ℝ := Real.exp (2*F.k p)

/-- Length density of the area metric that extends to the closed rectangle.
Unlike exp(a+log V), this vanishes at the two collapsed axes. -/
def completionDensity (F : Fields) (p : OrbitPlane) : ℝ := F.axial p * Real.exp (F.conformal p)

@[simp] theorem completionDensity_axis (F : Fields) {p : OrbitPlane} (h : F.axial p=0) :
    completionDensity F p=0 := by simp [completionDensity,h]

/-- The cyclic Gram determinant radius, not prescribed in advance. -/
def orbitRadius (F : Fields) (p : OrbitPlane) : ℝ := F.lapse p * F.axial p

/-- Actual horizontal bilinear form of the area metric on chart vectors. -/
def areaMetric (μ : ℝ) (F : Fields) (p v w : OrbitPlane) : ℝ :=
  areaScale F p * (μ^2 * v.1*w.1 + v.2*w.2)

/-- Chart bilinear form of the warped auxiliary metric on the horizontal
plane and the actual angular tangent coordinate. -/
def warpedMetric (μ : ℝ) (F : Fields) (p : OrbitPlane) (v w : OrbitPlane × ℝ) : ℝ :=
  areaMetric μ F p v.1 w.1 + (orbitRadius F p)^2*v.2*w.2

/-- The Laplace–Beltrami operator of the area metric on scalars in its
conformal coordinates. The constant coordinate modulus is retained. -/
def areaLap (μ : ℝ) (F : Fields) (f : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalLaplacian μ f p / areaScale F p

/-- Divergence-form Laplacian of the warped metric on circle-invariant scalars. -/
def warpedLap (μ : ℝ) (F : Fields) (f : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalDiv μ (orbitRadius F) f p / (areaScale F p * orbitRadius F p)

/-- Gaussian curvature expression of the actual conformal base. -/
def gaussianCurvature (μ : ℝ) (F : Fields) (p : OrbitPlane) : ℝ := -areaLap μ F F.k p

/-- The hyperbolic target energy density with the inverse area metric.
Here the first target coordinate is twice the logarithm of the axial radius. -/
def energy (μ : ℝ) (F : Fields) (p : OrbitPlane) : ℝ :=
  (conformalDot μ (Routhian.logAxial F.axial) (Routhian.logAxial F.axial) p +
    Real.exp (-(2*Routhian.logAxial F.axial p)) * conformalDot μ F.twist F.twist p) /
      (2*areaScale F p)

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
