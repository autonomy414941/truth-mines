module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci

/-! # Exact Boyer–Lindquist metric functions in the two-Killing-field gauge -/
@[expose] public section
noncomputable section
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquist

/-- Rescaling factor `Ξ = 1 + (Λ / 3) a²` ensuring regular `2π`-periodic polar axes. -/
def kdsXi (Λ a : ℝ) : ℝ :=
  1 + (Λ / 3) * a ^ 2

/-- Boyer–Lindquist `Σ(r, u) = r² + a² u²`. -/
def kdsSigma (a : ℝ) (p : OrbitPlane) : ℝ :=
  p.1 ^ 2 + a ^ 2 * p.2 ^ 2

/-- Quartic radial horizon function `Δ_r(r) = (r² + a²)(1 - (Λ / 3) r²) - 2 M r`. -/
def kdsDeltaR (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  (p.1 ^ 2 + a ^ 2) * (1 - (Λ / 3) * p.1 ^ 2) - 2 * M * p.1

/-- Polar cosmological factor `Δ_u(u) = 1 + (Λ / 3) a² u²`. -/
def kdsDeltaU (Λ a : ℝ) (p : OrbitPlane) : ℝ :=
  1 + (Λ / 3) * a ^ 2 * p.2 ^ 2

/-- Polar axis factor `b(u) = 1 - u² = sin² θ`. -/
def kdsPolarB (p : OrbitPlane) : ℝ :=
  1 - p.2 ^ 2

/-- Boyer–Lindquist axial numerator `A = (r² + a²)² Δ_u - a² (1 - u²) Δ_r`. -/
def kdsMetricA (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  (p.1 ^ 2 + a ^ 2) ^ 2 * kdsDeltaU Λ a p - a ^ 2 * kdsPolarB p * kdsDeltaR Λ M a p

/-- Axial Killing norm `X = g(∂_φ, ∂_φ) = (1 - u²) A / (Ξ² Σ)`. -/
def kdsAxialNorm (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  kdsPolarB p * kdsMetricA Λ M a p / ((kdsXi Λ a) ^ 2 * kdsSigma a p)

/-- Cosmological twist potential `Y` (`∂_r Y = -(X² / a₀) ∂_u w`, `∂_u Y = (X² / a₁) ∂_r w`). -/
def kdsTwist (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  (2 * M * a * (p.2 ^ 3 - 3 * p.2) * kdsSigma a p -
    2 * M * a ^ 3 * p.2 * (kdsPolarB p) ^ 2) / ((kdsXi Λ a) ^ 2 * kdsSigma a p)

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquist
