module

public import TruthMines.Results.KerrDeSitterUniqueness.ConformalFrameDefinitions

public import TruthMines.Core.Geometry.Lorentzian.Ernst.ConformalRectangleVirasoro
public import TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterErnstReduction
public import TruthMines.Core.Geometry.Lorentzian.Ernst.KerrDeSitterErnst
public import TruthMines.Core.Geometry.Lorentzian.Ernst.PetrovDeSitterMagicSquare
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Transparent Geometric, Wirtinger, Frame-Defect, Four-Current, and Area-Metric Definitions

Vocabulary submodule for `TruthMines.Results.KerrDeSitterUniqueness.Statement`.
All declarations are public, transparent (`@[expose]`), non-proxy definitions built
directly over `TruthMines.Core.Geometry.Lorentzian.Ernst` and Mathlib, with zero
`opaque` declarations and zero helper theorems.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open Complex MeasureTheory Matrix Set
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.KerrDeSitter
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

/-! ### 1. Orbit Rectangle, Shrunk Boundary Flux, and Routhian First-Variation Definitions -/

/-- Gradient vector field `i ↦ directional (directions i) σ` of the Mazur trace deviation `σ`. -/
def mazurDeviationGrad (X₁ Y₁ X₂ Y₂ : OrbitPlane → ℝ) (i : Fin 2) (p : OrbitPlane) : ℝ :=
  directional (directions i) (deviation X₁ Y₁ X₂ Y₂) p

/-- `log`-free Routhian first-variation flux vector field
`J₁ = 2 (U₁ V₁) ∇(δk) - 2 (δk) ∇(U₁ V₁) + 2 U₁ u̇₀ ∇V₁ + (U₁ / V₁³) Ẏ₀ ∇Y₁`
comparing two stationary axisymmetric solutions on `(D, γ_μ)`. -/
def routhianVariationFlux
    (U₁ V₁ Y₁ dk du₀ dY₀ : OrbitPlane → ℝ) : Fin 2 → OrbitPlane → ℝ
  | 0 => fun p =>
      2 * (U₁ p * V₁ p) * dxConformal dk p -
        2 * dk p * dxConformal (fun q => U₁ q * V₁ q) p +
        2 * U₁ p * du₀ p * dxConformal V₁ p +
        (U₁ p / (V₁ p) ^ 3) * dY₀ p * dxConformal Y₁ p
  | 1 => fun p =>
      2 * (U₁ p * V₁ p) * dyConformal dk p -
        2 * dk p * dyConformal (fun q => U₁ q * V₁ q) p +
        2 * U₁ p * du₀ p * dyConformal V₁ p +
        (U₁ p / (V₁ p) ^ 3) * dY₀ p * dyConformal Y₁ p

/-- `log`-free Routhian first-variation residual `F'(0)` (`u₁ = 2 ln V₁`, `k = a + ln V`):
`2 Δ_μ(δk) + 2 Λ e^{2 a₁} (2 δk - u̇₀) + (2 / V₁) ⟨∇V₁, ∇u̇₀⟩_μ - (u̇₀ / V₁⁴) |∇Y₁|_μ² + V₁⁻⁴ ⟨∇Y₁, ∇Ẏ₀⟩_μ`. -/
def routhianFirstVarResidual
    (μ Λ : ℝ) (V₁ a₁ Y₁ dk du₀ dY₀ : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  2 * conformalLaplacian μ dk p +
    2 * Λ * Real.exp (2 * a₁ p) * (2 * dk p - du₀ p) +
    (2 / V₁ p) * conformalDot μ V₁ du₀ p -
    (du₀ p / (V₁ p) ^ 4) * conformalDot μ Y₁ Y₁ p +
    (1 / (V₁ p) ^ 4) * conformalDot μ Y₁ dY₀ p

/-! ### 4. Constructive Boyer–Lindquist Kerr–de Sitter Weyl & Drift Definitions -/

/-- Radial derivative `Δ_r'(r)` of `kdsDeltaR Λ M a (r, u) = (r² + a²)(1 - (Λ/3) r²) - 2 M r`. -/
def kdsDeltaRDeriv (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  2 * p.1 * (1 - (Λ / 3) * p.1 ^ 2) - 2 * (Λ / 3) * p.1 * (p.1 ^ 2 + a ^ 2) - 2 * M

/-- Polar derivative `(b Δ_u)'(u) = -2 u (1 - (Λ/3) a² + 2 (Λ/3) a² u²)` of `(1 - u²)(1 + (Λ/3) a² u²)`. -/
def kdsPolarBDeriv (Λ a : ℝ) (p : OrbitPlane) : ℝ :=
  -(2 * p.2 * (1 - (Λ / 3) * a ^ 2 + 2 * (Λ / 3) * a ^ 2 * p.2 ^ 2))

/-- Squared `h₂`-norm `|∇ ln ρ|_{h₂}²` of `L = d ln √(Δ_r (1 - u²) Δ_u)` on Boyer–Lindquist Kerr–de Sitter. -/
def kdsAreaGradNormSq (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  (kdsDeltaR Λ M a p / kdsSigma a p) * (kdsDeltaRDeriv Λ M a p / (2 * kdsDeltaR Λ M a p)) ^ 2 +
  (kdsPolarB p * kdsDeltaU Λ a p / kdsSigma a p) *
    (kdsPolarBDeriv Λ a p / (2 * kdsPolarB p * kdsDeltaU Λ a p)) ^ 2

/-- Positive cosmological area-gradient weight `W_L = Λ + (3 / 4) |∇ ln ρ|_{h₂}²` on Kerr–de Sitter. -/
def kdsWeylWeightWL (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  Λ + (3 / 4) * kdsAreaGradNormSq Λ M a p

/-- Squared `h₂`-norm `|g_p|_{h₂}²` of the real Petrov drift `g_p = d ln ρ - d ln Σ` on Kerr–de Sitter. -/
def kdsPetrovDriftGpNormSq (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  (kdsDeltaR Λ M a p / kdsSigma a p) *
    (kdsDeltaRDeriv Λ M a p / (2 * kdsDeltaR Λ M a p) - 2 * p.1 / kdsSigma a p) ^ 2 +
  (kdsPolarB p * kdsDeltaU Λ a p / kdsSigma a p) *
    (kdsPolarBDeriv Λ a p / (2 * kdsPolarB p * kdsDeltaU Λ a p) -
      2 * a ^ 2 * p.2 / kdsSigma a p) ^ 2

/-! ### 5. All-Spin Dual Routhian Variational Definitions and Static Nariai Witness Fields -/

/-- Half-normalized Routhian constraint `C_{1/2}(k, Ψ) = Δ_μ k + Λ e^{2k - u} + (1/4)(|∇u|_μ² + e^{-2u} |∇Y|_μ²)`
paired with the Lagrange multiplier `ρ = U V` (`k = a + ln V`, `u = 2 ln V`, `Ψ = (u, Y) ∈ ℍ²`). -/
def routhianConstraintC
    (μ Λ : ℝ) (k u Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalLaplacian μ k p +
    Λ * Real.exp (2 * k p - u p) +
    (1 / 4) * (conformalDot μ u u p + Real.exp (-(2 * u p)) * conformalDot μ Y Y p)

/-- Euler–Lagrange residual `E_k = -Δ_μ ρ - 2 Λ ρ e^{2k - u}` of `𝓛_ℓ(ρ; k, Ψ)` with respect to `k`. -/
def routhianELk
    (μ Λ : ℝ) (ρ k u : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  -conformalLaplacian μ ρ p - 2 * Λ * ρ p * Real.exp (2 * k p - u p)

/-- Euler–Lagrange residual `E_u = (1/2) div_μ(ρ ∇u) + Λ ρ e^{2k - u} + (1/2) ρ e^{-2u} |∇Y|_μ²`
of `𝓛_ℓ(ρ; k, Ψ)` with respect to `u`. -/
def routhianELu
    (μ Λ : ℝ) (ρ k u Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  (1 / 2) * conformalDiv μ ρ u p +
    Λ * ρ p * Real.exp (2 * k p - u p) +
    (1 / 2) * ρ p * Real.exp (-(2 * u p)) * conformalDot μ Y Y p

/-- Euler–Lagrange residual `E_Y = (1/2) div_μ(ρ e^{-2u} ∇Y)` of `𝓛_ℓ(ρ; k, Ψ)` with respect to `Y`. -/
def routhianELY
    (μ : ℝ) (ρ u Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  (1 / 2) * conformalDiv μ (fun q => ρ q * Real.exp (-(2 * u q))) Y p

/-- Routhian stress-energy quadratic differential
`𝒬 = ∂_μ(∂_μ ρ) - 2 (∂_μ ρ)(∂_μ k) + (1/2) ρ ((∂_μ u)² + e^{-2u} (∂_μ Y)²)` on `(D_ℓ, γ_μ)`. -/
def routhianQuadraticDiffQ
    (μ : ℝ) (ρ k u Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  dzConformal μ (dzConformal μ (fun q => (ρ q : ℂ))) p -
    2 * dzConformal μ (fun q => (ρ q : ℂ)) p * dzConformal μ (fun q => (k q : ℂ)) p +
    (1 / 2 : ℂ) * (ρ p : ℂ) *
      ((dzConformal μ (fun q => (u q : ℂ)) p) ^ 2 +
        (Real.exp (-(2 * u p)) : ℂ) * (dzConformal μ (fun q => (Y q : ℂ)) p) ^ 2)

/-- Static Nariai (`dS₂ × S²`, `Ric(g) = Λ g`) lapse field `U(x, y) = Λ^{-1/2} sin x` on `[0, π]²`. -/
def staticNariaiU (Λ : ℝ) (p : OrbitPlane) : ℝ :=
  (Real.sqrt Λ)⁻¹ * Real.sin p.1

/-- Static Nariai (`dS₂ × S²`, `Ric(g) = Λ g`) axial radius `V(x, y) = Λ^{-1/2} sin y` on `[0, π]²`. -/
def staticNariaiV (Λ : ℝ) (p : OrbitPlane) : ℝ :=
  (Real.sqrt Λ)⁻¹ * Real.sin p.2

/-- Static Nariai (`dS₂ × S²`, `Ric(g) = Λ g`) conformal factor `a(x, y) = -(1/2) ln Λ` (`e^{2a} = Λ⁻¹`). -/
def staticNariaiA (Λ : ℝ) (_p : OrbitPlane) : ℝ :=
  -(1 / 2) * Real.log Λ

/-! ### 6. Closed-Form `X`-Invariant Neck & Ultracold Spin-Ceiling Definitions -/

/-- Dimensionless angular momentum `Λ |J|(u) = 3 √u (1 - u) / (3 - u)²` of the smooth `2π`-axis-regular
`X`-translation-invariant cosmological neck family (`u ∈ [0, 1]`). -/
def neckDimensionlessSpin (u : ℝ) : ℝ :=
  3 * Real.sqrt u * (1 - u) / (3 - u) ^ 2

/-- Normalized dimensionless horizon/throat area `Λ A_neck(u) / (4 π) = 3 (1 - u) / (3 - u)`
of the `X`-translation-invariant cosmological neck family (`u ∈ [0, 1]`). -/
def neckDimensionlessArea (u : ℝ) : ℝ :=
  3 * (1 - u) / (3 - u)

/-- Unique ultracold neck parameter `u_* = 2 √3 - 3 ∈ (0, 1)` separating rotating Kerr–Nariai
(`0 ≤ u < 2 √3 - 3`) from cold extremal `AdS₂` throats (`2 √3 - 3 < u < 1`). -/
def ultracoldNeckParam : ℝ :=
  2 * Real.sqrt 3 - 3

/-- Universal cosmological `N = 2` dimensionless spin ceiling
`Λ J_max = (1 / 4) √(2 √3 - 3)` attained uniquely at `u = ultracoldNeckParam`. -/
def ultracoldMaxSpin : ℝ :=
  (1 / 4) * Real.sqrt (2 * Real.sqrt 3 - 3)

end TruthMines.Results.KerrDeSitterUniqueness
end
