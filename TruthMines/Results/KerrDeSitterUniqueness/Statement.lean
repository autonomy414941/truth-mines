module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.ConformalRectangleVirasoro
public import TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterErnstReduction
public import TruthMines.Core.Geometry.Lorentzian.Ernst.KerrDeSitterErnst
public import TruthMines.Core.Geometry.Lorentzian.Ernst.PetrovDeSitterMagicSquare
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cosmological (`Λ > 0`) Stationary Axisymmetric Boundary & Horizon Area-Density Uniqueness and All-Spin `N = 2` Petrov Type-D Rigidity

Advances the non-perturbative stationary axisymmetric (`ℝ_t × U(1)_φ`) Kerr–de Sitter
black hole uniqueness problem for smooth 4-dimensional Einstein spacetimes solving
`Ric(g) = Λ g` (`Λ > 0`) between a black hole horizon and a cosmological horizon
(`N = 2` conformal orbit rectangle `D = [0, π]²`), directly extending:
- **Allen Juntao Fang** (`arXiv:2509.05789`, §1.1 & Remark 2.5), which established
  Kerr–de Sitter uniqueness only for small stationary perturbations and noted the
  absence of a global non-perturbative `Λ > 0` Carter–Robinson boundary-value
  uniqueness theorem once `Δ_{h₂} ρ + 2 Λ ρ = 0` breaks `Λ = 0` harmonic Weyl
  coordinates; and
- **Baohua Tian** (`arXiv:2612.29932`, Theorem 1.1), which proved Petrov Type-D
  rigidity on `S² × I` (`N = 2`) only in the zero-rotation static slice `J = 0` via
  Derdziński's 4D Riemannian positivity `E_W > 0` (which fails on rotating
  Kerr–de Sitter in the ultra-high-spin regime `3 a² > r_+²` where `Re E_W < 0`).

Every non-Mathlib, non-Core definition entering `Claim` is stated transparently in
this file without importing internal proof modules:

1. **`Claim.stationaryAxisymmetricMazurBoundaryUniqueness`**:
   - **(Global 4D `Λ > 0` Mazur–Carter–Robinson Boundary-Value Uniqueness)**:
     For any two smooth 4-dimensional circular Einstein spacetimes `(M₁, g₁)` and
     `(M₂, g₂)` solving `Ric(g_k) = Λ g_k` (`0 < Λ`) over an open orbit rectangle
     `(a₁, b₁) × (a₂, b₂)` (`NativeDeSitterChartOn`, derived directly from the
     intrinsic 4D Levi-Civita Ricci tensor with black hole and cosmological
     ergoregions permitted) with shared positive orbit weights `(a₀, a₁)` and orbit
     factor `Ω` whose shrunk-rectangle Mazur deviation flux tends to `0` as `δ → 0⁺`,
     the cosmological `+4 Λ Ω (Y₂ - Y₁)² / (X₁ X₂)` source forces **exact twist
     equality `Y₂ = Y₁`** and **identical `SL(2, ℝ)/SO(2)` currents `J₂ = J₁`**
     everywhere on `(a₁, b₁) × (a₂, b₂)`, and matching `X₂(p₀) = X₁(p₀)` at one point
     forces `X₂ = X₁`, `Y₂ = Y₁`, `∂_x w₂ = ∂_x w₁`, and `∂_y w₂ = ∂_y w₁` globally.
   - **(Constructive Subextremal Kerr–de Sitter Realization)**:
     Across the entire Vieta subextremal Kerr–de Sitter cone (`0 < l`, `Λ = 3 l`,
     `0 ≤ r_m ≤ r_p < r_c`), the explicit Boyer–Lindquist exterior `(r_p, r_c) × (-1, 1)`
     lies in `kdsExteriorDomain Λ M a`, carries Lorentzian `(−, +, +, +)` signature
     everywhere (including across ergoregions), and satisfies the exact cosmological
     Ernst–de Sitter matrix-current source equation `div(w J) = sourceMatrix (-2 Λ Ω) Y`.
   - **(1D Horizon Area-Density Uniqueness via Hyperbolic Routhian Geodesic Convexity)**:
     Eliminates the shared 2D bulk orbit-metric (`h₂`) hypothesis of Mazur's identity:
     along any `ℝ_k × ℍ²` geodesic interpolation (`k'' = 0`, `u'' = -e^{-2u} (Y')²`),
     `d²/ds² (2 Λ e^{2 k(s) - u(s)}) = 2 Λ e^{2k - u} ((2 k' - u')² + e^{-2u} (Y')²) ≥ 0`
     is strictly convex for `Λ > 0`, the Routhian first-variation flux satisfies the exact
     divergence law `div_μ J₁ = (U₁ V₁) F'(0)` on solutions of `(eq_V, eq_U, eq_Y) = 0`
     with automatic polar-axis cancellation, and matching 1D horizon area densities
     `k₂ = k₁` (`k = a + ln V`) on both Killing horizons `x ∈ {a₁, b₁}` forces
     `F'(0) ≡ 0` across `(a₁, b₁) × (a₂, b₂)` (while any strict interior discrepancy
     forces `∑_{i=b,c} κ_i¹ ∫_{H_i} ln(dA_i² / dA_i¹) dA_i¹ < 0`).
2. **`Claim.allSpinPetrovTypeDRigidity`**:
   - **(Gradient-Free Half-Plane Petrov Type-D Uniqueness & All-Spin Infinitesimal
     Non-Bifurcation)**:
     From the chiral linear Dirac / log-modulus system `(S7)–(S8)` for
     `v = (Q - 1) ρ^{1/2} E^{1/3}`, whenever `E ≠ 0` and `Re Q > 0` (`0 < Q_r`) on
     `[a₁, b₁] × [a₂, b₂]` with `v|_{∂D} = 0`, `|v|² ≡ 0` (`Q_r ≡ 1 ∧ Q_i ≡ 0`) holds
     **unconditionally with zero gradient or cone bound**, and the linearized Type-D
     Dirichlet operator `Δ_μ δv = 5 e^{2a} W δv` admits only `δv ≡ 0` (excluding all
     local bifurcations from Kerr–de Sitter / Kerr–Nariai across all spins).
   - **(Complex Mean-Value Theorem & Phase-Rotated `(S7)` Integral Criterion)**:
     Establishes `∫_D e^{2a} Re E = (Λ / 3) ∫_D e^{2a}`, `∫_D (Q - 1) e^{2a} W = 0`
     when `E ≠ 0` (hence `Re Q ≤ 1 ⟹ Re Q ≡ 1`), and the phase-rotated `(S7)` integral
     criterion `Re(e^{iϑ} R₊) ≤ 0 ∧ Re(e^{iϑ} conj R₋) ≤ 0 ⟹ v ≡ 0` (allowing `Re Q ≤ 0`
     and `Q = 0`).
   - **(Global Magic-Square Cone Uniqueness, Analytic All-Spin Kerr–de Sitter Inclusion
     `|g_p|² < 18 W_L < 20 W_L`, Self-Contained Cone-Free Static Closure, Connected-Family
     All-Spin Propagation, and `β = 0` C-Metric-Free `N = 2` Type-D Classification)**.

Scope note: Hypothetical disconnected non-Type-D stationary axisymmetric islands on
`N = 2` violating `E ≠ 0`, `Re Q > 0`, the `(S7)` phase criterion, and the Magic-Square
cone simultaneously while disconnected from `{J = 0}`, as well as symmetry-free
stationary uniqueness without axisymmetry (`arXiv:2509.05789` Conjecture 1.3), remain
open and are not claimed here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open Bundle Complex MeasureTheory Matrix Set Filter
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.KerrDeSitter
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

local notation "I₀" => 𝓘(ℝ, SpacetimeModel)

/-! ### Transparent Orbit-Rectangle, Routhian, Complex `∂̄`, and Kerr–de Sitter Drift Definitions -/

/-- Closed orbit rectangle `[a₁, b₁] × [a₂, b₂]` in `OrbitPlane = ℝ × ℝ`. -/
def orbitRect (a₁ b₁ a₂ b₂ : ℝ) : Set OrbitPlane :=
  Icc a₁ b₁ ×ˢ Icc a₂ b₂

/-- Anisotropic flat conformal metric weights `(μ⁻², 1)` on `OrbitPlane`. -/
def conformalWeights (μ : ℝ) : Fin 2 → OrbitPlane → ℝ
  | 0 => fun _ => μ⁻¹ ^ 2
  | 1 => fun _ => 1

/-- Boundary normal flux integral of a 2D weighted vector field `(w 0 * F 0, w 1 * F 1)`
around the shrunk compact subrectangle `[a₁ + δ, b₁ - δ] × [a₂ + δ, b₂ - δ]`. -/
def shrunkRectBoundaryFlux
    (a₁ b₁ a₂ b₂ : ℝ) (w F : Fin 2 → OrbitPlane → ℝ) (δ : ℝ) : ℝ :=
  (∫ y in (a₂ + δ)..(b₂ - δ),
    (w 0 (b₁ - δ, y) * F 0 (b₁ - δ, y) - w 0 (a₁ + δ, y) * F 0 (a₁ + δ, y))) +
  (∫ x in (a₁ + δ)..(b₁ - δ),
    (w 1 (x, b₂ - δ) * F 1 (x, b₂ - δ) - w 1 (x, a₂ + δ) * F 1 (x, a₂ + δ)))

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

/-- Complex antiholomorphic Cauchy–Riemann operator
`∂̄_μ F = (1 / 2) (μ⁻¹ ∂_x F + i ∂_y F)` in isothermal coordinates `z = μ x + i y`. -/
def dbarConformal (μ : ℝ) (F : OrbitPlane → ℂ) (p : OrbitPlane) : ℂ :=
  (1 / 2 : ℂ) *
    ((μ⁻¹ : ℂ) *
        ((dxConformal (fun q => (F q).re) p : ℂ) +
          Complex.I * (dxConformal (fun q => (F q).im) p : ℂ)) +
      Complex.I *
        ((dyConformal (fun q => (F q).re) p : ℂ) +
          Complex.I * (dyConformal (fun q => (F q).im) p : ℂ)))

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

/-! ### Flagship Claims -/

/-- **Flagship Claim 1 — Global 4D `Λ > 0` Mazur–Carter–Robinson Boundary-Value Uniqueness,
Constructive Subextremal Kerr–de Sitter Realization, and 1D Horizon Area-Density Uniqueness**:
1. **(4D Native-Chart Mazur–Carter–Robinson Boundary Uniqueness)**:
   Any two smooth 4-dimensional circular Einstein spacetimes solving `Ric(g_k) = Λ g_k` (`0 < Λ`)
   over `(a₁, b₁) × (a₂, b₂)` (`NativeDeSitterChartOn`, ergoregions permitted) with shared
   positive orbit weights `(a₀, a₁)` and orbit factor `Ω` whose shrunk-rectangle Mazur flux
   tends to `0` as `δ → 0⁺` have identical twist potentials `Y₂ = Y₁` and identical
   `SL(2, ℝ)/SO(2)` matrix currents `J₂ = J₁` everywhere on `(a₁, b₁) × (a₂, b₂)`, and
   matching `X₂(p₀) = X₁(p₀)` at any interior point forces `X₂ = X₁`, `Y₂ = Y₁`,
   `∂_x w₂ = ∂_x w₁`, and `∂_y w₂ = ∂_y w₁` globally;
2. **(Constructive Subextremal Kerr–de Sitter Realization)**:
   Every subextremal Vieta Kerr–de Sitter parameter tuple (`0 < l`, `Λ = 3 l`,
   `0 ≤ r_m ≤ r_p < r_c`) constructively realizes a Lorentzian `(−, +, +, +)` solution of the
   cosmological Ernst–de Sitter matrix-current source law `div(w J) = sourceMatrix (-2 Λ Ω) Y`
   across the entire stationary exterior `(r_p, r_c) × (-1, 1)`;
3. **(1D Horizon Area-Density Uniqueness via Hyperbolic Routhian Geodesic Convexity)**:
   - Along any 1-parameter `ℝ_k × ℍ²` geodesic interpolation (`k''(s) = 0`,
     `u''(s) = -e^{-2 u(s)} (Y'(s))²`), the cosmological Routhian potential satisfies
     `d²/ds² (2 Λ e^{2 k(s) - u(s)}) = 2 Λ e^{2 k(s) - u(s)} ((2 k'(s) - u'(s))² + e^{-2 u(s)} (Y'(s))²) ≥ 0`
     (strictly `> 0` for `0 < Λ` whenever `(2 k' - u', Y') ≠ (0, 0)`);
   - For every `C²` conformal solution `(U₁, V₁, a₁, Y₁)` of `(eq_V, eq_U, eq_Y) = 0` on
     `(a₁, b₁) × (a₂, b₂)` (`0 < U₁`, `0 < V₁`, `μ ≠ 0`), the `log`-free Routhian variation
     flux satisfies `div_μ J₁ = (U₁ V₁) F'(0)` identically;
   - Whenever `F'(0) ≤ 0` on `(a₁, b₁) × (a₂, b₂)` (from geodesic convexity `F''(s) ≥ 0`)
     and the shrunk-rectangle Routhian flux converges as `δ → 0⁺` to the horizon
     surface-gravity relative-entropy sum `H_ent`
     (`= 2 μ⁻¹ ∑_{i=b,c} κ_i¹ ∫_{H_i} ln(dA_i² / dA_i¹) dA_i¹`), any strict interior
     discrepancy (`∃ p, F'(0)(p) < 0`) forces `H_ent < 0`, while matching 1D horizon area
     densities (`H_ent = 0`) forces `F'(0) ≡ 0` across all of `(a₁, b₁) × (a₂, b₂)`. -/
def Claim.stationaryAxisymmetricMazurBoundaryUniqueness : Prop :=
  -- (1) 4D Native-Chart Mazur–Carter–Robinson Boundary Uniqueness:
  (∀ {M₁ M₂ : Type}
    [TopologicalSpace M₁] [ChartedSpace SpacetimeModel M₁] [IsManifold I₀ ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace SpacetimeModel M₂] [IsManifold I₀ ∞ M₂]
    (g₁ : PseudoRiemannianMetric I₀ M₁)
    (D₁ : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M₁ → Type))
    (hgm₁ : g₁.Compatible D₁) (ht₁ : D₁.torsion = 0)
    (c₁ : OpenPartialHomeomorph M₁ SpacetimeModel)
    (g₂ : PseudoRiemannianMetric I₀ M₂)
    (D₂ : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M₂ → Type))
    (hgm₂ : g₂.Compatible D₂) (ht₂ : D₂.torsion = 0)
    (c₂ : OpenPartialHomeomorph M₂ SpacetimeModel)
    (Λ a₁ b₁ a₂ b₂ t₁ φ₁ t₂ φ₂ : ℝ)
    (a₀ a₁w Ω X₁ w₁ Y₁ X₂ w₂ Y₂ : OrbitPlane → ℝ),
    0 < Λ →
    NativeDeSitterChartOn g₁ D₁ hgm₁ ht₁ c₁ Λ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)
      t₁ φ₁ a₀ a₁w Ω X₁ w₁ Y₁ →
    NativeDeSitterChartOn g₂ D₂ hgm₂ ht₂ c₂ Λ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)
      t₂ φ₂ a₀ a₁w Ω X₂ w₂ Y₂ →
    Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ (deSitterWeights a₀ a₁w)
      (mazurDeviationGrad X₁ Y₁ X₂ Y₂)) (𝓝[>] 0) (𝓝 0) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      Y₂ p = Y₁ p ∧
      ∀ i : Fin 2, current directions X₂ Y₂ i p = current directions X₁ Y₁ i p) ∧
    (∀ p₀ ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, X₂ p₀ = X₁ p₀ →
      ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
        X₂ p = X₁ p ∧ Y₂ p = Y₁ p ∧
        dxConformal w₂ p = dxConformal w₁ p ∧
        dyConformal w₂ p = dyConformal w₁ p)) ∧
  -- (2) Constructive Subextremal Kerr–de Sitter Realization:
  (∀ (Λ l rm rp rc M a : ℝ) (p : OrbitPlane),
    0 < l → Λ = 3 * l → 0 ≤ rm → rm ≤ rp → 0 < rp → rp < rc →
    a ^ 2 = l * (rm * rp * rc * (rm + rp + rc)) →
    2 * M = l * ((rp + rc) * (rm + rp) * (rm + rc)) →
    1 = l * (rm ^ 2 + rp ^ 2 + rc ^ 2 + rm * rp + rm * rc + rp * rc) + l * a ^ 2 →
    p ∈ Ioo rp rc ×ˢ Ioo (-1 : ℝ) 1 →
    p ∈ kdsExteriorDomain Λ M a ∧
    weightedDivergence directions (deSitterWeights (kdsWeightR Λ M a) (kdsWeightU Λ a))
      (current directions (kdsAxialNorm Λ M a) (kdsTwist Λ M a)) p =
      sourceMatrix (deSitterSource Λ (kdsOrbitFactor Λ a) p) (kdsTwist Λ M a p) ∧
    (let Mat4 := deSitterMetricMatrix (kdsWeightR Λ M a) (kdsWeightU Λ a)
        (kdsOrbitFactor Λ a) (kdsAxialNorm Λ M a) (kdsDragging Λ M a) p
     let q (u v : CircularSlot → ℝ) := ∑ i, ∑ j, Mat4 i j * u i * v j
     ∃ t : CircularSlot → ℝ, q t t = -1 ∧
       ∀ v : CircularSlot → ℝ, q t v = 0 → v ≠ 0 → 0 < q v v)) ∧
  -- (3) Theorem 4 — Hyperbolic Routhian Geodesic Convexity & 1D Horizon Area-Density Uniqueness:
  ((∀ (Λ s : ℝ) (k u Y : ℝ → ℝ),
    0 < Λ →
    HasDerivAt k (deriv k s) s →
    HasDerivAt (deriv k) 0 s →
    HasDerivAt u (deriv u s) s →
    HasDerivAt (deriv u) (-Real.exp (-(2 * u s)) * (deriv Y s) ^ 2) s →
    HasDerivAt (fun t => 2 * Λ * Real.exp (2 * k t - u t))
      (2 * Λ * (2 * deriv k s - deriv u s) * Real.exp (2 * k s - u s)) s ∧
    HasDerivAt (fun t => 2 * Λ * (2 * deriv k t - deriv u t) * Real.exp (2 * k t - u t))
      (2 * Λ * Real.exp (2 * k s - u s) *
        ((2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2)) s ∧
    0 ≤ 2 * Λ * Real.exp (2 * k s - u s) *
      ((2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2) ∧
    (2 * Λ * Real.exp (2 * k s - u s) *
        ((2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2) = 0 ↔
      2 * deriv k s = deriv u s ∧ deriv Y s = 0)) ∧
   (∀ (μ Λ a₁ b₁ a₂ b₂ : ℝ) (U₁ V₁ a₁f Y₁ dk du₀ dY₀ : OrbitPlane → ℝ) (Hent : ℝ),
    μ ≠ 0 →
    ContDiffOn ℝ 2 U₁ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 2 V₁ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 2 Y₁ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 2 dk (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1 du₀ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1 dY₀ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContinuousOn a₁f (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < U₁ p ∧ 0 < V₁ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, conformalEqV μ Λ U₁ V₁ a₁f Y₁ p = 0) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, conformalEqU μ Λ U₁ V₁ a₁f Y₁ p = 0) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, conformalEqY μ U₁ V₁ Y₁ p = 0) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p ≤ 0) →
    Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ (conformalWeights μ)
      (routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀)) (𝓝[>] 0) (𝓝 Hent) →
    ((∃ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
        routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p < 0) → Hent < 0) ∧
    (Hent = 0 →
      ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
        routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p = 0)))

/-- **Flagship Claim 2 — Gradient-Free Half-Plane Petrov Type-D Uniqueness, All-Spin
Infinitesimal Non-Bifurcation, Complex Mean-Value & Phase-Rotated `(S7)` Criteria,
Magic-Square Rigidity, Kerr–de Sitter Cone Inclusion, Cone-Free Static Closure,
Connected-Family Propagation, and Zero-Acceleration Type-D Classification**:
1. **(Theorem 1 — Gradient-Free Half-Plane Petrov Type-D Uniqueness & Infinitesimal
   Non-Bifurcation)**:
   - From `(S8)` on `orbitRect a₁ b₁ a₂ b₂`, any continuous nonnegative modulus
     `normSqV` (`|v|² = ((Q_r - 1)² + Q_i²) ρ |E|^{2/3}`) vanishing on `∂D` and solving
     the smooth `(S8)` modulus equation on `{p ∈ (a₁, b₁) × (a₂, b₂) | 0 < normSqV p}`
     with `0 < Q_r` and `0 < W` satisfies `normSqV ≡ 0` across `[a₁, b₁] × [a₂, b₂]`
     (forcing `Q_r ≡ 1 ∧ Q_i ≡ 0` wherever `0 < ρ |E|^{2/3}` — **with zero gradient bound**);
   - Every `C²` Dirichlet solution `δv|_{∂D} = 0` of the linearized Type-D operator
     `Δ_μ δv = 5 e^{2a} W δv` (`0 < μ`, `0 < W`) satisfies `δv ≡ 0` on `[a₁, b₁] × [a₂, b₂]`;
2. **(Theorems 2 & 3 — Complex Mean-Value Laws & Phase-Rotated `(S7)` Integral Criterion)**:
   - Every `C²` conformal factor `a` solving `e^{2a} Re E = (Λ / 3) e^{2a} + Δ_μ a` with
     Neumann symmetry on `∂([a₁, b₁] × [a₂, b₂])` satisfies
     `∫_D e^{2a} Re E = (Λ / 3) ∫_D e^{2a}`, and when `E ≠ 0` (`Δ_μ Υ = (1 - Q_r) e^{2a} W`
     with Neumann boundary conditions), `∫_D (Q_r - 1) e^{2a} W = 0` (hence `Q_r ≤ 1 ⟹ Q_r ≡ 1`);
   - In `(S7)`, for any `C¹` complex fields `(c, X₊, v)` on `[a₁, b₁] × [a₂, b₂]` (`0 < μ`)
     with `v|_{∂D} = 0` satisfying
     `Re(∂̄_μ(c X₊ conj v)) = w₁ ‖v‖² Re(e^{iϑ} R₊) + w₂ ‖X₊‖² Re(e^{iϑ} conj R₋)`
     (`0 < w₁`, `0 ≤ w₂`), the phase criterion `Re(e^{iϑ} R₊) < 0` and
     `Re(e^{iϑ} conj R₋) ≤ 0` forces `v ≡ 0` globally (even when `Re Q ≤ 0` or `Q = 0`);
3. **(Global All-Spin Magic-Square Rigidity & Analytic Kerr–de Sitter Cone Inclusion)**:
   Every Petrov-ratio field `(zr, zi)` inside the open `20 Q_r² (Q_r² + Q_i²) W_L`
   Magic-Square cone with vanishing shrunk-rectangle flux satisfies `zr ≡ 0 ∧ zi ≡ 0`,
   and every Vieta subextremal Kerr–de Sitter exterior (`0 < l`, `Λ = 3 l`,
   `0 ≤ r_m ≤ r_p < r_c`) satisfies `|g_p|_{h₂}² < 18 W_L < 20 W_L`;
4. **(Self-Contained Cone-Free Static `J = 0` Closure, Connected-Family All-Spin
   Propagation, and `β = 0` C-Metric-Free `N = 2` Type-D Classification)**. -/
def Claim.allSpinPetrovTypeDRigidity : Prop :=
  -- (1a) Theorem 1A — Gradient-Free Half-Plane Petrov Type-D Uniqueness (`E ≠ 0 ∧ Re Q > 0 ⟹ Q ≡ 1`):
  ((∀ (μ a₁ b₁ a₂ b₂ : ℝ) (normSqV Qr Qi a W tau : OrbitPlane → ℝ),
    a₁ < b₁ → a₂ < b₂ →
    ContinuousOn normSqV (orbitRect a₁ b₁ a₂ b₂) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂, 0 ≤ normSqV p) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → normSqV p = 0) →
    ContDiffOn ℝ 2 normSqV {p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ | 0 < normSqV p} →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < normSqV p →
      0 < Qr p ∧ 0 < W p ∧
      normSqV p * conformalLaplacian μ normSqV p - conformalDot μ normSqV normSqV p =
        (normSqV p) ^ 2 *
          ((-2 * Qi p * (conformalDot μ normSqV tau p / normSqV p) +
              Qr p * conformalDot μ tau tau p) /
            (2 * ((Qr p) ^ 2 + (Qi p) ^ 2)) +
            10 * Real.exp (2 * a p) * Qr p * W p)) →
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, normSqV p = 0) ∧
   -- (1b) Theorem 1B — All-Spin Infinitesimal Non-Bifurcation (`Δ_μ δv = 5 e^{2a} W δv ⟹ δv ≡ 0`):
   (∀ (μ a₁ b₁ a₂ b₂ : ℝ) (U : Set OrbitPlane) (δv a W : OrbitPlane → ℝ),
    0 < μ → a₁ < b₁ → a₂ < b₂ → IsOpen U → orbitRect a₁ b₁ a₂ b₂ ⊆ U →
    ContDiffOn ℝ 2 δv U → ContinuousOn a (orbitRect a₁ b₁ a₂ b₂) →
    ContinuousOn W (orbitRect a₁ b₁ a₂ b₂) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂, 0 < W p) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → δv p = 0) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      conformalLaplacian μ δv p = 5 * Real.exp (2 * a p) * W p * δv p) →
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, δv p = 0)) ∧
  -- (2a) Theorem 2 — Complex Weyl Gauss–Bonnet Mean Value & Petrov Half-Space Uniqueness (`Re Q ≤ 1 ⟹ Re Q ≡ 1`):
  (((∀ (μ Λ a₁ b₁ a₂ b₂ : ℝ) (U : Set OrbitPlane) (a ReE : OrbitPlane → ℝ),
    a₁ ≤ b₁ → a₂ ≤ b₂ → IsOpen U → orbitRect a₁ b₁ a₂ b₂ ⊆ U →
    ContDiffOn ℝ 2 a U → ContinuousOn ReE (orbitRect a₁ b₁ a₂ b₂) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      Real.exp (2 * a p) * ReE p =
        (Λ / 3) * Real.exp (2 * a p) + conformalLaplacian μ a p) →
    (∀ y ∈ Icc a₂ b₂, dxConformal a (b₁, y) = dxConformal a (a₁, y)) →
    (∀ x ∈ Icc a₁ b₁, dyConformal a (x, b₂) = dyConformal a (x, a₂)) →
    (∫ p in orbitRect a₁ b₁ a₂ b₂, Real.exp (2 * a p) * ReE p) =
      (Λ / 3) * (∫ p in orbitRect a₁ b₁ a₂ b₂, Real.exp (2 * a p))) ∧
    (∀ (μ a₁ b₁ a₂ b₂ : ℝ) (U : Set OrbitPlane) (a logAbsE K Qr WL : OrbitPlane → ℝ),
    a₁ < b₁ → a₂ < b₂ → IsOpen U → orbitRect a₁ b₁ a₂ b₂ ⊆ U →
    ContDiffOn ℝ 2 a U → ContDiffOn ℝ 2 logAbsE U →
    ContinuousOn Qr (orbitRect a₁ b₁ a₂ b₂) →
    ContinuousOn WL (orbitRect a₁ b₁ a₂ b₂) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂, 0 < WL p) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      conformalLaplacian μ a p = -Real.exp (2 * a p) * K p) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      K p * Real.exp (2 * a p) - (1 / 3) * conformalLaplacian μ logAbsE p =
        (Qr p - 1) * Real.exp (2 * a p) * WL p) →
    (∀ y ∈ Icc a₂ b₂, dxConformal a (a₁, y) = 0 ∧ dxConformal a (b₁, y) = 0) →
    (∀ x ∈ Icc a₁ b₁, dyConformal a (x, a₂) = 0 ∧ dyConformal a (x, b₂) = 0) →
    (∀ y ∈ Icc a₂ b₂, dxConformal logAbsE (a₁, y) = 0 ∧ dxConformal logAbsE (b₁, y) = 0) →
    (∀ x ∈ Icc a₁ b₁, dyConformal logAbsE (x, a₂) = 0 ∧ dyConformal logAbsE (x, b₂) = 0) →
    ((∫ p in orbitRect a₁ b₁ a₂ b₂, (Qr p - 1) * Real.exp (2 * a p) * WL p) = 0) ∧
    ((∀ p ∈ orbitRect a₁ b₁ a₂ b₂, Qr p ≤ 1) →
      ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, Qr p = 1))) ∧
   -- (2b) Theorem 3 — Phase-Rotated `(S7)` Integral Criterion (`Re(e^{iϑ} R_+) < 0 ∧ Re(e^{iϑ} conj R_-) ≤ 0 ⟹ v ≡ 0`):
   (∀ (μ a₁ b₁ a₂ b₂ : ℝ) (U : Set OrbitPlane)
      (c Xp v Rp Rm : OrbitPlane → ℂ) (ϑ w₁ w₂ : OrbitPlane → ℝ),
    0 < μ → a₁ < b₁ → a₂ < b₂ → IsOpen U → orbitRect a₁ b₁ a₂ b₂ ⊆ U →
    ContDiffOn ℝ 1 (fun p => (c p * Xp p * starRingEnd ℂ (v p)).re) U →
    ContDiffOn ℝ 1 (fun p => (c p * Xp p * starRingEnd ℂ (v p)).im) U →
    ContinuousOn v (orbitRect a₁ b₁ a₂ b₂) →
    ContinuousOn Xp (orbitRect a₁ b₁ a₂ b₂) →
    ContinuousOn Rp (orbitRect a₁ b₁ a₂ b₂) →
    ContinuousOn Rm (orbitRect a₁ b₁ a₂ b₂) →
    ContinuousOn ϑ (orbitRect a₁ b₁ a₂ b₂) →
    ContinuousOn w₁ (orbitRect a₁ b₁ a₂ b₂) →
    ContinuousOn w₂ (orbitRect a₁ b₁ a₂ b₂) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → v p = 0) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (dbarConformal μ (fun q => c q * Xp q * starRingEnd ℂ (v q)) p).re =
        w₁ p * Complex.normSq (v p) *
            (Complex.exp (Complex.I * (ϑ p : ℂ)) * Rp p).re +
          w₂ p * Complex.normSq (Xp p) *
            (Complex.exp (Complex.I * (ϑ p : ℂ)) * starRingEnd ℂ (Rm p)).re) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂, 0 < w₁ p ∧ 0 ≤ w₂ p) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (Complex.exp (Complex.I * (ϑ p : ℂ)) * Rp p).re < 0 ∧
      (Complex.exp (Complex.I * (ϑ p : ℂ)) * starRingEnd ℂ (Rm p)).re ≤ 0) →
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, v p = 0)) ∧
  -- (3) Global Non-Perturbative Magic-Square Petrov Type-D Rigidity:
  (∀ (a₁ b₁ a₂ b₂ : ℝ) (w gp gt : Fin 2 → OrbitPlane → ℝ) (zr zi WL : OrbitPlane → ℝ),
    ContDiffOn ℝ 2 zr (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 2 zi (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    (∀ i, ContDiffOn ℝ 1 (w i) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) →
    (∀ i, ContDiffOn ℝ 1 (gp i) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) →
    (∀ i, ContDiffOn ℝ 1 (gt i) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, ∀ i, 0 ≤ w i p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, zr p < 1) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      weightedDivergence directions w (petrovCurrentRe directions zr zi gp gt) p =
        4 * (petrovQr zr zi p - 1) * WL p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      weightedDivergence directions w (petrovCurrentIm directions zr zi gp gt) p =
        4 * petrovQi zr zi p * WL p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      weightedDivergence directions w gp p =
        (1 / 2) * (∑ i, w i p * ((1 - zr p) * ((gp i p) ^ 2 - (gt i p) ^ 2) +
          2 * zi p * gp i p * gt i p)) - 2 * petrovQr zr zi p * WL p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      ∑ i, w i p * (petrovQr zr zi p * gp i p + petrovQi zr zi p * gt i p) ^ 2 <
        20 * (petrovQr zr zi p) ^ 2 *
          ((petrovQr zr zi p) ^ 2 + (petrovQi zr zi p) ^ 2) * WL p) →
    Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ w
      (magicSquareFlux directions zr zi gp gt)) (𝓝[>] 0) (𝓝 0) →
    ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      zr p = 0 ∧ zi p = 0 ∧ petrovQr zr zi p = 1 ∧ petrovQi zr zi p = 0) ∧
  -- (4) Analytic All-Spin Kerr–de Sitter Inclusion Inside the Magic-Square Cone:
  (∀ (Λ l rm rp rc M a : ℝ) (p : OrbitPlane),
    0 < l → Λ = 3 * l → 0 ≤ rm → rm ≤ rp → 0 < rp → rp < rc →
    a ^ 2 = l * (rm * rp * rc * (rm + rp + rc)) →
    2 * M = l * ((rp + rc) * (rm + rp) * (rm + rc)) →
    1 = l * (rm ^ 2 + rp ^ 2 + rc ^ 2 + rm * rp + rm * rc + rp * rc) + l * a ^ 2 →
    p ∈ Ioo rp rc ×ˢ Ioo (-1 : ℝ) 1 →
    kdsPetrovDriftGpNormSq Λ M a p < 18 * kdsWeylWeightWL Λ M a p ∧
    kdsPetrovDriftGpNormSq Λ M a p < 20 * kdsWeylWeightWL Λ M a p) ∧
  -- (5) Self-Contained Cone-Free Static (`J = 0`) Petrov Type-D Theorem:
  (∀ (μ a₁ b₁ a₂ b₂ : ℝ) (U : Set OrbitPlane)
     (Qr a logAbsEW K WL EWr b₀ b₁d : OrbitPlane → ℝ),
    a₁ < b₁ → a₂ < b₂ → IsOpen U → orbitRect a₁ b₁ a₂ b₂ ⊆ U →
    ContDiffOn ℝ 2 Qr U → ContDiffOn ℝ 2 a U → ContDiffOn ℝ 2 logAbsEW U →
    ContinuousOn WL (orbitRect a₁ b₁ a₂ b₂) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂, 0 < WL p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 ≤ EWr p) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → Qr p = 1) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      Real.exp (-(2 * a p)) * conformalLaplacian μ Qr p +
        b₀ p * dxConformal Qr p + b₁d p * dyConformal Qr p =
      (Qr p - 1) * (2 * EWr p + (2 / 3) * (9 * Qr p - 1) * WL p)) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      conformalLaplacian μ a p = -Real.exp (2 * a p) * K p) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      K p * Real.exp (2 * a p) - (1 / 3) * conformalLaplacian μ logAbsEW p =
        (Qr p - 1) * Real.exp (2 * a p) * WL p) →
    (∀ y ∈ Icc a₂ b₂, dxConformal a (a₁, y) = 0 ∧ dxConformal a (b₁, y) = 0) →
    (∀ x ∈ Icc a₁ b₁, dyConformal a (x, a₂) = 0 ∧ dyConformal a (x, b₂) = 0) →
    (∀ y ∈ Icc a₂ b₂, dxConformal logAbsEW (a₁, y) = 0 ∧ dxConformal logAbsEW (b₁, y) = 0) →
    (∀ x ∈ Icc a₁ b₁, dyConformal logAbsEW (x, a₂) = 0 ∧ dyConformal logAbsEW (x, b₂) = 0) →
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, Qr p = 1) ∧
  -- (6) Open-and-Closed Connected-Family All-Spin Propagation:
  (∀ (K : Set OrbitPlane) (zr zi coneLHS WL : ℝ → OrbitPlane → ℝ),
    IsCompact K →
    ContinuousOn (fun sp : ℝ × OrbitPlane => zr sp.1 sp.2) (Icc 0 1 ×ˢ K) →
    ContinuousOn (fun sp : ℝ × OrbitPlane => zi sp.1 sp.2) (Icc 0 1 ×ˢ K) →
    ContinuousOn (fun sp : ℝ × OrbitPlane => coneLHS sp.1 sp.2) (Icc 0 1 ×ˢ K) →
    ContinuousOn (fun sp : ℝ × OrbitPlane => WL sp.1 sp.2) (Icc 0 1 ×ˢ K) →
    (∀ p ∈ K, zr 0 p = 0 ∧ zi 0 p = 0) →
    (∀ s ∈ Icc (0 : ℝ) 1,
      (∀ p ∈ K, zr s p = 0 ∧ zi s p = 0) →
      ∀ p ∈ K, coneLHS s p < 20 * WL s p) →
    (∀ s ∈ Icc (0 : ℝ) 1,
      (∀ p ∈ K, zr s p < 1 ∧
        coneLHS s p < 20 * (petrovQr (zr s) (zi s) p) ^ 2 *
          ((petrovQr (zr s) (zi s) p) ^ 2 + (petrovQi (zr s) (zi s) p) ^ 2) * WL s p) →
      ∀ p ∈ K, zr s p = 0 ∧ zi s p = 0) →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, zr s p = 0 ∧ zi s p = 0) ∧
  -- (7) Type-D `Υ` Constancy, `± i j_z`-Free Chiral Holomorphicity, and `β = 0` C-Metric Exclusion:
  ((∀ (μ a₁ b₁ a₂ b₂ : ℝ) (U : Set OrbitPlane) (a logAbsEW K Qr WL : OrbitPlane → ℝ),
    0 < μ → a₁ < b₁ → a₂ < b₂ → IsOpen U → orbitRect a₁ b₁ a₂ b₂ ⊆ U →
    ContDiffOn ℝ 2 a U → ContDiffOn ℝ 2 logAbsEW U →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      conformalLaplacian μ a p = -Real.exp (2 * a p) * K p) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      K p * Real.exp (2 * a p) - (1 / 3) * conformalLaplacian μ logAbsEW p =
        (Qr p - 1) * Real.exp (2 * a p) * WL p) →
    (∀ y ∈ Icc a₂ b₂, dxConformal a (a₁, y) = 0 ∧ dxConformal a (b₁, y) = 0) →
    (∀ x ∈ Icc a₁ b₁, dyConformal a (x, a₂) = 0 ∧ dyConformal a (x, b₂) = 0) →
    (∀ y ∈ Icc a₂ b₂, dxConformal logAbsEW (a₁, y) = 0 ∧ dxConformal logAbsEW (b₁, y) = 0) →
    (∀ x ∈ Icc a₁ b₁, dyConformal logAbsEW (x, a₂) = 0 ∧ dyConformal logAbsEW (x, b₂) = 0) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂, Qr p = 1) →
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, ∀ q ∈ orbitRect a₁ b₁ a₂ b₂,
      a p + (1 / 3) * logAbsEW p = a q + (1 / 3) * logAbsEW q) ∧
   (∀ (dbarLogRplus dbarLogConjRminus dbarUpsilon jz Qc Vz Vb : ℂ),
    dbarLogRplus = -2 * dbarUpsilon + Complex.I * jz + ((1 - Qc) / 2) * Vz →
    dbarLogConjRminus =
      -2 * dbarUpsilon - Complex.I * jz + ((1 - starRingEnd ℂ Qc) / 2) * starRingEnd ℂ Vb →
    Qc = 1 →
    dbarLogRplus + dbarLogConjRminus + 4 * dbarUpsilon = 0) ∧
   (∀ (a₂ b₂ k₀ β : ℝ) (Q K₂ : ℝ → ℝ),
    a₂ < b₂ → 0 < k₀ →
    ContinuousOn Q (Icc a₂ b₂) →
    (∀ y ∈ Icc a₂ b₂, HasDerivAt Q (deriv Q y) y) →
    (∀ y ∈ Icc a₂ b₂, HasDerivAt (deriv Q) (deriv (deriv Q) y) y) →
    (∀ y ∈ Icc a₂ b₂, HasDerivAt K₂ (6 * k₀ * β * Q y) y) →
    (∀ y ∈ Icc a₂ b₂, deriv (deriv Q) y = -(K₂ y * Q y)) →
    Q a₂ = 0 → Q b₂ = 0 →
    (∀ y ∈ Ioo a₂ b₂, 0 < Q y) →
    (deriv Q a₂) ^ 2 = (deriv Q b₂) ^ 2 →
    β = 0))

end TruthMines.Results.KerrDeSitterUniqueness
end
