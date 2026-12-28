module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement.FlagshipDefinitions
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.HorizonModel
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RectangleExhaustion

/-! # Exact reduced data contract of the flagship

The coordinate-free comparison can use the canonical previously
adopted conformal scalar equations. The Virasoro and Coulomb
residuals and the unchanged smoothness/axis contract are separated
from the later Weyl definitions so the Ricci-to-Routhian bridge can
be checked independently. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness

/-- Closed orbit rectangle `[a₁, b₁] × [a₂, b₂]` in `OrbitPlane = ℝ × ℝ`. -/
abbrev orbitRect := TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.orbitRect

/-- Balanced real component `W_sym = W_re + (eq_V + eq_U)` of the weighted Virasoro
quadratic differential `U V (μ⁻² Ein_{xx} - Ein_{yy} - 2 i μ⁻¹ Ein_{xy})`:
`(U V_{yy} + V U_{yy}) - μ⁻² (U V_{xx} + V U_{xx}) + 2 μ⁻² (U V)_x a_x - 2 (U V)_y a_y - (U / (2 V³)) (μ⁻² Y_x² - Y_y²)`. -/
def virasoroSym
    (μ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  (U p * dyConformal (dyConformal V) p + V p * dyConformal (dyConformal U) p) -
    μ⁻¹ ^ 2 * (U p * dxConformal (dxConformal V) p + V p * dxConformal (dxConformal U) p) +
    2 * μ⁻¹ ^ 2 * (dxConformal U p * V p + U p * dxConformal V p) * dxConformal a p -
    2 * (dyConformal U p * V p + U p * dyConformal V p) * dyConformal a p -
    (U p / (2 * (V p) ^ 3)) *
      (μ⁻¹ ^ 2 * (dxConformal Y p) ^ 2 - (dyConformal Y p) ^ 2)

/-- Raw real component `W_re = U V (μ⁻² Ein_{xx} - Ein_{yy})` of the weighted Virasoro
quadratic differential (`virasoroSym - (U · conformalEqV + V · conformalEqU)`). -/
def virasoroRe
    (μ Λ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  virasoroSym μ U V a Y p -
    (U p * conformalEqV μ Λ U V a Y p + V p * conformalEqU μ Λ U V a Y p)

/-- Imaginary component `W_im = -2 μ⁻¹ U V Ein_{xy}` of the weighted Virasoro
quadratic differential:
`μ⁻¹ [2 (U V_{xy} + V U_{xy}) - 2 (U V)_x a_y - 2 (U V)_y a_x + (U / V³) Y_x Y_y]`. -/
def virasoroIm
    (μ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  μ⁻¹ * (2 * (U p * dxConformal (dyConformal V) p + V p * dxConformal (dyConformal U) p) -
    2 * (dxConformal U p * V p + U p * dxConformal V p) * dyConformal a p -
    2 * (dyConformal U p * V p + U p * dyConformal V p) * dxConformal a p +
    (U p / (V p) ^ 3) * dxConformal Y p * dyConformal Y p)

/-- Coulomb boost gauge PDE residual
`Δ_μ λ - 2 μ⁻¹ ((∂_x V / V)(∂_y Y / V²) - (∂_y V / V)(∂_x Y / V²))`. -/
def coulombGaugeEq (μ : ℝ) (V Y lam : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalLaplacian μ lam p -
    2 * μ⁻¹ *
      ((dxConformal V p / V p) * (dyConformal Y p / (V p) ^ 2) -
        (dyConformal V p / V p) * (dxConformal Y p / (V p) ^ 2))

/-- Smooth `N = 2` two-horizon stationary axisymmetric Einstein–de Sitter exterior on the
conformal orbit rectangle `[0, π]²` (`g = -U² dt² + V² (dφ - ω dt)² + e^{2a}(μ² dx² + dy²)`),
with non-degenerate horizon/axis factorizations `U = sin x · u₀`, `V = sin y · v₀`,
Dirichlet Coulomb boost gauge `λ = sin x sin y · lam₀`, axis-regularized twist 1-form
`(Y_x / V² = sin x sin y · jx₀, Y_y / V² = sin y · jy₀)`, `ℤ₂ × ℤ₂` horizon/axis reflection
symmetry, and the interior conformal Einstein + Virasoro + Coulomb-gauge PDEs.
Crucially, **neither** `(I)–(II)`, `(L1)–(L4)`, `(B1)–(B2)`, **nor** the Horizon Zeroth Law,
constant axis conical ratio, `E ≠ 0` existence, or shrunk-rectangle boundary-flux vanishing
are assumed here: all of them are derived from these geometric data. -/
def SmoothTwoHorizonConformalEinstein
    (μ Λ : ℝ) (U V a Y lam : OrbitPlane → ℝ) : Prop :=
  μ ≠ 0 ∧ 0 < Λ ∧
  ∃ (Ω : Set OrbitPlane) (u₀ v₀ lam₀ jx₀ jy₀ : OrbitPlane → ℝ),
    IsOpen Ω ∧
    orbitRect 0 Real.pi 0 Real.pi ⊆ Ω ∧
    ContDiffOn ℝ 3 u₀ Ω ∧
    ContDiffOn ℝ 3 v₀ Ω ∧
    ContDiffOn ℝ 3 a Ω ∧
    ContDiffOn ℝ 3 lam₀ Ω ∧
    ContDiffOn ℝ 1 jx₀ Ω ∧
    ContDiffOn ℝ 1 jy₀ Ω ∧
    ContDiffOn ℝ 3 Y (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) ∧
    (∀ p ∈ orbitRect 0 Real.pi 0 Real.pi, 0 < u₀ p) ∧
    (∀ p ∈ orbitRect 0 Real.pi 0 Real.pi, 0 < v₀ p) ∧
    (∀ p ∈ Ω, U p = Real.sin p.1 * u₀ p) ∧
    (∀ p ∈ Ω, V p = Real.sin p.2 * v₀ p) ∧
    (∀ p ∈ Ω, lam p = Real.sin p.1 * Real.sin p.2 * lam₀ p) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      dxConformal Y p / (V p) ^ 2 = Real.sin p.1 * Real.sin p.2 * jx₀ p) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      dyConformal Y p / (V p) ^ 2 = Real.sin p.2 * jy₀ p) ∧
    (∀ y ∈ Icc 0 Real.pi, dxConformal a (0, y) = 0 ∧ dxConformal a (Real.pi, y) = 0) ∧
    (∀ x ∈ Icc 0 Real.pi, dyConformal a (x, 0) = 0 ∧ dyConformal a (x, Real.pi) = 0) ∧
    (∀ y ∈ Icc 0 Real.pi, dxConformal v₀ (0, y) = 0 ∧ dxConformal v₀ (Real.pi, y) = 0) ∧
    (∀ x ∈ Icc 0 Real.pi, dyConformal u₀ (x, 0) = 0 ∧ dyConformal u₀ (x, Real.pi) = 0) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, conformalEqV μ Λ U V a Y p = 0) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, conformalEqU μ Λ U V a Y p = 0) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, conformalEqY μ U V Y p = 0) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, conformalEqA μ U V a Y p = 0) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, virasoroSym μ U V a Y p = 0) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, virasoroIm μ U V a Y p = 0) ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, coulombGaugeEq μ V Y lam p = 0) ∧
    (∀ x ∈ Icc 0 Real.pi,
      v₀ (x, 0) = Real.exp (a (x, 0)) ∧ v₀ (x, Real.pi) = Real.exp (a (x, Real.pi)))


/-- Complete 2D reduced conformal-Einstein and dual-Routhian data package extracted by `D1` from
`S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4` (`ricci4 S.metric4 = S.Λ • S.metric4`). -/
structure ReducedConformalRouthianPackage
    (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4) where
  J : ℝ
  κ_b : ℝ
  κ_c : ℝ
  m_b : ℝ
  m_c : ℝ
  Y : OrbitPlane → ℝ
  lam : OrbitPlane → ℝ
  komar_const : ∀ x ∈ Ioo (0 : ℝ) Real.pi, S.komarAngularMomentumSlice x = J
  twist_dy :
    ∀ p ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi,
      dyConformal Y p = -(S.μ⁻¹ * (S.V p) ^ 3 / S.U p) * dxConformal S.drag p
  twist_dx :
    ∀ p ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi,
      S.μ⁻¹ * dxConformal Y p = ((S.V p) ^ 3 / S.U p) * dyConformal S.drag p
  twist_axes :
    ∀ x ∈ Icc (0 : ℝ) Real.pi, Y (x, 0) = -4 * J ∧ Y (x, Real.pi) = 4 * J
  κ_b_pos : 0 < κ_b
  κ_c_pos : 0 < κ_c
  m_b_pos : 0 < m_b
  m_c_pos : 0 < m_c
  m_b_eq : m_b = κ_b * S.horizonAreaLeft / (4 * Real.pi)
  m_c_eq : m_c = κ_c * S.horizonAreaRight / (4 * Real.pi)
  smooth_conformal : SmoothTwoHorizonConformalEinstein S.μ S.Λ S.U S.V S.a Y lam


end TruthMines.Results.KerrDeSitterUniqueness
