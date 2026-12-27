module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement.Definitions
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Cosmological (`Λ > 0`) Stationary Axisymmetric Boundary & Horizon Uniqueness, `E = 0`-Free Frame-Defect & Four-Current Rigidity, Area-Metric Slow-Rotation Uniqueness, and All-Spin `N = 2` Petrov Type-D Theory

Advances the non-perturbative stationary axisymmetric (`ℝ_t × U(1)_φ`) Kerr–de Sitter /
Kerr–Nariai black hole uniqueness problem for smooth 4-dimensional Einstein spacetimes
solving `Ric(g) = Λ g` (`Λ > 0`) between a black hole horizon and a cosmological horizon
(`N = 2` conformal orbit rectangle `D = [0, π]²`), directly extending:
- **Baohua Tian** (`arXiv:2612.29932`, Theorem 1.1), which proved Petrov Type-D rigidity
  on `S² × I` (`N = 2`) in the zero-rotation static slice `J = 0` via Derdziński's 4D
  Riemannian positivity `E_W > 0` (which fails on rotating Kerr–de Sitter in the
  high-spin regime `3 a² > r_+²` where `Re E_W < 0`);
- **Allen Juntao Fang** (`arXiv:2509.05789`, §1.1 & Remark 2.5), which established
  Kerr–de Sitter uniqueness under small stationary perturbations with two-sided horizon
  Mars–Simon compatibility and noted the absence of a global non-perturbative `Λ > 0`
  Carter–Robinson boundary-value uniqueness theorem once `Δ_{h₂} ρ + 2 Λ ρ = 0` breaks
  `Λ = 0` harmonic Weyl coordinates; and
- **Peter Hintz** (`arXiv:1702.05239`), which required perturbative metric closeness to
  slowly rotating Kerr–de Sitter in high Sobolev norms.

Every non-Mathlib, non-Core definition entering `Claim.*` lives transparently in
`TruthMines.Results.KerrDeSitterUniqueness.Statement.Definitions` without importing
internal proof modules:

1. **`Claim.stationaryAxisymmetricMazurBoundaryUniqueness`**:
   - Global 4D `Λ > 0` Mazur–Carter–Robinson boundary-value uniqueness directly on
     4-dimensional `NativeDeSitterChartOn` spacetimes (`Ric(g_k) = Λ g_k`, ergoregions
     permitted), constructive subextremal Boyer–Lindquist Kerr–de Sitter realization
     across the entire Vieta cone (`a² < r_+² ∧ (Λ / 3) a² < 1 / 4`, global Coulomb boost
     gauge positivity `P² - Q² = A > 0` with `Q|_{∂D} = 0`), and Theorem 4 1D horizon
     area-density uniqueness via hyperbolic Routhian geodesic convexity (`ℝ_k × ℍ²`).
2. **`Claim.frameDefectAndFourCurrentZeroFreeRigidity`**:
   - Direct Einstein-to-Wirtinger, `(I)–(II)`, `(L3)–(L4)`, `(B1)–(B2)`, and `ρ³`-weighted
     Complex Weyl Bochner divergence reduction from `(conformalEqV, conformalEqU,
     conformalEqY, conformalEqA, virasoroSym, virasoroIm, coulombGaugeEq) = 0` (Theorem 5(1)
     homogeneous Vekua PDEs for `(A, C)` with `E(z₀) ≥ Λ / 3 > 0` at every shear zero,
     Theorem 6 opposite-sign polar-axis `Im E` law), Theorem 7 `E`-free second-order linear
     elliptic frame-defect system `(I)–(II)` eliminating `E = 0` singularities and forcing
     `E ≠ 0 ∧ Q_ℂ ≡ 1` whenever `T₁ ≡ 0 ∧ T₂ ≡ 0`, `Ω`-shifted Hermitian square-completion
     rigidity (Theorem 8 `Re E ≥ 0 ∧ ‖j_z‖² ≤ n²`, Theorem 11 negative-`Re E` barrier
     coercivity `e^{2a} Re E ≥ -(127/100) n² ∧ ‖j_z‖² ≤ (121/400) n²`), Theorem 10
     Four-Current `(lam₁, lam₂, μ_c, ν_c)` all-spin vanishing criterion, Theorems 12 & 17
     all-spin hyperbolic curvature & trigonometric Ahlfors–Schwarz supersolution, and
     concrete end-to-end `SmoothTwoHorizonConformalEinstein` Petrov Type-D uniqueness
     (with automatic Horizon Zeroth Law, constant axis conical ratio, `N = 2` Gauss–Bonnet
     Weyl positivity `∃ p₀ ∈ (0, π)², E p₀ ≠ 0`, and automatic shrunk-rectangle
     boundary-flux vanishing, allowing simple boundary poles in `Ω_shift`).
3. **`Claim.areaMetricAndSlowRotationUniqueness`**:
   - All-`J` area-metric `G₃ = V² h₂ + ρ² dθ²` differential identities (`(R2)` exact
     `Re E`-canceling Bakry–Émery `N = 4` weighted Ricci identity and quadratic-form lower
     bound `Ric_{-ln(UV)}^{N=4}(h₂) ≥ (Λ - (1/2)|j|_{h₂}²) h₂`, `(R6)` & `(R7)` twist PDEs,
     and global maximum principle on `q = (Y - c) / V⁴`), monotonicity-free Duhamel
     Wronskian geodesic ODE & AM-GM `N_*` gap closure (`4 θ (1 + N_*) < 2/5` for
     `0 ≤ θ ≤ 1/100`), both abstract and concrete end-to-end `SmoothTwoHorizonConformalEinstein`
     slow-rotation Petrov Type-D uniqueness (`T₁ ≡ 0 ∧ T₂ ≡ 0 ∧ E ≠ 0 ∧ Q_ℂ ≡ 1`) at the
     non-perturbative threshold `|J| ≤ J₀(Λ, A_b, A_c) = 10⁻²³ Λ³ min(A_b, A_c)⁴`
     (`0` metric-closeness assumption, `0` horizon Mars–Simon assumption, `0` conformal
     modulus `μ` upper bound, `0` `Re E` sign hypothesis, `0` boundary-flux hypothesis), and
     the universal all-`J` `d(p)`-canceling Komar angular-momentum bound
     `|J| ≤ (√3 π C₃² / (2 c₁)) Λ⁻¹`.
4. **`Claim.allSpinPetrovTypeDRigidity`**:
   - Theorems 1–3 (`(S7)–(S8)` gradient-free half-plane `Re Q > 0` uniqueness & all-spin
     infinitesimal non-bifurcation with interior-only `W > 0`, complex Gauss–Bonnet
     mean-value laws with interior-only `W_L > 0`, phase-rotated `(S7)` criterion), global
     Magic-Square cone uniqueness, analytic all-spin Kerr–de Sitter cone inclusion
     `|g_p|² < 18 W_L < 20 W_L`, self-contained cone-free static `J = 0` closure
     (interior-only `W_L > 0`), connected-family all-spin propagation, and Type-D `Υ`
     constancy + `± i j_z`-free chiral holomorphicity + `β = 0` C-metric exclusion.

Scope note: In `Claim.areaMetricAndSlowRotationUniqueness`, the 2D conformal PDEs `(R2)`,
`(R6)`, `(R7)`, maximum principle, Duhamel geodesic variation-of-constants ODE, AM-GM `N_*`
gap closure, slow-rotation `J₀` scaling, and `E = 0`-free frame-defect Dirichlet vanishing
are proved unconditionally from scratch; the 3D Riemannian cut-locus / Bonnet–Myers /
Bernstein estimates of Theorems 13–15 (`|j|_{h₂} ≤ K |J| Λ⁻⁵/² min(A_b, A_c)⁻⁴`,
`diam(D, h₂) ≤ π √3 / √(Λ(1 - 2θ))`, and the interior minimum of `G`) enter transparently as
explicit quantitative hypotheses rather than hidden axioms. Arbitrary large-`J` disconnected
non-Type-D islands outside the Four-Current / `Ω`-shifted / Magic-Square cones and
symmetry-free stationary uniqueness (`arXiv:2509.05789` Conjecture 1.3) remain open.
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

/-- **Flagship Claim 1 — Global 4D `Λ > 0` Mazur–Carter–Robinson Boundary-Value Uniqueness,
Constructive Subextremal Kerr–de Sitter Realization, and 1D Horizon Area-Density Uniqueness**. -/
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
  -- (2) Constructive Subextremal Kerr–de Sitter Realization, Vieta Spin Ceiling (`a² < r_+² ∧ l a² < 1/4`),
  --     and Global Coulomb Boost Gauge Positivity (`P² - Q² = A > 0`, `Q|_{∂D} = 0`):
  ((∀ (Λ l rm rp rc M a : ℝ) (p : OrbitPlane),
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
   (∀ (l rm rp rc a2 : ℝ),
    0 < l → 0 ≤ rm → rm ≤ rp → 0 < rp → rp ≤ rc →
    a2 = l * (rm * rp * rc * (rm + rp + rc)) →
    1 = l * (rm ^ 2 + rp ^ 2 + rc ^ 2 + rm * rp + rm * rc + rp * rc) + l * a2 →
    (a2 < rp ^ 2 ∧ l * a2 < 1 / 4) ∧
    ∀ (Λ M a : ℝ) (p : OrbitPlane),
      0 ≤ Λ → 0 ≤ M → 0 < p.1 → p.2 ^ 2 ≤ 1 → 0 ≤ kdsDeltaR Λ M a p →
      let Pkds := (p.1 ^ 2 + a ^ 2) * Real.sqrt (kdsDeltaU Λ a p)
      let Qkds := a * Real.sqrt (kdsPolarB p * kdsDeltaR Λ M a p)
      Pkds ^ 2 - Qkds ^ 2 = kdsMetricA Λ M a p ∧
      0 < Pkds ^ 2 - Qkds ^ 2 ∧
      ((kdsDeltaR Λ M a p = 0 ∨ p.2 ^ 2 = 1) → Qkds = 0))) ∧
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

/-- **Flagship Claim 2 — `E = 0`-Free Coulomb-Gauge Frame-Defect Dirichlet System `(I)–(II)`,
`Ω`-Shifted & Four-Current `(lam₁, lam₂, μ_c, ν_c)` Zero-Free Petrov Type-D Rigidity,
and All-Spin Hyperbolic Curvature & Trigonometric Ahlfors–Schwarz Bounds (Theorems 5–12, 17)**. -/
def Claim.frameDefectAndFourCurrentZeroFreeRigidity : Prop :=
  -- (1) Einstein-to-Wirtinger Reduction ((B3)–(B5), Theorem 5(1) Vekua PDEs & Shear-Zero Positivity, Theorem 6 Axis Im E):
  ((∀ (μ Λ : ℝ) (U V a Y lam : OrbitPlane → ℝ) (p : OrbitPlane),
    μ ≠ 0 → 0 < Λ →
    ContDiffAt ℝ 2 U p → ContDiffAt ℝ 2 V p →
    ContDiffAt ℝ 2 a p → ContDiffAt ℝ 2 Y p → ContDiffAt ℝ 2 lam p →
    U p ≠ 0 → V p ≠ 0 →
    conformalEqV μ Λ U V a Y p = 0 →
    conformalEqU μ Λ U V a Y p = 0 →
    conformalEqY μ U V Y p = 0 →
    conformalEqA μ U V a Y p = 0 →
    conformalLaplacian μ lam p =
      2 * μ⁻¹ *
        ((dxConformal V p / V p) * (dyConformal Y p / (V p) ^ 2) -
          (dyConformal V p / V p) * (dxConformal Y p / (V p) ^ 2)) →
    (dzConformal μ (fun q => starRingEnd ℂ (wirtingerAreaGrad μ U V q)) p =
      -(1 / 2 : ℂ) * (Λ : ℂ) * (Real.exp (2 * a p) : ℂ) -
        wirtingerAreaGrad μ U V p * starRingEnd ℂ (wirtingerAreaGrad μ U V p)) ∧
    (2 * dzConformal μ (dbarConformal μ (fun q => (a q : ℂ))) p =
      (1 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) *
        (((wirtingerSelfDualWeyl μ Λ U V a Y p).re : ℂ) - (Λ : ℂ) / 3)) ∧
    (dbarConformal μ (coulombShearA μ U V Y lam) p =
      -starRingEnd ℂ (coulombBoostDrift μ V Y lam p) * coulombShearA μ U V Y lam p -
        (1 / 2 : ℂ) *
          (starRingEnd ℂ (wirtingerAreaGrad μ U V p) * coulombShearA μ U V Y lam p +
            wirtingerAreaGrad μ U V p * starRingEnd ℂ (coulombShearA μ U V Y lam p)) ∧
     dzConformal μ (coulombShearC μ U V Y lam) p =
      coulombBoostDrift μ V Y lam p * coulombShearC μ U V Y lam p -
        (1 / 2 : ℂ) *
          (wirtingerAreaGrad μ U V p * coulombShearC μ U V Y lam p +
            starRingEnd ℂ (wirtingerAreaGrad μ U V p) *
              starRingEnd ℂ (coulombShearC μ U V Y lam p))) ∧
    ((coulombShearA μ U V Y lam p = 0 ∨ coulombShearC μ U V Y lam p = 0) →
      (wirtingerSelfDualWeyl μ Λ U V a Y p).im = 0 ∧
      Λ / 3 ≤ (wirtingerSelfDualWeyl μ Λ U V a Y p).re ∧
      wirtingerSelfDualWeyl μ Λ U V a Y p ≠ 0)) ∧
    (∀ (μ Λ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane),
    μ ≠ 0 → U p ≠ 0 → V p ≠ 0 → dxConformal Y p = 0 →
    (0 < (dyConformal V p / V p - dyConformal U p / U p) * (dyConformal Y p / (V p) ^ 2) →
      (wirtingerSelfDualWeyl μ Λ U V a Y p).im < 0 ∧
      wirtingerSelfDualWeyl μ Λ U V a Y p ≠ 0) ∧
    ((dyConformal V p / V p - dyConformal U p / U p) * (dyConformal Y p / (V p) ^ 2) < 0 →
      0 < (wirtingerSelfDualWeyl μ Λ U V a Y p).im ∧
      wirtingerSelfDualWeyl μ Λ U V a Y p ≠ 0)) ∧
   (∀ (μ Λ : ℝ) (S : Set OrbitPlane) (U V a Y lam : OrbitPlane → ℝ),
    μ ≠ 0 → IsOpen S →
    ContDiffOn ℝ 3 U S → ContDiffOn ℝ 3 V S →
    ContDiffOn ℝ 3 a S → ContDiffOn ℝ 3 Y S → ContDiffOn ℝ 3 lam S →
    (∀ q ∈ S, U q ≠ 0) → (∀ q ∈ S, V q ≠ 0) →
    (∀ q ∈ S, conformalEqV μ Λ U V a Y q = 0) →
    (∀ q ∈ S, conformalEqU μ Λ U V a Y q = 0) →
    (∀ q ∈ S, conformalEqY μ U V Y q = 0) →
    (∀ q ∈ S, conformalEqA μ U V a Y q = 0) →
    (∀ q ∈ S, virasoroSym μ U V a Y q = 0) →
    (∀ q ∈ S, virasoroIm μ U V a Y q = 0) →
    (∀ q ∈ S, coulombGaugeEq μ V Y lam q = 0) →
    let L := wirtingerAreaGrad μ U V
    let n2 := wirtingerCosmoWeightSq μ Λ U V a
    let beta := coulombBoostDrift μ V Y lam
    let A := coulombShearA μ U V Y lam
    let C := coulombShearC μ U V Y lam
    let E := wirtingerSelfDualWeyl μ Λ U V a Y
    let Np := coulombWeylNp μ U V a Y lam
    let Nm := coulombWeylNm μ U V a Y lam
    let Mp := coulombTypeDDefectMp μ Λ U V a Y lam
    let Mm := coulombTypeDDefectMm μ Λ U V a Y lam
    let T₁ := coulombFrameDefectT1 μ U V a Y lam
    let T₂ := coulombFrameDefectT2 μ U V a Y lam
    ∀ p ∈ S,
      (dzConformal μ E p = (3 / 2 : ℂ) * (Np p * C p - L p * E p) ∧
       dbarConformal μ E p = (3 / 2 : ℂ) * (Nm p * A p - starRingEnd ℂ (L p) * E p)) ∧
      (dzConformal μ T₁ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mp p - A p * T₂ p ∧
       dbarConformal μ T₂ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mm p - C p * T₁ p) ∧
      (dzConformal μ (dbarConformal μ T₁) p +
          (starRingEnd ℂ (beta p) + (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * dzConformal μ T₁ p =
        (1 / 2 : ℂ) * A p * dbarConformal μ T₂ p +
          (1 / 2 : ℂ) * L p * starRingEnd ℂ (A p) * T₂ p +
          (3 / 2 : ℂ) * (n2 p : ℂ) * T₁ p ∧
       dzConformal μ (dbarConformal μ T₂) p +
          ((1 / 2 : ℂ) * L p - beta p) * dbarConformal μ T₂ p =
        (1 / 2 : ℂ) * C p * dzConformal μ T₁ p +
          (1 / 2 : ℂ) * starRingEnd ℂ (L p) * starRingEnd ℂ (C p) * T₁ p +
          (3 / 2 : ℂ) * (n2 p : ℂ) * T₂ p) ∧
      (weightedDivergence directions (conformalWeights μ)
          (weylBochnerGradRe (fun q => U q * V q) E) p =
        (U p * V p) ^ 3 * Real.exp (2 * a p) *
          (4 * (Λ : ℂ) * E p - 3 * (E p) ^ 2 - 9 * Np p * Nm p).re ∧
       weightedDivergence directions (conformalWeights μ)
          (weylBochnerGradIm (fun q => U q * V q) E) p =
        (U p * V p) ^ 3 * Real.exp (2 * a p) *
          (4 * (Λ : ℂ) * E p - 3 * (E p) ^ 2 - 9 * Np p * Nm p).im))) ∧
  -- (2) Theorems 7, 8, 9, 11 — Ω-Shifted Frame-Defect Vanishing & Explicit E=0-Free Coercivity Cones:
  ((∀ (μ a₁ b₁ a₂ b₂ : ℝ) (ρ lam a n2 : OrbitPlane → ℝ)
      (E Np Nm L Sz jz beta A C T₁ T₂ Mp Mm Ω : OrbitPlane → ℂ),
    μ ≠ 0 →
    ContDiffOn ℝ 1
      (fun p => dbarRealFluxWeights μ 0 p * complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω) 0 p)
      (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1
      (fun p => dbarRealFluxWeights μ 1 p * complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω) 1 p)
      (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1 ρ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1 lam (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    (ContDiffOn ℝ 2 (fun q => (T₁ q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 2 (fun q => (T₁ q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) →
    (ContDiffOn ℝ 2 (fun q => (T₂ q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 2 (fun q => (T₂ q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) →
    (ContDiffOn ℝ 1 (fun q => (Ω q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 1 (fun q => (Ω q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < ρ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ (fun q => (ρ q : ℂ)) p = (ρ p : ℂ) * starRingEnd ℂ (L p)) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      beta p = Complex.I * jz p + dzConformal μ (fun q => (lam q : ℂ)) p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      A p = (Real.exp (-lam p) : ℂ) * (Sz p + Complex.I * jz p)) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      C p = (Real.exp (lam p) : ℂ) * (starRingEnd ℂ (Sz p) + Complex.I * starRingEnd ℂ (jz p))) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ (dbarConformal μ T₁) p +
          (starRingEnd ℂ (beta p) + (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * dzConformal μ T₁ p =
        (1 / 2 : ℂ) * A p * dbarConformal μ T₂ p +
          (1 / 2 : ℂ) * L p * starRingEnd ℂ (A p) * T₂ p +
          (3 / 2 : ℂ) * (n2 p : ℂ) * T₁ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ (dbarConformal μ T₂) p +
          ((1 / 2 : ℂ) * L p - beta p) * dbarConformal μ T₂ p =
        (1 / 2 : ℂ) * C p * dzConformal μ T₁ p +
          (1 / 2 : ℂ) * starRingEnd ℂ (L p) * starRingEnd ℂ (C p) * T₁ p +
          (3 / 2 : ℂ) * (n2 p : ℂ) * T₂ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      0 < frameDefectHermitianK11 (n2 p) (Sz p) (jz p) (Ω p) ∧
      0 < frameDefectHermitianK22 (n2 p) (Sz p) (jz p) (Ω p) ∧
      Complex.normSq (frameDefectHermitianK12 (L p) (Sz p) (jz p) (Ω p) (dbarConformal μ Ω p)) <
        frameDefectHermitianK11 (n2 p) (Sz p) (jz p) (Ω p) *
          frameDefectHermitianK22 (n2 p) (Sz p) (jz p) (Ω p)) →
    Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ (dbarRealFluxWeights μ)
      (complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ Ω))) (𝓝[>] 0) (𝓝 0) →
    ContDiffOn ℝ 1 (fun q => (E q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1 (fun q => (E q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContinuousOn A (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContinuousOn C (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContinuousOn L (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Mp p = Np p + E p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Mm p = Nm p + E p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ T₁ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mp p - A p * T₂ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ T₂ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mm p - C p * T₁ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ E p = (3 / 2 : ℂ) * (Np p * C p - L p * E p)) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ E p = (3 / 2 : ℂ) * (Nm p * A p - starRingEnd ℂ (L p) * E p)) →
    (∃ p₀ ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, E p₀ ≠ 0) →
    ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
      Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1) ∧
   (∀ (n2 : ℝ) (L Sz jz : ℂ),
    0 < n2 → Complex.normSq L ≤ n2 →
    Complex.normSq Sz ≤ n2 + Complex.normSq jz →
    Complex.normSq jz ≤ n2 →
    0 < frameDefectHermitianK11 n2 Sz jz 0 ∧
    0 < frameDefectHermitianK22 n2 Sz jz 0 ∧
    Complex.normSq (frameDefectHermitianK12 L Sz jz 0 0) <
      frameDefectHermitianK11 n2 Sz jz 0 * frameDefectHermitianK22 n2 Sz jz 0 ∧
    ∀ u₁ u₂ : ℂ,
      (1 / 12) * n2 * (Complex.normSq u₁ + Complex.normSq u₂) ≤
        frameDefectHermitianK11 n2 Sz jz 0 * Complex.normSq u₁ +
          frameDefectHermitianK22 n2 Sz jz 0 * Complex.normSq u₂ +
          2 * (frameDefectHermitianK12 L Sz jz 0 0 * starRingEnd ℂ u₁ * u₂).re) ∧
   (∀ (n2 : ℝ) (L Sz jz : ℂ),
    0 < n2 → Complex.normSq L ≤ n2 →
    Complex.normSq Sz ≤ (227 / 100) * n2 + Complex.normSq jz →
    Complex.normSq jz ≤ (121 / 400) * n2 →
    0 < frameDefectHermitianK11 n2 Sz jz 0 ∧
    0 < frameDefectHermitianK22 n2 Sz jz 0 ∧
    Complex.normSq (frameDefectHermitianK12 L Sz jz 0 0) <
      frameDefectHermitianK11 n2 Sz jz 0 * frameDefectHermitianK22 n2 Sz jz 0 ∧
    ∀ u₁ u₂ : ℂ,
      (13 / 50) * n2 * (Complex.normSq u₁ + Complex.normSq u₂) ≤
        frameDefectHermitianK11 n2 Sz jz 0 * Complex.normSq u₁ +
          frameDefectHermitianK22 n2 Sz jz 0 * Complex.normSq u₂ +
          2 * (frameDefectHermitianK12 L Sz jz 0 0 * starRingEnd ℂ u₁ * u₂).re)) ∧
  -- (3) Theorem 10 — All-Spin Four-Current `(lam₁, lam₂, μ_c, ν_c)` Zero-Free Petrov Type-D Rigidity:
  (∀ (μ lam₁ lam₂ μc νc a₁ b₁ a₂ b₂ : ℝ) (ρ a n2 : OrbitPlane → ℝ)
     (E Np Nm L beta A C T₁ T₂ Mp Mm : OrbitPlane → ℂ),
    μ ≠ 0 → 0 < lam₁ → 0 < lam₂ →
    ContDiffOn ℝ 1
      (fun p => dbarRealFluxWeights μ 0 p *
        fourCurrentCombinedVec (fourCurrentFluxDbar μ lam₁ μc νc ρ A C T₁ T₂)
          (fourCurrentFluxDz μ lam₂ ρ T₂) 0 p)
      (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1
      (fun p => dbarRealFluxWeights μ 1 p *
        fourCurrentCombinedVec (fourCurrentFluxDbar μ lam₁ μc νc ρ A C T₁ T₂)
          (fourCurrentFluxDz μ lam₂ ρ T₂) 1 p)
      (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1 ρ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    (ContDiffOn ℝ 1 (fun q => (A q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 1 (fun q => (A q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) →
    (ContDiffOn ℝ 1 (fun q => (C q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 1 (fun q => (C q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) →
    (ContDiffOn ℝ 2 (fun q => (T₁ q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 2 (fun q => (T₁ q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) →
    (ContDiffOn ℝ 2 (fun q => (T₂ q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 2 (fun q => (T₂ q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < ρ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ (fun q => (ρ q : ℂ)) p = (ρ p : ℂ) * starRingEnd ℂ (L p)) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ (fun q => (ρ q : ℂ)) p = (ρ p : ℂ) * L p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ A p =
        -starRingEnd ℂ (beta p) * A p -
          (1 / 2 : ℂ) * (starRingEnd ℂ (L p) * A p + L p * starRingEnd ℂ (A p))) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ C p =
        beta p * C p -
          (1 / 2 : ℂ) * (L p * C p + starRingEnd ℂ (L p) * starRingEnd ℂ (C p))) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ (dbarConformal μ T₁) p +
          (starRingEnd ℂ (beta p) + (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * dzConformal μ T₁ p =
        (1 / 2 : ℂ) * A p * dbarConformal μ T₂ p +
          (1 / 2 : ℂ) * L p * starRingEnd ℂ (A p) * T₂ p +
          (3 / 2 : ℂ) * (n2 p : ℂ) * T₁ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ (dbarConformal μ T₂) p +
          ((1 / 2 : ℂ) * L p - beta p) * dbarConformal μ T₂ p =
        (1 / 2 : ℂ) * C p * dzConformal μ T₁ p +
          (1 / 2 : ℂ) * starRingEnd ℂ (L p) * starRingEnd ℂ (C p) * T₁ p +
          (3 / 2 : ℂ) * (n2 p : ℂ) * T₂ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      0 < fourCurrentK11 lam₁ lam₂ μc νc (n2 p) (A p) (C p) (beta p) ∧
      Complex.normSq (fourCurrentKappa lam₁ lam₂ μc νc (L p) (A p) (C p) (beta p)) <
        4 * fourCurrentK11 lam₁ lam₂ μc νc (n2 p) (A p) (C p) (beta p) *
          fourCurrentK22 lam₁ lam₂ μc νc (n2 p) (A p) (C p) (beta p)) →
    Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ (dbarRealFluxWeights μ)
      (fourCurrentCombinedVec (fourCurrentFluxDbar μ lam₁ μc νc ρ A C T₁ T₂)
        (fourCurrentFluxDz μ lam₂ ρ T₂))) (𝓝[>] 0) (𝓝 0) →
    ContDiffOn ℝ 1 (fun q => (E q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1 (fun q => (E q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContinuousOn L (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Mp p = Np p + E p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Mm p = Nm p + E p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ T₁ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mp p - A p * T₂ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ T₂ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mm p - C p * T₁ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ E p = (3 / 2 : ℂ) * (Np p * C p - L p * E p)) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ E p = (3 / 2 : ℂ) * (Nm p * A p - starRingEnd ℂ (L p) * E p)) →
    (∃ p₀ ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, E p₀ ≠ 0) →
    ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
      Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1) ∧
  -- (4) Theorems 12 & 17 — Universal All-Spin Hyperbolic Curvature Identity & Trigonometric Supersolution:
  ((∀ (μ Λ : ℝ) (U V a Y : OrbitPlane → ℝ) (Ωopen : Set OrbitPlane) (p : OrbitPlane),
    μ ≠ 0 → 0 < Λ → IsOpen Ωopen → p ∈ Ωopen →
    ContDiffOn ℝ 3 U Ωopen → ContDiffOn ℝ 3 V Ωopen →
    ContDiffOn ℝ 2 a Ωopen → ContDiffOn ℝ 2 Y Ωopen →
    (∀ q ∈ Ωopen, U q ≠ 0) → (∀ q ∈ Ωopen, V q ≠ 0) →
    (∀ q ∈ Ωopen, conformalEqV μ Λ U V a Y q = 0) →
    (∀ q ∈ Ωopen, conformalEqU μ Λ U V a Y q = 0) →
    (∀ q ∈ Ωopen, conformalEqY μ U V Y q = 0) →
    (∀ q ∈ Ωopen, conformalEqA μ U V a Y q = 0) →
    (∀ q ∈ Ωopen, virasoroSym μ U V a Y q = 0) →
    (∀ q ∈ Ωopen, virasoroIm μ U V a Y q = 0) →
    let n2 := wirtingerCosmoWeightSq μ Λ U V a
    let E := wirtingerSelfDualWeyl μ Λ U V a Y
    (n2 p : ℂ) * dzConformal μ (dbarConformal μ (fun q => (n2 q : ℂ))) p -
        dzConformal μ (fun q => (n2 q : ℂ)) p * dbarConformal μ (fun q => (n2 q : ℂ)) p =
      ((2 * (n2 p) ^ 3 +
          (Λ / 12) * Real.exp (6 * a p) * Complex.normSq (E p) : ℝ) : ℂ) ∧
    8 * (n2 p) ^ 3 ≤ n2 p * conformalLaplacian μ n2 p - conformalDot μ n2 n2 p) ∧
   (∀ (μ : ℝ) (p : OrbitPlane),
    μ ≠ 0 → Real.sin p.1 ≠ 0 → Real.sin p.2 ≠ 0 →
    let F := trigHyperbolicDensity μ
    4 * (F p) ^ 3 - (F p * conformalLaplacian μ F p - conformalDot μ F F p) / 2 =
      (μ ^ 2 + 1) / (8 * μ ^ 4 * (Real.sin p.1) ^ 2 * (Real.sin p.2) ^ 2) ∧
    (F p * conformalLaplacian μ F p - conformalDot μ F F p) / 2 < 4 * (F p) ^ 3)) ∧
  -- (5) Concrete End-to-End `SmoothTwoHorizonConformalEinstein` Geometry (Automatic Horizon Zeroth Law,
  --     Axis Conical-Ratio Constancy, `N = 2` Gauss–Bonnet Weyl Integral Law & Interior Non-Vanishing)
  --     and Zero-Boundary-Flux-Hypothesis Petrov Type-D Uniqueness (`Ω`-Shifted, Theorems 8/11, Four-Current):
  (∀ (μ Λ : ℝ) (U V a Y lam : OrbitPlane → ℝ),
    SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam →
    let T₁ := coulombFrameDefectT1 μ U V a Y lam
    let T₂ := coulombFrameDefectT2 μ U V a Y lam
    let Mp := coulombTypeDDefectMp μ Λ U V a Y lam
    let Mm := coulombTypeDDefectMm μ Λ U V a Y lam
    let E := wirtingerSelfDualWeyl μ Λ U V a Y
    let Np := coulombWeylNp μ U V a Y lam
    let Nm := coulombWeylNm μ U V a Y lam
    let n2 := wirtingerCosmoWeightSq μ Λ U V a
    let L := wirtingerAreaGrad μ U V
    let Sz := wirtingerRatioGrad μ U V
    let jz := wirtingerTwist μ V Y
    let A := coulombShearA μ U V Y lam
    let C := coulombShearC μ U V Y lam
    let beta := coulombBoostDrift μ V Y lam
    ((∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, Real.exp (2 * a p) * (E p).re) =
        (Λ / 3) * ∫ p in orbitRect 0 Real.pi 0 Real.pi, Real.exp (2 * a p) ∧
     0 < (∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, Real.exp (2 * a p) * (E p).re) ∧
     ∃ p₀ ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, 0 < (E p₀).re ∧ E p₀ ≠ 0) ∧
    (∀ (Ω_shift : OrbitPlane → ℂ),
      (ContDiffOn ℝ 1 (fun q => (Ω_shift q).re) (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) ∧
       ContDiffOn ℝ 1 (fun q => (Ω_shift q).im) (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi)) →
      (∃ C_Ω ≥ 0, ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        (Real.sin p.1 * Real.sin p.2) * |(Ω_shift p).re| ≤ C_Ω ∧
        (Real.sin p.1 * Real.sin p.2) * |(Ω_shift p).im| ≤ C_Ω) →
      (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        0 < frameDefectHermitianK11 (n2 p) (Sz p) (jz p) (Ω_shift p) ∧
        0 < frameDefectHermitianK22 (n2 p) (Sz p) (jz p) (Ω_shift p) ∧
        Complex.normSq (frameDefectHermitianK12 (L p) (Sz p) (jz p) (Ω_shift p)
            (dbarConformal μ Ω_shift p)) <
          frameDefectHermitianK11 (n2 p) (Sz p) (jz p) (Ω_shift p) *
            frameDefectHermitianK22 (n2 p) (Sz p) (jz p) (Ω_shift p)) →
      ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
        Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1) ∧
    (((∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        0 ≤ (E p).re ∧ Complex.normSq (jz p) ≤ n2 p) ∨
      (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        -(127 / 100) * n2 p ≤ Real.exp (2 * a p) * (E p).re ∧
        Complex.normSq (jz p) ≤ (121 / 400) * n2 p)) →
      ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
        Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1) ∧
    (∀ (lam₁ lam₂ μc νc : ℝ), 0 < lam₁ → 0 < lam₂ →
      (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        0 < fourCurrentK11 lam₁ lam₂ μc νc (n2 p) (A p) (C p) (beta p) ∧
        Complex.normSq (fourCurrentKappa lam₁ lam₂ μc νc (L p) (A p) (C p) (beta p)) <
          4 * fourCurrentK11 lam₁ lam₂ μc νc (n2 p) (A p) (C p) (beta p) *
            fourCurrentK22 lam₁ lam₂ μc νc (n2 p) (A p) (C p) (beta p)) →
      ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
        Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1))

/-- **Flagship Claim 3 — All-`J` Area-Metric `G₃ = V² h₂ + ρ² dθ²` Differential Identities,
Monotonicity-Free Duhamel Gap Closure, Unconditional Non-Perturbative Slow-Rotation Uniqueness
(`|J| ≤ 10⁻²³ Λ³ min(A_b, A_c)⁴`), and Universal All-Spin Komar Angular-Momentum Bounds
(Theorems 13–16)**. -/
def Claim.areaMetricAndSlowRotationUniqueness : Prop :=
  -- (1) `(R2)` Exact Re E-Canceling Bakry–Émery N = 4 Weighted Ricci Identity & Quadratic-Form Bound:
  (∀ (μ Λ : ℝ) (U V a Y : OrbitPlane → ℝ) (Ωopen : Set OrbitPlane) (p : OrbitPlane),
    μ ≠ 0 → IsOpen Ωopen → p ∈ Ωopen →
    ContDiffOn ℝ 2 U Ωopen → ContDiffOn ℝ 2 V Ωopen →
    (∀ q ∈ Ωopen, 0 < U q ∧ 0 < V q) →
    (conformalEqV μ Λ U V a Y p = 0 →
      conformalEqU μ Λ U V a Y p = 0 →
      conformalEqA μ U V a Y p = 0 →
      virasoroSym μ U V a Y p = 0 →
      virasoroIm μ U V a Y p = 0 →
      let σ : OrbitPlane → ℝ := fun q => -Real.log (U q * V q)
      ∀ vx vy : ℝ,
        (Λ - (1 / 2) * (Real.exp (-(2 * a p)) * conformalDot μ Y Y p / (V p) ^ 4)) *
            (Real.exp (2 * a p) * (μ ^ 2 * vx ^ 2 + vy ^ 2)) ≤
          bakryEmeryFourRicciXX μ a σ p * vx ^ 2 +
            2 * bakryEmeryFourRicciXY a σ p * vx * vy +
            bakryEmeryFourRicciYY μ a σ p * vy ^ 2)) ∧
  -- (2) `(R6)` & `(R7)` Area-Metric Twist PDEs & Global Quotient Maximum Principle on `q = (Y - c) / V⁴`:
  ((∀ (μ Λ c : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane),
    ContDiffAt ℝ 2 U p → ContDiffAt ℝ 2 V p → ContDiffAt ℝ 2 Y p →
    0 < U p → 0 < V p →
    conformalEqV μ Λ U V a Y p = 0 → conformalEqY μ U V Y p = 0 →
    let η := areaMetricNormalizedTwistEta c V Y
    let q := areaMetricAxisTwistQuotientQ c V Y
    areaMetricRhoLaplacian μ U V a η p =
      η p * (4 * (conformalDot μ V V p / ((V p) ^ 4 * Real.exp (2 * a p))) +
        conformalDot μ Y Y p / ((V p) ^ 6 * Real.exp (2 * a p)) +
        2 * Λ / (V p) ^ 2) ∧
    (1 / 2) * (conformalDot μ Y Y p / ((V p) ^ 6 * Real.exp (2 * a p))) +
        2 * Λ * (η p) ^ 2 / (V p) ^ 2 ≤
      (1 / 2) * areaMetricRhoLaplacian μ U V a (fun r => (η r) ^ 2) p ∧
    conformalDiv μ (fun r => U r * (V r) ^ 5) q p =
      U p * (V p) ^ 5 * q p *
        (2 * (conformalDot μ Y Y p / (V p) ^ 4) + 4 * Λ * Real.exp (2 * a p))) ∧
   (∀ (μ Λ a₁ b₁ a₂ b₂ B : ℝ) (w q a jSq : OrbitPlane → ℝ),
    0 < Λ → a₁ < b₁ → a₂ < b₂ → 0 ≤ B →
    ContinuousOn q (orbitRect a₁ b₁ a₂ b₂) →
    ContDiffOn ℝ 2 q (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1 w (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < w p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 ≤ jSq p) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → |q p| ≤ B) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      conformalDiv μ w q p = w p * q p * (2 * jSq p + 4 * Λ * Real.exp (2 * a p))) →
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, |q p| ≤ B)) ∧
  -- (3) Monotonicity-Free Duhamel Geodesic Variation-of-Constants, Gap Closure `4 θ (1 + N_*) < 2/5`,
  --     and End-to-End Slow-Rotation `|J| ≤ slowRotationThresholdJ0 Λ Ab Ac` Zero-Free Petrov Type-D Rigidity:
  ((∀ (ω₀ ℓ : ℝ) (σ σ' σ'' : ℝ → ℝ),
    0 < ω₀ → 0 < ℓ → (ω₀ * ℓ) ^ 2 ≤ 2 →
    σ 0 = 0 → σ' 0 = 0 →
    (∀ t ∈ Icc 0 ℓ, HasDerivAt σ (σ' t) t) →
    (∀ t ∈ Icc 0 ℓ, HasDerivAt σ' (σ'' t) t) →
    ContinuousOn σ'' (Icc 0 ℓ) →
    (∀ t ∈ Icc 0 ℓ, 0 ≤ σ'' t + ω₀ ^ 2 * σ t) →
    (∀ s ∈ Icc 0 ℓ, 0 ≤ σ s) ∧
    (1 - (ω₀ * ℓ) ^ 2 / 2) * σ ℓ ≤ ℓ * σ' ℓ) ∧
   (∀ (μ Λ Ab Ac J θ u a₁ b₁ a₂ b₂ : ℝ) (ρ lam a : OrbitPlane → ℝ)
      (E Np Nm L Sz jz beta A C T₁ T₂ Mp Mm : OrbitPlane → ℂ),
    μ ≠ 0 → 0 < Λ → 0 < Ab → 0 < Ac →
    |J| ≤ slowRotationThresholdJ0 Λ Ab Ac →
    0 ≤ θ →
    4 * θ * Λ ≤ (((13 / 10 : ℝ) * (10 : ℝ) ^ 22 * |J|) /
      (Λ ^ 2 * Real.sqrt Λ * (min Ab Ac) ^ 4)) ^ 2 →
    0 ≤ u → u ≤ 21 / 1000 →
    let x := (123 / 20) * Real.pi ^ 2 * θ / (1 - 2 * θ)
    let Nstar := Real.pi / ((1 - x) * Real.sqrt (1 - 2 * θ))
    let n2 : OrbitPlane → ℝ := fun p => Complex.normSq (L p) + (Λ / 3) * Real.exp (2 * a p)
    ContDiffOn ℝ 1
      (fun p => dbarRealFluxWeights μ 0 p *
        complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ (fun _ => 0)) 0 p)
      (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1
      (fun p => dbarRealFluxWeights μ 1 p *
        complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ (fun _ => 0)) 1 p)
      (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1 ρ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1 lam (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    (ContDiffOn ℝ 2 (fun q => (T₁ q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 2 (fun q => (T₁ q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) →
    (ContDiffOn ℝ 2 (fun q => (T₂ q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) ∧
      ContDiffOn ℝ 2 (fun q => (T₂ q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < ρ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ (fun q => (ρ q : ℂ)) p = (ρ p : ℂ) * starRingEnd ℂ (L p)) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      beta p = Complex.I * jz p + dzConformal μ (fun q => (lam q : ℂ)) p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      A p = (Real.exp (-lam p) : ℂ) * (Sz p + Complex.I * jz p)) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      C p = (Real.exp (lam p) : ℂ) * (starRingEnd ℂ (Sz p) + Complex.I * starRingEnd ℂ (jz p))) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ (dbarConformal μ T₁) p +
          (starRingEnd ℂ (beta p) + (1 / 2 : ℂ) * starRingEnd ℂ (L p)) * dzConformal μ T₁ p =
        (1 / 2 : ℂ) * A p * dbarConformal μ T₂ p +
          (1 / 2 : ℂ) * L p * starRingEnd ℂ (A p) * T₂ p +
          (3 / 2 : ℂ) * (n2 p : ℂ) * T₁ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ (dbarConformal μ T₂) p +
          ((1 / 2 : ℂ) * L p - beta p) * dbarConformal μ T₂ p =
        (1 / 2 : ℂ) * C p * dzConformal μ T₁ p +
          (1 / 2 : ℂ) * starRingEnd ℂ (L p) * starRingEnd ℂ (C p) * T₁ p +
          (3 / 2 : ℂ) * (n2 p : ℂ) * T₂ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      Complex.normSq (jz p) ≤ θ * Λ * Real.exp (2 * a p) ∧
      Complex.normSq (Sz p) ≤ n2 p + Complex.normSq (jz p) +
        (u + 2 * θ + (41 / 10) * θ * Nstar) * Λ * Real.exp (2 * a p)) →
    Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ (dbarRealFluxWeights μ)
      (complexReImVec (frameDefectFluxOmega μ ρ lam T₁ T₂ (fun _ => 0)))) (𝓝[>] 0) (𝓝 0) →
    ContDiffOn ℝ 1 (fun q => (E q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1 (fun q => (E q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContinuousOn A (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContinuousOn C (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContinuousOn L (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Mp p = Np p + E p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Mm p = Nm p + E p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ T₁ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mp p - A p * T₂ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ T₂ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * Mm p - C p * T₁ p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ E p = (3 / 2 : ℂ) * (Np p * C p - L p * E p)) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dbarConformal μ E p = (3 / 2 : ℂ) * (Nm p * A p - starRingEnd ℂ (L p) * E p)) →
    (∃ p₀ ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, E p₀ ≠ 0) →
    4 * θ * (1 + Nstar) < 2 / 5 ∧
    ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
      Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1) ∧
   (∀ (μ Λ Ab Ac J u : ℝ) (U V a Y lam : OrbitPlane → ℝ),
    SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam →
    0 < Ab → 0 < Ac →
    |J| ≤ slowRotationThresholdJ0 Λ Ab Ac →
    0 ≤ u → u ≤ 21 / 1000 →
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      let K : ℝ := (13 / 10) * (10 : ℝ) ^ 22;
      let j_sup := K * |J| / (Λ ^ 2 * Real.sqrt Λ * (min Ab Ac) ^ 4);
      Complex.normSq (wirtingerTwist μ V Y p) ≤ (1 / 4) * j_sup ^ 2 * Real.exp (2 * a p)) →
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      let θ : ℝ := 1 / 100;
      let x₀ := (123 / 20) * Real.pi ^ 2 * θ / (1 - 2 * θ);
      let Nstar := Real.pi / ((1 - x₀) * Real.sqrt (1 - 2 * θ));
      -(u + 2 * θ + (41 / 10) * θ * Nstar) * Λ ≤
        (wirtingerSelfDualWeyl μ Λ U V a Y p).re) →
    ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      let T₁ := coulombFrameDefectT1 μ U V a Y lam
      let T₂ := coulombFrameDefectT2 μ U V a Y lam
      let Mp := coulombTypeDDefectMp μ Λ U V a Y lam
      let Mm := coulombTypeDDefectMm μ Λ U V a Y lam
      let E := wirtingerSelfDualWeyl μ Λ U V a Y
      let Np := coulombWeylNp μ U V a Y lam
      let Nm := coulombWeylNm μ U V a Y lam
      T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
      Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1)) ∧
  -- (4) Universal All-`J` Axis-Regular Twist & Cosmological Komar Angular-Momentum Bound:
  (∀ (Λ c₁ C₃ : ℝ), 0 < Λ → 0 < c₁ → 0 < C₃ →
    (∀ d V j_hat : ℝ, 0 < d → 0 ≤ j_hat →
      j_hat ≤ Real.sqrt 48 / d → V ^ 2 ≤ C₃ * d →
      V ^ 2 * j_hat ≤ 4 * Real.sqrt 3 * C₃) ∧
    (∀ Y₁ Y₂ L_axis : ℝ, 0 ≤ L_axis →
      |Y₂ - Y₁| ≤ L_axis * (4 * Real.sqrt 3 * C₃) →
      L_axis ≤ Real.pi * C₃ / (c₁ * Λ) →
      |komarAngularMomentumFromAxisTwist Y₁ Y₂| ≤
        (Real.sqrt 3 * Real.pi * C₃ ^ 2 / (2 * c₁)) / Λ))

/-- **Flagship Claim 4 — Gradient-Free Half-Plane Petrov Type-D Uniqueness (`(S7)–(S8)`),
All-Spin Infinitesimal Non-Bifurcation, Complex Mean-Value & Phase-Rotated `(S7)` Criteria,
Magic-Square Rigidity, Kerr–de Sitter Cone Inclusion, Cone-Free Static Closure,
Connected-Family Propagation, and Zero-Acceleration Type-D Classification**. -/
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
   -- (1b) Theorem 1B — All-Spin Infinitesimal Non-Bifurcation (`Δ_μ δv = 5 e^{2a} W δv ⟹ δv ≡ 0`,
   --      with `W` required positive only on `(a₁, b₁) × (a₂, b₂)` and zero boundary `ContinuousOn W` hypothesis):
   (∀ (μ a₁ b₁ a₂ b₂ : ℝ) (δv a W : OrbitPlane → ℝ),
    a₁ < b₁ → a₂ < b₂ →
    ContinuousOn δv (orbitRect a₁ b₁ a₂ b₂) →
    ContDiffOn ℝ 2 δv (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < W p) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → δv p = 0) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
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
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < WL p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      conformalLaplacian μ a p = -Real.exp (2 * a p) * K p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      K p * Real.exp (2 * a p) - (1 / 3) * conformalLaplacian μ logAbsE p =
        (Qr p - 1) * Real.exp (2 * a p) * WL p) →
    (∀ y ∈ Icc a₂ b₂, dxConformal a (a₁, y) = 0 ∧ dxConformal a (b₁, y) = 0) →
    (∀ x ∈ Icc a₁ b₁, dyConformal a (x, a₂) = 0 ∧ dyConformal a (x, b₂) = 0) →
    (∀ y ∈ Icc a₂ b₂, dxConformal logAbsE (a₁, y) = 0 ∧ dxConformal logAbsE (b₁, y) = 0) →
    (∀ x ∈ Icc a₁ b₁, dyConformal logAbsE (x, a₂) = 0 ∧ dyConformal logAbsE (x, b₂) = 0) →
    ((∫ p in Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, (Qr p - 1) * Real.exp (2 * a p) * WL p) = 0) ∧
    ((∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Qr p ≤ 1) →
      ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, Qr p = 1))) ∧
   -- (2b) Theorem 3 — Phase-Rotated `(S7)` Integral Criterion:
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
  -- (5) Self-Contained Cone-Free Static (`J = 0`) Petrov Type-D Theorem (Interior-Only `WL` Positivity):
  (∀ (μ a₁ b₁ a₂ b₂ : ℝ) (U : Set OrbitPlane)
     (Qr a logAbsEW K WL EWr b₀ b₁d : OrbitPlane → ℝ),
    a₁ < b₁ → a₂ < b₂ → IsOpen U → orbitRect a₁ b₁ a₂ b₂ ⊆ U →
    ContinuousOn Qr (orbitRect a₁ b₁ a₂ b₂) →
    ContDiffOn ℝ 2 Qr (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 2 a U → ContDiffOn ℝ 2 logAbsEW U →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < WL p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 ≤ EWr p) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → Qr p = 1) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      Real.exp (-(2 * a p)) * conformalLaplacian μ Qr p +
        b₀ p * dxConformal Qr p + b₁d p * dyConformal Qr p =
      (Qr p - 1) * (2 * EWr p + (2 / 3) * (9 * Qr p - 1) * WL p)) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      conformalLaplacian μ a p = -Real.exp (2 * a p) * K p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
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
  -- (7) Type-D `Υ` Constancy (Interior-Only `WL`), `± i j_z`-Free Chiral Holomorphicity, and `β = 0` C-Metric Exclusion:
  ((∀ (μ a₁ b₁ a₂ b₂ : ℝ) (U : Set OrbitPlane) (a logAbsEW K Qr WL : OrbitPlane → ℝ),
    0 < μ → a₁ < b₁ → a₂ < b₂ → IsOpen U → orbitRect a₁ b₁ a₂ b₂ ⊆ U →
    ContDiffOn ℝ 2 a U → ContDiffOn ℝ 2 logAbsEW U →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      conformalLaplacian μ a p = -Real.exp (2 * a p) * K p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      K p * Real.exp (2 * a p) - (1 / 3) * conformalLaplacian μ logAbsEW p =
        (Qr p - 1) * Real.exp (2 * a p) * WL p) →
    (∀ y ∈ Icc a₂ b₂, dxConformal a (a₁, y) = 0 ∧ dxConformal a (b₁, y) = 0) →
    (∀ x ∈ Icc a₁ b₁, dyConformal a (x, a₂) = 0 ∧ dyConformal a (x, b₂) = 0) →
    (∀ y ∈ Icc a₂ b₂, dxConformal logAbsEW (a₁, y) = 0 ∧ dxConformal logAbsEW (b₁, y) = 0) →
    (∀ x ∈ Icc a₁ b₁, dyConformal logAbsEW (x, a₂) = 0 ∧ dyConformal logAbsEW (x, b₂) = 0) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Qr p = 1) →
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
