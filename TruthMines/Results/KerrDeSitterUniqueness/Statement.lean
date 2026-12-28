module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement.Definitions
public import TruthMines.Results.KerrDeSitterUniqueness.Statement.FlagshipDefinitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cosmological (`Λ > 0`) Stationary Axisymmetric Mazur Comparison, Dual Routhian Variational Principle, `E = 0`-Free Frame-Defect & Four-Current Petrov Type-D Rigidity, and Area-Metric Curvature Theory

Formalizes conditional Petrov Type-D rigidity theorems, dual Routhian variational identities,
and conformal area-metric curvature bounds for smooth 4-dimensional stationary axisymmetric
(`ℝ_t × U(1)_φ`) Einstein exteriors solving `Ric(g) = Λ g` (`Λ > 0`) between a black hole
horizon and a cosmological horizon (`N = 2` conformal orbit rectangle `D = [0, π]²`),
building on and extending:
- **Baohua Tian** (`arXiv:2612.29932`, Theorem A and Propositions 2.3, 3.3, 4.1; building on
  toric Einstein reductions of Li–Sun and Broder–Lafuente), which established full static
  (`J = 0`) axisymmetric `S² × I` classification up to isometry via Derdziński's 4D
  Riemannian positivity `E_W > 0` (whose sign fails on rotating Kerr–de Sitter at high spin
  `3 a² > r_+²` where `Re E_W < 0`, and which does not bypass interior zeros `E = 0` for
  `J ≠ 0`);
- **Allen Juntao Fang** (`arXiv:2509.05789`, Conjecture 1.3, Theorem 1.7 / 2.2 under
  two-sided bifurcate-horizon Mars–Simon compatibility, Theorems 1.6 & 1.8 for small
  stationary perturbations, and Remark 2.5 on the open non-perturbative `Λ ≠ 0`
  Carter–Robinson problem);
- **Peter Hintz** (`arXiv:1702.05239`, Theorem 1.1, perturbative slow-rotation Kerr–de Sitter
  uniqueness) and **Spyros Alexakis** (`arXiv:2612.32747`, general symmetry extension without
  real analyticity or axisymmetry in `Λ = 0` vacuum); and
- **Marc Mars & José M. M. Senovilla** (`arXiv:1307.5018`, Theorem 6, local Petrov Type-D
  Kerr–NUT–(A)dS characterization) and **María Eugenia Gabach Clément, Martín Reiris &
  Walter Simon** (`arXiv:1501.07243`, Theorem 1.1, axisymmetric stable MOTS angular-momentum
  bound).

Every non-Mathlib, non-Core definition entering `Claim.*` lives transparently in
`TruthMines.Results.KerrDeSitterUniqueness.Statement.Definitions` without importing
internal proof modules:

1. **`Claim.mazurComparisonAndDualRouthianVariationalPrinciple`**:
   - Conditional 4D `Λ > 0` Mazur comparison on `NativeDeSitterChartOn` spacetimes sharing
     orbit weights `(a₀, a₁w)` and orbit factor `Ω` with vanishing comparison flux
     (ergoregions permitted), subextremal Boyer–Lindquist Kerr–de Sitter Ernst-current &
     Lorentzian-signature realization across the Vieta cone (`a² < r_+² ∧ (Λ / 3) a² < 1 / 4`,
     global Coulomb boost positivity `P² - Q² = A > 0` with `Q|_{∂D} = 0`), Theorem 4
     hyperbolic Routhian (`ℝ_k × ℍ²`) geodesic convexity and relative-entropy divergence law,
     and the dual Routhian multiplier variational principle (`ρ = U V` as Lagrange multiplier
     for `C_{1/2}(k, Ψ) = 0`: exact Euler–Lagrange & Virasoro–`𝒬` equivalence
     `𝒬 = -(1 / 4)(virasoroSym + i · virasoroIm)`, off-shell Noether holomorphicity identity
     for `∂̄_μ 𝒬` at arbitrary trial modulus `μ ≠ 0`, global pointwise `k`-elimination Bregman
     concavity, second-variation Steklov coercivity `λ > 1`, and the exact algebraic lukewarm
     Kerr–Nariai pitchfork spin threshold `a / r_0 = √2 - 1`).
2. **`Claim.frameDefectAndFourCurrentPetrovTypeDRigidity`**:
   - Direct Einstein-to-Wirtinger, `(I)–(II)`, `(L3)–(L4)`, `(B1)–(B2)`, and `ρ³`-weighted
     Complex Weyl Bochner divergence reduction from `(conformalEqV, conformalEqU,
     conformalEqY, conformalEqA, virasoroSym, virasoroIm, coulombGaugeEq) = 0` (Theorem 5(1)
     homogeneous Vekua PDEs for `(A, C)` with `E(z₀) ≥ Λ / 3 > 0` at every shear zero,
     Theorem 6 interior near-axis opposite-sign `Im E` law), Theorem 7 `E = 0`-free
     second-order linear elliptic frame-defect system `(I)–(II)` forcing
     `E ≠ 0 ∧ N_± / E = -1` under `Ω`-shifted Hermitian coercivity (Theorem 8
     `Re E ≥ 0 ∧ ‖j_z‖² ≤ n²`, Theorem 11 `e^{2a} Re E ≥ -(127/100) n² ∧ ‖j_z‖² ≤ (121/400) n²`)
     or Theorem 10 Four-Current `(lam₁, lam₂, μ_c, ν_c)` coercivity, Theorem 12 cosmological
     weight `n²` hyperbolic curvature lower bound, conditional Petrov Type-D rigidity on
     `SmoothTwoHorizonConformalEinstein` (with automatic `N = 2` Gauss–Bonnet Weyl positivity
     `∃ p₀ ∈ (0, π)², E p₀ ≠ 0` and automatic shrunk-rectangle boundary-flux vanishing even
     for simple `(sin x sin y)⁻¹` boundary poles in `Ω_shift`), and the concrete non-vacuity
     witness `staticNariai_smoothTwoHorizon_witness` (`A_b = A_c = 4 π / Λ`, `E ≡ Λ / 3 > 0`).
3. **`Claim.areaMetricCurvatureAndConditionalSlowRotationRigidity`**:
   - Area-metric `G₃ = V² h₂ + ρ² dθ²` and area-squared orbit metric `ĥ = ρ² h₂` differential
     identities across arbitrary angular momentum `J`: `(R2)` exact `Re E`-canceling
     Bakry–Émery `N = 4` weighted Ricci lower bound
     `Ric_{-ln(UV)}^{N=4}(h₂) ≥ (Λ - (1/2)|j|_{h₂}²) h₂`, `(R6)` & `(R7)` twist PDEs and
     quotient maximum principle on `q = (Y - c) / V⁴`, exact `Re E`-canceling Gaussian
     curvature identity for `ĥ = ρ² h₂` together with the sharp factor-of-`2` polar-axis
     collapse diameter law `dist_h(x, y) ≤ 2 R₀`, monotonicity-free Duhamel geodesic
     variation-of-constants ODE, and conditional slow-rotation Petrov Type-D rigidity on
     `SmoothTwoHorizonConformalEinstein` with `A_b`, `A_c`, strut-free `2π`-periodic polar
     axes, and `J` via continuous axis twist traces bound directly to the solution.
4. **`Claim.chiralDiracAndMagicSquarePetrovTypeDCriteria`**:
   - Theorems 1–3 (`(S7)–(S8)` gradient-free half-plane `Re Q > 0` rigidity, interior-`W`
     Dirichlet non-bifurcation, Gauss–Bonnet `Re Q ≤ 1` mean-value rigidity with interior-only
     `W_L > 0`, phase-rotated `(S7)` integral criterion), Magic-Square cone rigidity, analytic
     subextremal Kerr–de Sitter cone inclusion `|g_p|² < 18 W_L < 20 W_L`, `E_W ≥ 0` static
     Petrov Type-D closure, compact-domain connected-family cone propagation, Type-D `Υ`
     constancy, and 1D ODE `β = 0` C-metric acceleration exclusion.
5. **`Claim.allSpinCompactnessConservationAndSolitonCoreExclusion`**:
   - Global area–modulus–spin conservation (`Λ ∫_0^π A(x) dx + 2π ∫ e^{-a}(V |∇_μ a|² + |∇_μ Y|²/(4 V³)) = 4 π²`,
     yielding `Λ min(A_b, A_c) ≤ 4 π` under slice minimization), universal principal-eigenvalue
     conformal scale floor `∃ p₀ ∈ (0, π)², μ⁻² + 1 ≤ 2 Λ e^{2 a(p₀)}`, exact strut-free `2π`-axis
     `S²`-weighted balance identity breaking conical `KdS / ℤ_k` lens-space rescaling, closed-form
     `X`-invariant neck ultracold spin ceiling `Λ |J|(u) ≤ (1 / 4) √(2 √3 - 3)` (`u_* = 2 √3 - 3`)
     and cold-throat area excess `8 π |J|(u) < A_throat(u)` with `ℍ²`-geodesic convexity comparison,
     universal `x`-independent reference Virasoro `4 Re 𝒬` slice decomposition and `ℝ × [a₂, b₂]`
     doubly extremal soliton core Routhian geodesic flux vanishing, self-contained linearized
     Type-D antisymmetric frame-defect harmonic decoupling (`δN_+ + δN_- = 0 ⟹ f ≡ 0, δT_1 = δT_2 ≡ 0`),
     double-root neck eigenvalue trichotomy and half-period / short-modulus Neumann slice sum laws,
     exact cosmological Smarr mass–axis–volume laws (`m_b + m_c + L_axis = 2 Λ ∫ e^{2a} U V`,
     `L_axis - (m_b + m_c) = ∫ U |∇_μ Y|² / V³ ≥ 0`), `a`-canceling 3D spatial lapse Green capacitary
     collar & Dirichlet 1D cutoff bound, closed-form half-strip harmonic-measure barrier
     `(2 / π) arctan(sin y / sinh(μ x))` and `sin y`-canceling exponential ratio
     `P_b / P_c ≤ (2 / π) sinh(μ π) / sinh²(μ x)`, and phase-free `(12, 5, 4, 1)` Four-Current
     edge/corner invariant `(78365 / 192) n⁴`, rational SOS box coercivity `(361803 / 5120) n⁴`,
     and unconditional boundary-and-corner collar `(0, π)² \ [δ, π - δ]²` localization reducing
     end-to-end Petrov Type-D rigidity to the compact interior core `[δ, π - δ]²`.
6. **`Claim.horizonIndexWronskianAndVirasoroConstraintPropagation`** (Theorems 37–39):
   - Exact horizon second-variation action-angle transformation `ψ = e^a F`, `P = V² = e^{2w}`
     with vanishing axis boundary derivative `-∂_y(e^k a' F²)`, universal `P`-canceling
     half-horizon linear trial identity yielding the sharp `Λ A_i ≤ 12 π` area ceiling,
     exact `γ = e^{2k} γ_μ` covariant Hessian of `ρ` (`Hess_γ(ρ)(T, T) + (-Δ_μ k) ρ =
     +(1 / 2) |dΨ(N)|_{ℍ²}² ρ ≥ 0`) governing the `+`-sign Jacobi–`ρ` Wronskian, and
     off-shell `χ = μ⁻¹ ∂_x ρ` augmented Fredholm Virasoro constraint propagation
     (`μ⁻¹ ∂_x(4 Re 𝒬) - ∂_y(4 Im 𝒬) = -2 λ_V (μ⁻¹ ∂_x ρ)² ⟹ λ_V = 0`).

Scope note: The end-to-end PDE claims establish conditional Petrov Type-D rigidity
(`T₁ = T₂ = 0`, `E ≠ 0`, `N_± / E = -1`) on the reduced conformal PDE predicate
`SmoothTwoHorizonConformalEinstein`. In `Claim.areaMetricCurvatureAndConditionalSlowRotationRigidity`,
the solution's horizon areas `(A_b, A_c)` (with positivity derived automatically) and Komar
angular momentum `J` (via continuous axis twist traces on strut-free `2π`-periodic axes) are
bound directly to `(V, a, Y)`, while the pointwise twist bound and negative `Re E` floor
corresponding to 3D cut-locus / Bernstein estimates remain explicit hypotheses. Deriving those
a priori geometric bounds unconditionally from `SmoothTwoHorizonConformalEinstein`, constructing
the global conformal rectangle from an arbitrary 4D manifold chart, and completing the rotating
Type-D-to-isometry metric classification remain open toward `arXiv:2509.05789` Conjecture 1.3.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open Bundle Complex MeasureTheory Matrix Set Filter
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Frobenius Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.KerrDeSitter
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

local notation "I₀" => 𝓘(ℝ, SpacetimeModel)

/-- **Claim 1 — Conditional 4D `Λ > 0` Mazur Comparison on Shared Orbit Geometry,
Subextremal Kerr–de Sitter Ernst Realization, Hyperbolic Routhian Geodesic Convexity,
and Dual Routhian Multiplier Variational Principle (`𝒬_{z̄} = 0`, `λ > 1`, `a / r_0 = √2 - 1`)**. -/
def Claim.mazurComparisonAndDualRouthianVariationalPrinciple : Prop :=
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
        routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p = 0))) ∧
  -- (4) Dual Routhian Multiplier Variational Principle (Euler–Lagrange & Virasoro–`𝒬` Equivalence,
  --     Off-Shell `∂̄_μ 𝒬` Noether Holomorphicity, Pointwise `k`-Maximization Bregman Concavity,
  --     `λ > 1` Steklov Second-Variation Coercivity, and `a / r_0 = √2 - 1` Lukewarm Pitchfork Spin):
  ((∀ (μ Λ : ℝ) (S : Set OrbitPlane) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane),
    μ ≠ 0 → IsOpen S → p ∈ S →
    ContDiffOn ℝ 2 U S → ContDiffOn ℝ 2 V S →
    ContDiffOn ℝ 2 a S → ContDiffOn ℝ 2 Y S →
    (∀ q ∈ S, 0 < U q) → (∀ q ∈ S, 0 < V q) →
    let ρ : OrbitPlane → ℝ := fun q => U q * V q;
    let k : OrbitPlane → ℝ := fun q => a q + Real.log (V q);
    let u : OrbitPlane → ℝ := fun q => 2 * Real.log (V q);
    routhianConstraintC μ Λ k u Y p =
      conformalEqA μ U V a Y p + conformalEqV μ Λ U V a Y p / V p ∧
    routhianELk μ Λ ρ k u p =
      -(U p * conformalEqV μ Λ U V a Y p + V p * conformalEqU μ Λ U V a Y p) ∧
    routhianELu μ Λ ρ k u Y p = U p * conformalEqV μ Λ U V a Y p ∧
    routhianELY μ ρ u Y p = (1 / 2) * conformalEqY μ U V Y p ∧
    routhianQuadraticDiffQ μ ρ k u Y p =
      -(1 / 4 : ℂ) *
        ((virasoroSym μ U V a Y p : ℂ) + Complex.I * (virasoroIm μ U V a Y p : ℂ))) ∧
   (∀ (μ Λ : ℝ) (S : Set OrbitPlane) (ρ k u Y : OrbitPlane → ℝ) (p : OrbitPlane),
    μ ≠ 0 → IsOpen S → p ∈ S →
    ContDiffOn ℝ 3 ρ S → ContDiffOn ℝ 2 k S →
    ContDiffOn ℝ 2 u S → ContDiffOn ℝ 2 Y S →
    dbarConformal μ (routhianQuadraticDiffQ μ ρ k u Y) p =
      -(1 / 4 : ℂ) * dzConformal μ (fun q => (routhianELk μ Λ ρ k u q : ℂ)) p +
        (1 / 2 : ℂ) *
          (dzConformal μ (fun q => (k q : ℂ)) p * (routhianELk μ Λ ρ k u p : ℂ) -
            dzConformal μ (fun q => (ρ q : ℂ)) p * (routhianConstraintC μ Λ k u Y p : ℂ) +
            dzConformal μ (fun q => (u q : ℂ)) p * (routhianELu μ Λ ρ k u Y p : ℂ) +
            dzConformal μ (fun q => (Y q : ℂ)) p * (routhianELY μ ρ u Y p : ℂ))) ∧
   (∀ (Λ ρ q u k : ℝ), 0 < Λ → 0 < ρ → 0 < q →
    let k_star := (1 / 2) * u + (1 / 2) * Real.log (q / (2 * Λ * ρ));
    let max_val := (1 / 2) * q * u + (1 / 2) * q * (Real.log (q / (2 * Λ * ρ)) - 1);
    q - 2 * Λ * ρ * Real.exp (2 * k_star - u) = 0 ∧
    q * k_star - Λ * ρ * Real.exp (2 * k_star - u) = max_val ∧
    max_val - (q * k - Λ * ρ * Real.exp (2 * k - u)) =
      (q / 2) * (Real.exp (2 * (k - k_star)) - (1 + 2 * (k - k_star))) ∧
    q * k - Λ * ρ * Real.exp (2 * k - u) ≤ max_val ∧
    (q * k - Λ * ρ * Real.exp (2 * k - u) = max_val ↔ k = k_star)) ∧
   (∀ (D2G B lam : ℝ), 0 ≤ B → 1 < lam → lam * B ≤ D2G →
    (lam - 1) * B ≤ D2G - B ∧
    0 ≤ D2G - B ∧
    (D2G - B = 0 ↔ D2G = 0 ∧ B = 0)) ∧
   (∀ (L₀ b s_m : ℝ), 0 ≤ b → 0 ≤ s_m → s_m < 1 →
    ((1 = L₀ * (s_m ^ 2 + 2 * s_m + 3) + L₀ ^ 2 * s_m * (s_m + 2) ∧
      b ^ 2 = L₀ * s_m * (s_m + 2) ∧
      1 / (1 - s_m) + 1 / (3 + s_m) = 2 / (1 + b ^ 2)) ↔
     (b = Real.sqrt 2 - 1 ∧
      L₀ = (2 * Real.sqrt 2 - 1) / 7 ∧
      (s_m + 1) ^ 2 = 4 * (Real.sqrt 2 - 1)))))

/-- **Claim 2 — `E = 0`-Free Coulomb-Gauge Frame-Defect Dirichlet System `(I)–(II)`,
Conditional `Ω`-Shifted & Four-Current `(lam₁, lam₂, μ_c, ν_c)` Petrov Type-D Rigidity,
Cosmological Hyperbolic Weight Curvature, and Concrete Static Nariai Witness**. -/
def Claim.frameDefectAndFourCurrentPetrovTypeDRigidity : Prop :=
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
  -- (4) Theorem 12 — Cosmological Weight `n²` Hyperbolic Curvature Identity & Lower Bound:
  (∀ (μ Λ : ℝ) (U V a Y : OrbitPlane → ℝ) (Ωopen : Set OrbitPlane) (p : OrbitPlane),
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
  -- (5) Concrete `SmoothTwoHorizonConformalEinstein` Gauss–Bonnet Weyl Integral Positivity
  --     and Zero-Boundary-Flux-Hypothesis Conditional Petrov Type-D Rigidity
  --     (`Ω`-Shifted with Simple Boundary Poles, Theorems 8/11, and Four-Current):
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
        Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1)) ∧
  -- (6) Concrete Non-Vacuity Witness (`StaticNariai` on `[0, π]²` with Strut-Free `2π`-Periodic Axes,
  --     Equal Horizon Areas `A_b = A_c = 4 π / Λ`, and Constant Self-Dual Weyl Scalar `E = Λ / 3 > 0`):
  (∀ (Λ : ℝ), 0 < Λ →
    SmoothTwoHorizonConformalEinstein 1 Λ
      (staticNariaiU Λ) (staticNariaiV Λ) (staticNariaiA Λ) (fun _ => 0) (fun _ => 0) ∧
    (∀ p : OrbitPlane,
      staticNariaiV Λ p = Real.exp (staticNariaiA Λ p) * Real.sin p.2) ∧
    horizonAreaFromConformal 0 Real.pi 0 (staticNariaiV Λ) (staticNariaiA Λ) =
      4 * Real.pi / Λ ∧
    horizonAreaFromConformal 0 Real.pi Real.pi (staticNariaiV Λ) (staticNariaiA Λ) =
      4 * Real.pi / Λ ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      wirtingerSelfDualWeyl 1 Λ
        (staticNariaiU Λ) (staticNariaiV Λ) (staticNariaiA Λ) (fun _ => 0) p =
        ((Λ / 3 : ℝ) : ℂ)))

/-- **Claim 3 — Area-Metric `G₃ = V² h₂ + ρ² dθ²` & Area-Squared `ĥ = ρ² h₂` Curvature Identities
(with Factor-of-`2` Polar-Axis-Collapse Diameter Law), Duhamel Geodesic Variation-of-Constants,
and Conditional Slow-Rotation Petrov Type-D Rigidity with Solution-Bound `(A_b, A_c, J)`**. -/
def Claim.areaMetricCurvatureAndConditionalSlowRotationRigidity : Prop :=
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
  -- (3) Exact `Re E`-Canceling Gaussian Curvature of `ĥ = ρ² h₂` & Factor-of-2 Polar-Axis-Collapse Diameter Law:
  (∀ (μ Λ : ℝ) (S : Set OrbitPlane) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane),
    IsOpen S → p ∈ S →
    ContDiffOn ℝ 2 U S → ContDiffOn ℝ 2 V S → ContDiffOn ℝ 2 a S →
    (∀ q ∈ S, 0 < U q) → (∀ q ∈ S, 0 < V q) →
    conformalEqV μ Λ U V a Y p = 0 →
    conformalEqU μ Λ U V a Y p = 0 →
    conformalEqA μ U V a Y p = 0 →
    let ρ : OrbitPlane → ℝ := fun q => U q * V q;
    (-Real.exp (-(2 * a p)) / (ρ p) ^ 2 *
        conformalLaplacian μ (fun q => a q + Real.log (ρ q)) p =
      (1 / (ρ p) ^ 2) *
        (2 * Λ +
          Real.exp (-(2 * a p)) *
            ((3 / 4) *
                (μ⁻¹ ^ 2 * (dxConformal U p / U p + dxConformal V p / V p) ^ 2 +
                  (dyConformal U p / U p + dyConformal V p / V p) ^ 2) +
              (1 / 4) *
                (μ⁻¹ ^ 2 * (dxConformal V p / V p - dxConformal U p / U p) ^ 2 +
                  (dyConformal V p / V p - dyConformal U p / U p) ^ 2) -
              (1 / 4) * (conformalDot μ Y Y p / (V p) ^ 4)))) ∧
    (∀ (θ ρ_max : ℝ),
      0 < Λ → θ < 2 → ρ p ≤ ρ_max →
      Real.exp (-(2 * a p)) * (conformalDot μ Y Y p / (V p) ^ 4) ≤ 4 * θ * Λ →
      ((2 - θ) * Λ) / ρ_max ^ 2 ≤
        -Real.exp (-(2 * a p)) / (ρ p) ^ 2 *
          conformalLaplacian μ (fun q => a q + Real.log (ρ q)) p) ∧
    (∀ (dist_h : OrbitPlane → OrbitPlane → ℝ) (B : Set OrbitPlane) (R₀ : ℝ),
      (∀ x y, dist_h x y = dist_h y x) →
      (∀ x y z, dist_h x z ≤ dist_h x y + dist_h y z) →
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, dist_h b₁ b₂ = 0) →
      (∀ x : OrbitPlane, ∃ b ∈ B, dist_h x b ≤ R₀) →
      ∀ x y : OrbitPlane, dist_h x y ≤ 2 * R₀)) ∧
  -- (4) Monotonicity-Free Duhamel Geodesic Variation-of-Constants ODE and Concrete Conditional
  --     `SmoothTwoHorizonConformalEinstein` Slow-Rotation Petrov Type-D Rigidity with Horizon Areas
  --     `(A_b, A_c)` (Automatically Positive), Strut-Free `2π`-Periodic Polar Axes, and Komar Angular
  --     Momentum `J` Bound Directly to the Solution's Axis Twist Traces `(Y_axis1, Y_axis2)`:
  ((∀ (ω₀ ℓ : ℝ) (σ σ' σ'' : ℝ → ℝ),
    0 < ω₀ → 0 < ℓ → (ω₀ * ℓ) ^ 2 ≤ 2 →
    σ 0 = 0 → σ' 0 = 0 →
    (∀ t ∈ Icc 0 ℓ, HasDerivAt σ (σ' t) t) →
    (∀ t ∈ Icc 0 ℓ, HasDerivAt σ' (σ'' t) t) →
    ContinuousOn σ'' (Icc 0 ℓ) →
    (∀ t ∈ Icc 0 ℓ, 0 ≤ σ'' t + ω₀ ^ 2 * σ t) →
    (∀ s ∈ Icc 0 ℓ, 0 ≤ σ s) ∧
    (1 - (ω₀ * ℓ) ^ 2 / 2) * σ ℓ ≤ ℓ * σ' ℓ) ∧
   (∀ (μ Λ Y_axis1 Y_axis2 u : ℝ) (U V a Y lam : OrbitPlane → ℝ),
    SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam →
    let Ab := horizonAreaFromConformal 0 Real.pi 0 V a;
    let Ac := horizonAreaFromConformal 0 Real.pi Real.pi V a;
    let J := komarAngularMomentumFromAxisTwist Y_axis1 Y_axis2;
    (∀ x ∈ Icc 0 Real.pi,
      dyConformal V (x, 0) = Real.exp (a (x, 0)) ∧
      dyConformal V (x, Real.pi) = -Real.exp (a (x, Real.pi))) →
    (∀ x ∈ Ioo 0 Real.pi,
      Tendsto Y (𝓝[Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi] (x, 0)) (𝓝 Y_axis1) ∧
      Tendsto Y (𝓝[Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi] (x, Real.pi)) (𝓝 Y_axis2)) →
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
    0 < Ab ∧ 0 < Ac ∧
    ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      let T₁ := coulombFrameDefectT1 μ U V a Y lam
      let T₂ := coulombFrameDefectT2 μ U V a Y lam
      let Mp := coulombTypeDDefectMp μ Λ U V a Y lam
      let Mm := coulombTypeDDefectMm μ Λ U V a Y lam
      let E := wirtingerSelfDualWeyl μ Λ U V a Y
      let Np := coulombWeylNp μ U V a Y lam
      let Nm := coulombWeylNm μ U V a Y lam
      T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
      Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1))

/-- **Claim 4 — Chiral Dirac `(S7)–(S8)` Half-Plane & Phase-Rotated Petrov Type-D Criteria,
Interior-`W` Dirichlet Non-Bifurcation, Magic-Square Cone Rigidity & Subextremal Kerr–de Sitter
Cone Inclusion, `E_W ≥ 0` Static Closure, Compact-Domain Connected-Family Propagation,
and 1D ODE Zero-Acceleration Exclusion**. -/
def Claim.chiralDiracAndMagicSquarePetrovTypeDCriteria : Prop :=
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
  -- (7) Type-D `Υ` Constancy (Interior-Only `WL`) and 1D ODE `β = 0` C-Metric Acceleration Exclusion:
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

/-- **Claim 5 — All-Spin Area–Modulus–Spin Conservation, Strut-Free `S²` Balance,
Ultracold Spin Ceiling `Λ |J| ≤ (1 / 4) √(2 √3 - 3)`, Doubly Extremal Soliton Core Flux
Elimination, and Linearized Type-D Antisymmetric Harmonic Decoupling**. -/
def Claim.allSpinCompactnessConservationAndSolitonCoreExclusion : Prop :=
  -- (1) Pointwise & Global Area–Modulus–Spin Conservation, Universal Principal-Eigenvalue Conformal
  --     Scale Floor, and Exact Strut-Free `S²`-Weighted Balance Identity on `SmoothTwoHorizonConformalEinstein`:
  ((∀ (μ Λ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane),
    ContDiffAt ℝ 2 U p → ContDiffAt ℝ 2 V p → ContDiffAt ℝ 2 a p →
    U p ≠ 0 → V p ≠ 0 →
    conformalEqV μ Λ U V a Y p = 0 →
    conformalEqU μ Λ U V a Y p = 0 →
    conformalEqA μ U V a Y p = 0 →
    (μ⁻¹ ^ 2 * dxConformal (fun q => Real.exp (-a q) * (V q * dxConformal a q + dxConformal V q)) p +
        dyConformal (fun q => Real.exp (-a q) * (V q * dyConformal a q + dyConformal V q)) p =
      -(Λ * V p * Real.exp (a p) +
        V p * Real.exp (-a p) * conformalDot μ a a p +
        Real.exp (-a p) * conformalDot μ Y Y p / (4 * (V p) ^ 3))) ∧
    (μ⁻¹ ^ 2 * dxConformal (fun q => Real.exp (-a q) * (U q * dxConformal a q + dxConformal U q)) p +
        dyConformal (fun q => Real.exp (-a q) * (U q * dyConformal a q + dyConformal U q)) p =
      -(Λ * U p * Real.exp (a p) +
        U p * Real.exp (-a p) * conformalDot μ a a p -
        (3 / 4) * U p * Real.exp (-a p) * conformalDot μ Y Y p / (V p) ^ 4))) ∧
   (∀ (μ Λ : ℝ) (U V a Y lam : OrbitPlane → ℝ),
    SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam →
    ((Λ * (∫ x in (0 : ℝ)..Real.pi, horizonAreaFromConformal 0 Real.pi x V a) +
        2 * Real.pi *
          (∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
            Real.exp (-a p) *
              (V p * conformalDot μ a a p + conformalDot μ Y Y p / (4 * (V p) ^ 3))) =
      4 * Real.pi ^ 2) ∧
     (Λ * (∫ x in (0 : ℝ)..Real.pi, horizonAreaFromConformal 0 Real.pi x V a) ≤
      4 * Real.pi ^ 2) ∧
     ((∀ x ∈ Icc (0 : ℝ) Real.pi,
        min (horizonAreaFromConformal 0 Real.pi 0 V a)
            (horizonAreaFromConformal 0 Real.pi Real.pi V a) ≤
          horizonAreaFromConformal 0 Real.pi x V a) →
      Λ * min (horizonAreaFromConformal 0 Real.pi 0 V a)
              (horizonAreaFromConformal 0 Real.pi Real.pi V a) ≤
        4 * Real.pi)) ∧
    (((∫ p in orbitRect 0 Real.pi 0 Real.pi,
        2 * Λ * Real.exp (2 * a p) * (U p * V p) * (Real.sin p.1 * Real.sin p.2)) =
      (μ⁻¹ ^ 2 + 1) *
        (∫ p in orbitRect 0 Real.pi 0 Real.pi,
          (U p * V p) * (Real.sin p.1 * Real.sin p.2))) ∧
     (∃ p₀ ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      μ⁻¹ ^ 2 + 1 ≤ 2 * Λ * Real.exp (2 * a p₀))) ∧
    (((∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        Real.sin p.2 *
          (Λ * Real.exp (2 * a p) - 1 +
            conformalDot μ (fun q => Real.log (V q / Real.sin q.2))
                           (fun q => Real.log (V q / Real.sin q.2)) p +
            conformalDot μ Y Y p / (4 * (V p) ^ 4))) =
      ∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        Real.sin p.2 * (a p - Real.log (V p / Real.sin p.2))) ∧
     (-2 * Real.pi ≤
      ∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        Real.sin p.2 * (a p - Real.log (V p / Real.sin p.2)))))) ∧
  -- (2) Universal Ultracold Spin Ceiling (`Λ |J|(u) ≤ (1 / 4) √(2 √3 - 3)`), Strict Cold-Throat
  --     Area Excess (`8 π |J|(u) < A_throat(u)`), and Intrinsic `ℍ²`-Geodesic Convexity Comparison:
  (((0 < ultracoldNeckParam ∧ ultracoldNeckParam < 1 ∧ 0 < ultracoldMaxSpin) ∧
    (∀ u ∈ Icc (0 : ℝ) 1,
      0 ≤ neckDimensionlessSpin u ∧
      neckDimensionlessSpin u ≤ ultracoldMaxSpin ∧
      (neckDimensionlessSpin u = ultracoldMaxSpin ↔ u = ultracoldNeckParam)) ∧
    (∀ u ∈ Ico (0 : ℝ) 1, 2 * neckDimensionlessSpin u < neckDimensionlessArea u)) ∧
   ((∀ (u dY : ℝ → ℝ),
      ContinuousOn u (Icc 0 1) →
      ContinuousOn (deriv u) (Icc 0 1) →
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u (deriv u t) t) →
      (∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (deriv u) (-Real.exp (-(2 * u t)) * (dY t) ^ 2) t) →
      u 1 - u 0 ≤ deriv u 0) ∧
    (∀ δa : ℝ, 0 ≤ Real.exp (2 * δa) - 1 - 2 * δa ∧
      (Real.exp (2 * δa) - 1 - 2 * δa = 0 ↔ δa = 0)))) ∧
  -- (3) Universal Throat Virasoro Slice Decomposition (`4 Re 𝒬`) and Doubly Extremal Soliton Core
  --     Routhian Geodesic Flux Elimination on the Infinite Strip `ℝ × [a₂, b₂]`:
  ((∀ (μ Λ : ℝ) (S : Set OrbitPlane) (q k u Y S₀ k₀ : OrbitPlane → ℝ) (p : OrbitPlane),
    IsOpen S → p ∈ S →
    ContDiffOn ℝ 2 q S → ContDiffOn ℝ 2 k S →
    ContDiffOn ℝ 2 S₀ S → ContDiffOn ℝ 2 k₀ S →
    (∀ r ∈ S, dxConformal k₀ r = 0) →
    (∀ r ∈ S, dyConformal S₀ r = S₀ r * dyConformal k₀ r) →
    routhianELk μ Λ (fun r => S₀ r * q r) k u p = 0 →
    routhianConstraintC μ Λ k u Y p = 0 →
    let ρ : OrbitPlane → ℝ := fun r => S₀ r * q r
    let dk : OrbitPlane → ℝ := fun r => k r - k₀ r
    4 * (routhianQuadraticDiffQ μ ρ k u Y p).re =
      2 * ρ p * μ⁻¹ ^ 2 * dxConformal (dxConformal dk) p -
        2 * μ⁻¹ ^ 2 * dxConformal ρ p * dxConformal dk p +
        ρ p * μ⁻¹ ^ 2 * ((dxConformal u p) ^ 2 + Real.exp (-(2 * u p)) * (dxConformal Y p) ^ 2) -
        2 * dyConformal (fun r => S₀ r * dyConformal q r - ρ r * dyConformal dk r) p) ∧
   (∀ (μ Λ a₂ b₂ : ℝ) (Ωstrip : Set OrbitPlane)
      (U₁ V₁ a₁f Y₁ dk du₀ dY₀ : OrbitPlane → ℝ),
    a₂ < b₂ → IsOpen Ωstrip → (univ : Set ℝ) ×ˢ Icc a₂ b₂ ⊆ Ωstrip →
    ContDiffOn ℝ 1
      (fun p => μ⁻¹ ^ 2 * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 0 p) Ωstrip →
    ContDiffOn ℝ 1
      (routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 1) Ωstrip →
    ContDiffOn ℝ 2 U₁ ((univ : Set ℝ) ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 2 V₁ ((univ : Set ℝ) ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 2 Y₁ ((univ : Set ℝ) ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 2 dk ((univ : Set ℝ) ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1 du₀ ((univ : Set ℝ) ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 1 dY₀ ((univ : Set ℝ) ×ˢ Ioo a₂ b₂) →
    (∀ p ∈ (univ : Set ℝ) ×ˢ Ioo a₂ b₂, 0 < U₁ p ∧ 0 < V₁ p) →
    (∀ p ∈ (univ : Set ℝ) ×ˢ Ioo a₂ b₂, conformalEqV μ Λ U₁ V₁ a₁f Y₁ p = 0) →
    (∀ p ∈ (univ : Set ℝ) ×ˢ Ioo a₂ b₂, conformalEqU μ Λ U₁ V₁ a₁f Y₁ p = 0) →
    (∀ p ∈ (univ : Set ℝ) ×ˢ Ioo a₂ b₂, conformalEqY μ U₁ V₁ Y₁ p = 0) →
    (∀ p ∈ (univ : Set ℝ) ×ˢ Ioo a₂ b₂,
      0 ≤ routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p) →
    (∀ x : ℝ,
      routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 1 (x, a₂) = 0 ∧
      routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 1 (x, b₂) = 0) →
    Tendsto
      (fun R : ℝ => ∫ y in a₂..b₂,
        (μ⁻¹ ^ 2 * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 0 (R, y) -
          μ⁻¹ ^ 2 * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 0 (-R, y)))
      atTop (𝓝 0) →
    ∀ p ∈ (univ : Set ℝ) ×ˢ Ioo a₂ b₂,
      routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p = 0)) ∧
  -- (4) Self-Contained Linearized Type-D Antisymmetric Mode Harmonic Decoupling (`δN_+ + δN_- = 0 ⟹ f ≡ 0`):
  (∀ (μ a₁ b₁ a₂ b₂ : ℝ) (a : OrbitPlane → ℝ)
     (E A C f dT₁ dT₂ dMp dMm : OrbitPlane → ℂ),
    μ ≠ 0 → a₁ < b₁ → a₂ < b₂ →
    ContinuousOn f (orbitRect a₁ b₁ a₂ b₂) →
    ContDiffOn ℝ 2 (fun q => (f q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    ContDiffOn ℝ 2 (fun q => (f q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      DifferentiableAt ℝ (fun q => (A q).re) p ∧ DifferentiableAt ℝ (fun q => (A q).im) p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ A p = C p * A p + (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * E p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, dMp p = E p * f p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, dMm p = -E p * f p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, dT₁ p = dbarConformal μ f p + A p * f p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, dT₂ p = -dzConformal μ f p - C p * f p) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ dT₁ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * dMp p - A p * dT₂ p) →
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → f p = 0) →
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      4 * dzConformal μ (dbarConformal μ f) p = 0 ∧
      conformalLaplacian μ (fun q => (f q).re) p = 0 ∧
      conformalLaplacian μ (fun q => (f q).im) p = 0) ∧
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂, f p = 0) ∧
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dMp p = 0 ∧ dMm p = 0 ∧ dT₁ p = 0 ∧ dT₂ p = 0)) ∧
  -- (5) Double-Root Neck Linearized Eigenvalue Trichotomy, Half-Period Translation Sum Law,
  --     and Short-Modulus Neumann Horizon Sum Law:
  ((∀ u_p ∈ Ico (0 : ℝ) 1,
      ((u_p ^ 2 + 6 * u_p - 3) / (u_p + 3) < 0 ↔ u_p < ultracoldNeckParam) ∧
      ((u_p ^ 2 + 6 * u_p - 3) / (u_p + 3) = 0 ↔ u_p = ultracoldNeckParam) ∧
      (0 < (u_p ^ 2 + 6 * u_p - 3) / (u_p + 3) ↔ ultracoldNeckParam < u_p)) ∧
   (∀ (w₀ X₀ : ℝ) (f f' f'' : ℝ → ℝ),
      0 < w₀ →
      ContinuousOn f (Icc X₀ (X₀ + Real.pi / w₀)) →
      ContinuousOn f' (Icc X₀ (X₀ + Real.pi / w₀)) →
      ContinuousOn f'' (Icc X₀ (X₀ + Real.pi / w₀)) →
      (∀ X ∈ Ioo X₀ (X₀ + Real.pi / w₀), HasDerivAt f (f' X) X ∧ HasDerivAt f' (f'' X) X) →
      (w₀ * (f X₀ + f (X₀ + Real.pi / w₀)) =
        ∫ X in X₀..(X₀ + Real.pi / w₀), (f'' X + w₀ ^ 2 * f X) * Real.sin (w₀ * (X - X₀))) ∧
      ((∀ X ∈ Icc X₀ (X₀ + Real.pi / w₀), f'' X + w₀ ^ 2 * f X ≤ 0) →
        f X₀ + f (X₀ + Real.pi / w₀) ≤ 0)) ∧
   (∀ (w₀ ℓ : ℝ) (f f' f'' : ℝ → ℝ),
      0 < w₀ → 0 < ℓ → w₀ * ℓ < Real.pi →
      ContinuousOn f (Icc 0 ℓ) →
      ContinuousOn f' (Icc 0 ℓ) →
      ContinuousOn f'' (Icc 0 ℓ) →
      (∀ X ∈ Ioo 0 ℓ, HasDerivAt f (f' X) X ∧ HasDerivAt f' (f'' X) X) →
      f' 0 = 0 → f' ℓ = 0 →
      (w₀ * Real.sin (w₀ * ℓ / 2) * (f 0 + f ℓ) =
        ∫ X in (0 : ℝ)..ℓ, (f'' X + w₀ ^ 2 * f X) * Real.cos (w₀ * (X - ℓ / 2))) ∧
      ((∀ X ∈ Icc 0 ℓ, f'' X + w₀ ^ 2 * f X ≤ 0) → f 0 + f ℓ ≤ 0))) ∧
  -- (6) Exact All-Spin Cosmological Smarr Mass–Axis–Volume Laws, `a`-Canceling 3D Spatial Lapse
  --     Green Capacitary Collar & Dirichlet 1D Cutoff Bound, and Closed-Form Half-Strip
  --     Harmonic-Measure Barrier & Exponential Ratio:
  ((∀ (μ Λ : ℝ) (U V a Y lam : OrbitPlane → ℝ),
      SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam →
      let mb := μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y)
      let mc := μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (Real.pi, y) * (-dxConformal U (Real.pi, y))
      let Laxis := ∫ x in (0 : ℝ)..Real.pi,
        (U (x, 0) * Real.exp (a (x, 0)) + U (x, Real.pi) * Real.exp (a (x, Real.pi)))
      (0 < mb ∧ 0 < mc ∧ 0 < Laxis) ∧
      (mb + mc + Laxis =
        ∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, 2 * Λ * Real.exp (2 * a p) * (U p * V p)) ∧
      (mb + mc +
          (∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
            U p * conformalDot μ Y Y p / (2 * (V p) ^ 3)) =
        ∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, Λ * Real.exp (2 * a p) * (U p * V p)) ∧
      (Laxis - (mb + mc) =
        ∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, U p * conformalDot μ Y Y p / (V p) ^ 3) ∧
      (mb + mc ≤ Laxis)) ∧
   (∀ (μ Λ xs : ℝ) (U V a Y lam η : OrbitPlane → ℝ) (Ωη : Set OrbitPlane),
      SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam →
      0 < xs → xs ≤ Real.pi →
      IsOpen Ωη → orbitRect 0 xs 0 Real.pi ⊆ Ωη →
      ContDiffOn ℝ 2 η Ωη →
      (∀ y ∈ Icc (0 : ℝ) Real.pi, η (0, y) = 1 ∧ η (xs, y) = 0) →
      ((μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y)) =
        (∫ p in Ioo 0 xs ×ˢ Ioo 0 Real.pi,
          η p * (Λ * Real.exp (2 * a p) * (U p * V p) -
            U p * conformalDot μ Y Y p / (2 * (V p) ^ 3))) +
        (∫ p in Ioo 0 xs ×ˢ Ioo 0 Real.pi, U p * conformalDiv μ V η p) +
        (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi,
          U (xs, y) * V (xs, y) * (-dxConformal η (xs, y)))) ∧
      (∀ (Umax : ℝ) (χ : ℝ → ℝ),
        (∀ p ∈ orbitRect 0 xs 0 Real.pi, 0 ≤ η p ∧ η p ≤ 1) →
        (∀ p ∈ Ioo 0 xs ×ˢ Ioo 0 Real.pi, conformalDiv μ V η p = 0) →
        (∀ y ∈ Icc (0 : ℝ) Real.pi, U (xs, y) ≤ Umax) →
        ContDiff ℝ 1 χ → χ 0 = 1 → χ xs = 0 →
        (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (xs, y) * (-dxConformal η (xs, y)) =
          ∫ p in Ioo 0 xs ×ˢ Ioo 0 Real.pi, V p * conformalDot μ η η p) ∧
        ((∫ p in Ioo 0 xs ×ˢ Ioo 0 Real.pi, V p * conformalDot μ η η p) ≤
          μ⁻¹ ^ 2 * ∫ x in (0 : ℝ)..xs,
            (deriv χ x) ^ 2 * (∫ y in (0 : ℝ)..Real.pi, V (x, y))) ∧
        ((μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y)) ≤
          (∫ p in Ioo 0 xs ×ˢ Ioo 0 Real.pi, Λ * Real.exp (2 * a p) * (U p * V p)) +
            Umax * (μ⁻¹ ^ 2 * ∫ x in (0 : ℝ)..xs,
              (deriv χ x) ^ 2 * (∫ y in (0 : ℝ)..Real.pi, V (x, y)))))) ∧
   (∀ μ : ℝ, 0 < μ →
      let Φb : OrbitPlane → ℝ := fun q =>
        (2 / Real.pi) * Real.arctan (Real.sin q.2 / Real.sinh (μ * q.1))
      let Ψc : OrbitPlane → ℝ := fun q =>
        Real.sinh (μ * q.1) * Real.sin q.2 / Real.sinh (μ * Real.pi)
      ((∀ p : OrbitPlane, 0 < p.1 → conformalLaplacian μ Φb p = 0) ∧
       (∀ p : OrbitPlane, conformalLaplacian μ Ψc p = 0)) ∧
      (∀ (Pb Pc : OrbitPlane → ℝ),
        ContinuousOn Pb (orbitRect 0 Real.pi 0 Real.pi) →
        ContDiffOn ℝ 2 Pb (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) →
        (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, 0 ≤ conformalLaplacian μ Pb p) →
        (∀ p ∈ orbitRect 0 Real.pi 0 Real.pi, Pb p ≤ 1) →
        (∀ x ∈ Icc (0 : ℝ) Real.pi, Pb (x, 0) ≤ 0 ∧ Pb (x, Real.pi) ≤ 0) →
        (∀ y ∈ Icc (0 : ℝ) Real.pi, Pb (Real.pi, y) ≤ 0) →
        ContinuousOn Pc (orbitRect 0 Real.pi 0 Real.pi) →
        ContDiffOn ℝ 2 Pc (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) →
        (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, conformalLaplacian μ Pc p ≤ 0) →
        (∀ y ∈ Icc (0 : ℝ) Real.pi, 0 ≤ Pc (0, y) ∧ Real.sin y ≤ Pc (Real.pi, y)) →
        (∀ x ∈ Icc (0 : ℝ) Real.pi, 0 ≤ Pc (x, 0) ∧ 0 ≤ Pc (x, Real.pi)) →
        (∀ p ∈ Ioc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) Real.pi,
          Pb p ≤ Φb p ∧ Φb p ≤ (2 / Real.pi) * (Real.sin p.2 / Real.sinh (μ * p.1))) ∧
        (∀ p ∈ orbitRect 0 Real.pi 0 Real.pi, Ψc p ≤ Pc p) ∧
        (∀ p ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi,
          0 < Pc p ∧
          Pb p / Pc p ≤ (2 / Real.pi) * Real.sinh (μ * Real.pi) / (Real.sinh (μ * p.1)) ^ 2)))) ∧
  -- (7) `(12, 5, 4, 1)` Four-Current All-Edge/All-Corner Invariant (`(78365 / 192) n⁴`),
  --     Phase-Free Rational SOS Box Coercivity (`(361803 / 5120) n⁴`), Unconditional
  --     Boundary-and-Corner Collar `(0, π)² \ [δ, π - δ]²` Localization, and Compact-Core
  --     Petrov Type-D Rigidity on `SmoothTwoHorizonConformalEinstein`:
  ((∀ (n2 : ℝ) (L Sz : ℂ),
      Complex.normSq L = n2 →
      Complex.normSq Sz = n2 →
      fourCurrentK11 12 5 4 1 n2 Sz (starRingEnd ℂ Sz) 0 = (359 / 20) * n2 ∧
      fourCurrentK22 12 5 4 1 n2 Sz (starRingEnd ℂ Sz) 0 = (1415 / 192) * n2 ∧
      4 * fourCurrentK11 12 5 4 1 n2 Sz (starRingEnd ℂ Sz) 0 *
          fourCurrentK22 12 5 4 1 n2 Sz (starRingEnd ℂ Sz) 0 -
        Complex.normSq (fourCurrentKappa 12 5 4 1 L Sz (starRingEnd ℂ Sz) 0) =
          (78365 / 192) * n2 ^ 2) ∧
   (∀ (n2 : ℝ) (L A C beta : ℂ),
      0 < n2 →
      Complex.normSq L ≤ n2 →
      Complex.normSq A ≤ (9 / 4) * n2 →
      Complex.normSq C ≤ (9 / 4) * n2 →
      Complex.normSq beta ≤ (1 / 4) * n2 →
      (1299 / 80) * n2 ≤ fourCurrentK11 12 5 4 1 n2 A C beta ∧
      (4431 / 768) * n2 ≤ fourCurrentK22 12 5 4 1 n2 A C beta ∧
      Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta) ≤ (77841 / 256) * n2 ^ 2 ∧
      (361803 / 5120) * n2 ^ 2 ≤
        4 * fourCurrentK11 12 5 4 1 n2 A C beta * fourCurrentK22 12 5 4 1 n2 A C beta -
          Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta)) ∧
   (∀ (μ Λ : ℝ) (U V a Y lam : OrbitPlane → ℝ),
      SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam →
      ∃ δ ∈ Ioo (0 : ℝ) (Real.pi / 2),
        (∀ p ∈ (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) \
            orbitRect δ (Real.pi - δ) δ (Real.pi - δ),
          let n2 := wirtingerCosmoWeightSq μ Λ U V a p
          let L := wirtingerAreaGrad μ U V p
          let A := coulombShearA μ U V Y lam p
          let C := coulombShearC μ U V Y lam p
          let beta := coulombBoostDrift μ V Y lam p
          0 < n2 ∧
          Complex.normSq L ≤ n2 ∧
          Complex.normSq A ≤ (9 / 4) * n2 ∧
          Complex.normSq C ≤ (9 / 4) * n2 ∧
          Complex.normSq beta ≤ (1 / 4) * n2 ∧
          (1299 / 80) * n2 ≤ fourCurrentK11 12 5 4 1 n2 A C beta ∧
          (361803 / 5120) * n2 ^ 2 ≤
            4 * fourCurrentK11 12 5 4 1 n2 A C beta * fourCurrentK22 12 5 4 1 n2 A C beta -
              Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta)) ∧
        ((∀ p ∈ orbitRect δ (Real.pi - δ) δ (Real.pi - δ),
          let n2 := wirtingerCosmoWeightSq μ Λ U V a p
          let L := wirtingerAreaGrad μ U V p
          let A := coulombShearA μ U V Y lam p
          let C := coulombShearC μ U V Y lam p
          let beta := coulombBoostDrift μ V Y lam p
          0 < fourCurrentK11 12 5 4 1 n2 A C beta ∧
          Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta) <
            4 * fourCurrentK11 12 5 4 1 n2 A C beta *
              fourCurrentK22 12 5 4 1 n2 A C beta) →
         ∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
          let T₁ := coulombFrameDefectT1 μ U V a Y lam
          let T₂ := coulombFrameDefectT2 μ U V a Y lam
          let Mp := coulombTypeDDefectMp μ Λ U V a Y lam
          let Mm := coulombTypeDDefectMm μ Λ U V a Y lam
          let E := wirtingerSelfDualWeyl μ Λ U V a Y
          let Np := coulombWeylNp μ U V a Y lam
          let Nm := coulombWeylNm μ U V a Y lam
          T₁ p = 0 ∧ T₂ p = 0 ∧ Mp p = 0 ∧ Mm p = 0 ∧ E p ≠ 0 ∧
          Np p / E p = -1 ∧ Nm p / E p = -1 ∧ (Np p / E p) * (Nm p / E p) = 1)))

/-- **Claim 6 — Horizon Geodesic-Index Action-Angle Identity (`Λ A_i ≤ 12 π`),
`γ = e^{2k} γ_μ` Covariant Hessian Wronskian Positivity, and `χ = μ⁻¹ ∂_x ρ` Augmented
Fredholm Virasoro Constraint Propagation (Theorems 37–39)**. -/
def Claim.horizonIndexWronskianAndVirasoroConstraintPropagation : Prop :=
  -- (1) Theorem 37(a) — Exact Horizon Second-Variation Action-Angle Transformation:
  (∀ (Λ jy : ℝ) (a w F : ℝ → ℝ) (y : ℝ),
    ContDiffAt ℝ 2 a y → ContDiffAt ℝ 2 w y → DifferentiableAt ℝ F y →
    let k : ℝ → ℝ := fun η => a η + w η
    let V : ℝ → ℝ := fun η => Real.exp (w η)
    let ψ : ℝ → ℝ := fun η => Real.exp (a η) * F η
    let dP_dt : ℝ → ℝ := fun η => Real.exp (-k η) * deriv (fun ζ => (V ζ) ^ 2) η
    let k_XX : ℝ := -deriv (deriv k) y - Λ * Real.exp (2 * a y) - (deriv w y) ^ 2 - jy ^ 2 / 4
    Real.exp (k y) * ((deriv F y) ^ 2 + k_XX * (F y) ^ 2) =
      Real.exp (k y) *
        ((V y) ^ 2 * (Real.exp (-k y) * deriv ψ y) ^ 2 +
          (-(1 / 2) * Real.exp (-k y) * deriv dP_dt y -
            Λ - jy ^ 2 / (4 * Real.exp (2 * a y))) * (ψ y) ^ 2) -
        deriv (fun η => Real.exp (k η) * deriv a η * (F η) ^ 2) y) ∧
  -- (2) Theorem 37(b) — `P`-Canceling Half-Horizon Linear Trial Identity & Sharp `Λ A_i ≤ 12 π` Ceiling:
  (∀ (Λ T A : ℝ) (P J_tw : ℝ → ℝ),
    0 < T → T = A / (4 * Real.pi) →
    ContDiff ℝ 2 P → P 0 = 0 → deriv P 0 = 2 →
    ContinuousOn J_tw (Icc 0 T) → (∀ t ∈ Icc 0 T, 0 ≤ J_tw t) →
    let I_half : ℝ :=
      ∫ t in (0 : ℝ)..T,
        (P t * (-1 / T) ^ 2 +
          (-(1 / 2) * deriv (deriv P) t - Λ - J_tw t) * (1 - t / T) ^ 2)
    I_half = 1 - Λ * (T / 3) - ∫ t in (0 : ℝ)..T, J_tw t * (1 - t / T) ^ 2 ∧
    (0 ≤ I_half → Λ * T ≤ 3 ∧ Λ * A ≤ 12 * Real.pi)) ∧
  -- (3) Theorem 38 — Exact `γ = e^{2k} γ_μ` Covariant Hessian of `ρ` & `+`-Sign Wronskian Positivity:
  (∀ (μ Λ α : ℝ) (ρ k u Y : OrbitPlane → ℝ) (p : OrbitPlane),
    ContDiffAt ℝ 2 ρ p → 0 ≤ ρ p →
    routhianConstraintC μ Λ k u Y p = 0 →
    routhianELk μ Λ ρ k u p = 0 →
    routhianQuadraticDiffQ μ ρ k u Y p = 0 →
    let Hess_XX : ℝ :=
      μ⁻¹ ^ 2 * dxConformal (dxConformal ρ) p -
        (μ⁻¹ * dxConformal k p * (μ⁻¹ * dxConformal ρ p) - dyConformal k p * dyConformal ρ p)
    let Hess_yy : ℝ :=
      dyConformal (dyConformal ρ) p -
        (-(μ⁻¹ * dxConformal k p * (μ⁻¹ * dxConformal ρ p)) + dyConformal k p * dyConformal ρ p)
    let Hess_Xy : ℝ :=
      μ⁻¹ * dxConformal (dyConformal ρ) p -
        (dyConformal k p * (μ⁻¹ * dxConformal ρ p) + μ⁻¹ * dxConformal k p * dyConformal ρ p)
    let rho_TT : ℝ :=
      (Real.cos α) ^ 2 * Hess_XX + 2 * Real.sin α * Real.cos α * Hess_Xy +
        (Real.sin α) ^ 2 * Hess_yy
    let e2k_Kgamma : ℝ := -conformalLaplacian μ k p
    let dPsi_N_sq : ℝ :=
      (-Real.sin α * (μ⁻¹ * dxConformal u p) + Real.cos α * dyConformal u p) ^ 2 +
      Real.exp (-(2 * u p)) *
        (-Real.sin α * (μ⁻¹ * dxConformal Y p) + Real.cos α * dyConformal Y p) ^ 2
    e2k_Kgamma =
      Λ * Real.exp (2 * k p - u p) +
        (1 / 4) * (conformalDot μ u u p + Real.exp (-(2 * u p)) * conformalDot μ Y Y p) ∧
    rho_TT + e2k_Kgamma * ρ p = (1 / 2) * dPsi_N_sq * ρ p ∧
    0 ≤ rho_TT + e2k_Kgamma * ρ p) ∧
  -- (4) Theorem 39 — Off-Shell `χ = μ⁻¹ ∂_x ρ` Augmented Fredholm Virasoro Constraint Propagation:
  (∀ (μ Λ lamV : ℝ) (S : Set OrbitPlane) (ρ k u Y : OrbitPlane → ℝ) (p : OrbitPlane),
    μ ≠ 0 → IsOpen S → p ∈ S →
    ContDiffOn ℝ 3 ρ S → ContDiffOn ℝ 2 k S → ContDiffOn ℝ 2 u S → ContDiffOn ℝ 2 Y S →
    (∀ q ∈ S, routhianELk μ Λ ρ k u q = 0) →
    routhianELu μ Λ ρ k u Y p = 0 →
    routhianELY μ ρ u Y p = 0 →
    routhianConstraintC μ Λ k u Y p = lamV * (μ⁻¹ * dxConformal ρ p) →
    let Q := routhianQuadraticDiffQ μ ρ k u Y
    (μ⁻¹ * dxConformal (fun q => 4 * (Q q).re) p -
      dyConformal (fun q => 4 * (Q q).im) p =
        -2 * lamV * (μ⁻¹ * dxConformal ρ p) ^ 2) ∧
    (∀ (D : Set OrbitPlane),
      MeasurableSet D →
      (∫ q in D, (μ⁻¹ * dxConformal (fun r => 4 * (Q r).re) q -
        dyConformal (fun r => 4 * (Q r).im) q)) = 0 →
      (∀ q ∈ D,
        μ⁻¹ * dxConformal (fun r => 4 * (Q r).re) q -
          dyConformal (fun r => 4 * (Q r).im) q =
            -2 * lamV * (μ⁻¹ * dxConformal ρ q) ^ 2) →
      0 < (∫ q in D, (μ⁻¹ * dxConformal ρ q) ^ 2) →
      lamV = 0))

/-- **Claim 7 (`D3`) — Modulus-Independent Small-Spin Non-Collapse: Conformally Reparametrized
Nariai Subsolution, Pointwise Horizon-Density Cancellation, and Uniform Slow-Rotation Entry**. -/
def Claim.modulusIndependentSmallSpinNonCollapse : Prop :=
  -- (1) Harmonicity of `(1 / 2) ln |∇_μ v|²` & Exact Reparametrized Nariai Routhian Subsolution:
  (∀ (μ Λ C_star J : ℝ) (S : Set OrbitPlane) (v : OrbitPlane → ℝ) (p : OrbitPlane),
    μ ≠ 0 → 0 < Λ → 0 < C_star → IsOpen S → p ∈ S →
    ContDiffOn ℝ 3 v S →
    (∀ q ∈ S, conformalLaplacian μ v q = 0) →
    0 < Real.sin (v p) →
    0 < conformalDot μ v v p →
    let u_hat : OrbitPlane → ℝ := fun q => Real.log (C_star / Λ) + 2 * Real.log (Real.sin (v q))
    let k_hat : OrbitPlane → ℝ :=
      fun q => Real.log ((C_star / Λ) * Real.sin (v q)) + (1 / 2 : ℝ) * Real.log (conformalDot μ v v q)
    let Y_hat : OrbitPlane → ℝ := fun q => -2 * J * Real.cos (v q) * (3 - (Real.cos (v q)) ^ 2)
    conformalLaplacian μ (fun q => (1 / 2 : ℝ) * Real.log (conformalDot μ v v q)) p = 0 ∧
    routhianConstraintC μ Λ k_hat u_hat Y_hat p =
      (-1 + C_star + (9 * Λ ^ 2 * J ^ 2 / C_star ^ 2) * (Real.sin (v p)) ^ 2) *
        conformalDot μ v v p ∧
    (C_star + 9 * Λ ^ 2 * J ^ 2 / C_star ^ 2 ≤ 1 →
      routhianConstraintC μ Λ k_hat u_hat Y_hat p ≤ 0)) ∧
  -- (2) Pointwise Horizon-Density Cancellation & `μ`-Free Logarithmic Area Lower Bound:
  (∀ (Λ C_star : ℝ),
    0 < Λ → 0 < C_star →
    (∀ (A_i sin_vi vi_X vi_y ki : ℝ),
      0 < A_i → 0 < sin_vi → 0 < vi_y →
      sin_vi * vi_y = (4 * Real.pi / A_i) * Real.exp ki →
      Real.log ((C_star / Λ) * sin_vi) + (1 / 2 : ℝ) * Real.log (vi_X ^ 2 + vi_y ^ 2) - ki =
        Real.log (4 * Real.pi * C_star / (Λ * A_i)) +
          (1 / 2 : ℝ) * Real.log (1 + vi_X ^ 2 / vi_y ^ 2)) ∧
    (∀ (A_b A_c m_b m_c : ℝ) (h_b h_c r_b r_c : ℝ → ℝ),
      0 < A_b → 0 < A_c →
      ContinuousOn h_b (Icc 0 Real.pi) → ContinuousOn h_c (Icc 0 Real.pi) →
      ContinuousOn r_b (Icc 0 Real.pi) → ContinuousOn r_c (Icc 0 Real.pi) →
      (∀ y ∈ Icc 0 Real.pi, 0 ≤ h_b y ∧ 0 ≤ r_b y) →
      (∀ y ∈ Icc 0 Real.pi, 0 ≤ h_c y ∧ 0 ≤ r_c y) →
      (∫ y in (0 : ℝ)..Real.pi, h_b y) = m_b →
      (∫ y in (0 : ℝ)..Real.pi, h_c y) = m_c →
      (∫ y in (0 : ℝ)..Real.pi,
          h_b y * (Real.log (4 * Real.pi * C_star / (Λ * A_b)) +
            (1 / 2 : ℝ) * Real.log (1 + r_b y))) +
        (∫ y in (0 : ℝ)..Real.pi,
          h_c y * (Real.log (4 * Real.pi * C_star / (Λ * A_c)) +
            (1 / 2 : ℝ) * Real.log (1 + r_c y))) ≤ 0 →
      0 ≤ m_b * Real.log (Λ * A_b / (4 * Real.pi * C_star)) +
            m_c * Real.log (Λ * A_c / (4 * Real.pi * C_star)))) ∧
  -- (3) Modulus-Independent Small-Spin Area Floor & Uniform Slow-Rotation Window Entry:
  (∀ (Λ S₀ : ℝ),
    0 < Λ →
    ∃ J_win : ℝ, 0 < J_win ∧
      ∀ (J A_b A_c m_b m_c : ℝ),
        0 < A_b → 0 < A_c → 0 < m_b → 0 < m_c →
        |J| ≤ J_win →
        0 ≤ m_b * Real.log (Λ * A_b / (4 * Real.pi * (1 - 16 * Λ ^ 2 * J ^ 2))) +
              m_c * Real.log (Λ * A_c / (4 * Real.pi * (1 - 16 * Λ ^ 2 * J ^ 2))) →
        Λ * A_b ≤ 12 * Real.pi →
        Λ * A_c ≤ 12 * Real.pi →
        |(1 / 2 : ℝ) * Real.log (m_b / m_c)| ≤ S₀ →
        Λ * |J| ≤ 1 / 10 ∧ |J| ≤ slowRotationThresholdJ0 Λ A_b A_c)

/-- The frozen, unconditional flagship specification. General rigidity remains the target of the proof modules. -/
def Claim.stationaryAxisymmetricTwoHorizonKerrDeSitterUniqueness : Prop :=
  (∀ (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4),
    (∃ J : ℝ,
      (∀ x ∈ Ioo 0 Real.pi, S.komarAngularMomentumSlice x = J) ∧
      S.Λ * |J| < (1 / 4 : ℝ) * Real.sqrt (2 * Real.sqrt 3 - 3) ∧
      (S.horizonAreaLeft ≠ S.horizonAreaRight →
        (¬ ∃ Q : KerrNariaiParams, Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q)) ∧
        (∃! P : SubextremalKerrDeSitterParams,
          Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S P)) ∧
        (∀ P : SubextremalKerrDeSitterParams,
          Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S P) →
          P.Λ = S.Λ ∧
          min S.horizonAreaLeft S.horizonAreaRight = P.blackHoleArea ∧
          max S.horizonAreaLeft S.horizonAreaRight = P.cosmologicalArea ∧
          (if S.horizonAreaLeft < S.horizonAreaRight
            then P.komarAngularMomentum
            else -P.komarAngularMomentum) = J)) ∧
      (S.horizonAreaLeft = S.horizonAreaRight →
        (¬ ∃ P : SubextremalKerrDeSitterParams,
          Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S P)) ∧
        (∃! Q : KerrNariaiParams,
          Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q)) ∧
        (∀ Q : KerrNariaiParams,
          Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q) →
          Q.Λ = S.Λ ∧
          S.horizonAreaLeft = Q.horizonArea ∧
          Q.komarAngularMomentum = |J|)))) ∧
  (∀ P : SubextremalKerrDeSitterParams,
    ∃ S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4,
      S.Λ = P.Λ ∧
      S.horizonAreaLeft = P.blackHoleArea ∧
      S.horizonAreaRight = P.cosmologicalArea ∧
      (∀ x ∈ Ioo 0 Real.pi, S.komarAngularMomentumSlice x = P.komarAngularMomentum) ∧
      Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S P)) ∧
  (∀ Q : KerrNariaiParams,
    ∃ S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4,
      S.Λ = Q.Λ ∧
      S.horizonAreaLeft = Q.horizonArea ∧
      S.horizonAreaRight = Q.horizonArea ∧
      (∀ x ∈ Ioo 0 Real.pi, S.komarAngularMomentumSlice x = Q.komarAngularMomentum) ∧
      Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q))

end TruthMines.Results.KerrDeSitterUniqueness
end
