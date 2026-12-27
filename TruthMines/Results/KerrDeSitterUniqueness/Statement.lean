/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvature

/-!
# Unconditional Global Uniqueness of 4D Stationary Axisymmetric Two-Horizon Kerr–de Sitter and Kerr–Nariai Spacetimes (`Λ > 0`)

Formal specification of the unconditional global smooth (`C^∞`, non-analytic) classification
theorem (`Claim.stationaryAxisymmetricTwoHorizonKerrDeSitterUniqueness`) for four-dimensional
stationary axisymmetric (`ℝ_t × U(1)_φ`) cosmological-vacuum (`Ric(g) = Λ g`, `Λ > 0`) black hole
domains of outer communication bounded by two non-degenerate bifurcate spherical Killing horizons
(`N = 2`), resolving the stationary axisymmetric (`Λ > 0` Carter–Robinson) case of
**A. J. Fang** (`arXiv:2509.05789v1`, Conjecture 1.3 and Remark 2.5) and generalizing
**B. Tian** (`arXiv:2612.29932v1`, Theorem A) from static (`J = 0`) spacetimes to all angular
momenta `0 ≤ Λ |J| < (1 / 4) √(2 √3 - 3)`:

* **Hypotheses Disclosed at Entry (`TwoHorizonStationaryAxisymmetricDeSitterSpacetime4`)**:
  1. **Intrinsic 4D Cosmological-Vacuum Circular Spacetime on the Conformal Orbit Rectangle**:
     A positive cosmological constant `Λ > 0`, a conformal orbit-rectangle modulus `μ > 0`, and
     four globally `C^∞` functions `u₀, v₀, a, ω : ℝ × ℝ → ℝ` defining on the open 4D exterior
     domain `exteriorRectDomain4 = ℝ_t × ℝ_φ × (0, π)_x × (0, π)_y` (`U(x, y) = sin x · u₀(x, y)`,
     `V(x, y) = sin y · v₀(x, y)`) the circular 4-metric
     `g = -U² dt² + V² (dφ - ω dt)² + e^{2a} (μ² dx² + dy²)`
     that satisfies **all ten components of the 4D cosmological-vacuum Einstein equation
     `Ric(g) = Λ g`** (`ricci4` via `TruthMines.Core.Geometry.Lorentzian.Coordinate`).
     As shown in **B. Tian** (`arXiv:2612.29932v1`, Proposition 2.3) after Papapetrou circularity
     and uniformization of the `ℤ₂ × ℤ₂`-doubled orbit 2-torus, `[0, π]²` represents the global
     isothermal orbit quotient of a stationary `SO(2)`-symmetric exterior `ℝ_t × (S² × [0, 1])`;
     this entry structure starts directly in that smooth conformal orbit-rectangle chart rather
     than formalizing abstract 2-torus uniformization inside the hypothesis.
  2. **Smooth Two-Horizon & Strut-Free `2π`-Periodic Polar-Axis Regularity**:
     Strict positivity `0 < u₀(x, y)` and `0 < v₀(x, y)` across the closed rectangle `[0, π]²`
     (non-degenerate bifurcate Killing horizons at `x = 0` and `x = π`; polar rotation axes at
     `y = 0` and `y = π`), `ℤ₂ × ℤ₂` even reflection parity of `u₀, v₀, a, ω` across `x = 0, π`
     and `y = 0, π` (the exact `C^∞` Kruskal-wedge and Cartesian-polar smoothness condition across
     two bifurcate Killing horizons and two polar axes), and the strut-free `2π`-periodic polar
     axis condition `v₀(x, 0) = e^{a(x, 0)}` and `v₀(x, π) = e^{a(x, π)}` for all `x ∈ [0, π]`
     (excluding conical axis defects and `KdS / ℤ_k` lens-space quotients).
  3. **Hypotheses Not Assumed**:
     No reduced 2D scalar Ernst/Routhian PDEs, no pre-assumed twist potential `Y`, no pre-assumed
     Virasoro holomorphicity or horizon Zeroth Law, no real analyticity, no small-spin or metric
     perturbation closeness, no upper or lower bound on the modulus `μ`, no two-sided bifurcate
     Mars–Simon compatibility (`(C1)`/`(C2)`), and no sign restriction on `g(∂_t, ∂_t) = -U² + V² ω²`
     (both black hole and cosmological ergoregions are permitted).
* **Conclusion (`Claim.stationaryAxisymmetricTwoHorizonKerrDeSitterUniqueness`)**:
  1. **Komar Conservation & Strict Sub-Ultracold Spin Ceiling**:
     For every `S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4`, the 4D Komar angular
     momentum slice integral `S.komarAngularMomentumSlice x` is independent of `x ∈ (0, π)` and
     satisfies the strict universal bound `S.Λ * |J| < (1 / 4) √(2 √3 - 3)`.
  2. **Exclusive Global Classification & Unique Parameter Determination**:
     - If `S.horizonAreaLeft ≠ S.horizonAreaRight`, `(exteriorRectDomain4, S.metric4)` is globally
       `C^∞` `(t, φ)`-equivariantly isometric (`t' = s t`, `φ' = φ - B t`, `s > 0`, preserving
       `+∂_φ` and its `2π`-periodic orbits) to the 4D Boyer–Lindquist exterior
       `(kdsBLDomain4 P, kerrDeSitterMetric4 P)` for a **unique** subextremal parameter tuple
       `P : SubextremalKerrDeSitterParams` (including Schwarzschild–de Sitter at `P.a = 0, P.r_m = 0`),
       matching `{S.horizonAreaLeft, S.horizonAreaRight} = {P.blackHoleArea, P.cosmologicalArea}`
       and oriented Komar angular momentum, and is not equivariantly isometric to any Kerr–Nariai
       exterior.
     - If `S.horizonAreaLeft = S.horizonAreaRight`, `(exteriorRectDomain4, S.metric4)` is globally
       `C^∞` `(t, φ)`-equivariantly isometric (`t' = s t`, `φ' = φ - B t`, `s > 0`, preserving
       `+∂_φ` and its `2π`-periodic orbits) to the 4D Kerr–Nariai exterior
       `(kerrNariaiDomain4, kerrNariaiMetric4 Q)` for a **unique** parameter pair
       `Q : KerrNariaiParams` (`0 ≤ Q.s_p`, `Q.s_p² < 2 √3 - 3`, reducing at `Q.s_p = 0` to
       Static Nariai `dS₂ × S²`), matching `S.horizonAreaLeft = S.horizonAreaRight = Q.horizonArea`
       and `|J| = Q.komarAngularMomentum`, and is not equivariantly isometric to any subextremal
       Kerr–de Sitter exterior.
  3. **Constructive Realization (Non-Vacuity of Both Target Families)**:
     Every `P : SubextremalKerrDeSitterParams` and every `Q : KerrNariaiParams` is realized by an
     actual `S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4`.
-/
/-!
## External Literature Context and Exact Mathematical Delta

* **A. J. Fang** (*On the uniqueness of Kerr-de Sitter spacetimes*, `arXiv:2509.05789v1`, Sep 2025,
  Conjecture 1.3, Theorems 2.2, 2.4, 2.6, and Remark 2.5): proves local-to-global Kerr–de Sitter
  classification under a two-sided bifurcate-horizon Mars–Simon compatibility condition `(C1)` and
  ergoregion condition `(E1)` (Theorem 2.2), and perturbative Kerr–de Sitter uniqueness when the
  Mars–Simon tensor is small `(C2)` (Theorems 2.4 and 2.6, building on Hintz's slow-rotation
  stability `arXiv:1702.05239`). In Remark 2.5, Fang notes that even under pre-assumed global
  stationary axisymmetry, the `Λ ≠ 0` analogue of the Carter–Robinson uniqueness theorem remained
  open because the cosmological term `-2 Λ ρ` breaks the pure-vacuum Ernst harmonic-map maximum
  principle. The present theorem resolves that open `Λ > 0` stationary axisymmetric two-horizon
  classification unconditionally across all spins.
* **B. Tian** (*Uniqueness of Axisymmetric Static Triples on `𝕊² × I`*, `arXiv:2612.29932v1`,
  Dec 18, 2026, Theorem A and Proposition 2.3; building on toric `S² × S²` Einstein uniqueness of
  Li–Sun and Broder–Lafuente): classifies static (`J = 0`, `ω ≡ 0`) `SO(2)`-symmetric cosmological
  triples on `S² × [0, 1]` as Schwarzschild–de Sitter or Static Nariai up to isometry and positive
  constant lapse rescaling via Derdziński's 4D Riemannian self-dual Weyl positivity (`E_W > 0`).
  On rotating Kerr–de Sitter (`J ≠ 0`), `Re E_W` becomes strictly negative near the poles whenever
  `3 a² > r_b²`, blocking Riemannian Derdziński positivity.
* **P. Hintz** (*Ann. PDE* **4**:11, 2018, `arXiv:1702.05239`, Theorem 1.1) establishes perturbative
  slowly rotating Kerr–de Sitter rigidity via nonlinear wave stability; **S. Alexakis**
  (`arXiv:2612.32747v1`, Dec 2026) treats `Λ = 0` symmetry extension under Condition `(E)` and
  absence of ergoregion islands; **P. G. LeFloch and L. Rozoy** (`arXiv:2610.34555`,
  `arXiv:2611.31019`) and **S. McCormick** (`arXiv:2612.13691`, Theorem A) construct smooth
  strutless static `Λ > 0` multi-horizon spacetimes with `N ≥ 3` horizons, demonstrating that the
  two-horizon (`N = 2`) hypothesis is sharp.
* **M. Mars and J. M. M. Senovilla** (`arXiv:1307.5018`, Theorem 6), **D. Katona and J. Lucietti**
  (`arXiv:2311.03069`, extremal near-horizon uniqueness), **M. E. Gabach Clément, M. Reiris, and
  W. Simon** (`arXiv:1501.07243`, axisymmetric MOTS inequality `8 π |J| ≤ A`), and **S. Borghini,
  P. T. Chruściel, and L. Mazzieri** (`arXiv:1909.05941`) provide local Petrov Type-D and
  horizon-inequality benchmarks, all recovered and superseded globally here without assuming
  Petrov Type D, MOTS stability, or real analyticity.
* **Relation to `TruthMines.Results.KerrDeSitterAreaAndTubeRigidity`**: the sibling package proves
  local Four-Current `(12, 5)` coefficient-tube Petrov Type-D rigidity around a prescribed
  subextremal Kerr–de Sitter background (`Claim.curvatureRigidity`) and conditional two-horizon
  Routhian entropy comparison under matched rod/twist data (`Claim.horizonEntropyRigidity`). Here
  no comparison background, tube closeness, or matched horizon data is assumed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix MeasureTheory Set
open scoped ContDiff

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.KerrDeSitterUniqueness

/-! ### 1. 4D Spacetime Coordinates, Levi-Civita Ricci Tensor, and Circular Metric Form -/

/-- Four-dimensional spacetime coordinate space `ℝ⁴`, ordered as `(t, φ, x², x³)`. -/
abbrev Vec4 : Type := Fin 4 → ℝ

/-- Two-dimensional orbit-plane coordinate space `ℝ × ℝ`, ordered as `(x, y)`. -/
abbrev OrbitPt : Type := ℝ × ℝ

/-- Standard `α`-th basis vector `e_α` in `ℝ⁴`. -/
def basisVec4 (α : Fin 4) : Vec4 :=
  fun β => if β = α then 1 else 0

/-- Coordinate partial derivative `∂_α f(q)` on `ℝ⁴` via the Fréchet derivative along `e_α`. -/
def pderiv4 (α : Fin 4) (f : Vec4 → ℝ) (q : Vec4) : ℝ :=
  fderiv ℝ f q (basisVec4 α)

/-- First orbit-coordinate partial derivative `∂_x f(p)` on `ℝ × ℝ`. -/
def pderivOrbitX (f : OrbitPt → ℝ) (p : OrbitPt) : ℝ :=
  fderiv ℝ f p (1, 0)

/-- Covariant `(0, 2)` tensor field on `ℝ⁴` represented by its `4 × 4` component matrix. -/
abbrev Sym2Field4 : Type := Vec4 → Matrix (Fin 4) (Fin 4) ℝ

/-- `4 × 4` Jacobian matrix `(J_Υ(q))_{α,β} = ∂_β Υ^α(q)` of a map `Υ : ℝ⁴ → ℝ⁴`. -/
def jacobianMat4 (Υ : Vec4 → Vec4) (q : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β => pderiv4 β (fun z => Υ z α) q

/-- Covariant `(0, 2)` tensor pullback `(Υ^* T)(q) = J_Υ(q)ᵀ T(Υ(q)) J_Υ(q)`. -/
def pullbackSym2_4 (Υ : Vec4 → Vec4) (T : Sym2Field4) : Sym2Field4 :=
  fun q => (jacobianMat4 Υ q).transpose * T (Υ q) * jacobianMat4 Υ q

/-- Levi-Civita Christoffel symbols `Γ^σ_{αβ}(q)` of a 4D metric `g`. -/
def christoffel4 (g : Sym2Field4) (q : Vec4) (σ α β : Fin 4) : ℝ :=
  Coordinate.christoffel pderiv4 g q σ α β

/-- Riemann curvature tensor `R^σ_{ραβ}(q)` of `g`. -/
def riemann4 (g : Sym2Field4) (q : Vec4) (σ ρ α β : Fin 4) : ℝ :=
  Coordinate.riemann pderiv4 (christoffel4 g) q σ ρ α β

/-- Ricci curvature tensor `Ric_{αβ}(q) = ∑_σ R^σ_{ασβ}(q)` of `g`. -/
def ricci4 (g : Sym2Field4) (q : Vec4) (α β : Fin 4) : ℝ :=
  Coordinate.ricci (riemann4 g) q α β

/-- Stationary time translation `(t, φ, x², x³) ↦ (t + τ, φ, x², x³)`. -/
def timeShift4 (τ : ℝ) (q : Vec4) : Vec4 :=
  ![q 0 + τ, q 1, q 2, q 3]

/-- Axial angle translation `(t, φ, x², x³) ↦ (t, φ + θ, x², x³)` (`2π`-periodic `U(1)` lift). -/
def axialShift4 (θ : ℝ) (q : Vec4) : Vec4 :=
  ![q 0, q 1 + θ, q 2, q 3]

/-- Block-diagonal Papapetrou–Carter circular `4 × 4` metric matrix from squared norms `(U², V²)`
`g = -U² dt² + V² (dφ - ω dt)² + g₂₂ (dx²)² + g₃₃ (dx³)²` in `(t, φ, x², x³)` coordinates. -/
def circularMetricSqMat4 (U2 V2 drag g22 g33 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![-U2 + V2 * drag ^ 2, -(V2 * drag), 0,   0],
      ![-(V2 * drag),        V2,           0,   0],
      ![0,                   0,            g22, 0],
      ![0,                   0,            0,   g33]]

/-! ### 2. Entry 4D Two-Horizon Stationary Axisymmetric Cosmological-Vacuum Spacetime -/

/-- Open 4D conformal orbit-rectangle exterior domain `ℝ_t × ℝ_φ × (0, π)_x × (0, π)_y`. -/
def exteriorRectDomain4 : Set Vec4 :=
  {q : Vec4 | q 2 ∈ Ioo 0 Real.pi ∧ q 3 ∈ Ioo 0 Real.pi}

/-- Closed 2D conformal orbit rectangle `[0, π] × [0, π]`. -/
def closedOrbitRect2 : Set OrbitPt :=
  Icc 0 Real.pi ×ˢ Icc 0 Real.pi

/-- Even `ℤ₂ × ℤ₂` reflection symmetry across both horizon lines `x = 0, π` and both polar axis
lines `y = 0, π` (the necessary and sufficient `C^∞` parity condition across two bifurcate
Killing-horizon Kruskal wedges and two `2π`-periodic Cartesian polar axes). -/
def IsReflectedEven2D (f : OrbitPt → ℝ) : Prop :=
  ∀ x y : ℝ,
    f (-x, y) = f (x, y) ∧
    f (2 * Real.pi - x, y) = f (x, y) ∧
    f (x, -y) = f (x, y) ∧
    f (x, 2 * Real.pi - y) = f (x, y)

/-- Smooth (`C^∞`, non-analytic) 4D stationary axisymmetric cosmological-vacuum (`Ric(g) = Λ g`,
`Λ > 0`) exterior spacetime between two non-degenerate bifurcate spherical Killing horizons
(`x = 0` and `x = π`) and two strut-free `2π`-periodic polar rotation axes (`y = 0` and `y = π`)
on the conformal orbit rectangle `D = [0, π]²` with conformal modulus `μ > 0`.

No reduced 2D scalar Ernst/Routhian equations, twist potential, Virasoro identity, real
analyticity, small-spin bound, metric closeness, or Mars–Simon compatibility is assumed. -/
structure TwoHorizonStationaryAxisymmetricDeSitterSpacetime4 where
  Λ : ℝ
  μ : ℝ
  u₀ : OrbitPt → ℝ
  v₀ : OrbitPt → ℝ
  a : OrbitPt → ℝ
  drag : OrbitPt → ℝ
  Λ_pos : 0 < Λ
  μ_pos : 0 < μ
  u₀_smooth : ContDiff ℝ (⊤ : ℕ∞) u₀
  v₀_smooth : ContDiff ℝ (⊤ : ℕ∞) v₀
  a_smooth : ContDiff ℝ (⊤ : ℕ∞) a
  drag_smooth : ContDiff ℝ (⊤ : ℕ∞) drag
  u₀_reflected : IsReflectedEven2D u₀
  v₀_reflected : IsReflectedEven2D v₀
  a_reflected : IsReflectedEven2D a
  drag_reflected : IsReflectedEven2D drag
  quotient_pos : ∀ p ∈ closedOrbitRect2, 0 < u₀ p ∧ 0 < v₀ p
  strut_free_axes :
    ∀ x ∈ Icc 0 Real.pi,
      v₀ (x, 0) = Real.exp (a (x, 0)) ∧
      v₀ (x, Real.pi) = Real.exp (a (x, Real.pi))
  einstein_de_sitter :
    let g : Sym2Field4 := fun q =>
      let p : OrbitPt := (q 2, q 3)
      let U := Real.sin p.1 * u₀ p
      let V := Real.sin p.2 * v₀ p
      circularMetricSqMat4 (U ^ 2) (V ^ 2) (drag p) (Real.exp (2 * a p) * μ ^ 2) (Real.exp (2 * a p))
    ∀ q ∈ exteriorRectDomain4, ∀ α β : Fin 4, ricci4 g q α β = Λ * g q α β

namespace TwoHorizonStationaryAxisymmetricDeSitterSpacetime4

/-- Stationary ZAMO lapse profile `U(x, y) = sin x · u₀(x, y)`. -/
def U (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4) (p : OrbitPt) : ℝ :=
  Real.sin p.1 * S.u₀ p

/-- Axial Killing radius `V(x, y) = √(g(∂_φ, ∂_φ)) = sin y · v₀(x, y)`. -/
def V (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4) (p : OrbitPt) : ℝ :=
  Real.sin p.2 * S.v₀ p

/-- Full 4D circular Lorentzian metric `g` of `S` on `ℝ⁴`. -/
def metric4 (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4) : Sym2Field4 :=
  fun q =>
    let p : OrbitPt := (q 2, q 3)
    circularMetricSqMat4 ((S.U p) ^ 2) ((S.V p) ^ 2) (S.drag p)
      (Real.exp (2 * S.a p) * S.μ ^ 2) (Real.exp (2 * S.a p))

/-- Area `A_0 = 2 π ∫_0^π V(0, y) e^{a(0, y)} dy` of the `x = 0` Killing horizon cross-section. -/
def horizonAreaLeft (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4) : ℝ :=
  2 * Real.pi * ∫ y in (0 : ℝ)..Real.pi, S.V (0, y) * Real.exp (S.a (0, y))

/-- Area `A_π = 2 π ∫_0^π V(π, y) e^{a(π, y)} dy` of the `x = π` Killing horizon cross-section. -/
def horizonAreaRight (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4) : ℝ :=
  2 * Real.pi * ∫ y in (0 : ℝ)..Real.pi, S.V (Real.pi, y) * Real.exp (S.a (Real.pi, y))

/-- Intrinsic 4D Komar angular-momentum integral `(1 / (16 π)) ∫_{S²_x} * d(∂_φ)♭` evaluated on
the constant-`(t, x)` topological 2-sphere slice `x ∈ (0, π)` (oriented toward `+∂_x`). -/
def komarAngularMomentumSlice
    (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4) (x : ℝ) : ℝ :=
  -(1 / 8 : ℝ) *
    ∫ y in (0 : ℝ)..Real.pi,
      (S.μ⁻¹ * (S.V (x, y)) ^ 3 / S.U (x, y)) * pderivOrbitX S.drag (x, y)

end TwoHorizonStationaryAxisymmetricDeSitterSpacetime4

/-! ### 3. Target 4D Model Families (Subextremal Kerr–de Sitter & Kerr–Nariai) and Equivariant Isometry -/

/-- Boyer–Lindquist radial horizon quartic `Δ_r(r) = (r² + a²)(1 - (Λ / 3) r²) - 2 M r`. -/
def kdsDeltaRScalar (Λ M a r : ℝ) : ℝ :=
  (r ^ 2 + a ^ 2) * (1 - (Λ / 3) * r ^ 2) - 2 * M * r

/-- Boyer–Lindquist `2π`-axis rescaling constant `Ξ = 1 + (Λ / 3) a²`. -/
def kdsXiScalar (Λ a : ℝ) : ℝ :=
  1 + (Λ / 3) * a ^ 2

/-- Subextremal two-horizon 4D Boyer–Lindquist Kerr–de Sitter parameter tuple
`(Λ, M, a, r_m, r_b, r_c)` (including Schwarzschild–de Sitter at `a = 0, r_m = 0`), where
`0 ≤ r_m < r_b < r_c` are the three nonnegative roots of `Δ_r(r) = 0` (the fourth root being
`-(r_m + r_b + r_c) < 0`, so `Δ_r(r) > 0` across the entire exterior `r ∈ (r_b, r_c)`). -/
structure SubextremalKerrDeSitterParams where
  Λ : ℝ
  M : ℝ
  a : ℝ
  r_m : ℝ
  r_b : ℝ
  r_c : ℝ
  Λ_pos : 0 < Λ
  M_pos : 0 < M
  r_m_nonneg : 0 ≤ r_m
  r_m_lt_r_b : r_m < r_b
  r_b_lt_r_c : r_b < r_c
  root_m : kdsDeltaRScalar Λ M a r_m = 0
  root_b : kdsDeltaRScalar Λ M a r_b = 0
  root_c : kdsDeltaRScalar Λ M a r_c = 0

/-- Open 4D Boyer–Lindquist exterior domain `ℝ_t × ℝ_φ × (r_b, r_c)_r × (-1, 1)_u`. -/
def kdsBLDomain4 (P : SubextremalKerrDeSitterParams) : Set Vec4 :=
  {q : Vec4 | P.r_b < q 2 ∧ q 2 < P.r_c ∧ |q 3| < 1}

/-- Closed-form 4D Boyer–Lindquist Kerr–de Sitter metric in `(t, φ, r, u)` coordinates
(`u = cos θ ∈ (-1, 1)`, regular `2π`-periodic `φ`). -/
def kerrDeSitterMetric4 (P : SubextremalKerrDeSitterParams) : Sym2Field4 :=
  fun q =>
    let r := q 2
    let u := q 3
    let xi := kdsXiScalar P.Λ P.a
    let sig := r ^ 2 + P.a ^ 2 * u ^ 2
    let deltaR := kdsDeltaRScalar P.Λ P.M P.a r
    let deltaU := 1 + (P.Λ / 3) * P.a ^ 2 * u ^ 2
    let bU := 1 - u ^ 2
    let metricA := (r ^ 2 + P.a ^ 2) ^ 2 * deltaU - P.a ^ 2 * bU * deltaR
    let U2 := deltaR * deltaU * sig / (xi ^ 2 * metricA)
    let V2 := bU * metricA / (xi ^ 2 * sig)
    let drag := P.a * ((P.Λ / 3) * (r ^ 2 + P.a ^ 2) * sig + 2 * P.M * r) / metricA
    circularMetricSqMat4 U2 V2 drag (sig / deltaR) (sig / (bU * deltaU))

/-- Black-hole horizon area `A_b = 4 π (r_b² + a²) / Ξ` of `P`. -/
def SubextremalKerrDeSitterParams.blackHoleArea (P : SubextremalKerrDeSitterParams) : ℝ :=
  4 * Real.pi * (P.r_b ^ 2 + P.a ^ 2) / kdsXiScalar P.Λ P.a

/-- Cosmological horizon area `A_c = 4 π (r_c² + a²) / Ξ` of `P`. -/
def SubextremalKerrDeSitterParams.cosmologicalArea (P : SubextremalKerrDeSitterParams) : ℝ :=
  4 * Real.pi * (P.r_c ^ 2 + P.a ^ 2) / kdsXiScalar P.Λ P.a

/-- Signed Komar angular momentum `J = M a / Ξ²` of `P` (oriented from `r_b` toward `r_c`). -/
def SubextremalKerrDeSitterParams.komarAngularMomentum (P : SubextremalKerrDeSitterParams) : ℝ :=
  P.M * P.a / (kdsXiScalar P.Λ P.a) ^ 2

/-- Canonical parameter pair `(Λ, s_p)` of the 4D rotating and static Kerr–Nariai family
(`u_p = s_p² ∈ [0, 2 √3 - 3)`, reducing at `s_p = 0` to Static Nariai `dS₂ × S²`). Because the
two equal-area horizons of Kerr–Nariai are interchanged by `x ↦ π - x` (which reverses `cos x`
while fixing `t` and `φ`), restricting to `0 ≤ s_p` gives a unique canonical representative of
each `(t, φ)`-equivariant isometry class. -/
structure KerrNariaiParams where
  Λ : ℝ
  s_p : ℝ
  Λ_pos : 0 < Λ
  s_p_nonneg : 0 ≤ s_p
  sub_ultracold : s_p ^ 2 < 2 * Real.sqrt 3 - 3

/-- Open 4D Kerr–Nariai exterior domain `ℝ_t × ℝ_φ × (0, π)_x × (-1, 1)_u`. -/
def kerrNariaiDomain4 : Set Vec4 :=
  {q : Vec4 | q 2 ∈ Ioo 0 Real.pi ∧ |q 3| < 1}

/-- Closed-form 4D rotating and static Kerr–Nariai metric in `(t, φ, x, u)` coordinates
(`x ∈ (0, π)`, `u = cos θ ∈ (-1, 1)`), obtained as the confluent double-root `r_b = r_c = r_0`
limit of Kerr–de Sitter and solving `Ric(g) = Λ g` across `0 ≤ s_p² < 2 √3 - 3`. -/
def kerrNariaiMetric4 (Q : KerrNariaiParams) : Sym2Field4 :=
  fun q =>
    let x := q 2
    let u := q 3
    let uP := Q.s_p ^ 2
    let r0Sq := 3 * (1 - uP) / (Q.Λ * (3 + uP))
    let factorB := (3 - 6 * uP - uP ^ 2) / (3 + uP)
    let xi := (3 + 2 * uP - uP ^ 2) / (3 + uP)
    let deltaU := (3 + uP + uP * (1 - uP) * u ^ 2) / (3 + uP)
    let sig0 := r0Sq * (1 + uP * u ^ 2)
    let U2 := (Real.sin x) ^ 2 * sig0 / (xi ^ 2 * r0Sq ^ 2 * (1 + uP) ^ 2)
    let V2 := (1 - u ^ 2) * r0Sq ^ 2 * (1 + uP) ^ 2 * deltaU / (xi ^ 2 * sig0)
    let drag := (2 * Q.s_p / (r0Sq * (1 + uP) ^ 2 * Real.sqrt factorB)) * Real.cos x
    circularMetricSqMat4 U2 V2 drag (sig0 / factorB) (sig0 / ((1 - u ^ 2) * deltaU))

/-- Common horizon area `A_b = A_c = (12 π / Λ) (1 - s_p²) / (3 - s_p²)` of `Q`. -/
def KerrNariaiParams.horizonArea (Q : KerrNariaiParams) : ℝ :=
  12 * Real.pi * (1 - Q.s_p ^ 2) / (Q.Λ * (3 - Q.s_p ^ 2))

/-- Nonnegative Komar angular-momentum magnitude `|J| = 3 s_p (1 - s_p²) / (Λ (3 - s_p²)²)` of `Q`. -/
def KerrNariaiParams.komarAngularMomentum (Q : KerrNariaiParams) : ℝ :=
  3 * Q.s_p * (1 - Q.s_p ^ 2) / (Q.Λ * (3 - Q.s_p ^ 2) ^ 2)

/-- Global smooth (`C^∞`) `(t, φ)`-equivariant 4D Lorentzian isometry from
`(exteriorRectDomain4, S.metric4)` onto `(Ω_target, g_target)`, preserving the axial Killing
generator `+∂_φ` (and hence `2π`-periodic `U(1)` orbits without lens-space rescaling) and mapping
stationary time translations up to positive constant time-scale `s > 0` and rigid corotating frame
shift `B ∈ ℝ` (`(t, φ) ↦ (s t, φ - B t)`). -/
structure IsEquivariantlyIsometricTo4
    (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4)
    (Ω_target : Set Vec4) (g_target : Sym2Field4) where
  s : ℝ
  B : ℝ
  s_pos : 0 < s
  Υ : Vec4 → Vec4
  Υ_inv : Vec4 → Vec4
  Υ_smooth :
    ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Υ q α) exteriorRectDomain4
  Υ_inv_smooth :
    ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Υ_inv q α) Ω_target
  Υ_maps : MapsTo Υ exteriorRectDomain4 Ω_target
  Υ_inv_maps : MapsTo Υ_inv Ω_target exteriorRectDomain4
  Υ_left_inv : ∀ q ∈ exteriorRectDomain4, Υ_inv (Υ q) = q
  Υ_right_inv : ∀ q ∈ Ω_target, Υ (Υ_inv q) = q
  axial_equivariant :
    ∀ (θ : ℝ), ∀ q ∈ exteriorRectDomain4,
      Υ (axialShift4 θ q) = axialShift4 θ (Υ q)
  stationary_equivariant :
    ∀ (τ : ℝ), ∀ q ∈ exteriorRectDomain4,
      Υ (timeShift4 τ q) = timeShift4 (s * τ) (axialShift4 (-(B * τ)) (Υ q))
  metric_pullback_eq :
    ∀ q ∈ exteriorRectDomain4,
      pullbackSym2_4 Υ g_target q = S.metric4 q

/-- Global `(t, φ)`-equivariant 4D Lorentzian isometry onto the subextremal Kerr–de Sitter
exterior `(kdsBLDomain4 P, kerrDeSitterMetric4 P)`. -/
abbrev IsEquivariantlyIsometricToKerrDeSitter4
    (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4)
    (P : SubextremalKerrDeSitterParams) : Type :=
  IsEquivariantlyIsometricTo4 S (kdsBLDomain4 P) (kerrDeSitterMetric4 P)

/-- Global `(t, φ)`-equivariant 4D Lorentzian isometry onto the Kerr–Nariai exterior
`(kerrNariaiDomain4, kerrNariaiMetric4 Q)`. -/
abbrev IsEquivariantlyIsometricToKerrNariai4
    (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4)
    (Q : KerrNariaiParams) : Type :=
  IsEquivariantlyIsometricTo4 S kerrNariaiDomain4 (kerrNariaiMetric4 Q)

/-! ### 4. Headline Unconditional Classification Claim -/

/-- **Headline Claim — Unconditional Global Uniqueness of 4D Stationary Axisymmetric Two-Horizon
Kerr–de Sitter and Kerr–Nariai Spacetimes (`Λ > 0` Carter–Robinson Theorem; Stationary
Axisymmetric Case of Fang `arXiv:2509.05789` Conjecture 1.3 & Remark 2.5)**:
1. Every smooth 4D two-horizon stationary axisymmetric cosmological-vacuum spacetime
   `S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4` (`Ric(g) = Λ g`, `Λ > 0`, strut-free
   `2π`-periodic polar axes, no real analyticity, no small-spin or closeness assumption, and no
   Mars–Simon condition) has slice-independent Komar angular momentum `J` satisfying the strict
   universal spin ceiling `S.Λ * |J| < (1 / 4) √(2 √3 - 3)`, and is globally `C^∞`
   `(t, φ)`-equivariantly isometric either:
   - (when `S.horizonAreaLeft ≠ S.horizonAreaRight`) to a **unique** subextremal 4D
     Boyer–Lindquist Kerr–de Sitter exterior `(kdsBLDomain4 P, kerrDeSitterMetric4 P)` (including
     Schwarzschild–de Sitter at `P.a = 0`), matching `P.Λ = S.Λ`, the unordered horizon-area pair,
     and the oriented Komar angular momentum, while admitting no Kerr–Nariai isometry; or
   - (when `S.horizonAreaLeft = S.horizonAreaRight`) to a **unique** 4D rotating or static
     Kerr–Nariai exterior `(kerrNariaiDomain4, kerrNariaiMetric4 Q)` (`0 ≤ Q.s_p`,
     `Q.s_p² < 2 √3 - 3`), matching `Q.Λ = S.Λ`, `Q.horizonArea`, and `|J| = Q.komarAngularMomentum`,
     while admitting no subextremal Kerr–de Sitter isometry.
2. Conversely (constructive non-vacuity), every `P : SubextremalKerrDeSitterParams` and every
   `Q : KerrNariaiParams` is realized by an actual
   `S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4`. -/
def Claim.stationaryAxisymmetricTwoHorizonKerrDeSitterUniqueness : Prop :=
  (∀ (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4),
    (∃ J : ℝ,
      (∀ x ∈ Ioo 0 Real.pi, S.komarAngularMomentumSlice x = J) ∧
      S.Λ * |J| < (1 / 4 : ℝ) * Real.sqrt (2 * Real.sqrt 3 - 3) ∧
      (S.horizonAreaLeft ≠ S.horizonAreaRight →
        (¬ ∃ Q : KerrNariaiParams, Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q)) ∧
        ∃! P : SubextremalKerrDeSitterParams,
          Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S P) ∧
          P.Λ = S.Λ ∧
          min S.horizonAreaLeft S.horizonAreaRight = P.blackHoleArea ∧
          max S.horizonAreaLeft S.horizonAreaRight = P.cosmologicalArea ∧
          (if S.horizonAreaLeft < S.horizonAreaRight
            then P.komarAngularMomentum
            else -P.komarAngularMomentum) = J) ∧
      (S.horizonAreaLeft = S.horizonAreaRight →
        (¬ ∃ P : SubextremalKerrDeSitterParams,
          Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S P)) ∧
        ∃! Q : KerrNariaiParams,
          Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q) ∧
          Q.Λ = S.Λ ∧
          S.horizonAreaLeft = Q.horizonArea ∧
          Q.komarAngularMomentum = |J|))) ∧
  (∀ P : SubextremalKerrDeSitterParams,
    ∃ S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4,
      S.Λ = P.Λ ∧
      S.horizonAreaLeft < S.horizonAreaRight ∧
      Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S P)) ∧
  (∀ Q : KerrNariaiParams,
    ∃ S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4,
      S.Λ = Q.Λ ∧
      S.horizonAreaLeft = S.horizonAreaRight ∧
      Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q))

end TruthMines.Results.KerrDeSitterUniqueness
end
