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
# Frozen 4D Circular Stationary Axisymmetric Flagship Definitions (`d09765d294`)

Contains verbatim the intrinsic 4D circular stationary axisymmetric cosmological-vacuum
(`Ric(g) = Λ g`, `Λ > 0`) definitions, subextremal Boyer–Lindquist Kerr–de Sitter and
rotating/static Kerr–Nariai target metric families, and `(t, φ)`-equivariant 4D Lorentzian
isometry structures from the 2-vendor-reviewed flagship `Statement.lean` (`d09765d294`),
enabling zero-overlap modular proof construction across `D1`–`D6`.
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
lines `y = 0, π`. Combined with `Ric(g) = Λ g`, this parity forces constant horizon angular
velocity (`∂_y drag = 0` on `x = 0, π`) and constant horizon surface gravity (Zeroth Law),
yielding smooth bifurcate Kruskal-wedge and `2π`-periodic Cartesian polar-axis extensions. -/
def IsReflectedEven2D (f : OrbitPt → ℝ) : Prop :=
  ∀ x y : ℝ,
    f (-x, y) = f (x, y) ∧
    f (2 * Real.pi - x, y) = f (x, y) ∧
    f (x, -y) = f (x, y) ∧
    f (x, 2 * Real.pi - y) = f (x, y)

/-- Full 4D circular Lorentzian metric on `ℝ⁴` assembled from conformal orbit-rectangle modulus
`μ` and profile functions `(u₀, v₀, a, drag)` (`U = sin x · u₀`, `V = sin y · v₀`). -/
def conformalCircularMetric4
    (μ : ℝ) (u₀ v₀ a drag : OrbitPt → ℝ) : Sym2Field4 :=
  fun q =>
    let p : OrbitPt := (q 2, q 3)
    let U := Real.sin p.1 * u₀ p
    let V := Real.sin p.2 * v₀ p
    circularMetricSqMat4 (U ^ 2) (V ^ 2) (drag p)
      (Real.exp (2 * a p) * μ ^ 2) (Real.exp (2 * a p))

/-- Smooth (`C^∞`, non-analytic) 4D circular stationary axisymmetric cosmological-vacuum
(`Ric(g) = Λ g`, `Λ > 0`) exterior spacetime in a conformal orbit-rectangle chart `D = [0, π]²`
(`μ > 0`) between two non-degenerate Killing horizons (`x = 0` and `x = π`) and two strut-free
`2π`-periodic polar rotation axes (`y = 0` and `y = π`).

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
    let g := conformalCircularMetric4 μ u₀ v₀ a drag
    ∀ q ∈ exteriorRectDomain4, ∀ α β : Fin 4, ricci4 g q α β = Λ * g q α β

namespace TwoHorizonStationaryAxisymmetricDeSitterSpacetime4

/-- Stationary ZAMO lapse profile `U(x, y) = sin x · u₀(x, y)`. -/
def U (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4) (p : OrbitPt) : ℝ :=
  Real.sin p.1 * S.u₀ p

/-- Axial Killing radius `V(x, y) = √(g(∂_φ, ∂_φ)) = sin y · v₀(x, y)`. -/
def V (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4) (p : OrbitPt) : ℝ :=
  Real.sin p.2 * S.v₀ p

/-- Full 4D circular Lorentzian metric `g` of `S` on `ℝ⁴` (definitionally identical to the metric
in `S.einstein_de_sitter`). -/
abbrev metric4 (S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4) : Sym2Field4 :=
  conformalCircularMetric4 S.μ S.u₀ S.v₀ S.a S.drag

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


end TruthMines.Results.KerrDeSitterUniqueness
end
