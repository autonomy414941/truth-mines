/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvature
public import TruthMines.Core.Geometry.Lorentzian.CoordinatePullback

/-!
# Smooth (`C^∞`) Diophantine-Free 5D Hawking Local Rigidity at Mean-Degenerate Vacuum Horizons

Formal specification on `ℝ⁵` (`Vec5 := EuclideanSpace ℝ (Fin 5)`) of smooth (`C^∞`, non-analytic),
Diophantine-free 5-dimensional Hawking local rigidity at a rotating mean-degenerate (`⟨κ⟩ = 0`)
pure-vacuum (`Ric(g) = 0`, `Λ = 0`) horizon collar covering both `S³` (Myers–Perry) and
`S¹ × S²` (Emparan–Reall / Pomeransky–Sen'kov black ring) horizon cross-section topologies:

* Exact 5D Lorentzian signature `(1, 4) = (-, +, +, +, +)` metrics (`IsLorentzianMatrix5`,
  `IsLorentzianMetric5`), Levi-Civita connection (`christoffel5`), Riemann and Ricci curvature
  (`riemann5`, `ricci5`), directional covariant derivatives (`covDerivVec10_5`,
  `covDerivAlongVec5`, `covDerivVec5`), Lie brackets (`lieBracket5`), metric Lie derivatives
  (`lieDerivMetric5`), Killing vector fields (`IsKillingField5`), and the exact `C^∞` 5D
  pure-vacuum Einstein equations `Ric(g) = 0` (`SatisfiesEinsteinVacuum5`), all specializing
  `TruthMines.Core.Geometry.Lorentzian.Coordinate` directly.
* Degenerate (`κ = 0`) 5D Killing horizons (`IsDegenerateKillingHorizon5`) and smooth effective
  `2π`-periodic `U(1)` Killing flows (`IsEffectivePeriodicKillingFlow5`).
* Unified smooth `SO(2) × SO(2)`-equivariant compact 3-dimensional tubular horizon cross-section
  shells in `ℝ⁴` (`CompactT2HorizonShell3`), encompassing both `S³ ⊂ ℝ⁴` and `S¹ × S² ⊂ ℝ⁴`.
* Smooth 5D stationary Gaussian-null horizon collar data (`FiveDimDegenerateHorizonCollarData`)
  following S. Hollands and A. Ishibashi (*Commun. Math. Phys.* **291** (2009), 443–471,
  `arXiv:0809.2659`, §2 eqs. (5)–(10) and §4 eqs. (82)–(87)), M. Dunajski and J. Lucietti
  (`arXiv:2307.02155`), and A. Colling (`arXiv:2512.10200v2`), imposing **no** real analyticity
  (`C^ω`), **no** Diophantine condition on `(Ω₁, Ω₂) ∈ ℝ² \ {(0, 0)}` (allowing arbitrary
  transcendental Liouville ratios as well as rational resonances), **no** cosmological `Λ > 0`
  spacelike-graph condition, and **no** off-horizon Killing assumption on `K`, `Z₁`, or `Z₂`.
* Headline specification `Claim.smooth_five_dim_degenerate_hawking_rigidity`: establishes for every
  `(Ω₁, Ω₂) ∈ ℝ² \ {(0, 0)}` (without real analyticity or any Diophantine condition):
  (1) off-horizon extension of the horizon null generator `K = horizonNullGen5` as a smooth Killing
      field making `(U, S.horizonSet5)` a degenerate (`κ = 0`) Killing horizon,
  (2) universal off-horizon existence of at least one smooth effective `2π`-periodic `U(1)` Killing
      flow `(Z, ΦZ)` on `U` commuting with `(T, ΦT)` and `K`,
  (3) in the rank-1 rational-resonance regime `¬ (Ω₁ ≠ 0 ∧ Irrational (Ω₂ / Ω₁))` (`Ω₁ = 0` or
      `Ω₂ / Ω₁ ∈ ℚ`), exact single-`U(1)` decomposition `K = T - ω₀ • Z` (`ω₀ ≠ 0`) with `(Z, ΦZ)`
      an effective `2π`-periodic `U(1)` Killing flow, and
  (4) in the rank-2 irrational regime `Ω₁ ≠ 0 ∧ Irrational (Ω₂ / Ω₁)` (including arbitrary
      transcendental Liouville ratios), full `T²` enhancement where **both** `(Z₁, rotT2_5 · 0)` and
      `(Z₂, rotT2_5 0 ·)` are smooth effective `2π`-periodic `U(1)` Killing flows on `U` commuting
      with `(T, ΦT)` and `K = T - Ω₁ • Z₁ - Ω₂ • Z₂`.
-/

@[expose] public section

noncomputable section

open Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Ambient 5D, 4D, and 3D Euclidean coordinate spaces -/

/-- Five-dimensional spacetime coordinate space `ℝ⁵ = ℝ_u × ℝ⁴_X`. -/
abbrev Vec5 : Type := EuclideanSpace ℝ (Fin 5)

/-- Four-dimensional spatial shell ambient space `ℝ⁴_X`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Three-dimensional cross-section chart space `ℝ³_{(y, θ₁, θ₂)}`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Standard `μ`-th coordinate basis vector `e_μ` in `ℝ⁵`. -/
def basisVec5 (μ : Fin 5) : Vec5 :=
  EuclideanSpace.single μ (1 : ℝ)

/-- Standard `i`-th coordinate basis vector `e_i` in `ℝ⁴`. -/
def basisVec4 (i : Fin 4) : Vec4 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Standard `a`-th coordinate basis vector `e_a` in `ℝ³`. -/
def basisVec3 (a : Fin 3) : Vec3 :=
  EuclideanSpace.single a (1 : ℝ)

/-- Continuous linear projection `π_μ : ℝ⁵ →L[ℝ] ℝ`. -/
def proj5CLM (μ : Fin 5) : Vec5 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) μ

/-- Explicit constructor `(x₀, x₁, x₂, x₃, x₄) ∈ ℝ⁵`. -/
def mkVec5 (x₀ x₁ x₂ x₃ x₄ : ℝ) : Vec5 :=
  (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![x₀, x₁, x₂, x₃, x₄]

/-- Explicit constructor `(X₀, X₁, X₂, X₃) ∈ ℝ⁴`. -/
def mkVec4 (X₀ X₁ X₂ X₃ : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![X₀, X₁, X₂, X₃]

/-- Explicit constructor `(y, θ₁, θ₂) ∈ ℝ³`. -/
def mkVec3 (y θ₁ θ₂ : ℝ) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![y, θ₁, θ₂]

/-- Spatial projection `proj4 (u, X₀, X₁, X₂, X₃) = (X₀, X₁, X₂, X₃) ∈ ℝ⁴`. -/
def proj4 (x : Vec5) : Vec4 :=
  mkVec4 (x 1) (x 2) (x 3) (x 4)

/-- Embedding `(u, X) ↦ (u, X₀, X₁, X₂, X₃) ∈ ℝ⁵`. -/
def embed4_5 (u : ℝ) (X : Vec4) : Vec5 :=
  mkVec5 u (X 0) (X 1) (X 2) (X 3)

/-- `μ`-th coordinate partial derivative `∂_μ f (x)` on `ℝ⁵` via `Coordinate.partialAlong`. -/
def pderiv5 (μ : Fin 5) (f : Vec5 → ℝ) (x : Vec5) : ℝ :=
  Coordinate.partialAlong basisVec5 μ f x

/-- `i`-th coordinate partial derivative `∂_i f (X)` on `ℝ⁴` via `Coordinate.partialAlong`. -/
def pderiv4 (i : Fin 4) (f : Vec4 → ℝ) (X : Vec4) : ℝ :=
  Coordinate.partialAlong basisVec4 i f X

/-- `a`-th coordinate partial derivative `∂_a f (z)` on `ℝ³` via `Coordinate.partialAlong`. -/
def pderiv3 (a : Fin 3) (f : Vec3 → ℝ) (z : Vec3) : ℝ :=
  Coordinate.partialAlong basisVec3 a f z

/-- Covariant `(0, 2)` tensor field on `ℝ⁵` represented by its `5 × 5` matrix components. -/
abbrev Sym2Field5 : Type := Vec5 → Matrix (Fin 5) (Fin 5) ℝ

/-- Smooth vector field on `ℝ⁵`. -/
abbrev VecField5 : Type := Vec5 → Vec5

/-- Bilinear form `u^μ M_{μν} v^ν` associated to a `5 × 5` matrix `M` on `ℝ⁵`. -/
def bilinForm5 (M : Matrix (Fin 5) (Fin 5) ℝ) (u v : Vec5) : ℝ :=
  ∑ μ : Fin 5, ∑ ν : Fin 5, M μ ν * u μ * v ν

/-- Quadratic form `v^μ M_{μν} v^ν` associated to a `5 × 5` matrix `M` on `ℝ⁵`. -/
def quadForm5 (M : Matrix (Fin 5) (Fin 5) ℝ) (v : Vec5) : ℝ :=
  bilinForm5 M v v

/-! ### 2. 5D Lorentzian Einstein vacuum equations, connections, and Killing horizons -/

/-- Exact 5D Lorentzian metric condition of signature `(-, +, +, +, +) = (1, 4)`:
`M` is symmetric with `det M < 0`, admits a timelike vector `t`, and is strictly positive-definite
on a 4D spacelike subspace `span{e₁, e₂, e₃, e₄}` (ruling out signatures `(3, 2)` and `(5, 0)` by
Sylvester's law of inertia). -/
structure IsLorentzianMatrix5 (M : Matrix (Fin 5) (Fin 5) ℝ) : Prop where
  isSymm : M.IsSymm
  det_neg : M.det < 0
  timelike_exists : ∃ t : Vec5, quadForm5 M t < 0
  spacelike4_exists : ∃ e : Fin 4 → Vec5,
    ∀ c : Fin 4 → ℝ, (∃ i : Fin 4, c i ≠ 0) →
      0 < quadForm5 M (∑ i : Fin 4, c i • e i)

/-- Pointwise 5D Lorentzian metric of signature `(-, +, +, +, +)` on `Ω ⊆ ℝ⁵`. -/
def IsLorentzianMetric5 (g : Sym2Field5) (Ω : Set Vec5) : Prop :=
  ∀ x ∈ Ω, IsLorentzianMatrix5 (g x)

/-- Levi-Civita Christoffel symbols `Γ^σ_{μν}(x)` of a 5D metric `g`. -/
def christoffel5 (g : Sym2Field5) (x : Vec5) (σ μ ν : Fin 5) : ℝ :=
  Coordinate.christoffel pderiv5 g x σ μ ν

/-- Riemann curvature tensor `R^σ_{ρμν}(x)` of a 5D metric `g`. -/
def riemann5 (g : Sym2Field5) (x : Vec5) (σ ρ μ ν : Fin 5) : ℝ :=
  Coordinate.riemann pderiv5 (christoffel5 g) x σ ρ μ ν

/-- Ricci curvature tensor `Ric_{μν}(x) = R^σ_{μσν}(x)` of a 5D metric `g`. -/
def ricci5 (g : Sym2Field5) (x : Vec5) (μ ν : Fin 5) : ℝ :=
  Coordinate.ricci (riemann5 g) x μ ν

/-- Intrinsic 3D Christoffel symbols `Γ^c_{ab}(z)` of a 3-metric `γ` on `ℝ³`. -/
def christoffel3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ) (z : Vec3) (c a b : Fin 3) : ℝ :=
  Coordinate.christoffel pderiv3 γ z c a b

/-- Intrinsic 3D Riemann curvature `R^c_{dab}(z)` of a 3-metric `γ` on `ℝ³`. -/
def riemann3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ) (z : Vec3) (c d a b : Fin 3) : ℝ :=
  Coordinate.riemann pderiv3 (christoffel3 γ) z c d a b

/-- Intrinsic 3D Ricci curvature `Ric^{(γ)}_{ab}(z)` of a 3-metric `γ` on `ℝ³`. -/
def ricci3 (γ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ) (z : Vec3) (a b : Fin 3) : ℝ :=
  Coordinate.ricci (riemann3 γ) z a b

/-- Exact `C^∞` 5D pure-vacuum (`Λ = 0`) Einstein equations `Ric(g) = 0` on an open domain
`Ω ⊆ ℝ⁵`. -/
structure SatisfiesEinsteinVacuum5 (g : Sym2Field5) (Ω : Set Vec5) : Prop where
  isOpen_domain : IsOpen Ω
  smooth : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω
  lorentzian : IsLorentzianMetric5 g Ω
  ricci_zero : ∀ x ∈ Ω, ∀ μ ν : Fin 5, ricci5 g x μ ν = 0

/-- Component `(∇_α X)^μ(x)` of the coordinate covariant derivative of a vector field on `ℝ⁵`. -/
def covDerivVec10_5 (g : Sym2Field5) (X : VecField5) (x : Vec5) (α μ : Fin 5) : ℝ :=
  Coordinate.covariant pderiv5 (christoffel5 g) (fun y i => X y i) x α μ

/-- Directional Levi-Civita covariant derivative `(∇_v Y)(x)` of `Y` along `v ∈ ℝ⁵` at `x`. -/
def covDerivAlongVec5 (g : Sym2Field5) (v : Vec5) (Y : VecField5) (x : Vec5) : Vec5 :=
  (WithLp.equiv 2 (Fin 5 → ℝ)).symm fun σ =>
    ∑ μ : Fin 5, v μ * covDerivVec10_5 g Y x μ σ

/-- Levi-Civita covariant derivative `(∇_X Y)(x)` of `Y` along `X`. -/
def covDerivVec5 (g : Sym2Field5) (X Y : VecField5) (x : Vec5) : Vec5 :=
  covDerivAlongVec5 g (X x) Y x

/-- Lie bracket `[X, Y](x)` of two vector fields on `ℝ⁵`. -/
def lieBracket5 (X Y : VecField5) (x : Vec5) : Vec5 :=
  (WithLp.equiv 2 (Fin 5 → ℝ)).symm fun σ =>
    ∑ μ : Fin 5,
      (X x μ * pderiv5 μ (fun z => Y z σ) x - Y x μ * pderiv5 μ (fun z => X z σ) x)

/-- Lie derivative `(ℒ_K g)_{μν}(x) = K^σ ∂_σ g_{μν} + g_{σν} ∂_μ K^σ + g_{μσ} ∂_ν K^σ`. -/
def lieDerivMetric5 (K : VecField5) (g : Sym2Field5) (x : Vec5) (μ ν : Fin 5) : ℝ :=
  (∑ σ : Fin 5, K x σ * pderiv5 σ (fun z => g z μ ν) x) +
  (∑ σ : Fin 5, g x σ ν * pderiv5 μ (fun z => K z σ) x) +
  (∑ σ : Fin 5, g x μ σ * pderiv5 ν (fun z => K z σ) x)

/-- `K` is a Killing vector field of `g` on `Ω` (`ℒ_K g = 0`). -/
def IsKillingField5 (K : VecField5) (g : Sym2Field5) (Ω : Set Vec5) : Prop :=
  ∀ x ∈ Ω, ∀ μ ν : Fin 5, lieDerivMetric5 K g x μ ν = 0

/-- `5 × 5` Jacobian matrix `J_{m, a}(x) = ∂_a Φ^m(x)` via `Coordinate.jacobian`. -/
def jacobianMat5 (Φ : Vec5 → Vec5) (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  Coordinate.jacobian basisVec5 proj5CLM Φ x

/-- Covariant `(0, 2)` tensor pullback `(Φ^* T)(x) = J(x)ᵀ T(Φ(x)) J(x)`. -/
def pullbackSym2_5 (Φ : Vec5 → Vec5) (T : Sym2Field5) : Sym2Field5 :=
  fun x => (jacobianMat5 Φ x).transpose * T (Φ x) * jacobianMat5 Φ x

/-- Scalar Killing norm `N_K(x) = g_x(K(x), K(x))` of a vector field `K`. -/
def killingNorm5 (K : VecField5) (g : Sym2Field5) (x : Vec5) : ℝ :=
  quadForm5 (g x) (K x)

/-- Lorentzian squared gradient norm `|∇f|_g²(x) = g^{μν}(x) ∂_μ f(x) ∂_ν f(x)`. -/
def gradNormSq5 (g : Sym2Field5) (f : Vec5 → ℝ) (x : Vec5) : ℝ :=
  ∑ μ : Fin 5, ∑ ν : Fin 5, (g x)⁻¹ μ ν * pderiv5 μ f x * pderiv5 ν f x

/-- A smooth embedded 4D null hypersurface `H ⊆ U` in 5D spacetime is a degenerate (`κ = 0`)
Killing horizon of `(g, K)` on `U` with affinely geodesic null generators (`∇_K K|_H = 0`). -/
structure IsDegenerateKillingHorizon5
    (g : Sym2Field5) (K : VecField5) (U H : Set Vec5) : Prop where
  isOpen_domain : IsOpen U
  subset_domain : H ⊆ U
  nonempty_horizon : H.Nonempty
  embedded_null_hypersurface :
    ∃ f : Vec5 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      H = {x ∈ U | f x = 0} ∧
      (∀ x ∈ H, ∃ μ : Fin 5, pderiv5 μ f x ≠ 0) ∧
      (∀ x ∈ H, gradNormSq5 g f x = 0) ∧
      (∀ x ∈ H, ∃ c : ℝ, c ≠ 0 ∧
        ∀ ν : Fin 5, (∑ μ : Fin 5, g x μ ν * K x μ) = c * pderiv5 ν f x)
  smooth_K : ContDiffOn ℝ (⊤ : ℕ∞) K U
  killing_K : IsKillingField5 K g U
  generator_nonvanishing : ∀ x ∈ H, K x ≠ 0
  null_on_horizon : ∀ x ∈ H, killingNorm5 K g x = 0
  zero_surface_gravity : ∀ x ∈ H, ∀ μ : Fin 5, pderiv5 μ (killingNorm5 K g) x = 0
  affinely_geodesic : ∀ x ∈ H, covDerivVec5 g K K x = 0

/-- Smooth effective `2π`-periodic `U(1)` Killing flow `(ΦZ, Z)` on `U ⊆ ℝ⁵` commuting with
`(ΦT, T)` and preserving `H ⊆ U` with minimal period `2π`. -/
structure IsEffectivePeriodicKillingFlow5
    (g : Sym2Field5) (T : VecField5) (ΦT : ℝ → Vec5 → Vec5)
    (Z : VecField5) (ΦZ : ℝ → Vec5 → Vec5) (U H : Set Vec5) : Prop where
  isOpen_domain : IsOpen U
  horizon_subset : H ⊆ U
  stationary_invariant : ∀ s : ℝ, MapsTo (ΦT s) U U
  smooth_Z : ContDiffOn ℝ (⊤ : ℕ∞) Z U
  killing_Z : IsKillingField5 Z g U
  smooth_flow_Z : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) (Set.univ ×ˢ U)
  flow_mapsTo : ∀ θ : ℝ, MapsTo (ΦZ θ) U U
  horizon_mapsTo : ∀ θ : ℝ, MapsTo (ΦZ θ) H H
  flow_zero : ∀ x ∈ U, ΦZ 0 x = x
  flow_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x)
  flow_period_two_pi : ∀ x ∈ U, ΦZ (2 * Real.pi) x = x
  flow_effective_on_horizon :
    ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ H, ΦZ θ x ≠ x
  flow_isometry : ∀ θ : ℝ, ∀ x ∈ U, pullbackSym2_5 (ΦZ θ) g x = g x
  flow_generator : ∀ x ∈ U, ∀ σ : Fin 5, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0
  commutes_with_T : ∀ x ∈ U, lieBracket5 T Z x = 0
  flows_commute : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x)

/-! ### 3. Canonical `SO(2) × SO(2)` action and unified `S³` / `S¹ × S²` tubular shells -/

/-- Orthogonal `SO(2) × SO(2)` action on `ℝ⁴` rotating `(X₀, X₁)` by `θ₁` and `(X₂, X₃)` by `θ₂`. -/
def rotT2_4 (θ₁ θ₂ : ℝ) (X : Vec4) : Vec4 :=
  mkVec4 (Real.cos θ₁ * X 0 - Real.sin θ₁ * X 1)
         (Real.sin θ₁ * X 0 + Real.cos θ₁ * X 1)
         (Real.cos θ₂ * X 2 - Real.sin θ₂ * X 3)
         (Real.sin θ₂ * X 2 + Real.cos θ₂ * X 3)

/-- Spatial `SO(2) × SO(2)` rotation on `ℝ⁵ = ℝ_u × ℝ⁴_X` fixing `x₀ = u`. -/
def rotT2_5 (θ₁ θ₂ : ℝ) (x : Vec5) : Vec5 :=
  embed4_5 (x 0) (rotT2_4 θ₁ θ₂ (proj4 x))

/-- First `2π`-periodic `U(1)` generator `Z₁(x) = (0, -x₂, x₁, 0, 0)` on `ℝ⁵`. -/
def torusGen1_5 (x : Vec5) : Vec5 :=
  mkVec5 0 (-x 2) (x 1) 0 0

/-- Second `2π`-periodic `U(1)` generator `Z₂(x) = (0, 0, 0, -x₄, x₃)` on `ℝ⁵`. -/
def torusGen2_5 (x : Vec5) : Vec5 :=
  mkVec5 0 0 0 (-x 4) (x 3)

/-- Horizon null-generator candidate `K(x) = ∂_u = (1, 0, 0, 0, 0)` on `ℝ⁵`. -/
def horizonNullGen5 (_x : Vec5) : Vec5 :=
  basisVec5 0

/-- Stationary Killing generator `T(x) = ∂_u + Ω₁ Z₁(x) + Ω₂ Z₂(x)` in Gaussian-null coordinates
(Hollands–Ishibashi `arXiv:0809.2659`, §2 eq. (10) and §4 eq. (82)). -/
def stationaryGen5 (Ω₁ Ω₂ : ℝ) (x : Vec5) : Vec5 :=
  horizonNullGen5 x + Ω₁ • torusGen1_5 x + Ω₂ • torusGen2_5 x

/-- Global `C^∞` flow `ΦT_s(u, X) = (u + s, rotT2_4 (s Ω₁) (s Ω₂) X)` of `stationaryGen5 Ω₁ Ω₂`. -/
def stationaryFlow5 (Ω₁ Ω₂ s : ℝ) (x : Vec5) : Vec5 :=
  embed4_5 (x 0 + s) (rotT2_4 (s * Ω₁) (s * Ω₂) (proj4 x))

/-- Smooth `SO(2) × SO(2)`-equivariant compact 3-dimensional tubular horizon cross-section shell in
`ℝ⁴`, unifying both `S³ ⊂ ℝ⁴` (5D Myers–Perry) and `S¹ × S² ⊂ ℝ⁴` (5D black rings / black strings):
* `U_shell ⊆ ℝ⁴` is an open `rotT2_4`-invariant tubular neighborhood of the compact connected
  3-manifold `Σ³ = {X ∈ U_shell | r_fn X = 0}` cut out by a smooth eikonal signed-distance function
  `r_fn : ℝ⁴ → ℝ` (`‖∇r_fn(X)‖² = 1` on `U_shell`, `|r_fn(X)| < r₀`).
* Normal rays `r ↦ q + r • ∇r_fn(q)` map `(-r₀, r₀) × Σ³` onto `U_shell` with
  `r_fn(q + r • ∇r_fn(q)) = r`.
* `chart : ℝ → ℝ → ℝ → Vec4` parameterizes `Σ³` over `[-1, 1] × [0, 2π] × [0, 2π]` equivariantly
  with respect to `rotT2_4`, smoothly on the open belt `(-1, 1) × ℝ × ℝ`, with positive continuous
  Euclidean surface-area density `surfJac : ℝ → ℝ` (`dμ_{Σ³, Euclid} = surfJac(y) dy dθ₁ dθ₂`,
  e.g. `surfJac(y) = 1/4` on `S³` and `surfJac(y) = 3 + y` on `S¹(3) × S²(1)`). -/
structure CompactT2HorizonShell3 where
  U_shell : Set Vec4
  r₀ : ℝ
  c_mer : ℝ
  r_fn : Vec4 → ℝ
  y_fn : Vec4 → ℝ
  chart : ℝ → ℝ → ℝ → Vec4
  meridianArc : ℝ → Vec4
  surfJac : ℝ → ℝ
  isOpen_shell : IsOpen U_shell
  hr₀ : 0 < r₀
  hc_mer : 0 < c_mer
  smooth_r : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U_shell
  smooth_y : ContDiffOn ℝ (⊤ : ℕ∞) y_fn U_shell
  r_bounds : ∀ X ∈ U_shell, |r_fn X| < r₀
  y_bounds : ∀ X ∈ U_shell, y_fn X ∈ Icc (-1 : ℝ) 1
  rot_invariant_shell : ∀ ψ₁ ψ₂ : ℝ, MapsTo (rotT2_4 ψ₁ ψ₂) U_shell U_shell
  rot_invariant_r : ∀ ψ₁ ψ₂ : ℝ, ∀ X ∈ U_shell, r_fn (rotT2_4 ψ₁ ψ₂ X) = r_fn X
  rot_invariant_y : ∀ ψ₁ ψ₂ : ℝ, ∀ X ∈ U_shell, y_fn (rotT2_4 ψ₁ ψ₂ X) = y_fn X
  eikonal_unit_grad : ∀ X ∈ U_shell, ∑ i : Fin 4, (pderiv4 i r_fn X) ^ 2 = 1
  ray_mem : ∀ q ∈ U_shell, r_fn q = 0 → ∀ r ∈ Ioo (-r₀) r₀,
    (q + r • ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i r_fn q)) ∈ U_shell
  ray_r_fn : ∀ q ∈ U_shell, r_fn q = 0 → ∀ r ∈ Ioo (-r₀) r₀,
    r_fn (q + r • ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i r_fn q)) = r
  ray_y_fn : ∀ q ∈ U_shell, r_fn q = 0 → ∀ r ∈ Ioo (-r₀) r₀,
    y_fn (q + r • ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i r_fn q)) = y_fn q
  retract_mem : ∀ X ∈ U_shell,
    (X - (r_fn X) • ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i r_fn X)) ∈ U_shell ∧
    r_fn (X - (r_fn X) • ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i r_fn X)) = 0
  retract_ray_eq : ∀ X ∈ U_shell,
    let q := X - (r_fn X) • ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i r_fn X)
    q + (r_fn X) • ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i r_fn q) = X
  cont_chart : Continuous fun p : ℝ × ℝ × ℝ => chart p.1 p.2.1 p.2.2
  smooth_chart_belt : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun z : Vec3 => chart (z 0) (z 1) (z 2))
    {z : Vec3 | z 0 ∈ Ioo (-1 : ℝ) 1}
  chart_mem_section : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ θ₁ θ₂ : ℝ,
    chart y θ₁ θ₂ ∈ U_shell ∧ r_fn (chart y θ₁ θ₂) = 0
  chart_y_fn : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ θ₁ θ₂ : ℝ, y_fn (chart y θ₁ θ₂) = y
  chart_surj_section : ∀ q ∈ U_shell, r_fn q = 0 →
    ∃ y ∈ Icc (-1 : ℝ) 1, ∃ θ₁ ∈ Icc (0 : ℝ) (2 * Real.pi), ∃ θ₂ ∈ Icc (0 : ℝ) (2 * Real.pi),
      chart y θ₁ θ₂ = q
  chart_equivariant : ∀ y θ₁ θ₂ ψ₁ ψ₂ : ℝ,
    rotT2_4 ψ₁ ψ₂ (chart y θ₁ θ₂) = chart y (θ₁ + ψ₁) (θ₂ + ψ₂)
  gradY_norm_sq : ∀ q ∈ U_shell, r_fn q = 0 →
    ∑ i : Fin 4, (pderiv4 i y_fn q) ^ 2 = c_mer * (1 - (y_fn q) ^ 2)
  chartDy_eq_gradY : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ θ₁ θ₂ : ℝ,
    ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 0 (fun z => chart (z 0) (z 1) (z 2) i) (mkVec3 y θ₁ θ₂)) =
    (1 / (c_mer * (1 - y ^ 2))) •
      ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i y_fn (chart y θ₁ θ₂))
  smooth_meridianArc : ContDiff ℝ (⊤ : ℕ∞) meridianArc
  meridianArc_eq_chart : ∀ α ∈ Icc (0 : ℝ) Real.pi,
    meridianArc α = chart (Real.cos α) 0 0
  meridianArc_even_zero : ∀ α : ℝ,
    meridianArc (-α) = rotT2_4 0 Real.pi (meridianArc α)
  meridianArc_even_pi : ∃ ψ₁ ψ₂ : ℝ, ∀ α : ℝ,
    meridianArc (2 * Real.pi - α) = rotT2_4 ψ₁ ψ₂ (meridianArc α)
  cont_surfJac : Continuous surfJac
  surfJac_pos : ∀ y ∈ Icc (-1 : ℝ) 1, 0 < surfJac y
  surfJac_belt_eq : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ θ₁ θ₂ : ℝ,
    let dy := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 0 (fun z => chart (z 0) (z 1) (z 2) i) (mkVec3 y θ₁ θ₂)
    let d1 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 1 (fun z => chart (z 0) (z 1) (z 2) i) (mkVec3 y θ₁ θ₂)
    let d2 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 2 (fun z => chart (z 0) (z 1) (z 2) i) (mkVec3 y θ₁ θ₂)
    let EMat : Matrix (Fin 3) (Fin 3) ℝ := fun a b =>
      @inner ℝ Vec4 _ (![dy, d1, d2] a) (![dy, d1, d2] b)
    EMat.det = (surfJac y) ^ 2
  principal_orbit_exists : ∃ q ∈ U_shell,
    r_fn q = 0 ∧ 0 < (q 0) ^ 2 + (q 1) ^ 2 ∧ 0 < (q 2) ^ 2 + (q 3) ^ 2

namespace CompactT2HorizonShell3

/-- 5D spacetime horizon collar domain `Ω = ℝ_u × U_shell ⊆ ℝ⁵`. -/
def collarDomain5 (S : CompactT2HorizonShell3) : Set Vec5 :=
  {x : Vec5 | proj4 x ∈ S.U_shell}

/-- 4D null horizon hypersurface `H = {x ∈ Ω | r_fn (proj4 x) = 0} ⊆ ℝ⁵`. -/
def horizonSet5 (S : CompactT2HorizonShell3) : Set Vec5 :=
  {x : Vec5 | proj4 x ∈ S.U_shell ∧ S.r_fn (proj4 x) = 0}

/-- 3D compact horizon cross-section `Σ³ = {q ∈ U_shell | r_fn q = 0} ⊆ ℝ⁴`. -/
def crossSectionSet3 (S : CompactT2HorizonShell3) : Set Vec4 :=
  {q : Vec4 | q ∈ S.U_shell ∧ S.r_fn q = 0}

/-- Euclidean unit normal `∇r_fn(X) ∈ ℝ⁴` to the level sets of `r_fn`. -/
def gradR4 (S : CompactT2HorizonShell3) (X : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => pderiv4 i S.r_fn X

/-- Transverse spatial radial vector field `L₀(x) = (0, ∇r_fn(proj4 x)) ∈ ℝ⁵`. -/
def radialDir5 (S : CompactT2HorizonShell3) (x : Vec5) : Vec5 :=
  embed4_5 0 (S.gradR4 (proj4 x))

/-- Orthogonal projection `P_X(w) = w - ⟨∇r_fn(X), w⟩ ∇r_fn(X)` onto `T_X Σ_r ⊂ ℝ⁴`. -/
def tangentProj4 (S : CompactT2HorizonShell3) (X w : Vec4) : Vec4 :=
  w - (@inner ℝ Vec4 _ (S.gradR4 X) w) • S.gradR4 X

/-- Globally smooth, pole-free `4 × 4` augmented intrinsic Gram matrix
`G_x(i, j) = ν_i(X) ν_j(X) + g_x(P_X e_i, P_X e_j)` on `ℝ⁴ = ℝ ν(X) ⊕ T_X Σ_r`. -/
def sectionGramMat4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec5) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let X := proj4 x
  let ν := S.gradR4 X
  fun i j =>
    ν i * ν j +
      bilinForm5 (g x)
        (embed4_5 0 (S.tangentProj4 X (basisVec4 i)))
        (embed4_5 0 (S.tangentProj4 X (basisVec4 j)))

/-- Pole-free Riemannian volume-density ratio `√(det G_x) = dμ_γ / dμ_{Σ³, Euclid}`. -/
def sectionVolDensity4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec5) : ℝ :=
  Real.sqrt (S.sectionGramMat4 g x).det

/-- Induced `3 × 3` chart metric `γ_{ab}(y, θ₁, θ₂)` of `Σ³` at `u = 0` on the open belt
`y ∈ (-1, 1)`. -/
def sectionChartMetric3 (S : CompactT2HorizonShell3) (g : Sym2Field5) (z : Vec3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let q := S.chart (z 0) (z 1) (z 2)
  let V : Fin 3 → Vec5 := fun a =>
    embed4_5 0 ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 a (fun w => S.chart (w 0) (w 1) (w 2) i) z)
  fun a b => bilinForm5 (g (embed4_5 0 q)) (V a) (V b)

/-- Meridian tangent vector `∂_y chart(y, θ₁, θ₂) ∈ ℝ⁴` on the open belt `y ∈ (-1, 1)`. -/
def chartDy (S : CompactT2HorizonShell3) (y θ₁ θ₂ : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
    pderiv3 0 (fun z => S.chart (z 0) (z 1) (z 2) i) (mkVec3 y θ₁ θ₂)

/-- Slicing-normalized horizon surface gravity `α(x) = -(1 / 2) L₀(g_{00})(x)` on `H`
(`∇_K K|_H = α K|_H` in Gaussian-null gauge `g(L₀, V) = V_0`, Hollands–Ishibashi
`arXiv:0809.2659`, §2 eq. (5)). -/
def horizonSurfaceGravity5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec5) : ℝ :=
  -(1 / 2 : ℝ) * ∑ μ : Fin 5, S.radialDir5 x μ * pderiv5 μ (fun z => g z 0 0) x

/-- Horizon twist `1`-form pairing `β_x(V) = - L₀(g(K, V))(x)` (`g_{uA} = -r β_A + O(r²)` in
Hollands–Ishibashi `arXiv:0809.2659`, §2 eq. (5)). -/
def horizonTwistForm5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x V : Vec5) : ℝ :=
  - ∑ μ : Fin 5, S.radialDir5 x μ * pderiv5 μ (fun z => bilinForm5 (g z) (horizonNullGen5 z) V) x

/-- Intrinsic Riemannian surface integral `∫_{Σ³} α dμ_γ` of the horizon surface gravity over
`{u = 0} × Σ³` (numerator of mean surface gravity `⟨κ⟩ = (1 / Vol(Σ³)) ∫_{Σ³} α dμ_γ`). -/
def totalSurfaceGravityIntegral5 (S : CompactT2HorizonShell3) (g : Sym2Field5) : ℝ :=
  ∫ y in (-1 : ℝ)..1,
    ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        S.horizonSurfaceGravity5 g (embed4_5 0 (S.chart y θ₁ θ₂)) *
          S.sectionVolDensity4 g (embed4_5 0 (S.chart y θ₁ θ₂)) *
          S.surfJac y

end CompactT2HorizonShell3

/-! ### 4. Entry data and headline claim for 5D smooth degenerate Hawking local rigidity -/

/-- Entry hypotheses for a smooth (`C^∞`) 5D stationary pure-vacuum rotating mean-degenerate
Gaussian-null horizon collar `(S.collarDomain5, g)` with compact 3D cross-section `S.crossSectionSet3`
(`S³` or `S¹ × S²`):
* `SatisfiesEinsteinVacuum5 g S.collarDomain5` (`C^∞`, signature `(1, 4)`, `Ric(g) = 0`),
* arbitrary nonzero angular-velocity pair `(Ω₁, Ω₂) ∈ ℝ² \ {(0, 0)}` (**no** Diophantine condition),
* `T = stationaryGen5 Ω₁ Ω₂ = ∂_u + Ω₁ Z₁ + Ω₂ Z₂` is a Killing vector field on `S.collarDomain5`
  (with **no** off-horizon Killing assumption on `K = ∂_u`, `Z₁`, or `Z₂`),
* Gaussian-null transverse geodesic gauge `g_x(L₀(x), V) = V_0` on `S.collarDomain5`,
* smooth non-expanding null horizon `H = S.horizonSet5` (`g_{uu}|_H = 0`, `g_{uA}|_H = 0`,
  `∂_u γ|_H = 0`) with spacelike Riemannian cross-section `Σ³` that is non-Ricci-flat
  (`Ric^{(γ)} ≠ 0`),
* `T²`-adapted intrinsic horizon 1-jet `(γ|_H, β|_H)` on `H` (`r = 0` only, cf. Dunajski–Lucietti
  `arXiv:2307.02155` and Colling `arXiv:2512.10200v2`), and
* **zero mean surface gravity** `S.totalSurfaceGravityIntegral5 g = 0`. -/
structure FiveDimDegenerateHorizonCollarData
    (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ) : Prop where
  vacuum : SatisfiesEinsteinVacuum5 g S.collarDomain5
  nonzero_angular_velocity : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0
  killing_T : IsKillingField5 (stationaryGen5 Ω₁ Ω₂) g S.collarDomain5
  gaussian_null_gauge :
    ∀ x ∈ S.collarDomain5, ∀ V : Vec5, bilinForm5 (g x) (S.radialDir5 x) V = V 0
  horizon_generator_null :
    ∀ x ∈ S.horizonSet5, quadForm5 (g x) (horizonNullGen5 x) = 0
  horizon_null_normal :
    ∀ x ∈ S.horizonSet5, ∀ V : Vec5, V 0 = 0 →
      bilinForm5 (g x) (horizonNullGen5 x) V = 0
  section_spacelike :
    ∀ q ∈ S.crossSectionSet3, ∀ w : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 q) w = 0 → w ≠ 0 →
        0 < quadForm5 (g (embed4_5 0 q)) (embed4_5 0 w)
  non_expanding :
    ∀ x ∈ S.horizonSet5, ∀ w₁ w₂ : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) w₁ = 0 →
      @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) w₂ = 0 →
        pderiv5 0 (fun z => bilinForm5 (g z) (embed4_5 0 w₁) (embed4_5 0 w₂)) x = 0
  section_metric_torus_invariant :
    ∀ q ∈ S.crossSectionSet3, ∀ ψ₁ ψ₂ : ℝ, ∀ w₁ w₂ : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 q) w₁ = 0 →
      @inner ℝ Vec4 _ (S.gradR4 q) w₂ = 0 →
        bilinForm5 (g (embed4_5 0 (rotT2_4 ψ₁ ψ₂ q)))
          (embed4_5 0 (rotT2_4 ψ₁ ψ₂ w₁)) (embed4_5 0 (rotT2_4 ψ₁ ψ₂ w₂)) =
        bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 w₁) (embed4_5 0 w₂)
  section_meridian_orth :
    ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ θ₁ θ₂ : ℝ,
      let x := embed4_5 0 (S.chart y θ₁ θ₂)
      let dy5 := embed4_5 0 (S.chartDy y θ₁ θ₂)
      bilinForm5 (g x) dy5 (torusGen1_5 x) = 0 ∧
      bilinForm5 (g x) dy5 (torusGen2_5 x) = 0
  horizon_twist_torus_invariant :
    ∀ q ∈ S.crossSectionSet3, ∀ ψ₁ ψ₂ : ℝ, ∀ w : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 q) w = 0 →
        S.horizonTwistForm5 g (embed4_5 0 (rotT2_4 ψ₁ ψ₂ q)) (embed4_5 0 (rotT2_4 ψ₁ ψ₂ w)) =
        S.horizonTwistForm5 g (embed4_5 0 q) (embed4_5 0 w)
  section_non_ricci_flat :
    ∃ z : Vec3, z 0 ∈ Ioo (-1 : ℝ) 1 ∧
      ∃ a b : Fin 3, ricci3 (S.sectionChartMetric3 g) z a b ≠ 0
  zero_mean_surface_gravity :
    S.totalSurfaceGravityIntegral5 g = 0

/-- **Headline Claim — Smooth (`C^∞`) Diophantine-Free 5D Hawking Local Rigidity at a Rotating
Mean-Degenerate Pure-Vacuum Horizon** (solving the smooth Diophantine-free open problem of
S. Hollands and A. Ishibashi, *Commun. Math. Phys.* **291** (2009), 443–471, `arXiv:0809.2659`,
Theorem 1 and §4 p. 19):
Without assuming real analyticity (`C^ω`), a Diophantine condition on `(Ω₁, Ω₂) ∈ ℝ² \ {(0, 0)}`,
a cosmological `Λ > 0` spacelike-graph condition, or any off-horizon symmetry beyond `T`, every
smooth 5D stationary pure-vacuum (`Ric(g) = 0`) mean-degenerate (`⟨κ⟩ = 0`) rotating horizon collar
`FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂` (covering both `S³` Myers–Perry and `S¹ × S²` black
ring cross-section topologies) admits a `(stationaryFlow5 Ω₁ Ω₂)`-invariant and `rotT2_5`-invariant
open collar `U ⊆ S.collarDomain5` containing `S.horizonSet5` such that:
1. `horizonNullGen5` makes `(U, S.horizonSet5)` a smooth degenerate (`κ = 0`) Killing horizon;
2. `U` always carries at least one smooth effective `2π`-periodic `U(1)` Killing flow `(Z, ΦZ)`
   commuting with `(T, ΦT)` and `[K, Z] = 0`;
3. Whenever `(Ω₁, Ω₂)` is rationally dependent (`¬ (Ω₁ ≠ 0 ∧ Irrational (Ω₂ / Ω₁))`), there exist a
   smooth effective `2π`-periodic `U(1)` Killing flow `(Z, ΦZ)` on `U` commuting with `(T, ΦT)` and
   a nonzero frequency `ω₀ ≠ 0` such that `K = T - ω₀ • Z` on `U`;
4. Whenever `Ω₁ ≠ 0` and `Irrational (Ω₂ / Ω₁)` (including arbitrary transcendental Liouville
   ratios), **both** `(torusGen1_5, fun θ => rotT2_5 θ 0)` and
   `(torusGen2_5, fun θ => rotT2_5 0 θ)` are smooth effective `2π`-periodic `U(1)` Killing flows
   on `U` commuting with `(T, ΦT)`, with `K = T - Ω₁ • Z₁ - Ω₂ • Z₂` on `U`. -/
def Claim.smooth_five_dim_degenerate_hawking_rigidity : Prop :=
  ∀ (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ),
    FiveDimDegenerateHorizonCollarData S g Ω₁ Ω₂ →
    ∃ U : Set Vec5,
      U ⊆ S.collarDomain5 ∧
      S.horizonSet5 ⊆ U ∧
      (∀ ψ₁ ψ₂ : ℝ, MapsTo (rotT2_5 ψ₁ ψ₂) U U) ∧
      IsDegenerateKillingHorizon5 g horizonNullGen5 U S.horizonSet5 ∧
      (∃ (Z : VecField5) (ΦZ : ℝ → Vec5 → Vec5),
        IsEffectivePeriodicKillingFlow5 g
          (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂) Z ΦZ U S.horizonSet5 ∧
        ∀ x ∈ U, lieBracket5 horizonNullGen5 Z x = 0) ∧
      (¬ (Ω₁ ≠ 0 ∧ Irrational (Ω₂ / Ω₁)) →
        ∃ (Z : VecField5) (ΦZ : ℝ → Vec5 → Vec5) (ω₀ : ℝ),
          ω₀ ≠ 0 ∧
          IsEffectivePeriodicKillingFlow5 g
            (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂) Z ΦZ U S.horizonSet5 ∧
          ∀ x ∈ U, horizonNullGen5 x = stationaryGen5 Ω₁ Ω₂ x - ω₀ • Z x) ∧
      (Ω₁ ≠ 0 → Irrational (Ω₂ / Ω₁) →
        IsEffectivePeriodicKillingFlow5 g
          (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂)
          torusGen1_5 (fun θ => rotT2_5 θ 0) U S.horizonSet5 ∧
        IsEffectivePeriodicKillingFlow5 g
          (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂)
          torusGen2_5 (fun θ => rotT2_5 0 θ) U S.horizonSet5 ∧
        ∀ x ∈ U,
          horizonNullGen5 x =
            stationaryGen5 Ω₁ Ω₂ x - Ω₁ • torusGen1_5 x - Ω₂ • torusGen2_5 x)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
