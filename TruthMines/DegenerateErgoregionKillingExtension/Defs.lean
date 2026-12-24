module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Connected.PathConnected

/-!
# Smooth 4D Stationary Einstein Vacuum Exteriors, Orthogonal Nontrapping, and Rotating Degenerate Horizon Collars

Core four-dimensional differential-geometric definitions on `ℝ⁴` (`Vec4 := Fin 4 → ℝ`) and
its stationary three-dimensional spatial quotient `ℝ³` (`Vec3 := Fin 3 → ℝ`) for:

1. Unconditional orthogonal nontrapping (`NT`, Radu `arXiv:2609.23872v3`, Assumption `NT` &
   eq. `(1.6)`) across all four-dimensional extremal Kerr exteriors (`|a| = M > 0`); and
2. Global smooth (`C^∞`, non-analytic) extension of a local periodic rotational Killing vector
   field `Z` from a rotating degenerate (`κ = 0`) 4D pure-vacuum (`Ric(g) = 0`) Killing horizon
   collar across the entire open ergoregion `{g(T, T) > 0}` and ergosurface `{g(T, T) = 0}` under
   orthogonal nontrapping (`NT`), establishing Papapetrou–Carter circularity, nonvanishing
   orbit-area invariant `W[T, Z] > 0`, and global local-timelike Killing coverage throughout the
   domain of outer communication `E`.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ContDiff Topology

namespace TruthMines.DegenerateErgoregionKillingExtension

/-- Four-dimensional spacetime coordinate space `ℝ⁴`. -/
abbrev Vec4 : Type := Fin 4 → ℝ

/-- Three-dimensional stationary quotient coordinate space `ℝ³`. -/
abbrev Vec3 : Type := Fin 3 → ℝ

/-- Standard `μ`-th coordinate basis vector `e_μ` in `ℝ⁴`. -/
def basisVec4 (μ : Fin 4) : Vec4 :=
  fun ν => if ν = μ then 1 else 0

/-- Construct a 4-vector from explicit components `(x₀, x₁, x₂, x₃)`. -/
def mkVec4 (x₀ x₁ x₂ x₃ : ℝ) : Vec4 :=
  ![x₀, x₁, x₂, x₃]

/-- Construct a 3-vector from explicit components `(q₀, q₁, q₂)`. -/
def mkVec3 (q₀ q₁ q₂ : ℝ) : Vec3 :=
  ![q₀, q₁, q₂]

/-- Stationary spatial projection `π : ℝ⁴ → ℝ³`, `(x₀, x₁, x₂, x₃) ↦ (x₁, x₂, x₃)`. -/
def spatialProj4 (x : Vec4) : Vec3 :=
  fun i => x i.succ

/-- Stationary lift `(t, q) ↦ (t, q₀, q₁, q₂)` from `ℝ × ℝ³` to `ℝ⁴`. -/
def spacetimePoint4 (t : ℝ) (q : Vec3) : Vec4 :=
  Fin.cases t q

/-- Stationary cylinder `ℝ × W ⊆ ℝ⁴` over a spatial set `W ⊆ ℝ³`. -/
def stationaryCylinder4 (W : Set Vec3) : Set Vec4 :=
  {x : Vec4 | spatialProj4 x ∈ W}

/-- Euclidean squared norm `q₀² + q₁² + q₂²` on `ℝ³`. -/
def euclidNormSq3 (q : Vec3) : ℝ :=
  ∑ i : Fin 3, (q i) ^ 2

/-- Euclidean norm `√(q₀² + q₁² + q₂²)` on `ℝ³`. -/
def euclidNorm3 (q : Vec3) : ℝ :=
  Real.sqrt (euclidNormSq3 q)

/-- Open exterior of the closed ball of radius `R` in `ℝ³`: `{q ∈ ℝ³ | R² < ‖q‖²}`. -/
def exteriorBall3 (R : ℝ) : Set Vec3 :=
  {q : Vec3 | R ^ 2 < euclidNormSq3 q}

/-- Unit 2-sphere `S² = {q ∈ ℝ³ | ‖q‖² = 1}`. -/
def unitSphere3 : Set Vec3 :=
  {q : Vec3 | euclidNormSq3 q = 1}

/-- Coordinate partial derivative `∂_μ f(x)` on `ℝ⁴` via the Fréchet derivative along `e_μ`. -/
def pderiv4 (μ : Fin 4) (f : Vec4 → ℝ) (x : Vec4) : ℝ :=
  fderiv ℝ f x (basisVec4 μ)

/-- A 4D vector field on `ℝ⁴`. -/
abbrev VecField4 : Type := Vec4 → Vec4

/-- A 4D covariant `(0, 2)` tensor field on `ℝ⁴` represented by its `4 × 4` component matrix. -/
abbrev Sym2Field4 : Type := Vec4 → Matrix (Fin 4) (Fin 4) ℝ

/-- Canonical stationary vector field `T = ∂₀ = (1, 0, 0, 0)` on stationary cylinders `ℝ × W`. -/
def stationaryVec4 : VecField4 :=
  fun _ => basisVec4 0

/-- Complete stationary flow `Φ^T_s(x₀, x₁, x₂, x₃) = (x₀ + s, x₁, x₂, x₃)`. -/
def stationaryFlow4 (s : ℝ) (x : Vec4) : Vec4 :=
  spacetimePoint4 (x 0 + s) (spatialProj4 x)

/-- Bilinear pairing `M(u, v) = ∑_{μ,ν} u^μ M_{μν} v^ν`. -/
def bilinForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, u μ * M μ ν * v ν

/-- Quadratic form `M(v, v) = ∑_{μ,ν} v^μ M_{μν} v^ν`. -/
def quadForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) : ℝ :=
  bilinForm4 M v v

/-- A `4 × 4` matrix has Lorentzian signature `(-, +, +, +)` (mostly-plus convention):
symmetric, negative determinant, and admitting a unit timelike vector `t` (`M(t, t) = -1`)
whose `M`-orthogonal complement is strictly positive definite. -/
structure IsLorentzianMatrix4 (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  symm : M.IsSymm
  det_neg : M.det < 0
  timelike_split :
    ∃ t : Vec4, quadForm4 M t = -1 ∧
      ∀ u : Vec4, bilinForm4 M t u = 0 → u ≠ 0 → 0 < quadForm4 M u

/-- Smooth (`C^∞`) Lorentzian metric on an open spacetime domain `Ω ⊆ ℝ⁴`. -/
structure IsSmoothLorentzianMetric4 (g : Sym2Field4) (Ω : Set Vec4) : Prop where
  open_domain : IsOpen Ω
  smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω
  lorentzian : ∀ x ∈ Ω, IsLorentzianMatrix4 (g x)

/-- Levi-Civita Christoffel symbols `Γ^σ_{μν}(x)` of a 4D metric `g`:
`½ ∑_ρ (g(x)⁻¹)_{σρ} (∂_μ g_{νρ} + ∂_ν g_{μρ} - ∂_ρ g_{μν})`. -/
def christoffel4 (g : Sym2Field4) (x : Vec4) (σ μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
    (pderiv4 μ (fun y => g y ν ρ) x +
     pderiv4 ν (fun y => g y μ ρ) x -
     pderiv4 ρ (fun y => g y μ ν) x)

/-- Riemann curvature tensor `R^σ_{ρμν}(x)` of `g`. -/
def riemann4 (g : Sym2Field4) (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  pderiv4 μ (fun y => christoffel4 g y σ ν ρ) x -
  pderiv4 ν (fun y => christoffel4 g y σ μ ρ) x +
  ∑ τ : Fin 4,
    (christoffel4 g x σ μ τ * christoffel4 g x τ ν ρ -
     christoffel4 g x σ ν τ * christoffel4 g x τ μ ρ)

/-- Ricci curvature tensor `Ric_{μν}(x) = ∑_σ R^σ_{μσν}(x)` of `g`. -/
def ricci4 (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  ∑ σ : Fin 4, riemann4 g x σ μ σ ν

/-- Four-dimensional Einstein pure-vacuum field equations (`Ric(g) = 0`, `Λ = 0`) on `Ω ⊆ ℝ⁴`. -/
structure SatisfiesEinsteinVacuum4 (g : Sym2Field4) (Ω : Set Vec4) : Prop
    extends IsSmoothLorentzianMetric4 g Ω where
  ricci_zero : ∀ x ∈ Ω, ∀ μ ν : Fin 4, ricci4 g x μ ν = 0

/-- Covariant derivative `(∇_v Y)^σ(x) = ∑_μ v^μ ∂_μ Y^σ(x) + ∑_{μ,ν} Γ^σ_{μν}(x) v^μ Y^ν(x)`. -/
def covDerivAlongVec4 (g : Sym2Field4) (v : Vec4) (Y : VecField4) (x : Vec4) : Vec4 :=
  fun σ =>
    (∑ μ : Fin 4, v μ * pderiv4 μ (fun y => Y y σ) x) +
    (∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g x σ μ ν * v μ * Y x ν)

/-- Covariant derivative `(∇_X Y)(x)` of a vector field `Y` along a vector field `X`. -/
def covDerivVec4 (g : Sym2Field4) (X Y : VecField4) (x : Vec4) : Vec4 :=
  covDerivAlongVec4 g (X x) Y x

/-- Lie bracket `[X, Y]^σ(x) = ∑_μ (X^μ ∂_μ Y^σ - Y^μ ∂_μ X^σ)` of two vector fields. -/
def lieBracket4 (X Y : VecField4) (x : Vec4) : Vec4 :=
  fun σ =>
    ∑ μ : Fin 4,
      (X x μ * pderiv4 μ (fun y => Y y σ) x -
       Y x μ * pderiv4 μ (fun y => X y σ) x)

/-- Lie derivative `(ℒ_X g)_{μν}(x)` of a covariant `(0, 2)` tensor `g` along `X`. -/
def lieDerivMetric4 (X : VecField4) (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  (∑ ρ : Fin 4, X x ρ * pderiv4 ρ (fun y => g y μ ν) x) +
  (∑ ρ : Fin 4, g x ρ ν * pderiv4 μ (fun y => X y ρ) x) +
  (∑ ρ : Fin 4, g x μ ρ * pderiv4 ν (fun y => X y ρ) x)

/-- Smooth (`C^∞`) Killing vector field (`ℒ_X g = 0`) on `Ω ⊆ ℝ⁴`. -/
structure IsKillingField4 (X : VecField4) (g : Sym2Field4) (Ω : Set Vec4) : Prop where
  smooth : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => X x μ) Ω
  killing : ∀ x ∈ Ω, ∀ μ ν : Fin 4, lieDerivMetric4 X g x μ ν = 0

/-- Scalar Killing norm `g_x(X, X)`. -/
def killingNorm4 (X : VecField4) (g : Sym2Field4) (x : Vec4) : ℝ :=
  quadForm4 (g x) (X x)

/-- Two-Killing Gram / orbit-area function
`W[T, Z](x) = g_x(T, Z)² - g_x(T, T) g_x(Z, Z)`. -/
def orbitAreaInvariant4 (T Z : VecField4) (g : Sym2Field4) (x : Vec4) : ℝ :=
  (bilinForm4 (g x) (T x) (Z x)) ^ 2 -
  killingNorm4 T g x * killingNorm4 Z g x

/-- Covariant Hessian `(D²f)_x(u, v) = ∑_{μ,ν} (∂_μ ∂_ν f(x) - ∑_σ Γ^σ_{μν}(x) ∂_σ f(x)) u^μ v^ν`
of a scalar function `f : ℝ⁴ → ℝ`. -/
def covHessian4 (g : Sym2Field4) (f : Vec4 → ℝ) (x : Vec4) (u v : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    (pderiv4 μ (pderiv4 ν f) x -
     ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ f x) * u μ * v ν

/-- Directional derivative `u(f) = ∑_μ u^μ ∂_μ f(x)` of `f` along `u ∈ ℝ⁴` at `x`. -/
def dirDeriv4 (f : Vec4 → ℝ) (x : Vec4) (u : Vec4) : ℝ :=
  ∑ μ : Fin 4, u μ * pderiv4 μ f x

/-- Strict `T`-null convexity (equivalent to `T`-conditional pseudoconvexity, Ionescu–Klainerman
`Invent. Math.` 175 (2009), Alexakis–Ionescu–Klainerman `CMP` 299 (2010), Radu `arXiv:2609.23872v3`
Definition 2.7): `T(f) = 0`, `df(x) ≠ 0`, and `(D²f)_x(u, u) < 0` for every nonzero `T`-orthogonal
null vector `u` tangent to `{f = f(x)}`. -/
def IsStrictlyTNullConvexAt4 (g : Sym2Field4) (T : VecField4) (f : Vec4 → ℝ) (x : Vec4) : Prop :=
  dirDeriv4 f x (T x) = 0 ∧
  (∃ μ : Fin 4, pderiv4 μ f x ≠ 0) ∧
  ∀ u : Vec4, u ≠ 0 →
    dirDeriv4 f x u = 0 →
    quadForm4 (g x) u = 0 →
    bilinForm4 (g x) (T x) u = 0 →
    covHessian4 g f x u u < 0

/-- Metric-lowered 1-form `(X♭)_α(x) = ∑_μ g_{αμ}(x) X^μ(x)`. -/
def covectorLower4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (α : Fin 4) : ℝ :=
  ∑ μ : Fin 4, g x α μ * X x μ

/-- Covariant derivative `(D_γ X♭)_δ(x) = ∂_γ (X♭)_δ(x) - ∑_σ Γ^σ_{γδ}(x) (X♭)_σ(x)`. -/
def covDerivCovec4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (γ δ : Fin 4) : ℝ :=
  pderiv4 γ (fun y => covectorLower4 g X y δ) x -
  ∑ σ : Fin 4, christoffel4 g x σ γ δ * covectorLower4 g X x σ

/-- Top-degree Papapetrou–Carter circularity 4-form coefficient
`(T♭ ∧ Z♭ ∧ D X♭)_{0123}(x) = ∑_{σ ∈ S₄} sgn(σ) T_{σ(0)} Z_{σ(1)} D_{σ(2)} X_{σ(3)}`.
In four dimensions `Λ⁴(ℝ⁴)*` is one-dimensional, so vanishing of `papapetrouFourForm4 T Z X g x`
is equivalent to `T_{[α} Z_β D_γ X_{δ]} = 0` (and to `ε^{αβγδ} T_α Z_β D_γ X_δ = 0`). -/
def papapetrouFourForm4 (T Z X : VecField4) (g : Sym2Field4) (x : Vec4) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 4),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      covectorLower4 g T x (σ 0) *
      covectorLower4 g Z x (σ 1) *
      covDerivCovec4 g X x (σ 2) (σ 3)

/-- Papapetrou–Carter circularity of a commuting stationary-axisymmetric Killing pair `(T, Z)`
on `U ⊆ ℝ⁴`: both `T♭ ∧ Z♭ ∧ dT♭ = 0` and `T♭ ∧ Z♭ ∧ dZ♭ = 0` hold everywhere on `U`. -/
def SatisfiesPapapetrouCircularity4 (T Z : VecField4) (g : Sym2Field4) (U : Set Vec4) : Prop :=
  ∀ x ∈ U,
    papapetrouFourForm4 T Z T g x = 0 ∧
    papapetrouFourForm4 T Z Z g x = 0

/-- Complete effective `2π`-periodic `S¹` Killing flow `Φ : ℝ → ℝ⁴ → ℝ⁴` generated by `Z`
on a stationary open domain `U ⊆ ℝ⁴`, commuting with the stationary flow `Φ^T`. -/
structure IsEffectivePeriodicKillingFlow4
    (Z : VecField4) (Φ : ℝ → Vec4 → Vec4) (g : Sym2Field4) (U : Set Vec4) : Prop where
  killing : IsKillingField4 Z g U
  commutes_stationary : ∀ x ∈ U, lieBracket4 stationaryVec4 Z x = 0
  flow_smooth : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2 μ) (Set.univ ×ˢ U)
  flow_maps : ∀ θ : ℝ, ∀ x ∈ U, Φ θ x ∈ U
  flow_zero : ∀ x ∈ U, Φ 0 x = x
  flow_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, Φ (θ₁ + θ₂) x = Φ θ₁ (Φ θ₂ x)
  flow_stationary : ∀ θ s : ℝ, ∀ x ∈ U, Φ θ (stationaryFlow4 s x) = stationaryFlow4 s (Φ θ x)
  flow_generator : ∀ x ∈ U, ∀ μ : Fin 4, deriv (fun θ => Φ θ x μ) 0 = Z x μ
  flow_period : ∀ x ∈ U, Φ (2 * Real.pi) x = x
  effective_period :
    ∀ θ : ℝ, 0 < θ → θ < 2 * Real.pi → ∃ x ∈ U, Φ θ x ≠ x

/-- Covariant acceleration `(D_s γ̇)^σ(s) = γ̈^σ(s) + ∑_{μ,ν} Γ^σ_{μν}(γ(s)) γ̇^μ(s) γ̇^ν(s)`
of a curve `γ : ℝ → ℝ⁴` at affine parameter `s ∈ ℝ`. -/
def geodesicAccel4 (g : Sym2Field4) (γ : ℝ → Vec4) (s : ℝ) : Vec4 :=
  fun σ =>
    deriv (fun t => deriv (fun u => γ u σ) t) s +
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      christoffel4 g (γ s) σ μ ν * deriv (fun u => γ u μ) s * deriv (fun u => γ u ν) s

/-- Nonconstant smooth affinely parametrized geodesic `γ : I → E` on a nonempty connected open
interval `I ⊆ ℝ`. -/
structure IsAffineGeodesicOn4
    (g : Sym2Field4) (E : Set Vec4) (I : Set ℝ) (γ : ℝ → Vec4) : Prop where
  open_interval : IsOpen I
  connected_interval : OrdConnected I
  nonempty_interval : I.Nonempty
  smooth_curve : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun s => γ s μ) I
  in_domain : ∀ s ∈ I, γ s ∈ E
  nonconstant : ∃ s₀ ∈ I, (fun μ : Fin 4 => deriv (fun u => γ u μ) s₀) ≠ 0
  accel_zero : ∀ s ∈ I, geodesicAccel4 g γ s = 0

/-- Maximally extended affine geodesic in `E`: no affine geodesic in `E` on a strictly larger
open connected interval agrees with `γ` on `I`. -/
def IsMaximalAffineGeodesicOn4
    (g : Sym2Field4) (E : Set Vec4) (I : Set ℝ) (γ : ℝ → Vec4) : Prop :=
  IsAffineGeodesicOn4 g E I γ ∧
  ∀ (I' : Set ℝ) (γ' : ℝ → Vec4),
    IsAffineGeodesicOn4 g E I' γ' →
    I ⊆ I' →
    (∀ s ∈ I, γ' s = γ s) →
    I' = I

/-- Maximally extended affine null geodesic in `E` orthogonal to a stationary Killing field `T`
(Radu `arXiv:2609.23872v3`, eq. `(1.6)`: `g(γ̇, γ̇) = 0` and `g(T, γ̇) = 0`). -/
structure IsMaximalTOrthogonalNullGeodesicOn4
    (g : Sym2Field4) (E : Set Vec4) (T : VecField4) (I : Set ℝ) (γ : ℝ → Vec4) : Prop where
  maximal_geodesic : IsMaximalAffineGeodesicOn4 g E I γ
  null_tangent :
    ∀ s ∈ I, quadForm4 (g (γ s)) (fun μ => deriv (fun u => γ u μ) s) = 0
  orthogonal_T :
    ∀ s ∈ I, bilinForm4 (g (γ s)) (T (γ s)) (fun μ => deriv (fun u => γ u μ) s) = 0

/-- Orthogonal nontrapping (`NT`, Radu `arXiv:2609.23872v3`, Assumption `NT`, p. 5):
no maximally extended null geodesic `γ` in `E = ℝ × Q` orthogonal to `T = ∂₀` has its
stationary quotient projection `π(γ(I))` contained in a compact subset `K ⊆ Q`. -/
def SatisfiesOrthogonalNontrapping4 (g : Sym2Field4) (Q : Set Vec3) : Prop :=
  ∀ (I : Set ℝ) (γ : ℝ → Vec4),
    IsMaximalTOrthogonalNullGeodesicOn4 g (stationaryCylinder4 Q) stationaryVec4 I γ →
    ¬ ∃ K : Set Vec3, IsCompact K ∧ K ⊆ Q ∧ ∀ s ∈ I, spatialProj4 (γ s) ∈ K

/-- Smooth (`C^∞`, non-analytic) 4D stationary asymptotically timelike Einstein pure-vacuum
exterior spacetime `(E = ℝ × Q, g, T = ∂₀)` satisfying orthogonal nontrapping (`NT`) and adjoined
along its smooth `S²` inner boundary `ℋ = ℝ × ∂Q` inside `(Ω = ℝ × Ω₃, g)` to a connected
rotating degenerate (`κ = 0`) Killing horizon collar `(U_col = ℝ × W_col, Z_col, Φ_col, Ω_rot ≠ 0)`.
Here the stationary product chart `E = ℝ × Q`, outer asymptotic timelikeness measured in `Ψ₃_inv`,
and a smooth temporal function `ϑ` with `T(ϑ) = 1` and timelike gradient (`temporal_function`)
encode the global exterior regularity package derived from `GR` in Radu `arXiv:2609.23872v3`,
Proposition 2.1, eq. `(2.3)`. -/
structure RotatingDegenerateVacuumExterior4 where
  r_in : ℝ
  r_in_pos : 0 < r_in
  r_in_lt_one : r_in < 1
  Ω₃ : Set Vec3
  Q : Set Vec3
  Ψ₃ : Vec3 → Vec3
  Ψ₃_inv : Vec3 → Vec3
  Ψ₃_smooth : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Ψ₃ u i) (exteriorBall3 r_in)
  Ψ₃_inv_smooth : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ₃_inv q i) Ω₃
  Ψ₃_maps_ambient : Set.MapsTo Ψ₃ (exteriorBall3 r_in) Ω₃
  Ψ₃_inv_maps_ambient : Set.MapsTo Ψ₃_inv Ω₃ (exteriorBall3 r_in)
  Ψ₃_left_inv : ∀ u ∈ exteriorBall3 r_in, Ψ₃_inv (Ψ₃ u) = u
  Ψ₃_right_inv : ∀ q ∈ Ω₃, Ψ₃ (Ψ₃_inv q) = q
  Q_eq_image : Q = Ψ₃ '' exteriorBall3 1
  g : Sym2Field4
  vacuum : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 Ω₃)
  stationary_killing : IsKillingField4 stationaryVec4 g (stationaryCylinder4 Ω₃)
  asymptotically_timelike :
    ∃ R_ergo > 1, ∀ x ∈ stationaryCylinder4 Q,
      R_ergo < euclidNorm3 (Ψ₃_inv (spatialProj4 x)) →
      killingNorm4 stationaryVec4 g x < 0
  temporal_function :
    ∃ ϑ : Vec4 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) ϑ (stationaryCylinder4 Q) ∧
      (∀ x ∈ stationaryCylinder4 Q, dirDeriv4 ϑ x (stationaryVec4 x) = 1) ∧
      (∀ x ∈ stationaryCylinder4 Q,
        ∑ μ : Fin 4, ∑ ν : Fin 4, (g x)⁻¹ μ ν * pderiv4 μ ϑ x * pderiv4 ν ϑ x < 0)
  orthogonal_nontrapping : SatisfiesOrthogonalNontrapping4 g Q
  W_col : Set Vec3
  W_col_open : IsOpen W_col
  W_col_connected : IsConnected W_col
  W_col_sub : W_col ⊆ Ω₃
  horizon_sub_collar : Ψ₃ '' unitSphere3 ⊆ W_col
  Z_col : VecField4
  Φ_col : ℝ → Vec4 → Vec4
  periodic_collar_flow :
    IsEffectivePeriodicKillingFlow4 Z_col Φ_col g (stationaryCylinder4 W_col)
  flow_preserves_horizon :
    ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 (Ψ₃ '' unitSphere3),
      Φ_col θ x ∈ stationaryCylinder4 (Ψ₃ '' unitSphere3)
  Ω_rot : ℝ
  Ω_rot_ne_zero : Ω_rot ≠ 0
  generator_nonvanishing :
    ∀ x ∈ stationaryCylinder4 (Ψ₃ '' unitSphere3),
      stationaryVec4 x - Ω_rot • Z_col x ≠ 0
  generator_null_on_horizon :
    ∀ x ∈ stationaryCylinder4 (Ψ₃ '' unitSphere3),
      quadForm4 (g x) (stationaryVec4 x - Ω_rot • Z_col x) = 0
  generator_normal_to_horizon :
    ∀ x ∈ stationaryCylinder4 (Ψ₃ '' unitSphere3), ∀ v : Vec4,
      dirDeriv4 (fun y => euclidNormSq3 (Ψ₃_inv (spatialProj4 y))) x v = 0 →
      bilinForm4 (g x) (stationaryVec4 x - Ω_rot • Z_col x) v = 0
  generator_degenerate_zero_gravity :
    ∀ x ∈ stationaryCylinder4 (Ψ₃ '' unitSphere3),
      covDerivVec4 g
        (fun y => stationaryVec4 y - Ω_rot • Z_col y)
        (fun y => stationaryVec4 y - Ω_rot • Z_col y) x = 0

/-- Exterior domain of outer communication `E = ℝ × Q` of `S`. -/
def RotatingDegenerateVacuumExterior4.exteriorDomain
    (S : RotatingDegenerateVacuumExterior4) : Set Vec4 :=
  stationaryCylinder4 S.Q

/-- Spatial horizon cross-section `∂Q = Ψ₃(S²) ⊆ Ω₃` of `S`. -/
def RotatingDegenerateVacuumExterior4.horizonSection3
    (S : RotatingDegenerateVacuumExterior4) : Set Vec3 :=
  S.Ψ₃ '' unitSphere3

/-- Open ergoregion `{x ∈ E | g_x(T, T) > 0}` of `S`. -/
def RotatingDegenerateVacuumExterior4.openErgoregion
    (S : RotatingDegenerateVacuumExterior4) : Set Vec4 :=
  {x ∈ S.exteriorDomain | 0 < killingNorm4 stationaryVec4 S.g x}

/-- Closed ergoregion `{x ∈ E | g_x(T, T) ≥ 0}` in `E` of `S`. -/
def RotatingDegenerateVacuumExterior4.closedErgoregion
    (S : RotatingDegenerateVacuumExterior4) : Set Vec4 :=
  {x ∈ S.exteriorDomain | 0 ≤ killingNorm4 stationaryVec4 S.g x}

/-- Ergosurface `{x ∈ E | g_x(T, T) = 0}` in `E` of `S`. -/
def RotatingDegenerateVacuumExterior4.ergosurface
    (S : RotatingDegenerateVacuumExterior4) : Set Vec4 :=
  {x ∈ S.exteriorDomain | killingNorm4 stationaryVec4 S.g x = 0}

/-! ### Four-dimensional Kerr–Schild extremal Kerr (`|a| = M > 0`) in global Cartesian coordinates -/

/-- Flat 4D Minkowski metric `η = diag(-1, 1, 1, 1)`. -/
def minkowskiMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- Oblate spheroidal squared radius `r_KS(a, x)²` solving
`r⁴ - (x₁² + x₂² + x₃² - a²) r² - a² x₃² = 0`. -/
def kerrSchildRadiusSq4 (a : ℝ) (x : Vec4) : ℝ :=
  let ρ2 := (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a ^ 2
  (ρ2 + Real.sqrt (ρ2 ^ 2 + 4 * a ^ 2 * (x 3) ^ 2)) / 2

/-- Oblate spheroidal radius `r_KS(a, x) = √(r_KS(a, x)²)`. -/
def kerrSchildRadius4 (a : ℝ) (x : Vec4) : ℝ :=
  Real.sqrt (kerrSchildRadiusSq4 a x)

/-- Kerr–Schild null covector `ℓ_μ(a, x)` with Boyer–Lindquist rotation orientation
(so the horizon null generator at `|a| = M > 0` is `K = T - Ω_H Z` with `Ω_H = a / (2 M²)`). -/
def kerrSchildNullCov4 (a : ℝ) (x : Vec4) : Vec4 :=
  let r := kerrSchildRadius4 a x
  mkVec4 1
    ((r * x 1 - a * x 2) / (r ^ 2 + a ^ 2))
    ((r * x 2 + a * x 1) / (r ^ 2 + a ^ 2))
    (x 3 / r)

/-- Kerr–Schild scalar profile `H(M, a, x) = 2 M r³ / (r⁴ + a² x₃²)`. -/
def kerrSchildProfile4 (M a : ℝ) (x : Vec4) : ℝ :=
  let r := kerrSchildRadius4 a x
  (2 * M * r ^ 3) / (r ^ 4 + a ^ 2 * (x 3) ^ 2)

/-- Global Cartesian Kerr–Schild metric `g_{μν}(M, a, x) = η_{μν} + H(M, a, x) ℓ_μ ℓ_ν`. -/
def kerrSchildKerrMetric4 (M a : ℝ) : Sym2Field4 :=
  fun x =>
    let H := kerrSchildProfile4 M a x
    let l := kerrSchildNullCov4 a x
    Matrix.of fun μ ν => minkowskiMat4 μ ν + H * l μ * l ν

/-- Ambient spatial collar-and-exterior domain `Ω_{3,EK}(M)` for 4D extremal Kerr (`|a| = M > 0`):
`{(q₀, q₁, q₂) ∈ ℝ³ | (q₀² + q₁²) / (2 M²) + q₂² / M² > 3/4}`, on which `r_KS > M / √2 > 0`
(strictly bounded away from the ring singularity `r_KS = 0, q₂ = 0`) and `{r_KS = M}` is the
smooth `S²` ellipsoid `(q₀² + q₁²) / (2 M²) + q₂² / M² = 1`. -/
def extremalKerrAmbient3 (M : ℝ) : Set Vec3 :=
  {q : Vec3 | (3 / 4 : ℝ) < ((q 0) ^ 2 + (q 1) ^ 2) / (2 * M ^ 2) + (q 2) ^ 2 / M ^ 2}

/-- Spatial exterior domain of outer communication `Q_EK(M)` for 4D extremal Kerr (`|a| = M > 0`):
`{(q₀, q₁, q₂) ∈ ℝ³ | (q₀² + q₁²) / (2 M²) + q₂² / M² > 1}` (`r_KS > M`). -/
def extremalKerrExterior3 (M : ℝ) : Set Vec3 :=
  {q : Vec3 | (1 : ℝ) < ((q 0) ^ 2 + (q 1) ^ 2) / (2 * M ^ 2) + (q 2) ^ 2 / M ^ 2}

/-- Canonical axial Killing vector field `Z = x₁ ∂₂ - x₂ ∂₁ = (0, -x₂, x₁, 0)` on `ℝ⁴`. -/
def axialVec4 : VecField4 :=
  fun x => mkVec4 0 (-x 2) (x 1) 0

/-- Canonical `2π`-periodic axial rotation flow `Φ^Z_θ` around `{x₁ = x₂ = 0}` on `ℝ⁴`. -/
def axialFlow4 (θ : ℝ) (x : Vec4) : Vec4 :=
  mkVec4 (x 0)
    (Real.cos θ * x 1 - Real.sin θ * x 2)
    (Real.sin θ * x 1 + Real.cos θ * x 2)
    (x 3)

end TruthMines.DegenerateErgoregionKillingExtension
