module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Four-dimensional Lorentzian Einstein vacuum geometry and degenerate Killing horizons

Core 4D coordinate-geometric definitions on `ℝ⁴` (`Vec4 := EuclideanSpace ℝ (Fin 4)`) for
two-sided `C^∞(S²)` pure-vacuum (`Ric(g) = 0`, `Λ = 0`) finite-multipole deformations `(q₂, …, q_N)`
and unmarked local non-isometry across the 4D extremal Kerr Killing horizon:

* Exact 4D Lorentzian signature `(-, +, +, +)` metrics (`IsLorentzianMetric4`), Levi-Civita
  Christoffel symbols (`christoffel4`), Riemann curvature (`riemann4`), Ricci curvature (`ricci4`),
  mixed Riemann bivector operator and algebraic curvature trace invariants (`mixedRiemannMat4`,
  `curvatureTrace4`), and the 4D pure-vacuum Einstein equation `Ric(g) = 0`
  (`SatisfiesEinsteinVacuum4`).
* Exact Lie derivative of a metric along a vector field (`lieDerivMetric4`), Killing vector fields
  (`IsKillingField4`), degenerate (extremal, `κ = 0`) Killing horizons
  (`IsDegenerateKillingHorizon4`), scalar Killing norm and Lorentzian gradient invariants
  (`killingNorm4`, `gradNormSq4`), and unmarked local `C^k` diffeomorphism-isometries
  (`IsLocalIsometry4`, `IsLocalOrientedIsometry4`).
* Explicit 4D Near-Horizon Extremal Kerr spacetime (`nhekMetric4`) and extremal Kerr horizon
  cross-section data (`extKerrGamma0`, `extKerrGyy`, `extKerrGpp`).
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-- Four-dimensional spacetime coordinate space `ℝ⁴`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Standard `μ`-th coordinate basis vector `e_μ` in `ℝ⁴`. -/
def basisVec4 (μ : Fin 4) : Vec4 :=
  EuclideanSpace.single μ (1 : ℝ)

/-- Explicit constructor `(x₀, x₁, x₂, x₃) ∈ ℝ⁴`. -/
def mkVec4 (x₀ x₁ x₂ x₃ : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![x₀, x₁, x₂, x₃]

@[simp] lemma mkVec4_zero (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 0 = x₀ := rfl
@[simp] lemma mkVec4_one (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 1 = x₁ := rfl
@[simp] lemma mkVec4_two (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 2 = x₂ := rfl
@[simp] lemma mkVec4_three (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 3 = x₃ := rfl

/-- `μ`-th coordinate partial derivative `∂_μ f (x)` on `ℝ⁴`. -/
def pderiv4 (μ : Fin 4) (f : Vec4 → ℝ) (x : Vec4) : ℝ :=
  fderiv ℝ f x (basisVec4 μ)

/-- Covariant `(0, 2)` tensor field on `ℝ⁴` represented by its `4 × 4` matrix components. -/
abbrev Sym2Field4 : Type := Vec4 → Matrix (Fin 4) (Fin 4) ℝ

/-- Smooth vector field on `ℝ⁴`. -/
abbrev VecField4 : Type := Vec4 → Vec4

/-- Bilinear form `u^μ M_{μν} v^ν` associated to a `4 × 4` matrix `M` on `ℝ⁴`. -/
def bilinForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * u μ * v ν

/-- Quadratic form `v^μ M_{μν} v^ν` associated to a `4 × 4` matrix `M` on `ℝ⁴`. -/
def quadForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) : ℝ :=
  bilinForm4 M v v

/-- Exact 4D Lorentzian metric condition of signature `(-, +, +, +) = (1, 3)` on `Ω ⊆ ℝ⁴`:
at every `x ∈ Ω`, `g(x)` is symmetric with `det g(x) < 0`, admits a `g(x)`-timelike vector `t`,
and is strictly positive-definite on a 3-dimensional spacelike span `span{e₁, e₂, e₃}` (which by
Sylvester's law of inertia rules out `(3, 1)` signature `(-, -, -, +)` and `(2, 2)` signature). -/
structure IsLorentzianMatrix4 (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  isSymm : M.IsSymm
  det_neg : M.det < 0
  timelike_exists : ∃ t : Vec4, quadForm4 M t < 0
  spacelike3_exists : ∃ e₁ e₂ e₃ : Vec4,
    ∀ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) →
      0 < quadForm4 M (c₁ • e₁ + c₂ • e₂ + c₃ • e₃)

/-- Pointwise 4D Lorentzian metric of signature `(-, +, +, +)` on `Ω ⊆ ℝ⁴`. -/
def IsLorentzianMetric4 (g : Sym2Field4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω, IsLorentzianMatrix4 (g x)

/-- Levi-Civita Christoffel symbols `Γ^σ_{μν}(x)` of a 4D metric `g`. -/
def christoffel4 (g : Sym2Field4) (x : Vec4) (σ μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
    (pderiv4 μ (fun z => g z ν ρ) x +
     pderiv4 ν (fun z => g z μ ρ) x -
     pderiv4 ρ (fun z => g z μ ν) x)

/-- Riemann curvature tensor `R^σ_{ρμν}(x)` of a 4D metric `g`. -/
def riemann4 (g : Sym2Field4) (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  pderiv4 μ (fun z => christoffel4 g z σ ν ρ) x -
  pderiv4 ν (fun z => christoffel4 g z σ μ ρ) x +
  ∑ lam : Fin 4,
    (christoffel4 g x σ μ lam * christoffel4 g x lam ν ρ -
     christoffel4 g x σ ν lam * christoffel4 g x lam μ ρ)

/-- Ricci curvature tensor `Ric_{μν}(x) = R^σ_{μσν}(x)` of a 4D metric `g`. -/
def ricci4 (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  ∑ σ : Fin 4, riemann4 g x σ μ σ ν

/-- Mixed `(2, 2)` Riemann operator `M_{(α, β), (μ, ν)}(x) = (1/2) R^{αβ}{}_{μν}(x) =
(1/2) ∑_σ g^{βσ}(x) R^α{}_{σμν}(x)` on `ℝ⁴ ⊗ ℝ⁴`, which conjugates by `(Dψ)⁻¹ ⊗ (Dψ)⁻¹` under any
`C³` local diffeomorphism-isometry `ψ`. -/
def mixedRiemannMat4 (g : Sym2Field4) (x : Vec4) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ :=
  fun p q => (1 / 2 : ℝ) * ∑ σ : Fin 4, (g x)⁻¹ p.2 σ * riemann4 g x p.1 σ q.1 q.2

/-- Degree-`m` algebraic Riemann trace invariant `ℐ_m(g)(x) = tr(mixedRiemannMat4 g x ^ m)` (in
particular `4 * curvatureTrace4 2 g x = R_{αβμν} R^{αβμν}` is the Kretschmann scalar and
`curvatureTrace4 3 g x` is the cubic Weyl invariant). -/
def curvatureTrace4 (m : ℕ) (g : Sym2Field4) (x : Vec4) : ℝ :=
  Matrix.trace (mixedRiemannMat4 g x ^ m)

/-- `4 × 4` Jacobian matrix `J_{m, a}(x) = ∂_a Φ^m(x)` of a map `Φ : ℝ⁴ → ℝ⁴`. -/
def jacobianMat4 (Φ : Vec4 → Vec4) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun m a => pderiv4 a (fun z => Φ z m) x

/-- Covariant `(0, 2)` tensor pullback `(Φ^* T)(x) = J(x)ᵀ T(Φ(x)) J(x)`. -/
def pullbackSym2_4 (Φ : Vec4 → Vec4) (T : Sym2Field4) : Sym2Field4 :=
  fun x => (jacobianMat4 Φ x).transpose * T (Φ x) * jacobianMat4 Φ x

/-- Exact `C^∞` 4D pure-vacuum (`Λ = 0`) Einstein equations `Ric(g) = 0` on an open domain
`Ω ⊆ ℝ⁴`. -/
structure SatisfiesEinsteinVacuum4 (g : Sym2Field4) (Ω : Set Vec4) : Prop where
  isOpen_domain : IsOpen Ω
  smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω
  lorentzian : IsLorentzianMetric4 g Ω
  ricci_zero : ∀ x ∈ Ω, ∀ μ ν : Fin 4, ricci4 g x μ ν = 0

/-- Lie derivative `(ℒ_K g)_{μν}(x) = K^σ ∂_σ g_{μν} + g_{σν} ∂_μ K^σ + g_{μσ} ∂_ν K^σ`. -/
def lieDerivMetric4 (K : VecField4) (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  (∑ σ : Fin 4, K x σ * pderiv4 σ (fun z => g z μ ν) x) +
  (∑ σ : Fin 4, g x σ ν * pderiv4 μ (fun z => K z σ) x) +
  (∑ σ : Fin 4, g x μ σ * pderiv4 ν (fun z => K z σ) x)

/-- `K` is a Killing vector field of `g` on `Ω` (`ℒ_K g = 0`). -/
def IsKillingField4 (K : VecField4) (g : Sym2Field4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω, ∀ μ ν : Fin 4, lieDerivMetric4 K g x μ ν = 0

/-- Coordinate Killing vector field `∂_v = e₀` in adapted horizon coordinates `(v, r, y, φ)`. -/
def horizonGeneratorVec4 : VecField4 :=
  fun _ => basisVec4 0

/-- Azimuthal vector field `∂_φ = e₃` in adapted horizon coordinates `(v, r, y, φ)`. -/
def axialVec4 : VecField4 :=
  fun _ => basisVec4 3

/-- Scalar norm function `N_K(x) = g_x(K(x), K(x))` of a vector field `K`. -/
def killingNorm4 (K : VecField4) (g : Sym2Field4) (x : Vec4) : ℝ :=
  quadForm4 (g x) (K x)

/-- Lorentzian squared gradient norm `|∇f|_g²(x) = g^{μν}(x) ∂_μ f(x) ∂_ν f(x)`. -/
def gradNormSq4 (g : Sym2Field4) (f : Vec4 → ℝ) (x : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, (g x)⁻¹ μ ν * pderiv4 μ f x * pderiv4 ν f x

/-- A smooth embedded null hypersurface `H ⊆ Ω` is a degenerate (extremal, `κ = 0`) Killing
horizon of `(g, K)` on `Ω` if:
1. `H = {x ∈ Ω | f(x) = 0}` is a nonempty smooth embedded regular level-set hypersurface of a
   defining function `f ∈ C^∞(Ω)` with nowhere-vanishing gradient `df|_H ≠ 0`,
2. `H` is a **null hypersurface** (`|∇f|_g²|_H = gradNormSq4 g f|_H = 0`),
3. `K` is a nowhere-vanishing Killing vector field on `Ω` that is **null normal** (and hence
   tangent) to `H` (`K^♭|_H = α df|_H` with `α(x) ≠ 0`, i.e.,
   `∑ μ, g_{μν}(x) K^μ(x) = α(x) ∂_ν f(x)`), and
4. `g(K, K)` vanishes to second order along `H` (`g(K, K)|_H = 0` and `d(g(K, K))|_H = 0`,
   equivalent to vanishing surface gravity `κ = 0`). -/
structure IsDegenerateKillingHorizon4
    (g : Sym2Field4) (K : VecField4) (Ω H : Set Vec4) : Prop where
  subset_domain : H ⊆ Ω
  nonempty_horizon : H.Nonempty
  embedded_null_hypersurface :
    ∃ f : Vec4 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f Ω ∧
      H = {x ∈ Ω | f x = 0} ∧
      (∀ x ∈ H, ∃ μ : Fin 4, pderiv4 μ f x ≠ 0) ∧
      (∀ x ∈ H, gradNormSq4 g f x = 0) ∧
      (∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
        ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * K x μ) = α * pderiv4 ν f x)
  killing : IsKillingField4 K g Ω
  generator_nonvanishing : ∀ x ∈ H, K x ≠ 0
  null_on_horizon : ∀ x ∈ H, killingNorm4 K g x = 0
  zero_surface_gravity : ∀ x ∈ H, ∀ μ : Fin 4, pderiv4 μ (killingNorm4 K g) x = 0

/-- Unmarked local `C^k` diffeomorphism-isometry `ψ : (U₁, g₁) → (U₂, g₂)` (`ψ* g₂ = g₁` with
everywhere-nonvanishing Jacobian determinant on `U₁`, imposing no Killing-field preservation,
horizon preservation, coordinate fixing, or spacetime orientation hypothesis). -/
structure IsLocalIsometry4
    (k : ℕ∞) (g₁ g₂ : Sym2Field4) (U₁ U₂ : Set Vec4) (ψ : Vec4 → Vec4) : Prop where
  isOpen_src : IsOpen U₁
  isOpen_dst : IsOpen U₂
  contDiff : ContDiffOn ℝ k ψ U₁
  mapsTo : MapsTo ψ U₁ U₂
  jacobian_det_ne_zero : ∀ x ∈ U₁, (jacobianMat4 ψ x).det ≠ 0
  pullback_metric : ∀ x ∈ U₁, pullbackSym2_4 ψ g₂ x = g₁ x

/-- Unmarked orientation-preserving local `C^k` diffeomorphism-isometry `ψ : (U₁, g₁) → (U₂, g₂)`
(`ψ* g₂ = g₁` with `det(Dψ) > 0` on `U₁`, imposing no Killing-field or horizon preservation). -/
structure IsLocalOrientedIsometry4
    (k : ℕ∞) (g₁ g₂ : Sym2Field4) (U₁ U₂ : Set Vec4) (ψ : Vec4 → Vec4) : Prop where
  isOpen_src : IsOpen U₁
  isOpen_dst : IsOpen U₂
  contDiff : ContDiffOn ℝ k ψ U₁
  mapsTo : MapsTo ψ U₁ U₂
  jacobian_det_pos : ∀ x ∈ U₁, 0 < (jacobianMat4 ψ x).det
  pullback_metric : ∀ x ∈ U₁, pullbackSym2_4 ψ g₂ x = g₁ x

/-! ### Extremal Kerr horizon cross-section data and 4D Near-Horizon Extremal Kerr (NHEK) -/

/-- Boost function `Γ₀(y) = a₀² (1 + y²)` on the extremal Kerr horizon section (`y = cos θ`). -/
def extKerrGamma0 (a₀ y : ℝ) : ℝ :=
  a₀ ^ 2 * (1 + y ^ 2)

/-- Polar metric component `γ_{yy}(y) = a₀² (1 + y²) / (1 - y²)` of the extremal Kerr `S²`
horizon cross-section. -/
def extKerrGyy (a₀ y : ℝ) : ℝ :=
  a₀ ^ 2 * (1 + y ^ 2) / (1 - y ^ 2)

/-- Azimuthal metric component `γ_{φφ}(y) = 4 a₀² (1 - y²) / (1 + y²)` of the extremal Kerr `S²`
horizon cross-section. -/
def extKerrGpp (a₀ y : ℝ) : ℝ :=
  4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)

/-- Open coordinate domain `Ω_NHEK = {x = (v, r, y, φ) ∈ ℝ⁴ | |y| < 1}` covering the two-sided
horizon collar (`r ∈ ℝ`, with degenerate Killing horizon at `{r = 0}`). -/
def nhekDomain4 : Set Vec4 :=
  {x : Vec4 | |x 2| < 1}

/-- Exact 4D Near-Horizon Extremal Kerr (NHEK) metric in boosted Gaussian-null coordinates
`x = (v, r, y, φ)` with scale `a₀ > 0`:
`g_NHEK = Γ₀(y) (-r² dv² + 2 dv dr) + γ_{yy}(y) dy² + γ_{φφ}(y) (dφ + r dv)²`. -/
def nhekMetric4 (a₀ : ℝ) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let y := x 2
  let gam0 := extKerrGamma0 a₀ y
  let gyy := extKerrGyy a₀ y
  let gpp := extKerrGpp a₀ y
  !![(-gam0 + gpp) * r ^ 2, gam0, 0, r * gpp;
     gam0,                  0,    0, 0;
     0,                     0,    gyy, 0;
     r * gpp,               0,    0, gpp]

end TruthMines.BlackHoleUniqueness
