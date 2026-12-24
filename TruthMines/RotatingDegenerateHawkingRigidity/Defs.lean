module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Smooth 4D Einstein Vacuum Geometry and Rotating Mean-Degenerate Horizon Data

Core four-dimensional differential-geometric definitions on `ℝ⁴`
(`Vec4 := EuclideanSpace ℝ (Fin 4)`) for smooth (`C^∞`, non-analytic) Hawking local rigidity at a
rotating mean-degenerate (`⟨κ⟩ = 0`) horizon component in 4D pure-vacuum general relativity:

* Exact 4D Lorentzian signature `(-, +, +, +)` metrics (`IsLorentzianMatrix4`,
  `IsLorentzianMetric4`), Levi-Civita Christoffel symbols (`christoffel4`), Riemann and Ricci
  curvature (`riemann4`, `ricci4`), directional covariant derivatives (`covDerivAlongVec4`,
  `covDerivVec4`), Lie brackets (`lieBracket4`), metric Lie derivatives (`lieDerivMetric4`),
  Killing vector fields (`IsKillingField4`), and the exact `C^∞` 4D pure-vacuum Einstein equations
  `Ric(g) = 0` (`SatisfiesEinsteinVacuum4`).
* Degenerate (`κ = 0`) Killing horizons with affinely geodesic null generators
  (`IsDegenerateKillingHorizon4`) and smooth effective `2π`-periodic `S¹` Killing flows
  (`IsEffectivePeriodicKillingFlow4`).
* Coordinate-free entry data for a smooth 4D stationary pure-vacuum rotating mean-degenerate
  horizon component with compact `S²` cross-sections (`RotatingMeanDegenerateHorizonData4`),
  imposing **no** second Killing vector field, **no** constant surface gravity at entry, **no**
  real analyticity, **no** bifurcation sphere, **no** small-spin or near-Kerr closeness, and **no**
  non-trapping hypothesis, following P. T. Chruściel (`arXiv:2305.07329`, §3, eq. (3.7) and
  Proposition 3.1) and S. Hollands and A. Ishibashi (*Commun. Math. Phys.* **291** (2009),
  443–471, `arXiv:0809.2659`, §2). Because any smooth tubular collar `ℝ × S² × (-ε, ε)` around a
  single connected horizon component `H ≅ ℝ × S²` embeds smoothly as an open subset `Ω ⊆ ℝ⁴`
  (embedding `S² × (-ε, ε)` as an open spherical shell in `ℝ³ \ {0}`), formulating the local collar
  rigidity theorem on an open domain `Ω ⊆ ℝ⁴` captures full `4`-manifold generality.
* Explicit pole-free 4D Kerr–Schild extremal Kerr spacetime (`kerrSchildExtremalKerrMetric4`,
  `M = a > 0`) serving as the global entry and exit non-vacuity and model-fidelity witness.
-/

@[expose] public section

noncomputable section

open Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### 1. Ambient 4D and 3D Euclidean coordinate spaces -/

/-- Four-dimensional spacetime coordinate space `ℝ⁴`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Three-dimensional auxiliary Euclidean space `ℝ³` hosting the unit `2`-sphere `unitSphere2`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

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

/-- Standard `i`-th coordinate basis vector `e_i` in `ℝ³`. -/
def basisVec3 (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Explicit constructor `(u₀, u₁, u₂) ∈ ℝ³`. -/
def mkVec3 (u₀ u₁ u₂ : ℝ) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![u₀, u₁, u₂]

@[simp] lemma mkVec3_zero (u₀ u₁ u₂ : ℝ) : mkVec3 u₀ u₁ u₂ 0 = u₀ := rfl
@[simp] lemma mkVec3_one (u₀ u₁ u₂ : ℝ) : mkVec3 u₀ u₁ u₂ 1 = u₁ := rfl
@[simp] lemma mkVec3_two (u₀ u₁ u₂ : ℝ) : mkVec3 u₀ u₁ u₂ 2 = u₂ := rfl

/-- Unit `2`-sphere `S² = {q ∈ ℝ³ | ‖q‖ = 1}`. -/
def unitSphere2 : Set Vec3 :=
  {q : Vec3 | ‖q‖ = 1}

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

/-! ### 2. 4D Lorentzian Einstein vacuum equations, connections, and Killing horizons -/

/-- Exact 4D Lorentzian metric condition of signature `(-, +, +, +) = (1, 3)`: `M` is symmetric
with `det M < 0`, admits a timelike vector `t`, and is strictly positive-definite on a 3D
spacelike subspace `span{e₁, e₂, e₃}` (ruling out signatures `(3, 1)` and `(2, 2)` by
Sylvester's law of inertia). -/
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

/-- Exact `C^∞` 4D pure-vacuum (`Λ = 0`) Einstein equations `Ric(g) = 0` on an open domain
`Ω ⊆ ℝ⁴`. -/
structure SatisfiesEinsteinVacuum4 (g : Sym2Field4) (Ω : Set Vec4) : Prop where
  isOpen_domain : IsOpen Ω
  smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω
  lorentzian : IsLorentzianMetric4 g Ω
  ricci_zero : ∀ x ∈ Ω, ∀ μ ν : Fin 4, ricci4 g x μ ν = 0

/-- Directional Levi-Civita covariant derivative `(∇_v Y)(x)` of a vector field `Y` along a
tangent vector `v ∈ ℝ⁴` at `x`. -/
def covDerivAlongVec4 (g : Sym2Field4) (v : Vec4) (Y : VecField4) (x : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun σ =>
    ∑ μ : Fin 4, v μ *
      (pderiv4 μ (fun z => Y z σ) x + ∑ ν : Fin 4, christoffel4 g x σ μ ν * Y x ν)

/-- Levi-Civita covariant derivative `(∇_X Y)(x)` of `Y` along `X`. -/
def covDerivVec4 (g : Sym2Field4) (X Y : VecField4) (x : Vec4) : Vec4 :=
  covDerivAlongVec4 g (X x) Y x

/-- Lie bracket `[X, Y](x)` of two vector fields on `ℝ⁴`. -/
def lieBracket4 (X Y : VecField4) (x : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun σ =>
    ∑ μ : Fin 4,
      (X x μ * pderiv4 μ (fun z => Y z σ) x - Y x μ * pderiv4 μ (fun z => X z σ) x)

/-- Lie derivative `(ℒ_K g)_{μν}(x) = K^σ ∂_σ g_{μν} + g_{σν} ∂_μ K^σ + g_{μσ} ∂_ν K^σ`. -/
def lieDerivMetric4 (K : VecField4) (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  (∑ σ : Fin 4, K x σ * pderiv4 σ (fun z => g z μ ν) x) +
  (∑ σ : Fin 4, g x σ ν * pderiv4 μ (fun z => K z σ) x) +
  (∑ σ : Fin 4, g x μ σ * pderiv4 ν (fun z => K z σ) x)

/-- `K` is a Killing vector field of `g` on `Ω` (`ℒ_K g = 0`). -/
def IsKillingField4 (K : VecField4) (g : Sym2Field4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω, ∀ μ ν : Fin 4, lieDerivMetric4 K g x μ ν = 0

/-- `4 × 4` Jacobian matrix `J_{m, a}(x) = ∂_a Φ^m(x)` of a map `Φ : ℝ⁴ → ℝ⁴`. -/
def jacobianMat4 (Φ : Vec4 → Vec4) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun m a => pderiv4 a (fun z => Φ z m) x

/-- Covariant `(0, 2)` tensor pullback `(Φ^* T)(x) = J(x)ᵀ T(Φ(x)) J(x)`. -/
def pullbackSym2_4 (Φ : Vec4 → Vec4) (T : Sym2Field4) : Sym2Field4 :=
  fun x => (jacobianMat4 Φ x).transpose * T (Φ x) * jacobianMat4 Φ x

/-- Scalar Killing norm `N_K(x) = g_x(K(x), K(x))` of a vector field `K`. -/
def killingNorm4 (K : VecField4) (g : Sym2Field4) (x : Vec4) : ℝ :=
  quadForm4 (g x) (K x)

/-- Lorentzian gradient vector field `(∇^♯ f)^μ(x) = ∑_ν g^{μν}(x) ∂_ν f(x)`. -/
def lorentzGrad4 (g : Sym2Field4) (f : Vec4 → ℝ) (x : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    ∑ ν : Fin 4, (g x)⁻¹ μ ν * pderiv4 ν f x

/-- Lorentzian squared gradient norm `|∇f|_g²(x) = g^{μν}(x) ∂_μ f(x) ∂_ν f(x)`. -/
def gradNormSq4 (g : Sym2Field4) (f : Vec4 → ℝ) (x : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, (g x)⁻¹ μ ν * pderiv4 μ f x * pderiv4 ν f x

/-- A smooth embedded null hypersurface `H ⊆ U` is a degenerate (`κ = 0`) Killing horizon of
`(g, K)` on `U` with affinely geodesic null generators (`∇_K K|_H = 0`) if:
1. `H = {x ∈ U | f(x) = 0}` is a nonempty smooth embedded regular null level-set hypersurface,
2. `K ∈ C^∞(U)` is a nowhere-vanishing Killing vector field on `U` that is null normal to `H`,
3. `g(K, K)` vanishes to second order along `H` (`g(K, K)|_H = 0` and `d(g(K, K))|_H = 0`), and
4. `K` is affinely geodesic along `H` (`∇_K K|_H = 0`). -/
structure IsDegenerateKillingHorizon4
    (g : Sym2Field4) (K : VecField4) (U H : Set Vec4) : Prop where
  isOpen_domain : IsOpen U
  subset_domain : H ⊆ U
  nonempty_horizon : H.Nonempty
  embedded_null_hypersurface :
    ∃ f : Vec4 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      H = {x ∈ U | f x = 0} ∧
      (∀ x ∈ H, ∃ μ : Fin 4, pderiv4 μ f x ≠ 0) ∧
      (∀ x ∈ H, gradNormSq4 g f x = 0) ∧
      (∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
        ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * K x μ) = α * pderiv4 ν f x)
  smooth_K : ContDiffOn ℝ (⊤ : ℕ∞) K U
  killing_K : IsKillingField4 K g U
  generator_nonvanishing : ∀ x ∈ H, K x ≠ 0
  null_on_horizon : ∀ x ∈ H, killingNorm4 K g x = 0
  zero_surface_gravity : ∀ x ∈ H, ∀ μ : Fin 4, pderiv4 μ (killingNorm4 K g) x = 0
  affinely_geodesic : ∀ x ∈ H, covDerivVec4 g K K x = 0

/-- Smooth effective `2π`-periodic `S¹` Killing flow `(ΦZ, Z)` on `U` commuting with `(ΦT, T)` and
preserving the horizon `H ⊆ U` with minimal period `2π`. -/
structure IsEffectivePeriodicKillingFlow4
    (g : Sym2Field4) (T : VecField4) (ΦT : ℝ → Vec4 → Vec4)
    (Z : VecField4) (ΦZ : ℝ → Vec4 → Vec4) (U H : Set Vec4) : Prop where
  isOpen_domain : IsOpen U
  horizon_subset : H ⊆ U
  stationary_invariant : ∀ s : ℝ, MapsTo (ΦT s) U U
  smooth_Z : ContDiffOn ℝ (⊤ : ℕ∞) Z U
  killing_Z : IsKillingField4 Z g U
  smooth_flow_Z : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) (Set.univ ×ˢ U)
  flow_mapsTo : ∀ θ : ℝ, MapsTo (ΦZ θ) U U
  horizon_mapsTo : ∀ θ : ℝ, MapsTo (ΦZ θ) H H
  flow_zero : ∀ x ∈ U, ΦZ 0 x = x
  flow_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x)
  flow_period_two_pi : ∀ x ∈ U, ΦZ (2 * Real.pi) x = x
  flow_effective_on_horizon :
    ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ H, ΦZ θ x ≠ x
  flow_isometry : ∀ θ : ℝ, ∀ x ∈ U, pullbackSym2_4 (ΦZ θ) g x = g x
  flow_generator : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0
  commutes_with_T : ∀ x ∈ U, lieBracket4 T Z x = 0
  flows_commute : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x)

/-! ### 3. Coordinate-free entry data for a rotating mean-degenerate `S²` horizon component -/

/-- Global polynomial orthogonal projection `P_q(u) = u - ⟨q, u⟩ q` onto `T_q S² ⊂ ℝ³` (smooth and
pole-free everywhere on `ℝ³`). -/
def sphereTangentProj3 (q u : Vec3) : Vec3 :=
  u - (@inner ℝ Vec3 _ q u) • q

/-- Pole-free `3 × 3` augmented intrinsic Gram matrix
`G_q(i, j) = q_i q_j + g_{ι(q)}(dι_q(P_q e_i), dι_q(P_q e_j))` of the section `Σ₀ = ι '' unitSphere2`
at `q ∈ unitSphere2`. On `T_q S² ⊕ ℝ q`, `G_q` is block-diagonal `γ_q ⊕ 1`, so `G_q` is globally
`C^∞` and strictly positive-definite across all of `unitSphere2` (including both poles), with
`det G_q` equal to the square of the intrinsic Riemannian area density `dμ_γ / dμ_{S²}`. -/
def sectionGramMat3 (g : Sym2Field4) (ι : Vec3 → Vec4) (q : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    q i * q j +
      bilinForm4 (g (ι q))
        (fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 i)))
        (fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 j)))

/-- Pole-free intrinsic Riemannian area density `√(det G_q) = dμ_γ / dμ_{S²}` on `unitSphere2`. -/
def sectionAreaDensity3 (g : Sym2Field4) (ι : Vec3 → Vec4) (q : Vec3) : ℝ :=
  Real.sqrt (sectionGramMat3 g ι q).det

/-- Intrinsic `T_q S²` parameter `u_s(q) ∈ T_q S²` of the `g`-orthogonal projection `s(ι q)` of
`T(ι q)` onto `T_{ι(q)} Σ₀`, globally smooth and pole-free across `unitSphere2`. -/
def sectionShiftParam3 (g : Sym2Field4) (T : VecField4) (ι : Vec3 → Vec4) (q : Vec3) : Vec3 :=
  let Ginv := (sectionGramMat3 g ι q)⁻¹
  let b : Fin 3 → ℝ := fun j =>
    bilinForm4 (g (ι q)) (T (ι q)) (fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 j)))
  ∑ i : Fin 3, (∑ j : Fin 3, Ginv i j * b j) • sphereTangentProj3 q (basisVec3 i)

/-- Pole-free intrinsic `g`-orthogonal shift vector `s₀(q) = dι_q(u_s(q)) ∈ T_{ι(q)} Σ₀`. -/
def sectionShiftVec4 (g : Sym2Field4) (T : VecField4) (ι : Vec3 → Vec4) (q : Vec3) : Vec4 :=
  fderiv ℝ ι q (sectionShiftParam3 g T ι q)

/-- Pole-free slicing-normalized null generator `n₀(q) = T(ι q) - s₀(q)` along `Σ₀ = ι '' unitSphere2`
(Hollands–Ishibashi `arXiv:0809.2659`, §2, eq. (4); Chruściel `arXiv:2305.07329`, §3,
eq. (3.6)–(3.7)). -/
def sectionGeneratorVec4 (g : Sym2Field4) (T : VecField4) (ι : Vec3 → Vec4) (q : Vec3) : Vec4 :=
  T (ι q) - sectionShiftVec4 g T ι q

/-- Pole-free intrinsic 4D Levi-Civita covariant acceleration `(∇_n n)(ι q)` of the `ΦT`-invariant
slicing-normalized null generator `n(ΦT v (ι q)) = (dΦT_v)_{ι(q)}(n₀(q))` evaluated at `ι q ∈ Σ₀`:
because `(d/dv)|_{v=0} (dΦT_v)_{ι(q)}(n₀(q)) = (dT)_{ι(q)}(n₀(q))` and `n₀(q) = T(ι q) - dι_q(u_s(q))`,
`(D_n n)(ι q) = (dT)_{ι(q)}(n₀(q)) - (dn₀)_q(u_s(q))` globally across `unitSphere2` (including both
poles). -/
def sectionGeneratorAccel4 (g : Sym2Field4) (T : VecField4) (ι : Vec3 → Vec4) (q : Vec3) : Vec4 :=
  let p := ι q
  let n0 := sectionGeneratorVec4 g T ι q
  let us := sectionShiftParam3 g T ι q
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun σ =>
    fderiv ℝ (fun z => T z σ) p n0 -
    fderiv ℝ (fun w => sectionGeneratorVec4 g T ι w σ) q us +
    ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g p σ μ ν * n0 μ * n0 ν

/-- Pole-free intrinsic slicing-normalized surface gravity function `α(q)` on `unitSphere2`
characterized by `∇_n n = α n` along `H` (Chruściel `arXiv:2305.07329`, §3, eq. (3.6)–(3.7)). -/
def sectionSurfaceGravity3 (g : Sym2Field4) (T : VecField4) (ι : Vec3 → Vec4) (q : Vec3) : ℝ :=
  let n0 := sectionGeneratorVec4 g T ι q
  let acc := sectionGeneratorAccel4 g T ι q
  (@inner ℝ Vec4 _ n0 acc) / ‖n0‖ ^ 2

/-- Standard cylindrical equal-area spherical parameterization
`(y, φ) ↦ (√(1 - y²) cos φ, √(1 - y²) sin φ, y)` with unit round Jacobian `dμ_{S²} = dy dφ` on
`[-1, 1] × [0, 2π]`. -/
def sphereChart2 (y φ : ℝ) : Vec3 :=
  mkVec3 (Real.sqrt (1 - y ^ 2) * Real.cos φ) (Real.sqrt (1 - y ^ 2) * Real.sin φ) y

/-- Stationary horizon chart `(v, y, φ) ↦ ΦT v (ι (sphereChart2 y φ))` along `H`. -/
def horizonChart4 (ΦT : ℝ → Vec4 → Vec4) (ι : Vec3 → Vec4) (v y φ : ℝ) : Vec4 :=
  ΦT v (ι (sphereChart2 y φ))

/-- Tangent vector `∂_v Ψ_H(v, y, φ)` along the stationary flow on `H`. -/
def horizonChartDv4 (ΦT : ℝ → Vec4 → Vec4) (ι : Vec3 → Vec4) (v y φ : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun σ =>
    deriv (fun s => horizonChart4 ΦT ι s y φ σ) v

/-- Tangent vector `∂_y Ψ_H(v, y, φ)` along a horizon cross-section `Σ_v` (retained for
calibrating the pole-free definitions against the `(y, φ)` spherical chart in
`SectionCalibration.lean`). -/
def horizonChartDy4 (ΦT : ℝ → Vec4 → Vec4) (ι : Vec3 → Vec4) (v y φ : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun σ =>
    deriv (fun z => horizonChart4 ΦT ι v z φ σ) y

/-- Tangent vector `∂_φ Ψ_H(v, y, φ)` along a horizon cross-section `Σ_v` (retained for
calibrating the pole-free definitions against the `(y, φ)` spherical chart in
`SectionCalibration.lean`). -/
def horizonChartDphi4 (ΦT : ℝ → Vec4 → Vec4) (ι : Vec3 → Vec4) (v y φ : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun σ =>
    deriv (fun ψ => horizonChart4 ΦT ι v y ψ σ) φ

/-- Determinant `Δ_γ(y, φ) = γ_{yy} γ_{φφ} - γ_{yφ}²` of the induced 2D Riemannian metric on
`Σ₀ = ι '' unitSphere2` in `(y, φ)` coordinates (retained as a spherical-chart calibration target
and proved in `SectionCalibration.lean` to equal
`(sectionGramMat3 g ι (sphereChart2 y φ)).det` everywhere on `(-1, 1) × ℝ`). -/
def sectionMetricDet2 (g : Sym2Field4) (ΦT : ℝ → Vec4 → Vec4) (ι : Vec3 → Vec4)
    (y φ : ℝ) : ℝ :=
  let p := horizonChart4 ΦT ι 0 y φ
  let Ey := horizonChartDy4 ΦT ι 0 y φ
  let Ep := horizonChartDphi4 ΦT ι 0 y φ
  let g11 := quadForm4 (g p) Ey
  let g22 := quadForm4 (g p) Ep
  let g12 := bilinForm4 (g p) Ey Ep
  g11 * g22 - g12 ^ 2

/-- Coordinates `(s^y(y, φ), s^φ(y, φ))` of the canonical `g`-orthogonal projection `s` of `T`
onto `T Σ_v` away from the poles `y = ±1` (retained for spherical-chart calibration in
`SectionCalibration.lean`). -/
def slicingShiftCoords2 (g : Sym2Field4) (ΦT : ℝ → Vec4 → Vec4) (ι : Vec3 → Vec4)
    (y φ : ℝ) : ℝ × ℝ :=
  let p := horizonChart4 ΦT ι 0 y φ
  let Ev := horizonChartDv4 ΦT ι 0 y φ
  let Ey := horizonChartDy4 ΦT ι 0 y φ
  let Ep := horizonChartDphi4 ΦT ι 0 y φ
  let g11 := quadForm4 (g p) Ey
  let g22 := quadForm4 (g p) Ep
  let g12 := bilinForm4 (g p) Ey Ep
  let detG := g11 * g22 - g12 ^ 2
  let b1 := bilinForm4 (g p) Ev Ey
  let b2 := bilinForm4 (g p) Ev Ep
  ((g22 * b1 - g12 * b2) / detG, (g11 * b2 - g12 * b1) / detG)

/-- Coordinate expression `n(v, y, φ) = ∂_v Ψ_H - s^y ∂_y Ψ_H - s^φ ∂_φ Ψ_H` of the
slicing-normalized null generator away from the poles `y = ±1` (retained as a spherical-chart
calibration target and proved in `SectionCalibration.lean` to agree identically at `v = 0` with
`sectionGeneratorVec4 g T ι (sphereChart2 y φ)` on `(-1, 1) × ℝ`). -/
def slicingGeneratorChart4 (g : Sym2Field4) (ΦT : ℝ → Vec4 → Vec4) (ι : Vec3 → Vec4)
    (v y φ : ℝ) : Vec4 :=
  let sc := slicingShiftCoords2 g ΦT ι y φ
  horizonChartDv4 ΦT ι v y φ - sc.1 • horizonChartDy4 ΦT ι v y φ -
    sc.2 • horizonChartDphi4 ΦT ι v y φ

/-- Intrinsic Riemannian surface integral `∫_{Σ₀} α dμ_γ` of the pole-free slicing-normalized
generator acceleration `α` over `Σ₀ = ι '' unitSphere2` (numerator of Chruściel's mean surface
gravity `⟨κ⟩ = (1 / A) ∫_{Σ₀} α dμ_γ`, `arXiv:2305.07329`, eq. (3.7)). Because both
`sectionSurfaceGravity3` and `sectionAreaDensity3` are globally continuous on `unitSphere2` and
`sphereChart2` has unit round Jacobian `dμ_{S²} = dy dφ`, the integrand is globally continuous and
integrable on the entire closed rectangle `[-1, 1] × [0, 2π]` including both poles `y = ±1`. -/
def totalSurfaceGravityIntegral4 (g : Sym2Field4) (T : VecField4) (ι : Vec3 → Vec4) :
    ℝ :=
  ∫ y in (-1 : ℝ)..1,
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      sectionSurfaceGravity3 g T ι (sphereChart2 y φ) *
        sectionAreaDensity3 g ι (sphereChart2 y φ)

/-- Coordinate-free entry hypotheses for a smooth (`C^∞`) 4D stationary pure-vacuum rotating
mean-degenerate horizon component `H ⊆ Ω` with compact `S²` cross-sections `Σ₀ = ι '' unitSphere2`:
* `SatisfiesEinsteinVacuum4 g Ω` (`C^∞`, signature `(-, +, +, +)`, `Ric(g) = 0`),
* smooth complete stationary Killing flow `(T, ΦT)` on `Ω`,
* smooth embedded regular non-expanding null horizon `H = {x ∈ Ω | f_H x = 0}` cut out by a smooth
  `ΦT`-invariant defining function `f_H` on `Ω` (`fH_stationary : ∀ s, ∀ x ∈ Ω, f_H (ΦT s x) = f_H x`;
  on any stationary black hole horizon collar `Ω ≅ ℝ × (Σ ∩ Ω)` admitting a `T`-transverse partial
  Cauchy slice `Σ`, dragging a smooth spatial defining function of `H ∩ Σ` in `Σ` along `ΦT`
  furnishes such a `ΦT`-invariant `f_H`, as realized globally by `kerrSchildHorizonDefFn4`),
* smooth compact spacelike `S²` cross-section `Σ₀ = ι '' unitSphere2 ⊆ H` (`section_mapsTo`)
  globally slicing `H` transversely under `ΦT` (smooth across both poles of `S²`),
* **nonzero induced rotation** (`T` is not everywhere tangent to the null generators of `H`), and
* **zero mean surface gravity** (`∫_{Σ₀} α dμ_γ = 0`).

No second Killing field, constant surface gravity, real analyticity, bifurcation sphere, small spin,
spacelike-graph condition (`Λ > 0`), agreement with Kerr to positive transverse order, or
non-trapping condition is assumed. -/
structure RotatingMeanDegenerateHorizonData4
    (g : Sym2Field4) (T : VecField4) (ΦT : ℝ → Vec4 → Vec4)
    (Ω H : Set Vec4) (f_H : Vec4 → ℝ) (ι : Vec3 → Vec4) : Prop where
  vacuum : SatisfiesEinsteinVacuum4 g Ω
  smooth_T : ContDiffOn ℝ (⊤ : ℕ∞) T Ω
  killing_T : IsKillingField4 T g Ω
  smooth_flow_T : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) (Set.univ ×ˢ Ω)
  flow_mapsTo : ∀ s : ℝ, MapsTo (ΦT s) Ω Ω
  flow_zero : ∀ x ∈ Ω, ΦT 0 x = x
  flow_add : ∀ s₁ s₂ : ℝ, ∀ x ∈ Ω, ΦT (s₁ + s₂) x = ΦT s₁ (ΦT s₂ x)
  flow_generator : ∀ x ∈ Ω, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0
  smooth_fH : ContDiffOn ℝ (⊤ : ℕ∞) f_H Ω
  horizon_def : H = {x ∈ Ω | f_H x = 0}
  fH_stationary : ∀ s : ℝ, ∀ x ∈ Ω, f_H (ΦT s x) = f_H x
  fH_regular : ∀ x ∈ H, ∃ μ : Fin 4, pderiv4 μ f_H x ≠ 0
  fH_null : ∀ x ∈ H, gradNormSq4 g f_H x = 0
  smooth_section : ContDiff ℝ (⊤ : ℕ∞) ι
  section_mapsTo : MapsTo ι unitSphere2 H
  section_inj : InjOn ι unitSphere2
  section_spacelike :
    ∀ q ∈ unitSphere2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 → u ≠ 0 →
      0 < quadForm4 (g (ι q)) (fderiv ℝ ι q u)
  horizon_slicing : H = {p : Vec4 | ∃ s : ℝ, ∃ q ∈ unitSphere2, ΦT s (ι q) = p}
  slicing_bijective :
    ∀ s₁ s₂ : ℝ, ∀ q₁ ∈ unitSphere2, ∀ q₂ ∈ unitSphere2,
      ΦT s₁ (ι q₁) = ΦT s₂ (ι q₂) → s₁ = s₂ ∧ q₁ = q₂
  slicing_transverse :
    ∀ q ∈ unitSphere2, T (ι q) ∉ (fderiv ℝ ι q) '' {u : Vec3 | @inner ℝ Vec3 _ q u = 0}
  non_expanding :
    ∀ q ∈ unitSphere2, ∀ E₁ E₂ : Vec4,
      E₁ ∈ (fderiv ℝ ι q) '' {u : Vec3 | @inner ℝ Vec3 _ q u = 0} →
      E₂ ∈ (fderiv ℝ ι q) '' {u : Vec3 | @inner ℝ Vec3 _ q u = 0} →
      quadForm4 (g (ι q)) E₁ = 1 →
      quadForm4 (g (ι q)) E₂ = 1 →
      bilinForm4 (g (ι q)) E₁ E₂ = 0 →
      bilinForm4 (g (ι q)) (covDerivAlongVec4 g E₁ (lorentzGrad4 g f_H) (ι q)) E₁ +
        bilinForm4 (g (ι q)) (covDerivAlongVec4 g E₂ (lorentzGrad4 g f_H) (ι q)) E₂ = 0
  rotating : ∃ x ∈ H, ¬ ∃ c : ℝ, T x = c • lorentzGrad4 g f_H x
  zero_mean_surface_gravity : totalSurfaceGravityIntegral4 g T ι = 0

/-- Standard Minkowski metric `η = diag(-1, 1, 1, 1)` on `ℝ⁴`. -/
def minkowskiMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-! ### 4. Explicit global pole-free 4D Kerr–Schild extremal Kerr witness (`M = a > 0`) -/

/-- Oblate spheroidal Kerr–Schild radius `r_KS(x)` solving
`(x₁² + x₂²) / (r² + a²) + x₃² / r² = 1` outside the ring singularity `{x₃ = 0, x₁² + x₂² = a²}`:
`2 r_KS² = (|x⃗|² - a²) + √((|x⃗|² - a²)² + 4 a² x₃²)`. -/
def kerrSchildRadiusSq4 (a : ℝ) (x : Vec4) : ℝ :=
  let ρ2 := (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a ^ 2
  (ρ2 + Real.sqrt (ρ2 ^ 2 + 4 * a ^ 2 * (x 3) ^ 2)) / 2

/-- Positive Kerr–Schild radius `r_KS(x) = √(kerrSchildRadiusSq4 a x)`. -/
def kerrSchildRadius4 (a : ℝ) (x : Vec4) : ℝ :=
  Real.sqrt (kerrSchildRadiusSq4 a x)

/-- Kerr–Schild null covector `ℓ_μ(x) = (1, (r x₁ + a x₂)/(r² + a²), (r x₂ - a x₁)/(r² + a²), x₃/r)`
satisfying `η^{μν} ℓ_μ ℓ_ν = 0`. -/
def kerrSchildNullCov4 (a : ℝ) (x : Vec4) : Fin 4 → ℝ :=
  let r := kerrSchildRadius4 a x
  ![1,
    (r * x 1 + a * x 2) / (r ^ 2 + a ^ 2),
    (r * x 2 - a * x 1) / (r ^ 2 + a ^ 2),
    (x 3) / r]

/-- Kerr–Schild scalar profile `H(x) = a r³ / (r⁴ + a² x₃²)` for extremal Kerr (`M = a > 0`). -/
def kerrSchildProfile4 (a : ℝ) (x : Vec4) : ℝ :=
  let r := kerrSchildRadius4 a x
  a * r ^ 3 / (r ^ 4 + a ^ 2 * (x 3) ^ 2)

/-- Exact 4D Kerr–Schild extremal Kerr metric `g_{μν} = η_{μν} + 2 H ℓ_μ ℓ_ν` (`M = a > 0`),
smooth and pole-free across the entire exterior and horizon collar `{r_KS(x) > a / 2} ⊆ ℝ⁴`. -/
def kerrSchildExtremalKerrMetric4 (a : ℝ) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let H := kerrSchildProfile4 a x
  let l := kerrSchildNullCov4 a x
  fun μ ν => minkowskiMat4 μ ν + 2 * H * l μ * l ν

/-- Open collar-plus-exterior domain `Ω_KS(a) = {x ∈ ℝ⁴ | a / 2 < r_KS(x)}` containing both the
degenerate horizon `H_KS(a) = {r_KS(x) = a}` and the asymptotically flat exterior `r_KS → ∞`. -/
def kerrSchildDomain4 (a : ℝ) : Set Vec4 :=
  {x : Vec4 | a / 2 < kerrSchildRadius4 a x}

/-- Horizon defining function `f_KS(x) = r_KS(x) - a` on `Ω_KS(a)`. -/
def kerrSchildHorizonDefFn4 (a : ℝ) (x : Vec4) : ℝ :=
  kerrSchildRadius4 a x - a

/-- Future event horizon `H_KS(a) = {x ∈ Ω_KS(a) | r_KS(x) - a = 0}` of Kerr–Schild extremal Kerr
(the smooth cylinder `ℝ × {(x₁² + x₂²)/(2a²) + x₃²/a² = 1}`). -/
def kerrSchildHorizon4 (a : ℝ) : Set Vec4 :=
  {x ∈ kerrSchildDomain4 a | kerrSchildHorizonDefFn4 a x = 0}

/-- Stationary time-translation Killing field `T_KS = ∂_t = e₀` and its complete flow `ΦT_KS`. -/
def kerrSchildStationaryVec4 : VecField4 :=
  fun _ => basisVec4 0

/-- Complete stationary translation flow `ΦT_KS s x = x + s • e₀`. -/
def kerrSchildStationaryFlow4 (s : ℝ) (x : Vec4) : Vec4 :=
  x + s • basisVec4 0

/-- Rotational Killing vector field `Z_KS(x) = (0, -x₂, x₁, 0)` and its `2π`-periodic flow. -/
def kerrSchildAxialVec4 : VecField4 :=
  fun x => mkVec4 0 (-x 2) (x 1) 0

/-- `2π`-periodic axial rotation flow `ΦZ_KS θ (t, x₁, x₂, x₃)` around the `x₃`-axis. -/
def kerrSchildAxialFlow4 (θ : ℝ) (x : Vec4) : Vec4 :=
  mkVec4 (x 0) (Real.cos θ * x 1 - Real.sin θ * x 2)
    (Real.sin θ * x 1 + Real.cos θ * x 2) (x 3)

/-- Global pole-free linear embedding `ι_KS(a) : S² → Σ₀ ⊂ H_KS(a)`,
`q ↦ (0, √2 a q₁, √2 a q₂, a q₃)`, parameterizing the `t = 0` ellipsoidal horizon cross-section. -/
def kerrSchildSphereEmbed4 (a : ℝ) (q : Vec3) : Vec4 :=
  mkVec4 0 (Real.sqrt 2 * a * q 0) (Real.sqrt 2 * a * q 1) (a * q 2)

end TruthMines.RotatingDegenerateHawkingRigidity
