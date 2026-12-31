module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
public import TruthMines.Core.Geometry.Lorentzian.ChartFrame
public import TruthMines.Core.Geometry.Lorentzian.ChartIndex
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
public import TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
public import TruthMines.Core.Geometry.Lorentzian.TimelikeFrame

/-!
# Shared geometric vocabulary for `TruthMines.Results.BlackHoleUniqueness`

Definitions from `Defs`, `ManifoldConnection` and `IntrinsicSignature`
(also imported by `TruthMines.Results.StrongCosmicCensorship.Statement`).
The open metric realization uses the shared finite-dimensional Core construction.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section DefsPart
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


end TruthMines.BlackHoleUniqueness
end DefsPart

section ManifoldConnectionPart
open Set Bundle
open scoped ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
namespace TruthMines.BlackHoleUniqueness.ManifoldConnection
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- Metric coefficients in an arbitrary actual chart. This total function
only carries a geometric meaning on the chart target. -/
def metricInChart4 (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) : Sym2Field4 := fun y i j =>
  let x := c.symm y
  g.form x (AtlasChart.field c (basisVec4 i) x) (AtlasChart.field c (basisVec4 j) x)


end TruthMines.BlackHoleUniqueness.ManifoldConnection
end ManifoldConnectionPart

section IntrinsicSignaturePart
open Set Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuum
open TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
local notation "I₄" => 𝓘(ℝ,Vec4)

/-- Associate a genuine smooth intrinsic Lorentzian metric to the signed coordinate field.
No choices of a continuous or oriented timelike vector field are made. -/
def lorentzianOfComponents (U : TopologicalSpace.Opens Vec4) (h : Sym2Field4)
    (hs : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z i j) U)
    (hL : IsLorentzianMetric4 h U) : LorentzianMetric I₄ U where
  toPseudoRiemannianMetric := metricOfComponents U h hs (fun z hz => (hL z hz).isSymm)
    (fun z hz => ne_of_lt (hL z hz).det_neg)
  index_one := fun x => by
    have hmat_eq (A : Matrix (Fin 4) (Fin 4) ℝ) (v w : Vec4) :
        matrixPair A v w = bilinForm4 A v w := matrixPair_apply A v w
    have hA := hL x x.prop
    let A := h x
    let B := Matrix.toBilin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis A
    obtain ⟨t, ht⟩ := hA.timelike_exists
    obtain ⟨e₁, e₂, e₃, he⟩ := hA.spacelike3_exists
    let S : (Fin 3 → ℝ) →ₗ[ℝ] Vec4 :=
      (LinearMap.proj 0).smulRight e₁ + (LinearMap.proj 1).smulRight e₂ + (LinearMap.proj 2).smulRight e₃
    have hd : Module.finrank ℝ Vec4 = Module.finrank ℝ (Fin 3 → ℝ) + 1 := by
      simp [Vec4]
    have hB : B.IsSymm := (Matrix.isSymm_toBilin_iff_isSymm _).2 hA.isSymm
    have hS (w : Fin 3 → ℝ) (hw : w ≠ 0) : 0 < B (S w) (S w) := by
      have hh : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
        by_contra! hh; apply hw; funext i; fin_cases i <;> simp [hh]
      change 0 < matrixPair A (w 0 • e₁ + w 1 • e₂ + w 2 • e₃) (w 0 • e₁ + w 1 • e₂ + w 2 • e₃)
      rw [hmat_eq]; exact he _ _ _ hh
    have hneg : B t t < 0 := by
      change matrixPair A t t < 0; rw [hmat_eq]; exact ht
    exact Inertia.normalized_timelike_of_spacelike_frame B hB S hd hS hneg


end TruthMines.BlackHoleUniqueness.ManifoldVacuum
end IntrinsicSignaturePart
