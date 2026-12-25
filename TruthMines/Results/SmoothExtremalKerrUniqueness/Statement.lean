/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Connected.Basic

/-!
# Smooth (`C^∞`, Non-Analytic) Uniqueness of 4D Rotating Degenerate Vacuum Black Holes

Formal specification of two paired public theorems for global smooth (`C^∞`, without real
analyticity) uniqueness of four-dimensional asymptotically flat stationary pure-vacuum
(`Ric(g) = 0`, `Λ = 0`) rotating degenerate (`κ = 0`) black hole exteriors over a single `S²`
horizon exterior `Q = Ψ₃ '' exteriorBall3 1` adjoined to a two-sided smooth vacuum collar carrying
an effective `2π`-periodic rotational Killing field `(Z_col, Φ_col, Ω_rot ≠ 0)` and equipped with
global exterior regularity (`temporal_function` on `E = ℝ × Q`) and a single `O₂(r⁻¹)`
asymptotically flat outer end with `g_{0i} = O₂(r⁻²)` ADM rest-frame / zero-NUT-charge decay:

1. **`NT`-Free Ergoregion-Killing / Condition `(E)` Entry Theorem
   (`Claim.smooth_rotating_degenerate_vacuum_extremal_kerr_uniqueness_of_ergoregion_killing`)**:
   Assumes **no orthogonal nontrapping (`NT`)**, **no** real analyticity, **no** pre-assumed global
   axisymmetry, **no** `dρ ≠ 0` Weyl-chart assumption, and **no** collar Mars–Simon condition; given
   an ergoregion rotational Killing extension `ErgoregionRotationalKillingExtension4 S.toExterior`
   across a connected stationary open neighborhood of `{x ∈ E | g_x(T, T) ≥ 0}` (such as the
   Condition-`(E)` output of `TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension`), it
   establishes global `2π`-periodic exterior rotational symmetry `(Z, Φ)` across `E` and a global
   smooth time- and rotation-equivariant Lorentzian isometry onto the 4D extremal Kerr exterior
   `(stationaryCylinder4 (extremalKerrExterior3 M), kerrSchildKerrMetric4 M a)` at uniquely
   determined parameters `M = 1 / (2 |Ω_rot|) > 0`, `a = 1 / (2 Ω_rot)` (`|a| = M`,
   `Ω_rot = a / (2 M²)`).
2. **`NT`-Conditional Headline Uniqueness Theorem
   (`Claim.smooth_rotating_degenerate_vacuum_extremal_kerr_uniqueness`)**:
   Assuming orthogonal nontrapping `SatisfiesOrthogonalNontrapping4 S.toExterior.g S.toExterior.Q`
   together with the two-sided smooth `2π`-periodic rotational Killing collar (and **no** Condition
   `(E)`, **no** `"no islands of ergoregion"` hypothesis, **no** real analyticity, and **no**
   pre-assumed global axisymmetry), establishes `Nonempty (GlobalExtremalKerrIsometry4 S)`.

## External Literature Context and Exact Mathematical Delta

* **Y. Huang, J. Li, J. Li, and X.-P. Zhu** (*The uniqueness of smooth stationary black holes*,
  `arXiv:2611.16853v1`, Nov 12, 2026, Theorem 1.1 & §1.3, p. 5) prove unconditional smooth (`C^∞`)
  uniqueness for single **non-degenerate (`κ > 0`)** bifurcate rotating black holes using I. M.
  Radu's Harrison transformation (`arXiv:2610.09729`, Oct 2026) and a MOTS area-charge barrier
  whose Ionescu–Klainerman recovery factor `2 Re((1 - σ)⁻¹) - 1 = 4 κ / d₀ > 0` and maximal-slice
  collar barrier `2 κ M` vanish identically at `κ = 0`. In §1.3 (p. 5), Huang–Li–Li–Zhu explicitly
  state that non-analytic uniqueness for **degenerate (`κ = 0`)** rotating black holes remains
  **open**. The present package resolves smooth (`C^∞`, non-analytic) global extremal Kerr
  uniqueness for a single rotating degenerate (`κ = 0`) `S²` horizon exterior both under
  `ErgoregionRotationalKillingExtension4` **without `NT`** (composing directly with Condition-`(E)`
  ergoregion synthesis) and under `NT` + a two-sided smooth `2π`-periodic Killing collar, while
  imposing **strictly weaker** `O₂(r⁻¹)` / `g_{0i} = O₂(r⁻²)` asymptotic decay than the
  6-derivative `O₆` + explicit `2 M / r` hypothesis of `arXiv:2611.16853v1`, Definition 1.1(1).
* **I. M. Radu** (`arXiv:2609.23872v3`, Oct–Dec 2026, Theorem 1.1 & Proposition 5.2) and
  **S. Alexakis** (`arXiv:2612.32747v1`, Dec 2026, Theorems 1.1–1.2 & Observation 1, p. 11) treat
  **non-degenerate bifurcate (`κ > 0`)** horizons; `Claim.smooth_rotating_degenerate_vacuum_extremal_kerr_uniqueness`
  provides the degenerate (`κ = 0`) counterpart of Radu's `NT`-conditional uniqueness theorem,
  while `Claim.smooth_rotating_degenerate_vacuum_extremal_kerr_uniqueness_of_ergoregion_killing`
  factors out `NT` completely from the outer `{g(T, T) < 0}` Carleman continuation and the entire
  degenerate-puncture `(0, 0)` Weyl–Ernst–Mazur uniqueness proof.
* **Q. Han, M. Khuri, G. Weinstein, and C. Xiong** (`arXiv:2608.23325`, Aug 2026, Theorem 1.1 &
  Proposition 2.2(ii)) rule out multi-horizon (`≥ 2`) configurations under **pre-assumed global
  axisymmetry** and analyze degenerate-puncture Ernst asymptotics (`Proposition 2.2(ii)`), without
  addressing single-horizon uniqueness without pre-assumed global axisymmetry.
* **P. Figueras and J. Lucietti** (*Class. Quantum Grav.* **27**:095001, 2010, `arXiv:0906.5565v4`,
  Theorem 1 & Footnote 5) prove extremal Kerr uniqueness under pre-assumed **global** `ℝ × U(1)`
  axisymmetry (and standard analyticity / global `dρ ≠ 0` Weyl-chart reductions), whereas here
  neither global axisymmetry, real analyticity, `dρ ≠ 0`, nor any collar Mars–Simon assumption is
  assumed.
* **Y. Zhou** (`arXiv:2611.11495v2`, Dec 2026, Theorems 1.1–1.2) requires a spacelike-graph
  condition forcing cosmological constant `Λ > 0` (which fails in pure vacuum `Λ = 0` inside the
  extremal Kerr NHEK ergoregion), while **J. Lucietti** (*Gen. Relativ. Gravit.* **58**:79, Jul
  2026, `10.1007/s10714-026-03584-5`) showed that pure-vacuum local horizon rigidity fails at
  `κ = 0` unless global exterior boundary conditions are imposed.
* **Connection to Local Two-Sided Collar Hawking Rigidity
  (`TruthMines.Results.RotatingDegenerateHawkingRigidity`)**:
  At `κ = 0` there is no bifurcation `2`-sphere; the companion result
  `TruthMines.Results.RotatingDegenerateHawkingRigidity.smooth_hawking_rigidity_rotating_mean_degenerate_horizon`
  derives the local `T`-invariant open collar carrying an effective `2π`-periodic rotational
  Killing flow `(Z_col, Φ_col, Ω_rot ≠ 0)` with degenerate generator `K = T - Ω_rot • Z_col` from
  coordinate-free rotating mean-degenerate (`⟨κ⟩ = 0`) two-sided stationary horizon data without
  real analyticity or `NT`.
* **P. O. Mazur** (*J. Phys. A* **15** (1982), 3173–3180, `10.1088/0305-4470/15/10/021`) and
  **P. T. Chruściel, J. Lopes Costa, and M. Heusler** (*Living Rev. Relativ.* **15**:7 (2012),
  `10.12942/lrr-2012-7`; Chruściel–Costa *Astérisque* **321** (2008), `arXiv:0806.0016`) provide
  the classical Ernst–Mazur divergence identity and `I⁺`-regular black hole uniqueness framework.
  Non-vacuity of `AsymptoticallyFlatRotatingDegenerateVacuumExterior4` and
  `SatisfiesOrthogonalNontrapping4` across all 4D Kerr–Schild extremal Kerr exteriors (`M > 0`,
  `|a| = M`) is machine-verified on the proof side in `Solution.lean` (`AsymptoticEndWitness4.lean`).
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ContDiff

namespace TruthMines.Results.SmoothExtremalKerrUniqueness

/-! ### 1. Ambient 4D Spacetime and 3D Stationary Quotient Coordinates -/

/-- Four-dimensional spacetime coordinate space `ℝ⁴`. -/
abbrev Vec4 : Type := Fin 4 → ℝ

/-- Three-dimensional stationary quotient coordinate space `ℝ³`. -/
abbrev Vec3 : Type := Fin 3 → ℝ

/-- Standard `μ`-th coordinate basis vector `e_μ` in `ℝ⁴`. -/
def basisVec4 (μ : Fin 4) : Vec4 :=
  fun ν => if ν = μ then 1 else 0

/-- Explicit 4-vector constructor `(x₀, x₁, x₂, x₃) ∈ ℝ⁴`. -/
def mkVec4 (x₀ x₁ x₂ x₃ : ℝ) : Vec4 :=
  ![x₀, x₁, x₂, x₃]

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

/-- `4 × 4` Jacobian matrix `(J_Φ(x))_{μ,ν} = ∂_ν Φ^μ(x)` of a map `Φ : ℝ⁴ → ℝ⁴`. -/
def jacobianMat4 (Φ : Vec4 → Vec4) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => pderiv4 ν (fun y => Φ y μ) x

/-- Covariant `(0, 2)` tensor pullback `(Φ^* T)(x) = J_Φ(x)ᵀ T(Φ(x)) J_Φ(x)`. -/
def pullbackSym2_4 (Φ : Vec4 → Vec4) (T : Sym2Field4) : Sym2Field4 :=
  fun x => (jacobianMat4 Φ x).transpose * T (Φ x) * jacobianMat4 Φ x

/-- Canonical stationary vector field `T = ∂₀ = (1, 0, 0, 0)` on stationary cylinders `ℝ × W`. -/
def stationaryVec4 : VecField4 :=
  fun _ => basisVec4 0

/-- Complete stationary translation flow `Φ^T_s(x₀, x₁, x₂, x₃) = (x₀ + s, x₁, x₂, x₃)`. -/
def stationaryFlow4 (s : ℝ) (x : Vec4) : Vec4 :=
  spacetimePoint4 (x 0 + s) (spatialProj4 x)

/-- Bilinear pairing `M(u, v) = ∑_{μ,ν} u^μ M_{μν} v^ν`. -/
def bilinForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, u μ * M μ ν * v ν

/-- Quadratic form `M(v, v) = ∑_{μ,ν} v^μ M_{μν} v^ν`. -/
def quadForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) : ℝ :=
  bilinForm4 M v v
/-! ### 2. 4D Lorentzian Einstein Vacuum Equations, Circularity, and Orthogonal Nontrapping -/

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

/-- Directional derivative `u(f) = ∑_μ u^μ ∂_μ f(x)` of `f` along `u ∈ ℝ⁴` at `x`. -/
def dirDeriv4 (f : Vec4 → ℝ) (x : Vec4) (u : Vec4) : ℝ :=
  ∑ μ : Fin 4, u μ * pderiv4 μ f x

/-- Metric-lowered 1-form `(X♭)_α(x) = ∑_μ g_{αμ}(x) X^μ(x)`. -/
def covectorLower4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (α : Fin 4) : ℝ :=
  ∑ μ : Fin 4, g x α μ * X x μ

/-- Covariant derivative `(D_γ X♭)_δ(x) = ∂_γ (X♭)_δ(x) - ∑_σ Γ^σ_{γδ}(x) (X♭)_σ(x)`. -/
def covDerivCovec4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (γ δ : Fin 4) : ℝ :=
  pderiv4 γ (fun y => covectorLower4 g X y δ) x -
  ∑ σ : Fin 4, christoffel4 g x σ γ δ * covectorLower4 g X x σ

/-- Top-degree Papapetrou–Carter circularity 4-form coefficient
`(T♭ ∧ Z♭ ∧ D X♭)_{0123}(x) = ∑_{σ ∈ S₄} sgn(σ) T_{σ(0)} Z_{σ(1)} D_{σ(2)} X_{σ(3)}`. -/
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

/-! ### 3. Rotating Degenerate Horizon Collar, Asymptotically Flat End, and Extremal Kerr Target -/

/-- Smooth (`C^∞`, non-analytic, **`NT`-free**) 4D stationary asymptotically timelike Einstein
pure-vacuum exterior spacetime `(E = ℝ × Q, g, T = ∂₀)` over a single `S²` horizon exterior
`Q = Ψ₃ '' exteriorBall3 1`, satisfying global exterior regularity (`temporal_function`) and
adjoined along `ℋ = ℝ × ∂Q` inside `(Ω = ℝ × Ω₃, g)` to a connected two-sided smooth vacuum collar
`(ℝ × W_col, Z_col, Φ_col, Ω_rot ≠ 0)` carrying an effective `2π`-periodic rotational Killing flow
with degenerate (`κ = 0`) null generator `K = T - Ω_rot • Z_col`. Orthogonal nontrapping (`NT`) is
**not** baked into this base structure so that the `NT`-free ergoregion-Killing / Condition `(E)`
entry theorem and the `NT`-conditional theorem share identical spacetime and conclusion types. -/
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

/-- Open exterior ergoregion `{x ∈ E | g_x(T, T) > 0}` of `S`. -/
def RotatingDegenerateVacuumExterior4.openErgoregion
    (S : RotatingDegenerateVacuumExterior4) : Set Vec4 :=
  {x ∈ S.exteriorDomain | 0 < killingNorm4 stationaryVec4 S.g x}

/-- Closed exterior ergoregion `{x ∈ E | g_x(T, T) ≥ 0}` in `E` of `S`. -/
def RotatingDegenerateVacuumExterior4.closedErgoregion
    (S : RotatingDegenerateVacuumExterior4) : Set Vec4 :=
  {x ∈ S.exteriorDomain | 0 ≤ killingNorm4 stationaryVec4 S.g x}

/-- **`NT`-Free Ergoregion Rotational Killing Witness (`ErgoregionRotationalKillingExtension4`)**:
output of ergoregion rotational Killing continuation across a connected stationary open neighborhood
`ℝ × W_ext` (`W_ext ⊆ S.Q`) of the entire closed exterior ergoregion `{x ∈ E | g_x(T, T) ≥ 0}`
(produced without `NT` under Condition `(E)` by
`TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension`, or under `NT` by `PR #1038`),
carrying an effective `2π`-periodic rotational Killing flow `(Z, Φ)` agreeing with `S.Z_col` on an
exterior horizon collar `W_col' ∩ S.Q`, satisfying Papapetrou–Carter circularity on `ℝ × W_ext`,
having `g(Z, Z) > 0` and `W[T, Z] > 0` on `S.openErgoregion`, and providing local strictly timelike
Killing fields `K_p` around every exterior point `p ∈ E`. -/
structure ErgoregionRotationalKillingExtension4
    (S : RotatingDegenerateVacuumExterior4) where
  W_col' : Set Vec3
  W_ext : Set Vec3
  Z : VecField4
  Φ : ℝ → Vec4 → Vec4
  W_col'_open : IsOpen W_col'
  W_col'_sub : W_col' ⊆ S.W_col
  horizon_sub_W_col' : S.horizonSection3 ⊆ W_col'
  W_ext_open : IsOpen W_ext
  W_ext_connected : IsConnected W_ext
  W_ext_sub_Q : W_ext ⊆ S.Q
  collar_sub_ext : W_col' ∩ S.Q ⊆ W_ext
  closed_ergoregion_sub_ext :
    S.closedErgoregion ⊆ stationaryCylinder4 W_ext
  periodic_flow :
    IsEffectivePeriodicKillingFlow4 Z Φ S.g (stationaryCylinder4 W_ext)
  agrees_on_collar :
    ∀ x ∈ stationaryCylinder4 (W_col' ∩ S.Q), Z x = S.Z_col x
  circularity :
    SatisfiesPapapetrouCircularity4 stationaryVec4 Z S.g (stationaryCylinder4 W_ext)
  spacelike_and_orbit_area_pos_on_open_ergoregion :
    ∀ x ∈ S.openErgoregion,
      0 < killingNorm4 Z S.g x ∧
      0 < orbitAreaInvariant4 stationaryVec4 Z S.g x
  everywhere_locally_timelike_killing :
    ∀ p ∈ S.exteriorDomain,
      ∃ (V : Set Vec3) (K_p : VecField4),
        IsOpen V ∧ V ⊆ S.Q ∧ spatialProj4 p ∈ V ∧
        IsKillingField4 K_p S.g (stationaryCylinder4 V) ∧
        ∀ x ∈ stationaryCylinder4 V, killingNorm4 K_p S.g x < 0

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

/-- Spatial exterior domain of outer communication `Q_EK(M)` for 4D extremal Kerr (`|a| = M > 0`):
`{(q₀, q₁, q₂) ∈ ℝ³ | (q₀² + q₁²) / (2 M²) + q₂² / M² > 1}` (`r_KS > M`). -/
def extremalKerrExterior3 (M : ℝ) : Set Vec3 :=
  {q : Vec3 | (1 : ℝ) < ((q 0) ^ 2 + (q 1) ^ 2) / (2 * M ^ 2) + (q 2) ^ 2 / M ^ 2}

/-- Canonical `2π`-periodic axial rotation flow `Φ^Z_θ` around `{x₁ = x₂ = 0}` on `ℝ⁴`. -/
def axialFlow4 (θ : ℝ) (x : Vec4) : Vec4 :=
  mkVec4 (x 0)
    (Real.cos θ * x 1 - Real.sin θ * x 2)
    (Real.sin θ * x 1 + Real.cos θ * x 2)
    (x 3)

/-- Lifted 4D stationary asymptotically flat end embedding
`Φ̂_end(t, y) = (t + τ_end(y), Φ_end(y))`, mapping `∂_0 = stationaryVec4` identically to
`stationaryVec4`. -/
def stationaryEndMap4 (τ_end : Vec3 → ℝ) (Φ_end : Vec3 → Vec3) (x : Vec4) : Vec4 :=
  spacetimePoint4 (x 0 + τ_end (spatialProj4 x)) (Φ_end (spatialProj4 x))

/-- Smooth (`C^∞`, non-analytic, **`NT`-free**) 4D asymptotically flat stationary pure-vacuum
exterior spacetime adjoined to a two-sided smooth vacuum collar carrying an effective `2π`-periodic
rotational Killing field (`RotatingDegenerateVacuumExterior4`), equipped with a single stationary
asymptotically flat outer end chart `Φ̂_end(t, y) = (t + τ_end(y), Φ_end(y))` on
`ℝ × {y ∈ ℝ³ | ‖y‖ > R_end}` satisfying `O₂(‖y‖⁻¹)` metric decay and `g_{0i} = O₂(‖y‖⁻²)`
ADM rest-frame / zero-NUT-charge mixed decay (**weaker than** the 6-derivative `O₆` + explicit
`2 M / r` asymptotic hypothesis of Huang–Li–Li–Zhu `arXiv:2611.16853v1`, Definition 1.1(1)). -/
structure AsymptoticallyFlatRotatingDegenerateVacuumExterior4 where
  toExterior : RotatingDegenerateVacuumExterior4
  R_end : ℝ
  R_end_pos : 0 < R_end
  Q_end : Set Vec3
  Q_end_open : IsOpen Q_end
  Q_end_sub_Q : Q_end ⊆ toExterior.Q
  Φ_end : Vec3 → Vec3
  Φ_end_inv : Vec3 → Vec3
  τ_end : Vec3 → ℝ
  Φ_end_smooth :
    ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Φ_end y i) (exteriorBall3 R_end)
  Φ_end_inv_smooth :
    ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Φ_end_inv q i) Q_end
  τ_end_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) τ_end (exteriorBall3 R_end)
  Φ_end_maps : MapsTo Φ_end (exteriorBall3 R_end) Q_end
  Φ_end_inv_maps : MapsTo Φ_end_inv Q_end (exteriorBall3 R_end)
  Φ_end_left_inv : ∀ y ∈ exteriorBall3 R_end, Φ_end_inv (Φ_end y) = y
  Φ_end_right_inv : ∀ q ∈ Q_end, Φ_end (Φ_end_inv q) = q
  end_covers_outer :
    ∃ R_cov > (1 : ℝ),
      ∀ q ∈ toExterior.Q, R_cov < euclidNorm3 (toExterior.Ψ₃_inv q) → q ∈ Q_end
  end_proper_at_infinity :
    ∀ B > R_end, ∃ R_B > (1 : ℝ),
      ∀ q ∈ Q_end, euclidNorm3 (Φ_end_inv q) ≤ B →
        euclidNorm3 (toExterior.Ψ₃_inv q) ≤ R_B
  C_af : ℝ
  C_af_pos : 0 < C_af
  asymptotic_flatness_decay :
    let g_end : Sym2Field4 := pullbackSym2_4 (stationaryEndMap4 τ_end Φ_end) toExterior.g
    ∀ x ∈ stationaryCylinder4 (exteriorBall3 R_end),
      let r : ℝ := euclidNorm3 (spatialProj4 x)
      (∀ μ ν : Fin 4,
        |g_end x μ ν - minkowskiMat4 μ ν| ≤ C_af / r) ∧
      (∀ i : Fin 3,
        |g_end x 0 i.succ| ≤ C_af / r ^ 2) ∧
      (∀ (k : Fin 3) (μ ν : Fin 4),
        |pderiv4 k.succ (fun z => g_end z μ ν) x| ≤ C_af / r ^ 2) ∧
      (∀ (k i : Fin 3),
        |pderiv4 k.succ (fun z => g_end z 0 i.succ) x| ≤ C_af / r ^ 3) ∧
      (∀ (j k : Fin 3) (μ ν : Fin 4),
        |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν)) x| ≤ C_af / r ^ 3) ∧
      (∀ (j k i : Fin 3),
        |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z 0 i.succ)) x| ≤ C_af / r ^ 4)

/-- Global smooth (`C^∞`) `ℝ × U(1)` exterior rotational symmetry, global Papapetrou–Carter
circularity, and off-axis spacelike orbit-area positivity on all of `E = ℝ × S.toExterior.Q`. -/
structure GlobalSmoothExteriorAxisymmetry4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) where
  W_col' : Set Vec3
  Z : VecField4
  Φ : ℝ → Vec4 → Vec4
  W_col'_open : IsOpen W_col'
  W_col'_sub : W_col' ⊆ S.toExterior.W_col
  horizon_sub_W_col' : S.toExterior.horizonSection3 ⊆ W_col'
  periodic_flow :
    IsEffectivePeriodicKillingFlow4 Z Φ S.toExterior.g S.toExterior.exteriorDomain
  agrees_on_collar :
    ∀ x ∈ stationaryCylinder4 (W_col' ∩ S.toExterior.Q), Z x = S.toExterior.Z_col x
  circularity :
    SatisfiesPapapetrouCircularity4 stationaryVec4 Z S.toExterior.g S.toExterior.exteriorDomain
  axis_nonempty :
    ∃ x ∈ S.toExterior.exteriorDomain, Z x = 0
  spacelike_and_orbit_area_pos_off_axis :
    ∀ x ∈ S.toExterior.exteriorDomain,
      (Z x = 0 ↔ killingNorm4 Z S.toExterior.g x = 0) ∧
      (Z x = 0 ↔ orbitAreaInvariant4 stationaryVec4 Z S.toExterior.g x = 0) ∧
      (Z x ≠ 0 →
        0 < killingNorm4 Z S.toExterior.g x ∧
        0 < orbitAreaInvariant4 stationaryVec4 Z S.toExterior.g x)

/-- Global smooth (`C^∞`) time- and rotation-equivariant Lorentzian isometry identifying
`(S.toExterior.exteriorDomain, S.toExterior.g)` with the 4D extremal Kerr exterior
`(stationaryCylinder4 (extremalKerrExterior3 M), kerrSchildKerrMetric4 M a)` at uniquely
determined extremal parameters `M > 0`, `|a| = M`, `S.toExterior.Ω_rot = a / (2 M²)`
(`M = 1 / (2 |Ω_rot|)`, `a = 1 / (2 Ω_rot)`). -/
structure GlobalExtremalKerrIsometry4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) extends
    GlobalSmoothExteriorAxisymmetry4 S where
  M : ℝ
  a : ℝ
  M_pos : 0 < M
  extremal_spin : |a| = M
  horizon_angular_velocity_eq : S.toExterior.Ω_rot = a / (2 * M ^ 2)
  mass_eq_of_angular_velocity : M = 1 / (2 * |S.toExterior.Ω_rot|)
  spin_eq_of_angular_velocity : a = 1 / (2 * S.toExterior.Ω_rot)
  Υ : Vec4 → Vec4
  Υ_inv : Vec4 → Vec4
  Υ_smooth :
    ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Υ x μ) S.toExterior.exteriorDomain
  Υ_inv_smooth :
    ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Υ_inv y μ)
      (stationaryCylinder4 (extremalKerrExterior3 M))
  Υ_maps :
    MapsTo Υ S.toExterior.exteriorDomain (stationaryCylinder4 (extremalKerrExterior3 M))
  Υ_inv_maps :
    MapsTo Υ_inv (stationaryCylinder4 (extremalKerrExterior3 M)) S.toExterior.exteriorDomain
  Υ_left_inv :
    ∀ x ∈ S.toExterior.exteriorDomain, Υ_inv (Υ x) = x
  Υ_right_inv :
    ∀ y ∈ stationaryCylinder4 (extremalKerrExterior3 M), Υ (Υ_inv y) = y
  metric_pullback_eq :
    ∀ x ∈ S.toExterior.exteriorDomain,
      pullbackSym2_4 Υ (kerrSchildKerrMetric4 M a) x = S.toExterior.g x
  stationary_equivariant :
    ∀ (s : ℝ), ∀ x ∈ S.toExterior.exteriorDomain,
      Υ (stationaryFlow4 s x) = stationaryFlow4 s (Υ x)
  axial_equivariant :
    ∀ (θ : ℝ), ∀ x ∈ S.toExterior.exteriorDomain,
      Υ (Φ θ x) = axialFlow4 θ (Υ x)

/-! ### 4. Headline Claims (`NT`-Free Ergoregion-Killing Entry & `NT`-Conditional Uniqueness) -/

/-- **`NT`-Free Ergoregion-Killing / Condition `(E)` Entry Claim — Smooth (`C^∞`, Non-Analytic)
4D Rotating Degenerate Vacuum Black Hole Uniqueness Given Ergoregion Rotational Symmetry**:
Assuming **no orthogonal nontrapping (`NT`)**, **no** real analyticity, **no** pre-assumed global
axisymmetry, **no** `dρ ≠ 0` Weyl-chart assumption, and **no** collar Mars–Simon condition, every
smooth 4D asymptotically flat stationary pure-vacuum (`Ric(g) = 0`) rotating degenerate (`κ = 0`)
exterior `S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4` equipped with an ergoregion
rotational Killing extension `ErgoregionRotationalKillingExtension4 S.toExterior` (as produced
without `NT` under Condition `(E)` by
`TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension`) admits global smooth `2π`-periodic
exterior rotational symmetry `(Z, Φ)` across `E = ℝ × S.toExterior.Q` and a global smooth time- and
rotation-equivariant Lorentzian isometry onto the 4D extremal Kerr exterior
`(stationaryCylinder4 (extremalKerrExterior3 M), kerrSchildKerrMetric4 M a)` at the uniquely
determined extremal parameters `M = 1 / (2 |Ω_rot|) > 0`, `a = 1 / (2 Ω_rot)` (`|a| = M`,
`Ω_rot = a / (2 M²)`). -/
def Claim.smooth_rotating_degenerate_vacuum_extremal_kerr_uniqueness_of_ergoregion_killing : Prop :=
  ∀ (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4),
    ErgoregionRotationalKillingExtension4 S.toExterior →
    Nonempty (GlobalExtremalKerrIsometry4 S)

/-- **Headline Claim — Smooth (`C^∞`, Non-Analytic) Uniqueness of 4D Rotating Degenerate Vacuum
Black Holes Assuming `NT` and a Two-Sided Smooth `2π`-Periodic Killing Collar**:
Without assuming real analyticity, global axisymmetry, `dρ ≠ 0`, Condition `(E)`, absence of
ergoregion islands, or any collar Mars–Simon condition, every smooth 4D asymptotically flat
stationary pure-vacuum (`Ric(g) = 0`) exterior `S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4`
(carrying global exterior regularity `temporal_function` over a single `S²` horizon exterior
`Q = Ψ₃ '' exteriorBall3 1`, a two-sided smooth vacuum collar with an effective `2π`-periodic
rotational Killing flow `(Z_col, Φ_col, Ω_rot ≠ 0)`, and a single `O₂(r⁻¹)` asymptotically flat
outer end with `g_{0i} = O₂(r⁻²)`) satisfying orthogonal nontrapping
`SatisfiesOrthogonalNontrapping4 S.toExterior.g S.toExterior.Q` admits global smooth `2π`-periodic
exterior rotational symmetry `(Z, Φ)` and a global smooth time- and rotation-equivariant Lorentzian
isometry onto the 4D extremal Kerr exterior
`(stationaryCylinder4 (extremalKerrExterior3 M), kerrSchildKerrMetric4 M a)` at the uniquely
determined extremal parameters `M = 1 / (2 |Ω_rot|) > 0`, `a = 1 / (2 Ω_rot)` (`|a| = M`,
`Ω_rot = a / (2 M²)`). -/
def Claim.smooth_rotating_degenerate_vacuum_extremal_kerr_uniqueness : Prop :=
  ∀ (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4),
    SatisfiesOrthogonalNontrapping4 S.toExterior.g S.toExterior.Q →
    Nonempty (GlobalExtremalKerrIsometry4 S)

end TruthMines.Results.SmoothExtremalKerrUniqueness
