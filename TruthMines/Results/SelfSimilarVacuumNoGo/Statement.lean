/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvature

/-!
# Structural Twist Rigidity and Regularity No-Go Theorems for 4D Pure-Vacuum Self-Similar Horizons

Formalizes two non-perturbative four-dimensional pure-vacuum (`Ric(g) = 0`, `Λ = 0`) structural
obstructions across a self-similar past null cone `H₀ = (-∞, 0) × S²` with homothetic symmetry
`ℒ_K g = 2 g` (`K = t ∂_t`) in canonical homothetic incoming-null coordinates
(Y. Shlapentokh-Rothman, *Commun. Math. Phys.* **401** (2023), 2269–2325, `arXiv:2205.11715`,
Proposition 4.1, eq. (70)), addressing the twist-sign barrier and the smooth / `C²` regularity
question for self-similar vacuum naked singularities (I. Rodnianski and Y. Shlapentokh-Rothman,
*Ann. of Math.* **198** (2023), 231–391, `arXiv:1912.08478`; Y. Shlapentokh-Rothman,
*C. R. Mécanique* **353** (2025), 379–410, §4.2.1–§4.2.2 and §4.5 Open Question 2):

1. **`Claim.nonpositive_twist_horizon_rigidity` — Universal Non-Positive Twist Rigidity on `S²`**:
   Without any symmetry assumption on the horizon data or the 4D bulk metric, every `C²` 4D
   pure-vacuum canonical homothetic Lorentzian collar around `H₀` whose induced `S²` cross-section
   metric `e^{2σ} g_{S²}` and shift `B` have strictly negative incoming null expansion
   (`2 + div_σ B > 0`) and non-positive horizon twist potential (`W₀ ≤ 0`) satisfies `W₀ ≡ 0`,
   `div_σ B ≡ 0`, and `ℒ_B (e^{2σ} g_{S²}) ≡ 0` (`B` is an isometric Killing vector field of the
   horizon cross-section); conversely, every constant axial rotation rate `ω₀ ∈ ℝ` is realized by a
   global `C^∞` 4D pure-vacuum canonical homothetic spacetime collar.
2. **`Claim.twisted_self_similar_regularity_no_go` — Sharp `C^{⌈2/α₀ - 1⌉ + 1}` and `C²` Regularity
   No-Go Across Real-Analytic Twisted Self-Similar `S²` Horizon Seeds**:
   Across the entire real-analytic (`C^∞(S²)`) twisted polynomial horizon family
   `B_{α₀,ω₁}(q) = -α₀ q₂ P_q(e₂) + ω₁ q₂ (-q₁, q₀, 0)` (`α₀ ∈ (0, 2)`, `ω₁ ≠ 0`) with uniquely
   determined horizon twist potential `W_{0,α₀,ω₁} ∈ C^∞(S²)` (strictly positive on `S²` both at
   arbitrarily small amplitude `0 < W₀ ≤ 2 α₀` for `ω₁² = 3 α₀`, `α₀ ∈ (0, 11/28)` and in the
   moderate-convergence regime `α₀ ∈ [1, 4/3]`, `ω₁² ≥ 16 α₀`), **no** `C^m` 4D pure-vacuum
   canonical homothetic spacetime collar—**without assuming axisymmetry or any spatial symmetry on
   the 4D spacetime off `H₀`**—exists whenever `⌈2 / α₀ - 1⌉ + 1 ≤ m` (in particular excluding all
   `C²` extensions for `α₀ ∈ [1, 2)` and excluding all `C^∞` extensions for every `α₀ ∈ (0, 2)`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset Matrix Set
open scoped ContDiff

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.SelfSimilarVacuumNoGo

/-! ### 1. Pole-Free 4D Spherical-Shell Coordinates and Lorentzian Einstein Vacuum Operators -/

/-- Four-dimensional spacetime coordinate space `ℝ⁴`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Three-dimensional spatial coordinate space `ℝ³` hosting `unitSphere2`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Standard `μ`-th coordinate basis vector `e_μ` in `ℝ⁴`. -/
def basisVec4 (μ : Fin 4) : Vec4 :=
  EuclideanSpace.single μ (1 : ℝ)

/-- Standard `i`-th coordinate basis vector `e_i` in `ℝ³`. -/
def basisVec3 (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Explicit constructor `(u₀, u₁, u₂) ∈ ℝ³`. -/
def mkVec3 (u₀ u₁ u₂ : ℝ) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![u₀, u₁, u₂]

/-- Spacetime point constructor `(t, y) ↦ (t, y₀, y₁, y₂) ∈ ℝ⁴`. -/
def mkSpacetime4 (t : ℝ) (y : Vec3) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![t, y 0, y 1, y 2]

/-- Spatial projection `(x₀, x₁, x₂, x₃) ↦ (x₁, x₂, x₃) ∈ ℝ³`. -/
def spatialProj3 (x : Vec4) : Vec3 :=
  mkVec3 (x 1) (x 2) (x 3)

/-- Unit `2`-sphere `S² = {q ∈ ℝ³ | ‖q‖ = 1}`. -/
def unitSphere2 : Set Vec3 :=
  {q : Vec3 | ‖q‖ = 1}

/-- Global polynomial orthogonal projection `P_q(u) = u - ⟨q, u⟩ q` onto `T_q S² ⊂ ℝ³`. -/
def sphereTangentProj3 (q u : Vec3) : Vec3 :=
  u - (@inner ℝ Vec3 _ q u) • q

/-- `μ`-th coordinate partial derivative `∂_μ f (x)` on `ℝ⁴`. -/
def pderiv4 (μ : Fin 4) (f : Vec4 → ℝ) (x : Vec4) : ℝ :=
  fderiv ℝ f x (basisVec4 μ)

/-- Covariant `(0, 2)` tensor field on `ℝ⁴`. -/
abbrev Sym2Field4 : Type := Vec4 → Matrix (Fin 4) (Fin 4) ℝ

/-- Vector field on `ℝ⁴`. -/
abbrev VecField4 : Type := Vec4 → Vec4

/-- Bilinear form `u^μ M_{μν} v^ν` on `ℝ⁴`. -/
def bilinForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * u μ * v ν

/-- Quadratic form `v^μ M_{μν} v^ν` on `ℝ⁴`. -/
def quadForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) : ℝ :=
  bilinForm4 M v v

/-- Exact 4D Lorentzian matrix signature `(-, +, +, +) = (1, 3)`. -/
structure IsLorentzianMatrix4 (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  isSymm : M.IsSymm
  det_neg : M.det < 0
  timelike_exists : ∃ t : Vec4, quadForm4 M t < 0
  spacelike3_exists : ∃ e₁ e₂ e₃ : Vec4,
    ∀ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) →
      0 < quadForm4 M (c₁ • e₁ + c₂ • e₂ + c₃ • e₃)

/-- Pointwise 4D Lorentzian signature `(-, +, +, +)` on `Ω ⊆ ℝ⁴`. -/
def IsLorentzianMetric4 (g : Sym2Field4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω, IsLorentzianMatrix4 (g x)

/-- Levi-Civita Christoffel symbols `Γ^σ_{μν}(x)` of `g`. -/
def christoffel4 (g : Sym2Field4) (x : Vec4) (σ μ ν : Fin 4) : ℝ :=
  Coordinate.christoffel pderiv4 g x σ μ ν

/-- Riemann curvature tensor `R^σ_{ρμν}(x)` of `g`. -/
def riemann4 (g : Sym2Field4) (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  Coordinate.riemann pderiv4 (christoffel4 g) x σ ρ μ ν

/-- Ricci curvature tensor `Ric_{μν}(x) = R^σ_{μσν}(x)` of `g`. -/
def ricci4 (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  Coordinate.ricci (riemann4 g) x μ ν

/-- Metric Lie derivative `(ℒ_K g)_{μν}(x)` along a vector field `K` on `ℝ⁴`. -/
def lieDerivMetric4 (K : VecField4) (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  (∑ σ : Fin 4, K x σ * pderiv4 σ (fun z => g z μ ν) x) +
  (∑ σ : Fin 4, g x σ ν * pderiv4 μ (fun z => K z σ) x) +
  (∑ σ : Fin 4, g x μ σ * pderiv4 ν (fun z => K z σ) x)

/-! ### 2. Pole-Free 4D Canonical Homothetic Vacuum Collar Around `H₀ = (-∞, 0) × S²` -/

/-- Open pole-free 4D spherical-shell collar
`Ω(ρ₀) = {(t, y) ∈ ℝ × ℝ³ | t < 0 ∧ |‖y‖ - 1| < ρ₀}` around the self-similar past null cone
`H₀ = {(t, y) | t < 0 ∧ ‖y‖ = 1} = (-∞, 0) × S²`, embedding canonical homothetic coordinates
`(t, ρ, q) ↦ (t, (1 + ρ) q)` (`ρ = ‖y‖ - 1 ∈ (-ρ₀, ρ₀)`, `q = y / ‖y‖ ∈ S²`) globally into `ℝ⁴`
with zero coordinate singularities at the North and South poles. -/
def homotheticShellCollar4 (ρ₀ : ℝ) : Set Vec4 :=
  {x : Vec4 | x 0 < 0 ∧ |‖spatialProj3 x‖ - 1| < ρ₀}

/-- Canonical homothetic scaling vector field `K(t, y) = (t, 0, 0, 0) = t ∂_t`. -/
def homotheticVec4 : VecField4 :=
  fun x => (x 0) • basisVec4 0

/-- Transverse incoming radial vector field `V(t, y) = (0, y / ‖y‖) = ∂_ρ` on `Ω(ρ₀)`. -/
def radialNullVec4 : VecField4 :=
  fun x => mkSpacetime4 0 (‖spatialProj3 x‖⁻¹ • spatialProj3 x)

/-- Exact `C^m` (`2 ≤ m`) 4D pure-vacuum (`Ric(g) = 0`) Lorentzian metric on `homotheticShellCollar4 ρ₀`
satisfying homothetic symmetry `ℒ_K g = 2 g` and the canonical homothetic incoming-null gauge
conditions of Y. Shlapentokh-Rothman (*Commun. Math. Phys.* **401** (2023), 2269–2325,
`arXiv:2205.11715`, Proposition 4.1, eq. (70)):
`g(V, V) = 0`, `g(V, ∂_A) = 0`, `g(∂_t, V) = 2 t` everywhere on `Ω(ρ₀)`, and `H₀ = {‖y‖ = 1}` is
a null cone (`g(L, L)|_{t=-1, ρ=0} = 0` for the induced null generator `L = ∂_t - B`). -/
structure IsCanonicalHomotheticVacuumCollar4 (m : ℕ∞) (ρ₀ : ℝ) (g : Sym2Field4) : Prop where
  radius_pos : 0 < ρ₀
  radius_lt_one : ρ₀ < 1
  two_le_reg : (2 : ℕ∞) ≤ m
  smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ m (fun x => g x μ ν) (homotheticShellCollar4 ρ₀)
  lorentzian : IsLorentzianMetric4 g (homotheticShellCollar4 ρ₀)
  ricci_zero : ∀ x ∈ homotheticShellCollar4 ρ₀, ∀ μ ν : Fin 4, ricci4 g x μ ν = 0
  homothetic :
    ∀ x ∈ homotheticShellCollar4 ρ₀, ∀ μ ν : Fin 4,
      lieDerivMetric4 homotheticVec4 g x μ ν = 2 * g x μ ν
  radial_null : ∀ x ∈ homotheticShellCollar4 ρ₀, quadForm4 (g x) (radialNullVec4 x) = 0
  radial_orthog :
    ∀ x ∈ homotheticShellCollar4 ρ₀, ∀ u : Vec3,
      @inner ℝ Vec3 _ (spatialProj3 x) u = 0 →
      bilinForm4 (g x) (radialNullVec4 x) (mkSpacetime4 0 u) = 0
  radial_pairing :
    ∀ x ∈ homotheticShellCollar4 ρ₀,
      bilinForm4 (g x) (basisVec4 0) (radialNullVec4 x) = 2 * x 0
  horizon_null :
    ∀ q ∈ unitSphere2, ∀ b : Vec3,
      @inner ℝ Vec3 _ q b = 0 →
      (∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
        bilinForm4 (g (mkSpacetime4 (-1) q)) (basisVec4 0) (mkSpacetime4 0 u) =
          bilinForm4 (g (mkSpacetime4 (-1) q)) (mkSpacetime4 0 b) (mkSpacetime4 0 u)) →
      quadForm4 (g (mkSpacetime4 (-1) q)) (mkSpacetime4 1 (-b)) = 0

/-- Pole-free identification of the induced horizon cross-section conformal factor `σ`, shift
vector field `B`, and twist potential `W₀` on `H₀ ∩ {t = -1} = {-1} × S²`
(`arXiv:2205.11715`, eq. (70), where `g_{00}|_{t=-1} = |v|_{g̃}² + (4 - 8 W₀) ρ + O(ρ²)` so that
`L₀(q) = (1, -B(q))` satisfies `(d/dρ)|_{ρ=0} g_{(-1, (1+ρ)q)}(L₀(q), L₀(q)) = 4 - 8 W₀(q)`). -/
structure HasHorizonSeed4
    (g : Sym2Field4) (σ : Vec3 → ℝ) (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ) : Prop where
  shift_tangent : ∀ q ∈ unitSphere2, @inner ℝ Vec3 _ q (B q) = 0
  induced_metric :
    ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (g (mkSpacetime4 (-1) q)) (mkSpacetime4 0 u) (mkSpacetime4 0 w) =
        Real.exp (2 * σ q) * @inner ℝ Vec3 _ u w
  induced_shift :
    ∀ q ∈ unitSphere2, ∀ u : Vec3,
      @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (g (mkSpacetime4 (-1) q)) (basisVec4 0) (mkSpacetime4 0 u) =
        bilinForm4 (g (mkSpacetime4 (-1) q)) (mkSpacetime4 0 (B q)) (mkSpacetime4 0 u)
  induced_twist_potential :
    ∀ q ∈ unitSphere2,
      HasDerivAt
        (fun ρ : ℝ =>
          quadForm4 (g (mkSpacetime4 (-1) ((1 + ρ) • q))) (mkSpacetime4 1 (-B q)))
        (4 - 8 * W₀ q) 0

/-! ### 3. Pole-Free Conformal `S²` Divergence, Metric Lie Derivative, and Twisted Horizon Seeds -/

/-- Pole-free intrinsic divergence `div_{S²} B (q) = ∑_{i=1}^3 ⟨P_q e_i, (dB)_q(P_q e_i)⟩` of a
tangent vector field `B` on the round unit sphere `S² ⊂ ℝ³`. -/
def sphereRoundDiv3 (B : Vec3 → Vec3) (q : Vec3) : ℝ :=
  ∑ i : Fin 3,
    @inner ℝ Vec3 _ (sphereTangentProj3 q (basisVec3 i))
      (fderiv ℝ B q (sphereTangentProj3 q (basisVec3 i)))

/-- Pole-free intrinsic divergence `div_{e^{2σ} g_{S²}} B (q) = div_{S²} B (q) + 2 (dσ)_q(B(q))`
on `(S², e^{2σ} g_{S²})`. -/
def sphereConformalDiv3 (σ : Vec3 → ℝ) (B : Vec3 → Vec3) (q : Vec3) : ℝ :=
  sphereRoundDiv3 B q + 2 * fderiv ℝ σ q (B q)

/-- Pole-free intrinsic metric Lie derivative `(ℒ_B (e^{2σ} g_{S²}))_q(u, w)` evaluated on tangent
vectors `u, w ∈ T_q S²`. -/
def sphereConformalLie3 (σ : Vec3 → ℝ) (B : Vec3 → Vec3) (q u w : Vec3) : ℝ :=
  Real.exp (2 * σ q) *
    (2 * fderiv ℝ σ q (B q) * @inner ℝ Vec3 _ u w +
      @inner ℝ Vec3 _ (fderiv ℝ B q u) w +
      @inner ℝ Vec3 _ u (fderiv ℝ B q w))

/-- Rigid axial rotation shift `B_{ω₀}(q) = ω₀ (-q₁, q₀, 0) ∈ T_q S²`. -/
def axialRotShift3 (ω₀ : ℝ) (q : Vec3) : Vec3 :=
  mkVec3 (-ω₀ * q 1) (ω₀ * q 0) 0

/-- Real-analytic (`C^∞(S²)`) twisted polynomial shift family
`B_{α₀,ω₁}(q) = -α₀ q₂ P_q(e₂) + ω₁ q₂ (-q₁, q₀, 0) ∈ T_q S²` (`B = -α₀ z(1 - z²) ∂_z + ω₁ z ∂_φ`
in spherical coordinates `z = q₂`). -/
def twistedPolynomialShift3 (α₀ ω₁ : ℝ) (q : Vec3) : Vec3 :=
  -(α₀ * q 2) • sphereTangentProj3 q (basisVec3 2) +
    (ω₁ * q 2) • mkVec3 (-q 1) (q 0) 0

/-- Real-analytic (`C^∞(S²)`) horizon twist potential `W_{0,α₀,ω₁}(q)` determined uniquely on
`(S², g_{S²})` by the horizon Raychaudhuri–twist constraint `R_{LL}|_{H₀} = 0` for
`twistedPolynomialShift3 α₀ ω₁`. -/
def twistedPolynomialLapse3 (α₀ ω₁ : ℝ) (q : Vec3) : ℝ :=
  (α₀ ^ 2 * (22 * (q 2) ^ 4 - 20 * (q 2) ^ 2 + 2) +
    α₀ * (6 * (q 2) ^ 2 - 2) +
    ω₁ ^ 2 * (1 - (q 2) ^ 2) ^ 2) /
    (4 * (2 - α₀ + 3 * α₀ * (q 2) ^ 2))

/-! ### 4. Headline Structural Rigidity and Regularity No-Go Claims -/

/-- **Claim 1 — Universal Non-Positive Twist Rigidity on `S²` and Rotating Homothetic Realizability**:
1. For **any** `C²` (`2 ≤ m`) 4D pure-vacuum canonical homothetic Lorentzian collar around
   `H₀ = (-∞, 0) × S²`—with **no** symmetry assumed on the conformal factor `σ`, shift `B`, twist
   potential `W₀`, or 4D bulk metric `g`—if the incoming null expansion is strictly negative across
   `S²` (`0 < 2 + div_σ B`) and `W₀ ≤ 0` on `S²`, then `W₀ ≡ 0`, `div_σ B ≡ 0`, and `B` is an
   exact isometric Killing vector field of `(S², e^{2σ} g_{S²})`.
2. Conversely, every constant axial rotation rate `ω₀ ∈ ℝ` and collar width `ρ₀ ∈ (0, 1)` is
   realized by a global `C^∞` 4D pure-vacuum canonical homothetic spacetime collar with `σ = 0`,
   `B = axialRotShift3 ω₀`, and `W₀ = 0`. -/
def Claim.nonpositive_twist_horizon_rigidity : Prop :=
  (∀ (m : ℕ∞) (ρ₀ : ℝ) (g : Sym2Field4) (σ : Vec3 → ℝ) (B : Vec3 → Vec3) (W₀ : Vec3 → ℝ),
    IsCanonicalHomotheticVacuumCollar4 m ρ₀ g →
    HasHorizonSeed4 g σ B W₀ →
    ContDiff ℝ 2 σ →
    ContDiff ℝ 2 B →
    ContinuousOn W₀ unitSphere2 →
    (∀ q ∈ unitSphere2, 0 < 2 + sphereConformalDiv3 σ B q) →
    (∀ q ∈ unitSphere2, W₀ q ≤ 0) →
    ∀ q ∈ unitSphere2,
      W₀ q = 0 ∧
      sphereConformalDiv3 σ B q = 0 ∧
      ∀ u w : Vec3,
        @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
        sphereConformalLie3 σ B q u w = 0) ∧
  (∀ (ω₀ ρ₀ : ℝ), 0 < ρ₀ → ρ₀ < 1 →
    ∃ g : Sym2Field4,
      IsCanonicalHomotheticVacuumCollar4 (⊤ : ℕ∞) ρ₀ g ∧
      HasHorizonSeed4 g (fun _ => 0) (axialRotShift3 ω₀) (fun _ => 0))

/-- **Claim 2 — Sharp `C^{⌈2/α₀ - 1⌉ + 1}` and `C²` Regularity No-Go Theorem for 4D Pure-Vacuum
Twisted Self-Similar Horizons** (Y. Shlapentokh-Rothman, *C. R. Mécanique* **353** (2025),
§4.2.2 & §4.5 Open Question 2):
For every `α₀ ∈ (0, 2)` and nonzero differential twist `ω₁ ≠ 0`:
1. The horizon seed `(0, twistedPolynomialShift3 α₀ ω₁, twistedPolynomialLapse3 α₀ ω₁)` is globally
   `C^∞` on `S²` with strictly negative incoming null expansion (`0 < 2 + div_{S²} B`), and
   `W_{0,α₀,ω₁} > 0` everywhere on `S²` both at arbitrarily small twist amplitude
   (`α₀ < 11/28`, `ω₁² = 3 α₀`, where `0 < W₀ ≤ 2 α₀`) and at moderate convergence
   (`α₀ ∈ [1, 4/3]`, `ω₁² ≥ 16 α₀`, where `⌈2 / α₀ - 1⌉ + 1 = 2`).
2. **Without assuming axisymmetry or any spatial symmetry on the 4D bulk metric `g`**, there exists
   **no** `C^m` 4D pure-vacuum canonical homothetic spacetime collar realizing this `C^∞(S²)`
   horizon seed whenever `((Nat.ceil (2 / α₀ - 1) + 1 : ℕ) : ℕ∞) ≤ m` (ruling out all `C²`
   extensions for `α₀ ∈ [1, 2)` and all `C^∞` extensions across the entire range `α₀ ∈ (0, 2)`). -/
def Claim.twisted_self_similar_regularity_no_go : Prop :=
  ∀ (α₀ ω₁ : ℝ), 0 < α₀ → α₀ < 2 → ω₁ ≠ 0 →
    ContDiff ℝ (⊤ : ℕ∞) (twistedPolynomialShift3 α₀ ω₁) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (twistedPolynomialLapse3 α₀ ω₁) unitSphere2 ∧
    (∀ q ∈ unitSphere2,
      0 < 2 + sphereConformalDiv3 (fun _ => 0) (twistedPolynomialShift3 α₀ ω₁) q) ∧
    (α₀ < 11 / 28 → ω₁ ^ 2 = 3 * α₀ →
      ∀ q ∈ unitSphere2,
        0 < twistedPolynomialLapse3 α₀ ω₁ q ∧
        twistedPolynomialLapse3 α₀ ω₁ q ≤ 2 * α₀) ∧
    (1 ≤ α₀ → α₀ ≤ 4 / 3 → 16 * α₀ ≤ ω₁ ^ 2 →
      ∀ q ∈ unitSphere2, 0 < twistedPolynomialLapse3 α₀ ω₁ q) ∧
    ∀ (ρ₀ : ℝ) (m : ℕ∞), 0 < ρ₀ → ρ₀ < 1 →
      ((Nat.ceil (2 / α₀ - 1) + 1 : ℕ) : ℕ∞) ≤ m →
      ¬ ∃ g : Sym2Field4,
          IsCanonicalHomotheticVacuumCollar4 m ρ₀ g ∧
          HasHorizonSeed4 g (fun _ => 0)
            (twistedPolynomialShift3 α₀ ω₁) (twistedPolynomialLapse3 α₀ ω₁)

end TruthMines.Results.SelfSimilarVacuumNoGo
