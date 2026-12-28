module

public import TruthMines.Results.BlackHoleUniqueness.Statement.Geometry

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




@[simp] lemma mkVec4_zero (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 0 = x₀ := rfl
@[simp] lemma mkVec4_one (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 1 = x₁ := rfl
@[simp] lemma mkVec4_two (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 2 = x₂ := rfl
@[simp] lemma mkVec4_three (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 3 = x₃ := rfl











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







/-- Azimuthal vector field `∂_φ = e₃` in adapted horizon coordinates `(v, r, y, φ)`. -/
def axialVec4 : VecField4 :=
  fun _ => basisVec4 3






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
