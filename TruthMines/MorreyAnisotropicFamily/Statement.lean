import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A sharp anisotropic family of quartic integrands on `ℝ^{2×2}`: rank-one convexity equals
quasiconvexity

Statement skeleton for early feedback (work in progress, proofs not yet written).

For real parameters `γ, α` let
`f_{γ,α}(X) = |X|⁴ - 2γ |X|² det X + α ((|Xe₁|² - |Xe₂|²)² - 4 (Xe₁ · Xe₂)²)`.
The integrand is frame-indifferent (`f(RX) = f(X)` for `R ∈ SO(2)`) and invariant under
right multiplication by the rotation by `π/2`; it is not isotropic when `α ≠ 0`.  For
`α = 0` it is the Dacorogna–Marcellini family, for which quasiconvexity iff
`|γ| ≤ 2/√3` is due to Bruno–Pasqualotto (arXiv:2608.06367).

Claims:
* `rankOneConvex_iff`: `f_{γ,α}` is rank-one convex iff `(γ, α)` lies in the explicit
  region `|γ| ≤ 2/√3`, `|α| ≤ alphaPlus γ`, where, with `s = √3 |γ|`,
  `alphaPlus γ = (√(16 - 3γ²) - 2)/6` for `s ≤ √7 - 1` and
  `alphaPlus γ = √((2 - s)(s² + 3s - 6)/(3(s - 1)))/2` for `√7 - 1 ≤ s ≤ 2`.
* `quasiconvex_iff`: the same region characterizes quasiconvexity.

Planned proof:
* rank-one convexity reduces, by left-rotation invariance, to positivity of a `4 × 4` pencil
  `M(θ) = M₀ + 2α'(cos θ N₁ + sin θ N₂)` for all `θ`; `det M` is quadratic in `cos θ`, which
  yields the two regimes of `alphaPlus`;
* quasiconvexity reduces, by convexity in `α` and the symmetries `α ↦ -α` (right rotation by
  `π/4`) and `γ ↦ -γ` (right reflection), to the boundary forms `f_{γ, alphaPlus γ}`; these are
  certified by componentwise heat-flow monotonicity with a null-Lagrangian correction whose
  multiplier is polynomial in `(γ, α)` on each boundary arc (linear on the conic arc
  `s ≤ √7 - 1`, cubic on the genus-one arc `s ≥ √7 - 1`, with one extra linear condition at
  the merge point `s = √7 - 1` where the two sharp plane-wave orbits coalesce).
-/

open Matrix MeasureTheory

namespace TruthMines.MorreyAnisotropicFamily

/-- The Jacobian matrix `(∂ⱼ φᵢ)` of `φ : ℝ² → ℝ²` at `x`. -/
noncomputable def jac (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i

/-- The open unit square `(0,1)²`. -/
def unitSquare : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ => Set.Ioo 0 1

/-- Quasiconvexity in the sense of Morrey, tested with `C¹` maps whose support is a compact
subset of the open unit square (the square has measure one). -/
def Quasiconvex (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ) : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
    ContDiff ℝ 1 φ → tsupport φ ⊆ unitSquare →
      f A ≤ ∫ x in unitSquare, f (A + jac φ x)

/-- Rank-one convexity: convexity along every rank-one line `t ↦ A + t a bᵀ`. -/
def RankOneConvex (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ) : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ),
    ConvexOn ℝ Set.univ fun t : ℝ => f (A + t • Matrix.vecMulVec a b)

/-- The family `f_{γ,α}`. -/
def fam (γ α : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  let n := X 0 0 ^ 2 + X 0 1 ^ 2 + X 1 0 ^ 2 + X 1 1 ^ 2
  let d := X 0 0 ^ 2 + X 1 0 ^ 2 - X 0 1 ^ 2 - X 1 1 ^ 2
  let e := X 0 0 * X 0 1 + X 1 0 * X 1 1
  n ^ 2 - 2 * γ * n * X.det + α * (d ^ 2 - 4 * e ^ 2)

/-- The boundary of the rank-one convexity region (for `|γ| ≤ 2/√3`). -/
noncomputable def alphaPlus (γ : ℝ) : ℝ :=
  let s := Real.sqrt 3 * |γ|
  if s ≤ Real.sqrt 7 - 1 then (Real.sqrt (16 - 3 * γ ^ 2) - 2) / 6
  else Real.sqrt ((2 - s) * (s ^ 2 + 3 * s - 6) / (3 * (s - 1))) / 2

/-- The explicit parameter region. -/
def Region (γ α : ℝ) : Prop :=
  |γ| ≤ 2 / Real.sqrt 3 ∧ |α| ≤ alphaPlus γ

theorem rankOneConvex_iff (γ α : ℝ) : RankOneConvex (fam γ α) ↔ Region γ α := by
  sorry

/-- Main claim: rank-one convexity and quasiconvexity coincide on the whole family. -/
theorem quasiconvex_iff (γ α : ℝ) : Quasiconvex (fam γ α) ↔ Region γ α := by
  sorry

end TruthMines.MorreyAnisotropicFamily
