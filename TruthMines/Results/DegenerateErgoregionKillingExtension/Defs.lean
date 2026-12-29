module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.Statement.Defs

/-!
# Auxiliary Definitions for `DegenerateErgoregionKillingExtension`

Re-exports `Statement.Defs` and provides auxiliary witness definitions not referenced in the
top-level `Claim.*` statements (`mkVec3`, `RotatingDegenerateVacuumExterior4.ergosurface`,
`extremalKerrAmbient3`, `axialVec4`, `axialFlow4`, `covHessian4`, `IsStrictlyTNullConvexAt4`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.DegenerateErgoregionKillingExtension

/-- Construct a 3-vector from explicit components `(q₀, q₁, q₂)`. -/
def mkVec3 (q₀ q₁ q₂ : ℝ) : Vec3 :=
  ![q₀, q₁, q₂]

/-- Ergosurface `{x ∈ E | g_x(T, T) = 0}` in `E` of `S`. -/
def RotatingDegenerateVacuumExterior4.ergosurface
    (S : RotatingDegenerateVacuumExterior4) : Set Vec4 :=
  {x ∈ S.exteriorDomain | killingNorm4 stationaryVec4 S.g x = 0}

/-- Ambient spatial collar-and-exterior domain `Ω_{3,EK}(M)` for 4D extremal Kerr (`|a| = M > 0`):
`{(q₀, q₁, q₂) ∈ ℝ³ | (q₀² + q₁²) / (2 M²) + q₂² / M² > 3/4}`, on which `r_KS > M / √2 > 0`
(strictly bounded away from the ring singularity `r_KS = 0, q₂ = 0`) and `{r_KS = M}` is the
smooth `S²` ellipsoid `(q₀² + q₁²) / (2 M²) + q₂² / M² = 1`. -/
def extremalKerrAmbient3 (M : ℝ) : Set Vec3 :=
  {q : Vec3 | (3 / 4 : ℝ) < ((q 0) ^ 2 + (q 1) ^ 2) / (2 * M ^ 2) + (q 2) ^ 2 / M ^ 2}

/-- Canonical axial Killing vector field `Z = x₁ ∂₂ - x₂ ∂₁ = (0, -x₂, x₁, 0)` on `ℝ⁴`. -/
def axialVec4 : VecField4 :=
  fun x => mkVec4 0 (-x 2) (x 1) 0

/-- Canonical `2π`-periodic axial rotation flow `Φ^Z_θ` around `{x₁ = x₂ = 0}` on `ℝ⁴`. -/
def axialFlow4 (θ : ℝ) (x : Vec4) : Vec4 :=
  mkVec4 (x 0)
    (Real.cos θ * x 1 - Real.sin θ * x 2)
    (Real.sin θ * x 1 + Real.cos θ * x 2)
    (x 3)

/-- Covariant Hessian `(D²f)_x(u, v) = ∑_{μ,ν} (∂_μ ∂_ν f(x) - ∑_σ Γ^σ_{μν}(x) ∂_σ f(x)) u^μ v^ν`
of a scalar function `f : ℝ⁴ → ℝ`. -/
def covHessian4 (g : Sym2Field4) (f : Vec4 → ℝ) (x : Vec4) (u v : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    (pderiv4 μ (pderiv4 ν f) x -
     ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ f x) * u μ * v ν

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

end TruthMines.DegenerateErgoregionKillingExtension
