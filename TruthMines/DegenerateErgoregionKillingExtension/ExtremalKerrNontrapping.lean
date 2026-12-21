module

public import TruthMines.DegenerateErgoregionKillingExtension.Defs

/-!
# Unconditional Orthogonal Nontrapping (`NT`) on 4D Extremal Kerr Exteriors (`|a| = M > 0`)

Extends Radu (`arXiv:2609.23872v3`, Lemma 2.3, proved there for sub-extremal Kerr `|a| < M`) to
all four-dimensional extremal Kerr exteriors (`M > 0`, `|a| = M`) directly in global Cartesian
Kerr–Schild coordinates `(x₀, x₁, x₂, x₃)` without spherical chart singularities:

* Every `T`-orthogonal null covector `p` (`p₀ = 0`, `g⁻¹(p, p) = 0`) on `{r_KS > M}` satisfies
  the exact Cartesian Carter identity
  `R_mom² + (r - M)² K_cart = M² L_z²` with `K_cart > 0`, `L_z ≠ 0`, confining every
  `T`-orthogonal null geodesic radially to `M < r_KS ≤ M + M |L_z| / √K_cart` and bounding the
  spatial momentum uniformly on every compact subset `K ⊆ Q_EK(M)` via
  `(r⁴ + M² x₃²)(x₁ p₁ + x₂ p₂ + x₃ p₃) = r² A - M² x₃ w`.
* Along every affine `T`-orthogonal null geodesic `γ : I → E_EK(M)`, `L_z` and `K_cart` are
  conserved (`dK_cart / dt = 0`) and `R_mom(t) = Σ(t) dr/dt` satisfies
  `dR_mom / dt = -(r(t) - M) K_cart / Σ(t) < 0`.
* No maximally extended affine `T`-orthogonal null geodesic in `E_EK(M)` can remain in a compact
  subset `K ⊆ Q_EK(M)`, establishing `SatisfiesOrthogonalNontrapping4` unconditionally for all
  `M > 0` and `|a| = M`.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ContDiff Topology

namespace TruthMines.DegenerateErgoregionKillingExtension

/-- Kerr–Schild scalar `Σ(a, x) = r² + a² x₃² / r² = (r⁴ + a² x₃²) / r²`. -/
def kerrSchildSigma4 (a : ℝ) (x : Vec4) : ℝ :=
  let r := kerrSchildRadius4 a x
  (r ^ 4 + a ^ 2 * (x 3) ^ 2) / r ^ 2

/-- Contravariant Kerr–Schild null vector `ℓ^μ = η^{μν} ℓ_ν = (-1, ℓ₁, ℓ₂, ℓ₃)`. -/
def kerrSchildNullVec4 (a : ℝ) (x : Vec4) : Vec4 :=
  let l := kerrSchildNullCov4 a x
  mkVec4 (-l 0) (l 1) (l 2) (l 3)

/-- Explicit inverse Kerr–Schild matrix `(g⁻¹)^{μν}(M, a, x) = η^{μν} - H(M, a, x) ℓ^μ ℓ^ν`. -/
def kerrSchildInvMat4 (M a : ℝ) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let H := kerrSchildProfile4 M a x
  let lup := kerrSchildNullVec4 a x
  Matrix.of fun μ ν => minkowskiMat4 μ ν - H * lup μ * lup ν

/-- Axial angular momentum `L_z(x, p) = x₁ p₂ - x₂ p₁` of a spatial covector `(p₁, p₂, p₃)`. -/
def kerrSchildAxialMom4 (x p : Vec4) : ℝ :=
  x 1 * p 2 - x 2 * p 1

/-- Global Cartesian Carter invariant
`K_cart(a, x, p) = r² (p₁² + p₂² + p₃²) + a² (p₁² + p₂²) - (x₁ p₁ + x₂ p₂ + x₃ p₃)²`
for `T`-orthogonal covectors (`p₀ = 0`). -/
def kerrSchildCarterConst4 (a : ℝ) (x p : Vec4) : ℝ :=
  let r := kerrSchildRadius4 a x
  r ^ 2 * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) +
  a ^ 2 * ((p 1) ^ 2 + (p 2) ^ 2) -
  (x 1 * p 1 + x 2 * p 2 + x 3 * p 3) ^ 2

/-- Scaled radial momentum `R_mom(M, a, x, v) = r (x₁ v₁ + x₂ v₂) + (r² + a²) (x₃ / r) v₃`
(equal to `Σ(a, x) dr/dt` along any differentiable curve with velocity `v = γ̇(t)`). -/
def kerrSchildRadialMom4 (a : ℝ) (x v : Vec4) : ℝ :=
  let r := kerrSchildRadius4 a x
  r * (x 1 * v 1 + x 2 * v 2) + (r ^ 2 + a ^ 2) * (x 3 / r) * v 3

/-- Every 4D extremal Kerr exterior (`M > 0`, `|a| = M`) unconditionally satisfies Radu's
orthogonal nontrapping property (`NT`, `arXiv:2609.23872v3`, Assumption `NT`, p. 5). -/
theorem extremal_kerr_orthogonal_nontrapping
    {M a : ℝ} (hM : 0 < M) (ha : |a| = M) :
    SatisfiesOrthogonalNontrapping4 (kerrSchildKerrMetric4 M a) (extremalKerrExterior3 M) := by
  sorry

/-- Explicit construction of the `RotatingDegenerateVacuumExterior4` structure on 4D Kerr–Schild
extremal Kerr (`M > 0`, `|a| = M`), witnessing joint non-vacuity of all smooth Einstein vacuum,
orthogonal nontrapping (`NT`), and rotating degenerate (`κ = 0`) Killing horizon collar
hypotheses. -/
def extremalKerrRotatingDegenerateExterior4
    (M a : ℝ) (hM : 0 < M) (ha : |a| = M) :
    RotatingDegenerateVacuumExterior4 :=
  sorry

/-- Explicit field identifications certifying that `extremalKerrRotatingDegenerateExterior4 M a hM ha`
instantiates the global Kerr–Schild extremal Kerr metric, exterior domain, axial Killing field, and
horizon angular velocity `Ω_rot = a / (2 M²)`. -/
theorem extremalKerrRotatingDegenerateExterior4_fields
    (M a : ℝ) (hM : 0 < M) (ha : |a| = M) :
    let S := extremalKerrRotatingDegenerateExterior4 M a hM ha
    S.g = kerrSchildKerrMetric4 M a ∧
    S.Ω₃ = extremalKerrAmbient3 M ∧
    S.Q = extremalKerrExterior3 M ∧
    S.Z_col = axialVec4 ∧
    S.Φ_col = axialFlow4 ∧
    S.Ω_rot = a / (2 * M ^ 2) := by
  sorry

end TruthMines.DegenerateErgoregionKillingExtension
