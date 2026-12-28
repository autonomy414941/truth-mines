module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Canonical Definitions for `TruthMines.Results.UniversalBsdRegulatorAndPeriods`

Defines `realCubic`, `realPosLocus`, and the archimedean Néron real period `realPeriod`.
-/

@[expose] public section
noncomputable section

open MeasureTheory WeierstrassCurve

namespace TruthMines.Results.UniversalBsdRegulatorAndPeriods

/-- The completed-square real cubic polynomial `P_W(x) = 4 x³ + b₂ x² + 2 b₄ x + b₆` associated
to a rational Weierstrass curve `W : WeierstrassCurve ℚ`, satisfying
`(2 y + a₁ x + a₃)² = P_W(x)` on `W(ℝ)`. -/
def realCubic (W : WeierstrassCurve ℚ) (x : ℝ) : ℝ :=
  4 * x ^ 3 + (W.b₂ : ℝ) * x ^ 2 + 2 * (W.b₄ : ℝ) * x + (W.b₆ : ℝ)

/-- Positive real locus `{x ∈ ℝ | 0 < 4 x³ + b₂ x² + 2 b₄ x + b₆}` over which `W(ℝ)` is a `2`-to-`1`
cover above the `x`-line. -/
def realPosLocus (W : WeierstrassCurve ℚ) : Set ℝ :=
  {x : ℝ | 0 < realCubic W x}

/-- **Archimedean Néron Real Period `Ω_W = ∫_{W(ℝ)} |ω_W|`**:
Defined canonically as the Lebesgue integral of `2 / √(4 x³ + b₂ x² + 2 b₄ x + b₆)` over
`{x ∈ ℝ | 0 < 4 x³ + b₂ x² + 2 b₄ x + b₆}`. When `W` is a global minimal Weierstrass model over `ℤ`,
`realPeriod W` equals the classical Birch–Swinnerton-Dyer / Bloch–Kato real period `Ω_{W/ℚ}`
(including the connected-component factor `[W(ℝ) : W(ℝ)⁰] ∈ {1, 2}`). -/
def realPeriod (W : WeierstrassCurve ℚ) : ℝ :=
  ∫ x in realPosLocus W, 2 / Real.sqrt (realCubic W x)

end TruthMines.Results.UniversalBsdRegulatorAndPeriods
end
