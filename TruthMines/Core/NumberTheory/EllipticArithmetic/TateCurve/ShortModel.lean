module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.Coordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointChange
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-!
# Short Weierstrass coordinates of the Tate curve

The short-model variable change, discriminant, coordinate parity, and periodicity.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial WeierstrassCurve
open scoped BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

/-! Short Tate model and coordinate identities. -/

section ShortTateAndZetaQuadratic

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

/-- Short Weierstrass coefficient `A_short(q) = a₄(q) - 1/48` of `tateWeierstrassCurve q`. -/
def tateShortA (q : K) : K :=
  tateA4 q - 1 / 48

/-- Short Weierstrass coefficient `B_short(q) = a₆(q) - a₄(q)/12 + 1/864` of `tateWeierstrassCurve q`. -/
def tateShortB (q : K) : K :=
  tateA6 q - tateA4 q / 12 + 1 / 864

/-- Short Weierstrass `x`-coordinate `x_s(u, q) = X(u, q) + 1/12` on `y² = x³ + A_short(q) x + B_short(q)`. -/
def tateShortX (u q : K) : K :=
  tateX u q + 1 / 12

/-- Short Weierstrass `y`-coordinate `y_s(u, q) = Y(u, q) + X(u, q)/2` on `y² = x³ + A_short(q) x + B_short(q)`. -/
def tateShortY (u q : K) : K :=
  tateY u q + tateX u q / 2

/-- Unipotent (`u = 1`) Weierstrass variable change `(1, -1/12, -1/2, 1/24)` mapping
`shortWeierstrassCurve (tateShortA q) (tateShortB q)` to `tateWeierstrassCurve q`. -/
def tateToShortChange (K : Type*) [Field K] [CharZero K] : VariableChange K where
  u := 1
  r := -1 / 12
  s := -1 / 2
  t := 1 / 24

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateToShortChange_smul (q : K) :
    tateToShortChange K • tateWeierstrassCurve q =
      shortWeierstrassCurve (tateShortA q) (tateShortB q) := by
  ext <;>
    simp [tateToShortChange, tateWeierstrassCurve, shortWeierstrassCurve,
      tateShortA, tateShortB, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆] <;>
    try ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem shortTateCurve_Δ (q : K) :
    (shortWeierstrassCurve (tateShortA q) (tateShortB q)).Δ =
      (tateWeierstrassCurve q).Δ := by
  rw [← tateToShortChange_smul q, WeierstrassCurve.variableChange_Δ]
  simp [tateToShortChange]

theorem shortTateCurve_isElliptic {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (shortWeierstrassCurve (tateShortA q) (tateShortB q)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, shortTateCurve_Δ]
  exact (tateWeierstrassCurve_isElliptic hq0 hq1).isUnit

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem tateShortX_inv (u q : K) :
    tateShortX u⁻¹ q = tateShortX u q := by
  simp [tateShortX, tateX_inv]

theorem tateShortY_inv {u q : K} (hq1 : ‖q‖ < 1) :
    tateShortY u⁻¹ q = -tateShortY u q := by
  unfold tateShortY
  rw [tateY_inv hq1, tateX_inv]
  ring

omit [CharZero K] in
theorem tateShortX_zpow_mul {u q : K} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℤ) :
    tateShortX (q ^ m * u) q = tateShortX u q := by
  simp [tateShortX, tateX_zpow_mul hq0 hq1 m]

omit [CharZero K] in
theorem tateShortY_zpow_mul {u q : K} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℤ) :
    tateShortY (q ^ m * u) q = tateShortY u q := by
  simp [tateShortY, tateY_zpow_mul hq0 hq1 m, tateX_zpow_mul hq0 hq1 m]

end ShortTateAndZetaQuadratic

end TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

end
