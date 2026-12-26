module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TruthMines.Results.BirchSwinnertonDyer.Statement

/-!
# Extended Period–Regulator Determinant Identity for `bsdLeadingTerm`

Formalizes the Scholl (1991) and Kontsevich–Zagier (2001, §3.5, eqs. (17)–(19)) `(1 + r) × (1 + r)`
extended period–regulator determinant identity: combining the invariant-differential period volume
`Ω ≠ 0`, any elliptic-logarithm vector `u : Fin r → ℝ`, any third-kind differential / Weierstrass
quasi-period vector `π : Fin r → ℝ`, and the unnormalized height-period block `H i j + π i * u j / Ω`
into an `(1 + r) × (1 + r)` block matrix `extendedPeriodMatrix Ω u π H` yields
`(extendedPeriodMatrix Ω u π H).det = Ω * H.det`, cancelling `π` and `u` identically via Schur's
complement and expressing `bsdLeadingTerm F W` as a single `(1 + r) × (1 + r)` determinant up to
the rational factor `#Ш(W/F) / (#W(F)_tors)²`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.BirchSwinnertonDyer

open Matrix MeasureTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical ENNReal

/-- The `(1 + r) × (1 + r)` Scholl–Kontsevich–Zagier extended period–regulator matrix indexed by
`Unit ⊕ Fin r`, with top-left period entry `Ω`, first-row elliptic-logarithm vector `u`,
first-column third-kind period vector `π`, and unnormalized `(i, j)` pairing block
`H i j + π i * u j / Ω`. -/
def extendedPeriodMatrix {r : ℕ} (Ω : ℝ) (u π : Fin r → ℝ) (H : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Unit ⊕ Fin r) (Unit ⊕ Fin r) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ Ω)
    (Matrix.of fun _ j ↦ u j)
    (Matrix.of fun i _ ↦ π i)
    (Matrix.of fun i j ↦ H i j + π i * u j / Ω)

/-- **Scholl–Kontsevich–Zagier Schur-complement cancellation**: for every `Ω ≠ 0` and arbitrary
vectors `u, π : Fin r → ℝ`, `(extendedPeriodMatrix Ω u π H).det = Ω * H.det`. -/
theorem det_extendedPeriodMatrix {r : ℕ} {Ω : ℝ} (hΩ : Ω ≠ 0)
    (u π : Fin r → ℝ) (H : Matrix (Fin r) (Fin r) ℝ) :
    (extendedPeriodMatrix Ω u π H).det = Ω * H.det := by
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ Ω
  let B : Matrix Unit (Fin r) ℝ := Matrix.of fun _ j ↦ u j
  let C : Matrix (Fin r) Unit ℝ := Matrix.of fun i _ ↦ π i
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ H i j + π i * u j / Ω
  have hAdet : A.det = Ω := by
    rw [Matrix.det_unique]
    rfl
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (hAdet ▸ isUnit_iff_ne_zero.mpr hΩ)
  have hAinv : (⅟A) () () = Ω⁻¹ := by
    have hmul : (A * ⅟A) () () = 1 := by rw [mul_invOf_self]; rfl
    rw [Matrix.mul_apply, Fintype.sum_unique] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  have hSchur : D - C * ⅟A * B = H := by
    ext i j
    simp only [D, C, B, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply,
      hAinv]
    ring
  change (Matrix.fromBlocks A B C D).det = Ω * H.det
  rw [Matrix.det_fromBlocks₁₁, hAdet, hSchur]

/-- Strict positivity of Tate's normalized adelic Tamagawa volume
`(adelicTamagawaMeasure W Set.univ).toReal` over any algebraic number field `K`. -/
theorem adelicTamagawaVolume_toReal_pos {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    0 < (adelicTamagawaMeasure W Set.univ).toReal := by
  have _ : (adelicTamagawaMeasure W).IsAddHaarMeasure := adelicTamagawaMeasure_isHaar W
  have hpos : 0 < adelicTamagawaMeasure W Set.univ :=
    isOpen_univ.measure_pos (adelicTamagawaMeasure W) Set.univ_nonempty
  have htop : adelicTamagawaMeasure W Set.univ < ⊤ :=
    IsFiniteMeasureOnCompacts.lt_top_of_isCompact isCompact_univ
  exact ENNReal.toReal_pos hpos.ne' htop.ne

/-- **Single-determinant representation of `bsdLeadingTerm F W`**: for any basis
`P : Fin r → W.toAffine.Point` of `W(F)` modulo torsion and any vectors `u, π : Fin r → ℝ`,
the product `(adelicTamagawaMeasure W Set.univ).toReal * mordellWeilRegulator W` equals
`(extendedPeriodMatrix (adelicTamagawaMeasure W Set.univ).toReal u π (numberFieldBsdHeightMatrix W P)).det`,
and `bsdLeadingTerm F W` factors through that single `(1 + r) × (1 + r)` determinant. -/
theorem bsdLeadingTerm_eq_det_extendedPeriodMatrix
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    {r : ℕ} (P : Fin r → W.toAffine.Point)
    (hP : LinearIndependent ℤ P) (htop : pointLattice W P = ⊤)
    (u π : Fin r → ℝ) :
    bsdLeadingTerm F W =
      ((Nat.card (pointSha F W) : ℝ) *
        (extendedPeriodMatrix (adelicTamagawaMeasure W Set.univ).toReal u π
          (numberFieldBsdHeightMatrix W P)).det) /
        ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2) := by
  have hΩ : (adelicTamagawaMeasure W Set.univ).toReal ≠ 0 :=
    (adelicTamagawaVolume_toReal_pos W).ne'
  rw [det_extendedPeriodMatrix hΩ, ← numberFieldBsdRegulator,
    numberFieldBsdRegulator_eq_mordellWeilRegulator W P hP htop, bsdLeadingTerm, mul_assoc]

end TruthMines.Results.BirchSwinnertonDyer
