module

public import TruthMines.Core.NumberTheory.Arith.AlgHeight.NumberFieldExtension
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointBaseChange
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.CanonicalHeight
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.VariableChange
import Mathlib.Tactic.Ring

/-!
# Transport of the canonical elliptic height and regulator

The existing canonical height, pairing and regulator under number-field
extensions: the relative height scales by the extension degree, and the
determinant by the appropriate power. The variable-change invariance
theorems are exported from the independent VariableChange module.
-/

@[expose] public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Arith (logHeight₁_algebraMap_eq_finrank_mul)

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

section NumberFieldBaseChangeScaling

open scoped Classical

theorem naiveHeight_baseChangePointHom
    {K L : Type*} [Field K] [NumberField K] [DecidableEq K]
    [Field L] [NumberField L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    Point.naiveHeight (baseChangePointHom L W P) =
      (Module.finrank K L : ℝ) * Point.naiveHeight P := by
  cases P with
  | zero =>
    change Point.naiveHeight (baseChangePointHom L W 0) =
      (Module.finrank K L : ℝ) * Point.naiveHeight 0
    rw [map_zero, nf_naiveHeight_zero_point, nf_naiveHeight_zero_point, mul_zero]
  | some x y hns =>
    change Point.naiveHeight (Point.some (algebraMap K L x) (algebraMap K L y) _) = _
    rw [Point.naiveHeight_eq_logHeight₁, Point.naiveHeight_eq_logHeight₁]
    dsimp [Point.xRep]
    exact logHeight₁_algebraMap_eq_finrank_mul x

/-- **Exact Base-Change Scaling of Canonical Néron–Tate Heights (`K ⊆ L`)**:
`ĥ_{W_L / L}(P_L) = [L : K] * ĥ_{W / K}(P)`. -/
theorem numberFieldNeronTateHeight_baseChange
    {K L : Type*} [Field K] [NumberField K] [DecidableEq K]
    [Field L] [NumberField L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) :
    numberFieldNeronTateHeight (W.baseChange L) (baseChangePointHom L W P) =
      (Module.finrank K L : ℝ) * numberFieldNeronTateHeight W P := by
  have htL := tendsto_numberFieldNeronTateHeight (W.baseChange L) (baseChangePointHom L W P)
  have htK := (tendsto_numberFieldNeronTateHeight W P).const_mul (Module.finrank K L : ℝ)
  refine tendsto_nhds_unique htL (htK.congr fun n ↦ ?_)
  rw [← map_nsmul (baseChangePointHom L W), naiveHeight_baseChangePointHom]
  ring

theorem numberFieldNeronTatePairing_baseChange
    {K L : Type*} [Field K] [NumberField K] [DecidableEq K]
    [Field L] [NumberField L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve K) [W.IsElliptic] (P Q : W.toAffine.Point) :
    numberFieldNeronTatePairing (W.baseChange L)
        (baseChangePointHom L W P) (baseChangePointHom L W Q) =
      (Module.finrank K L : ℝ) * numberFieldNeronTatePairing W P Q := by
  unfold numberFieldNeronTatePairing
  rw [← map_add (baseChangePointHom L W),
    numberFieldNeronTateHeight_baseChange,
    numberFieldNeronTateHeight_baseChange,
    numberFieldNeronTateHeight_baseChange]
  ring

theorem numberFieldBsdHeightMatrix_baseChange
    {K L : Type*} [Field K] [NumberField K] [DecidableEq K]
    [Field L] [NumberField L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve K) [W.IsElliptic] {r : ℕ} (P : Fin r → W.toAffine.Point) :
    numberFieldBsdHeightMatrix (W.baseChange L) (fun i ↦ baseChangePointHom L W (P i)) =
      (Module.finrank K L : ℝ) • numberFieldBsdHeightMatrix W P := by
  ext i j
  simp [numberFieldBsdHeightMatrix, numberFieldNeronTatePairing_baseChange]

/-- **Exact Base-Change Scaling of the Number-Field BSD Regulator (`K ⊆ L`)**:
`Reg_{BSD}(W_L / L, P_L) = [L : K]^r * Reg_{BSD}(W / K, P)`. -/
theorem numberFieldBsdRegulator_baseChange
    {K L : Type*} [Field K] [NumberField K] [DecidableEq K]
    [Field L] [NumberField L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve K) [W.IsElliptic] {r : ℕ} (P : Fin r → W.toAffine.Point) :
    numberFieldBsdRegulator (W.baseChange L) (fun i ↦ baseChangePointHom L W (P i)) =
      ((Module.finrank K L : ℝ) ^ r) * numberFieldBsdRegulator W P := by
  unfold numberFieldBsdRegulator
  rw [numberFieldBsdHeightMatrix_baseChange, Matrix.det_smul, Fintype.card_fin]

end NumberFieldBaseChangeScaling

end TruthMines.Core.NumberTheory.EllipticArithmetic
