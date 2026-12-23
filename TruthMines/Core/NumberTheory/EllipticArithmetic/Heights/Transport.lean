module

public import TruthMines.Core.NumberTheory.Arith.AlgHeight.NumberFieldExtension
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointBaseChange
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.CanonicalHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transport of the canonical elliptic height and regulator

The existing canonical height, pairing and regulator are invariant under
a change of Weierstrass variables. Under a number-field extension the
relative height scales by the extension degree and the determinant by
the appropriate power of that degree.
-/

@[expose] public section

noncomputable section

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine Matrix NumberField
open scoped Matrix Topology
open TruthMines.Core.NumberTheory.SingleFold
open TruthMines.Core.NumberTheory.Arith (logHeight₁_algebraMap_eq_finrank_mul)

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

section NumberFieldVariableChange

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

omit [DecidableEq K] in
private theorem logHeight₁_affine_le (a b : K) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : K,
      Height.logHeight₁ (a * x + b) ≤ Height.logHeight₁ x + C₀ := by
  let C₀ : ℝ := (Height.totalWeight K : ℝ) * Real.log 2 +
    Height.logHeight₁ a + Height.logHeight₁ b
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    have hlog2 : 0 ≤ (Height.totalWeight K : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    linarith [Height.zero_le_logHeight₁ a, Height.zero_le_logHeight₁ b]
  refine ⟨C₀, hC₀, fun x ↦ ?_⟩
  calc Height.logHeight₁ (a * x + b)
      ≤ (Height.totalWeight K : ℝ) * Real.log 2 +
          Height.logHeight₁ (a * x) + Height.logHeight₁ b := Height.logHeight₁_add_le _ _
    _ ≤ (Height.totalWeight K : ℝ) * Real.log 2 +
          (Height.logHeight₁ a + Height.logHeight₁ x) + Height.logHeight₁ b := by
        linarith [Height.logHeight₁_mul_le a x]
    _ = Height.logHeight₁ x + C₀ := by dsimp [C₀]; ring

private theorem abs_naiveHeight_variableChange_sub_le
    (C : VariableChange K) (W : WeierstrassCurve K) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ Q' : (C • W).toAffine.Point,
      |Point.naiveHeight (variableChangePointEquiv C W Q') - Point.naiveHeight Q'| ≤ K₀ := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hu2 : (C.u : K) ^ 2 ≠ 0 := pow_ne_zero 2 hu
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := logHeight₁_affine_le ((C.u : K) ^ 2) C.r
  obtain ⟨C₂, _, hC₂⟩ :=
    logHeight₁_affine_le (((C.u : K) ^ 2)⁻¹) (-(((C.u : K) ^ 2)⁻¹ * C.r))
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁_nn, fun Q' ↦ ?_⟩
  cases Q' with
  | zero =>
    change |Point.naiveHeight (variableChangePointEquiv C W 0) - Point.naiveHeight 0| ≤ max C₁ C₂
    rw [map_zero, nf_naiveHeight_zero_point, nf_naiveHeight_zero_point, sub_self, abs_zero]
    exact le_max_of_le_left hC₁_nn
  | some x' y' hns =>
    have hpt : variableChangePointEquiv C W (Point.some x' y' hns) =
        Point.some (variableChangeX C x') (variableChangeY C x' y')
          ((variableChange_nonsingular_iff C W x' y').mp hns) := rfl
    rw [hpt, Point.naiveHeight_eq_logHeight₁, Point.naiveHeight_eq_logHeight₁]
    dsimp [Point.xRep, variableChangeX]
    rw [abs_le]
    constructor
    · have hinv : x' = ((C.u : K) ^ 2)⁻¹ * ((C.u : K) ^ 2 * x' + C.r) +
          (-(((C.u : K) ^ 2)⁻¹ * C.r)) := by
        field_simp [hu2]; ring
      have h2 := hC₂ ((C.u : K) ^ 2 * x' + C.r)
      rw [← hinv] at h2
      linarith [le_max_right C₁ C₂]
    · have h1 := hC₁ x'
      linarith [le_max_left C₁ C₂]

/-- Invariance of `numberFieldNeronTateHeight` under arbitrary `C : VariableChange K`. -/
theorem numberFieldNeronTateHeight_variableChange
    (C : VariableChange K) (W : WeierstrassCurve K) [W.IsElliptic] [hCW : (C • W).IsElliptic]
    (P' : (C • W).toAffine.Point) :
    numberFieldNeronTateHeight W (variableChangePointEquiv C W P') =
      numberFieldNeronTateHeight (C • W) P' := by
  obtain ⟨K₀, _, hK₀⟩ := abs_naiveHeight_variableChange_sub_le C W
  have hdiff : Tendsto
      (fun n : ℕ ↦
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n *
          Point.naiveHeight ((2 ^ n) • variableChangePointEquiv C W P') -
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * Point.naiveHeight ((2 ^ n) • P'))
      atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * K₀) atTop (𝓝 0) := by
      have h4 : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h4.const_mul (1 / 2 : ℝ)).mul_const K₀
    refine squeeze_zero_norm (fun n ↦ ?_) hbound
    have hmap : (2 ^ n) • variableChangePointEquiv C W P' =
        variableChangePointEquiv C W ((2 ^ n) • P') :=
      (map_nsmul (variableChangePointEquiv C W) (2 ^ n) P').symm
    rw [hmap, ← mul_sub, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) n))]
    exact mul_le_mul_of_nonneg_left (hK₀ _)
      (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) n))
  have ht1 := tendsto_numberFieldNeronTateHeight W (variableChangePointEquiv C W P')
  have ht2 := tendsto_numberFieldNeronTateHeight (C • W) P'
  exact sub_eq_zero.mp (tendsto_nhds_unique (ht1.sub ht2) hdiff)

theorem numberFieldNeronTatePairing_variableChange
    (C : VariableChange K) (W : WeierstrassCurve K) [W.IsElliptic] [(C • W).IsElliptic]
    (P' Q' : (C • W).toAffine.Point) :
    numberFieldNeronTatePairing W
        (variableChangePointEquiv C W P') (variableChangePointEquiv C W Q') =
      numberFieldNeronTatePairing (C • W) P' Q' := by
  unfold numberFieldNeronTatePairing
  rw [← map_add (variableChangePointEquiv C W) P' Q',
    numberFieldNeronTateHeight_variableChange,
    numberFieldNeronTateHeight_variableChange,
    numberFieldNeronTateHeight_variableChange]

theorem numberFieldBsdHeightMatrix_variableChange
    (C : VariableChange K) (W : WeierstrassCurve K) [W.IsElliptic] [(C • W).IsElliptic]
    {r : ℕ} (P' : Fin r → (C • W).toAffine.Point) :
    numberFieldBsdHeightMatrix W (fun i ↦ variableChangePointEquiv C W (P' i)) =
      numberFieldBsdHeightMatrix (C • W) P' := by
  ext i j
  simp [numberFieldBsdHeightMatrix, numberFieldNeronTatePairing_variableChange]

theorem numberFieldBsdRegulator_variableChange
    (C : VariableChange K) (W : WeierstrassCurve K) [W.IsElliptic] [(C • W).IsElliptic]
    {r : ℕ} (P' : Fin r → (C • W).toAffine.Point) :
    numberFieldBsdRegulator W (fun i ↦ variableChangePointEquiv C W (P' i)) =
      numberFieldBsdRegulator (C • W) P' := by
  unfold numberFieldBsdRegulator
  rw [numberFieldBsdHeightMatrix_variableChange]

end NumberFieldVariableChange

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
