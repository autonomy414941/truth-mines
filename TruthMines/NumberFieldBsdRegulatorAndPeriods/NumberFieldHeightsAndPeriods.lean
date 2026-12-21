module

public import TruthMines.MultiplicativeBsdRegulator.ArchimedeanHeightAndPeriods
public import TruthMines.UniversalBsdRegulatorAndPeriods.RealPeriodAndTwist
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Number-Field Canonical Néron–Tate Heights, BSD Regulators, Base-Change Scaling, and Multi-Place Periods

Establishes the polymorphic number-field height, regulator, trace-positivity determinant, and
multi-place archimedean period foundation for elliptic curves over arbitrary algebraic number fields
`K` (`[Field K] [NumberField K]`):

1. **Section 1 (`NumberFieldCanonicalHeight`)**:
   Canonical `K`-relative Néron–Tate height `numberFieldNeronTateHeight`, bilinear pairing
   `numberFieldNeronTatePairing`, Néron–Tate height Gram matrix `numberFieldBsdHeightMatrix`,
   tuple regulator determinant `numberFieldBsdRegulator`, and unconditional positive definiteness
   `numberFieldBsdHeightMatrix_posDef` & `numberFieldBsdRegulator_pos`.
2. **Section 2 (`NumberFieldVariableChange`)**:
   Invariance of `numberFieldNeronTateHeight`, `numberFieldNeronTatePairing`,
   `numberFieldBsdHeightMatrix`, and `numberFieldBsdRegulator` under arbitrary `VariableChange K`.
3. **Section 3 (`NumberFieldBaseChangeScaling`)**:
   Exact Weil height degree scaling `logHeight₁ (algebraMap K L x) = [L : K] * logHeight₁ x` and
   exact canonical height / regulator scaling under arbitrary number-field extensions `K ⊆ L`.
4. **Section 4 (`TracePositivityDeterminantPolynomial`)**:
   Non-constancy (`1 ≤ natDegree`) of `X ↦ det (A + X • κ • B)` for positive-definite `A` and
   non-zero sum-of-outer-products `B`.
5. **Section 5 (`ComplexPlacePeriods`)**:
   Intrinsic Lebesgue definitions of `complexWeierstrassPeriod` and `complexPeriod`
   (`Ω_ℂ(W) = ∫_{W(ℂ)} |ω_W ∧ ω̄_W|`, noting the factor-of-`2` conversion per complex place
   relative to Dokchitser–Dokchitser's `2 ∫ |ω ∧ ω̄|` convention in `[DD2010]` Conjecture 2.1 and
   `[DD2013]` Definition 7.2), together with `det_real_mulLeft_complex` and rational
   `VariableChange` scaling laws (`complexWeierstrassPeriod_variableChange`,
   `complexPeriod_variableChange`).
-/

@[expose] public section

noncomputable section

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine Matrix NumberField MeasureTheory
open scoped Matrix Topology
open TruthMines.Core.NumberTheory.SingleFold
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods (realPeriod realPeriod_variableChange)

namespace TruthMines.NumberFieldBsdRegulatorAndPeriods

/-! ## Section 1: Number-Field Canonical Néron–Tate Height and Positive Definiteness -/

section NumberFieldCanonicalHeight

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

/-- Canonical `K`-relative Néron–Tate height
`ĥ_{W/K}(P) = (1/2) · lim_{n → ∞} 4⁻ⁿ h_{K, naive}(2ⁿ P)` on `W.toAffine.Point` for an elliptic
curve `W : WeierstrassCurve K` over a number field `K` (matching Dokchitser–Dokchitser `[DD2010]`
§2.1 and specializing to `MultiplicativeBsdRegulator.neronTateHeight` when `K = ℚ`; the
degree-normalized absolute height convention differs by the nonzero rational factor
`([K : ℚ] : ℝ)⁻¹`). -/
def numberFieldNeronTateHeight (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point) : ℝ :=
  (1 / 2 : ℝ) * QuadraticLimit.limit Point.naiveHeight P

omit [DecidableEq K] in
@[simp]
theorem nf_naiveHeight_zero_point (W : WeierstrassCurve K) :
    Point.naiveHeight (0 : W.toAffine.Point) = 0 := by
  rw [Point.naiveHeight_eq_logHeight₁, Point.xRep_zero]
  simp

omit [DecidableEq K] in
theorem nf_naiveHeight_nonneg_point (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    0 ≤ Point.naiveHeight P := by
  rw [Point.naiveHeight_eq_logHeight]
  exact Height.logHeight_nonneg _

theorem tendsto_numberFieldNeronTateHeight (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point) :
    Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * Point.naiveHeight ((2 ^ n) • P))
      atTop (𝓝 (numberFieldNeronTateHeight W P)) := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  simpa [numberFieldNeronTateHeight, QuadraticLimit.sequence, mul_assoc] using
    (QuadraticLimit.tendsto_sequence Point.naiveHeight C (nf_naiveHeight_zero_point W) hC P).const_mul
      (1 / 2 : ℝ)

@[simp]
theorem numberFieldNeronTateHeight_zero (W : WeierstrassCurve K) [W.IsElliptic] :
    numberFieldNeronTateHeight W 0 = 0 := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  rw [numberFieldNeronTateHeight,
    QuadraticLimit.limit_zero Point.naiveHeight C (nf_naiveHeight_zero_point W) hC, mul_zero]

theorem numberFieldNeronTateHeight_nonneg (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point) :
    0 ≤ numberFieldNeronTateHeight W P := by
  classical
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  exact mul_nonneg (by norm_num)
    (QuadraticLimit.limit_nonneg Point.naiveHeight C (nf_naiveHeight_zero_point W) hC
      (nf_naiveHeight_nonneg_point W) P)

theorem numberFieldNeronTateHeight_parallelogram (W : WeierstrassCurve K) [W.IsElliptic]
    (P Q : W.toAffine.Point) :
    numberFieldNeronTateHeight W (P + Q) + numberFieldNeronTateHeight W (P - Q) =
      2 * (numberFieldNeronTateHeight W P + numberFieldNeronTateHeight W Q) := by
  classical
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  have hp :=
    QuadraticLimit.limit_parallelogram Point.naiveHeight C (nf_naiveHeight_zero_point W) hC P Q
  unfold numberFieldNeronTateHeight
  linarith

theorem numberFieldNeronTateHeight_zsmul (W : WeierstrassCurve K) [W.IsElliptic]
    (n : ℤ) (P : W.toAffine.Point) :
    numberFieldNeronTateHeight W (n • P) = ((n : ℝ) ^ 2) * numberFieldNeronTateHeight W P := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  have hz := QuadraticLimit.limit_zsmul Point.naiveHeight C (nf_naiveHeight_zero_point W) hC P n
  unfold numberFieldNeronTateHeight
  linarith

theorem numberFieldNeronTateHeight_nsmul (W : WeierstrassCurve K) [W.IsElliptic]
    (n : ℕ) (P : W.toAffine.Point) :
    numberFieldNeronTateHeight W (n • P) = ((n : ℝ) ^ 2) * numberFieldNeronTateHeight W P := by
  simpa using numberFieldNeronTateHeight_zsmul W (n : ℤ) P

theorem exists_naiveHeight_sub_two_numberFieldNeronTateHeight_le
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ P : W.toAffine.Point, |Point.naiveHeight P - 2 * numberFieldNeronTateHeight W P| ≤ B := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  refine ⟨|C| / 3 + 1, by positivity, fun P ↦ ?_⟩
  have hb := QuadraticLimit.error_bound Point.naiveHeight C (nf_naiveHeight_zero_point W) hC P
  have h2 : 2 * numberFieldNeronTateHeight W P = QuadraticLimit.limit Point.naiveHeight P := by
    unfold numberFieldNeronTateHeight; ring
  rw [h2]
  exact hb.trans (by linarith [le_abs_self C])

/-- Bilinear `K`-relative Néron–Tate height pairing
`⟨P, Q⟩_{W/K} = ĥ_{W/K}(P + Q) - ĥ_{W/K}(P) - ĥ_{W/K}(Q)` satisfying `⟨P, P⟩_{W/K} = 2 ĥ_{W/K}(P)`. -/
def numberFieldNeronTatePairing (W : WeierstrassCurve K) [W.IsElliptic]
    (P Q : W.toAffine.Point) : ℝ :=
  numberFieldNeronTateHeight W (P + Q) -
    numberFieldNeronTateHeight W P - numberFieldNeronTateHeight W Q

theorem numberFieldNeronTatePairing_comm (W : WeierstrassCurve K) [W.IsElliptic]
    (P Q : W.toAffine.Point) :
    numberFieldNeronTatePairing W P Q = numberFieldNeronTatePairing W Q P := by
  unfold numberFieldNeronTatePairing
  rw [add_comm P Q]
  ring

theorem numberFieldNeronTatePairing_self (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point) :
    numberFieldNeronTatePairing W P P = 2 * numberFieldNeronTateHeight W P := by
  unfold numberFieldNeronTatePairing
  have h2 : P + P = (2 : ℕ) • P := (two_nsmul P).symm
  rw [h2, numberFieldNeronTateHeight_nsmul]
  push_cast; ring

@[simp]
theorem numberFieldNeronTatePairing_zero_left (W : WeierstrassCurve K) [W.IsElliptic]
    (Q : W.toAffine.Point) :
    numberFieldNeronTatePairing W 0 Q = 0 := by
  unfold numberFieldNeronTatePairing
  simp [numberFieldNeronTateHeight_zero]

theorem numberFieldNeronTatePairing_add_left (W : WeierstrassCurve K) [W.IsElliptic]
    (P₁ P₂ Q : W.toAffine.Point) :
    numberFieldNeronTatePairing W (P₁ + P₂) Q =
      numberFieldNeronTatePairing W P₁ Q + numberFieldNeronTatePairing W P₂ Q := by
  have h1 := numberFieldNeronTateHeight_parallelogram W (P₁ + Q) P₂
  have h2 := numberFieldNeronTateHeight_parallelogram W P₁ (P₂ - Q)
  have h3 := numberFieldNeronTateHeight_parallelogram W (P₁ + P₂) Q
  have h4 := numberFieldNeronTateHeight_parallelogram W P₂ Q
  have heq1 : (P₁ + Q) + P₂ = (P₁ + P₂) + Q := by abel
  have heq2 : (P₁ + Q) - P₂ = P₁ - (P₂ - Q) := by abel
  have heq3 : P₁ + (P₂ - Q) = (P₁ + P₂) - Q := by abel
  rw [heq1, heq2] at h1
  rw [heq3] at h2
  unfold numberFieldNeronTatePairing
  linarith

theorem numberFieldNeronTatePairing_neg_left (W : WeierstrassCurve K) [W.IsElliptic]
    (P Q : W.toAffine.Point) :
    numberFieldNeronTatePairing W (-P) Q = -numberFieldNeronTatePairing W P Q := by
  have h := numberFieldNeronTatePairing_add_left W P (-P) Q
  rw [add_neg_cancel, numberFieldNeronTatePairing_zero_left] at h
  linarith

theorem numberFieldNeronTatePairing_nsmul_left (W : WeierstrassCurve K) [W.IsElliptic]
    (n : ℕ) (P Q : W.toAffine.Point) :
    numberFieldNeronTatePairing W (n • P) Q = (n : ℝ) * numberFieldNeronTatePairing W P Q := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, numberFieldNeronTatePairing_add_left, ih]
    push_cast; ring

theorem numberFieldNeronTatePairing_zsmul_left (W : WeierstrassCurve K) [W.IsElliptic]
    (n : ℤ) (P Q : W.toAffine.Point) :
    numberFieldNeronTatePairing W (n • P) Q = (n : ℝ) * numberFieldNeronTatePairing W P Q := by
  cases n with
  | ofNat k =>
    simpa using numberFieldNeronTatePairing_nsmul_left W k P Q
  | negSucc k =>
    rw [negSucc_zsmul, numberFieldNeronTatePairing_neg_left,
      numberFieldNeronTatePairing_nsmul_left]
    push_cast; ring

theorem numberFieldNeronTatePairing_zsmul_right (W : WeierstrassCurve K) [W.IsElliptic]
    (n : ℤ) (P Q : W.toAffine.Point) :
    numberFieldNeronTatePairing W P (n • Q) = (n : ℝ) * numberFieldNeronTatePairing W P Q := by
  rw [numberFieldNeronTatePairing_comm, numberFieldNeronTatePairing_zsmul_left,
    numberFieldNeronTatePairing_comm]

theorem numberFieldNeronTatePairing_sum_left {ι : Type*} (W : WeierstrassCurve K) [W.IsElliptic]
    (s : Finset ι) (f : ι → W.toAffine.Point) (Q : W.toAffine.Point) :
    numberFieldNeronTatePairing W (∑ i ∈ s, f i) Q =
      ∑ i ∈ s, numberFieldNeronTatePairing W (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, numberFieldNeronTatePairing_add_left, ih, Finset.sum_insert ha]

theorem numberFieldNeronTatePairing_sum_right {ι : Type*} (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point) (s : Finset ι) (f : ι → W.toAffine.Point) :
    numberFieldNeronTatePairing W P (∑ i ∈ s, f i) =
      ∑ i ∈ s, numberFieldNeronTatePairing W P (f i) := by
  rw [numberFieldNeronTatePairing_comm, numberFieldNeronTatePairing_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ numberFieldNeronTatePairing_comm W (f i) P

/-- The `r × r` number-field Néron–Tate height Gram matrix `(⟨Pᵢ, Pⱼ⟩_{W/K})` associated to an
`r`-tuple `P : Fin r → W.toAffine.Point`. -/
def numberFieldBsdHeightMatrix (W : WeierstrassCurve K) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ numberFieldNeronTatePairing W (P i) (P j)

/-- The `K`-relative Néron–Tate height Gram determinant `det (⟨Pᵢ, Pⱼ⟩_{W/K})` of an `r`-tuple
`P : Fin r → W.toAffine.Point`. When `P` is a `ℤ`-basis of `W(K) / W(K)_tors`, this equals the
Birch–Swinnerton-Dyer regulator `Reg(W/K)` in the convention of Dokchitser–Dokchitser `[DD2010]`
§2.1; for an arbitrary `ℤ`-linearly independent tuple `P`, it is the regulator of the free subgroup
spanned by `P` (differing from `Reg(W/K)` by `[W(K) / W(K)_tors : span_ℤ P]²` when `r = rank W(K)`,
and differing from the degree-normalized convention by `([K : ℚ] : ℝ)⁻ʳ`). -/
def numberFieldBsdRegulator (W : WeierstrassCurve K) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) : ℝ :=
  (numberFieldBsdHeightMatrix W P).det

theorem numberFieldBsdHeightMatrix_isSymm (W : WeierstrassCurve K) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) :
    (numberFieldBsdHeightMatrix W P).IsSymm := by
  ext i j
  simp [numberFieldBsdHeightMatrix, numberFieldNeronTatePairing_comm]

theorem numberFieldBsdHeightMatrix_isHermitian (W : WeierstrassCurve K) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) :
    (numberFieldBsdHeightMatrix W P).IsHermitian := by
  simpa using numberFieldBsdHeightMatrix_isSymm W P

theorem numberFieldBsdHeightMatrix_quad_zsmul (W : WeierstrassCurve K) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) (c : Fin r → ℤ) :
    (fun i ↦ (c i : ℝ)) ⬝ᵥ (numberFieldBsdHeightMatrix W P) *ᵥ (fun i ↦ (c i : ℝ)) =
      2 * numberFieldNeronTateHeight W (∑ i : Fin r, c i • P i) := by
  rw [← numberFieldNeronTatePairing_self,
    numberFieldNeronTatePairing_sum_left W (Finset.univ : Finset (Fin r)) (fun i ↦ c i • P i)]
  change (∑ i : Fin r, (c i : ℝ) * ∑ j : Fin r, numberFieldNeronTatePairing W (P i) (P j) * (c j : ℝ)) =
    ∑ i : Fin r, numberFieldNeronTatePairing W (c i • P i) (∑ j : Fin r, c j • P j)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [numberFieldNeronTatePairing_zsmul_left,
    numberFieldNeronTatePairing_sum_right W (P i) (Finset.univ : Finset (Fin r)) (fun j ↦ c j • P j)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [numberFieldNeronTatePairing_zsmul_right]
  ring

theorem numberFieldBsdHeightMatrix_quad_nonneg (W : WeierstrassCurve K) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) (v : Fin r → ℝ) :
    0 ≤ v ⬝ᵥ (numberFieldBsdHeightMatrix W P) *ᵥ v := by
  set H := numberFieldBsdHeightMatrix W P
  have hrat_lim :
      Tendsto
        (fun k : ℕ ↦
          (fun i ↦ ((⌊((k + 1 : ℕ) : ℝ) * v i⌋ : ℤ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ⬝ᵥ
            H *ᵥ (fun i ↦ ((⌊((k + 1 : ℕ) : ℝ) * v i⌋ : ℤ) : ℝ) / ((k + 1 : ℕ) : ℝ)))
        atTop (𝓝 (v ⬝ᵥ H *ᵥ v)) := by
    have hcoord : ∀ i : Fin r,
        Tendsto (fun k : ℕ ↦ ((⌊((k + 1 : ℕ) : ℝ) * v i⌋ : ℤ) : ℝ) / ((k + 1 : ℕ) : ℝ))
          atTop (𝓝 (v i)) := by
      intro i
      have hinv : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hdiff : Tendsto
          (fun k : ℕ ↦ ((⌊((k + 1 : ℕ) : ℝ) * v i⌋ : ℤ) : ℝ) / ((k + 1 : ℕ) : ℝ) - v i)
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ ?_) hinv
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have heq : ((⌊((k + 1 : ℕ) : ℝ) * v i⌋ : ℤ) : ℝ) / ((k + 1 : ℕ) : ℝ) - v i =
            (((⌊((k + 1 : ℕ) : ℝ) * v i⌋ : ℤ) : ℝ) - ((k + 1 : ℕ) : ℝ) * v i) /
              ((k + 1 : ℕ) : ℝ) := by
          field_simp [hk_pos.ne']
        rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hk_pos, div_eq_mul_inv]
        have habs : |((⌊((k + 1 : ℕ) : ℝ) * v i⌋ : ℤ) : ℝ) - ((k + 1 : ℕ) : ℝ) * v i| ≤ 1 := by
          rw [abs_le]
          constructor
          · linarith [Int.sub_one_lt_floor (((k + 1 : ℕ) : ℝ) * v i)]
          · linarith [Int.floor_le (((k + 1 : ℕ) : ℝ) * v i)]
        simpa using mul_le_mul_of_nonneg_right habs (inv_nonneg.mpr hk_pos.le)
      simpa using hdiff.add (tendsto_const_nhds (x := v i))
    have hvec : Tendsto
        (fun k : ℕ ↦ fun i : Fin r ↦
          ((⌊((k + 1 : ℕ) : ℝ) * v i⌋ : ℤ) : ℝ) / ((k + 1 : ℕ) : ℝ))
        atTop (𝓝 v) := tendsto_pi_nhds.mpr hcoord
    have hquad_cont : Continuous (fun u : Fin r → ℝ ↦ u ⬝ᵥ H *ᵥ u) := by
      dsimp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact (hquad_cont.tendsto v).comp hvec
  refine ge_of_tendsto' hrat_lim fun k ↦ ?_
  let c : Fin r → ℤ := fun i ↦ ⌊((k + 1 : ℕ) : ℝ) * v i⌋
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hscale :
      (fun i ↦ (c i : ℝ) / ((k + 1 : ℕ) : ℝ)) = (((k + 1 : ℕ) : ℝ))⁻¹ • (fun i ↦ (c i : ℝ)) := by
    ext i; simp [div_eq_inv_mul]
  rw [hscale, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    numberFieldBsdHeightMatrix_quad_zsmul]
  exact mul_nonneg (inv_nonneg.mpr hk_pos.le)
    (mul_nonneg (inv_nonneg.mpr hk_pos.le)
      (mul_nonneg (by norm_num) (numberFieldNeronTateHeight_nonneg W _)))

/-- **Number-Field Néron–Tate Positive Definiteness**: for any number field `K`, any elliptic
curve `W : WeierstrassCurve K`, and any `ℤ`-linearly independent tuple `P : Fin r → W.toAffine.Point`,
`numberFieldBsdHeightMatrix W P` is strictly positive definite over `ℝ`. -/
theorem numberFieldBsdHeightMatrix_posDef (W : WeierstrassCurve K) [W.IsElliptic] {r : ℕ}
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    (numberFieldBsdHeightMatrix W P).PosDef := by
  set H := numberFieldBsdHeightMatrix W P
  have hSymm : Hᵀ = H := numberFieldBsdHeightMatrix_isSymm W P
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨numberFieldBsdHeightMatrix_isHermitian W P, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  have hv_nonneg : 0 ≤ v ⬝ᵥ H *ᵥ v := numberFieldBsdHeightMatrix_quad_nonneg W P v
  by_contra hnot_pos
  have hv0 : v ⬝ᵥ H *ᵥ v = 0 := le_antisymm (le_of_not_gt hnot_pos) hv_nonneg
  have hHv_zero : H *ᵥ v = 0 := by
    ext i
    by_contra hi_ne
    set a : ℝ := (H *ᵥ v) i
    let w : Fin r → ℝ := Pi.single i 1
    have hwHv : w ⬝ᵥ H *ᵥ v = a := by simp [w, a]
    have hvHw : v ⬝ᵥ H *ᵥ w = a := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hSymm, dotProduct_comm, hwHv]
    set b : ℝ := w ⬝ᵥ H *ᵥ w
    let t : ℝ := if b ≤ 0 then -a else -a / (b + 1)
    have hpoly : (v + t • w) ⬝ᵥ H *ᵥ (v + t • w) = 2 * t * a + t ^ 2 * b := by
      have hwHw : w ⬝ᵥ H *ᵥ w = b := rfl
      rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hv0, hwHv, hvHw, hwHw]
      simp only [smul_eq_mul]; ring
    have hge : 0 ≤ 2 * t * a + t ^ 2 * b :=
      hpoly ▸ numberFieldBsdHeightMatrix_quad_nonneg W P (v + t • w)
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero hi_ne
    by_cases hb : b ≤ 0
    · have ht : t = -a := by simp [t, hb]
      rw [ht] at hge
      have htb : (-a) ^ 2 * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hb
      nlinarith
    · push Not at hb
      have ht : t = -a / (b + 1) := by simp [t, hb.not_ge]
      rw [ht] at hge
      have hb1 : 0 < b + 1 := by linarith
      have hmul : 0 ≤ (2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b) * (b + 1) ^ 2 :=
        mul_nonneg hge (sq_nonneg _)
      have hcalc :
          (2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b) * (b + 1) ^ 2 =
            -a ^ 2 * (b + 2) := by
        field_simp [hb1.ne']; ring
      rw [hcalc] at hmul
      nlinarith
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin r, v i ≠ 0 := by
    by_contra hzero; push Not at hzero; exact hv (funext hzero)
  let c : ℕ → Fin r → ℤ := fun k i ↦ ⌊(k : ℝ) * v i⌋
  let B₀ : ℝ := ∑ i : Fin r, ∑ j : Fin r, |H i j|
  have hc_bound : ∀ k : ℕ, (fun i ↦ (c k i : ℝ)) ⬝ᵥ H *ᵥ (fun i ↦ (c k i : ℝ)) ≤ B₀ := by
    intro k
    let δ : Fin r → ℝ := fun i ↦ (c k i : ℝ) - (k : ℝ) * v i
    have hδ_abs : ∀ i : Fin r, |δ i| ≤ 1 := by
      intro i; dsimp [δ, c]; rw [abs_le]
      constructor
      · linarith [Int.sub_one_lt_floor ((k : ℝ) * v i)]
      · linarith [Int.floor_le ((k : ℝ) * v i)]
    have hc_decomp : (fun i ↦ (c k i : ℝ)) = (k : ℝ) • v + δ := by
      ext i; simp [δ]
    have hHkv : H *ᵥ ((k : ℝ) • v) = 0 := by rw [mulVec_smul, hHv_zero, smul_zero]
    have hkvHδ : ((k : ℝ) • v) ⬝ᵥ H *ᵥ δ = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hSymm, mulVec_smul, hHv_zero, smul_zero,
        zero_dotProduct]
    rw [hc_decomp, mulVec_add, hHkv, zero_add, add_dotProduct, hkvHδ, zero_add]
    dsimp [dotProduct, Matrix.mulVec, B₀]
    refine le_trans (le_abs_self _) (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul]
    calc |δ i| * |∑ j : Fin r, H i j * δ j|
        ≤ 1 * ∑ j : Fin r, |H i j * δ j| :=
          mul_le_mul (hδ_abs i) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
      _ = ∑ j : Fin r, |H i j| * |δ j| := by
          rw [one_mul]; exact Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin r, |H i j| :=
          Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (abs_nonneg _) (hδ_abs j)
  obtain ⟨B₁, _, hB₁⟩ := exists_naiveHeight_sub_two_numberFieldNeronTateHeight_le W
  let ptSeq : ℕ → W.toAffine.Point := fun k ↦ ∑ i : Fin r, c k i • P i
  have hpt_naive : ∀ k : ℕ, Point.naiveHeight (ptSeq k) ≤ B₀ + B₁ := by
    intro k
    have h2h : 2 * numberFieldNeronTateHeight W (ptSeq k) ≤ B₀ := by
      rw [← numberFieldBsdHeightMatrix_quad_zsmul]; exact hc_bound k
    have hsub := (abs_le.mp (hB₁ (ptSeq k))).2
    linarith
  have hfin_pts : {Q : W.toAffine.Point | Point.naiveHeight Q ≤ B₀ + B₁}.Finite :=
    WeierstrassCurve.Affine.finite_naiveHeight_le W.toAffine (B₀ + B₁)
  have hfin_range : (Set.range ptSeq).Finite :=
    hfin_pts.subset fun _ ⟨k, hk⟩ ↦ hk ▸ hpt_naive k
  let step : ℕ := Nat.ceil (2 / |v i₀|) + 1
  have hv_abs_pos : 0 < |v i₀| := abs_pos.mpr hi₀
  have hstep_gt : 2 < (step : ℝ) * |v i₀| := by
    have hc_le : 2 / |v i₀| ≤ (Nat.ceil (2 / |v i₀|) : ℝ) := Nat.le_ceil _
    have hmul := (div_le_iff₀ hv_abs_pos).mp hc_le
    dsimp [step]; push_cast; linarith
  have hsubseq_inj : Function.Injective fun m : ℕ ↦ ptSeq (m * step) := by
    intro m₁ m₂ hpt
    have hvec_eq : c (m₁ * step) = c (m₂ * step) := by
      have hlin := (Fintype.linearIndependent_iff.mp hP) (c (m₁ * step) - c (m₂ * step)) (by
        simp only [Pi.sub_apply, sub_zsmul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        exact add_neg_eq_zero.mpr hpt)
      exact funext fun i ↦ sub_eq_zero.mp (hlin i)
    have hci := congrFun hvec_eq i₀
    by_contra hne
    have hdiff_ge1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
      have hne_z : (m₁ : ℤ) ≠ (m₂ : ℤ) := fun hz ↦ hne (Int.ofNat.inj hz)
      have h1z : (1 : ℤ) ≤ |(m₁ : ℤ) - (m₂ : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne_z)
      exact_mod_cast h1z
    have hreal_diff :
        2 < |(((m₁ * step : ℕ) : ℝ) * v i₀) - (((m₂ * step : ℕ) : ℝ) * v i₀)| := by
      have hfac : (((m₁ * step : ℕ) : ℝ) * v i₀) - (((m₂ * step : ℕ) : ℝ) * v i₀) =
          ((m₁ : ℝ) - (m₂ : ℝ)) * ((step : ℝ) * v i₀) := by push_cast; ring
      have habs_step : |(step : ℝ) * v i₀| = (step : ℝ) * |v i₀| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg step)]
      rw [hfac, abs_mul, habs_step]
      nlinarith
    have hf1 := Int.sub_one_lt_floor (((m₁ * step : ℕ) : ℝ) * v i₀)
    have hf2 := Int.floor_le (((m₁ * step : ℕ) : ℝ) * v i₀)
    have hg1 := Int.sub_one_lt_floor (((m₂ * step : ℕ) : ℝ) * v i₀)
    have hg2 := Int.floor_le (((m₂ * step : ℕ) : ℝ) * v i₀)
    have hci_r : ((c (m₁ * step) i₀ : ℤ) : ℝ) = ((c (m₂ * step) i₀ : ℤ) : ℝ) := by
      exact_mod_cast hci
    dsimp [c] at hci_r
    cases le_total (((m₁ * step : ℕ) : ℝ) * v i₀) (((m₂ * step : ℕ) : ℝ) * v i₀) with
    | inl hle =>
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hreal_diff
      linarith
    | inr hge =>
      rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hreal_diff
      linarith
  have hfin_univ : (Set.univ : Set ℕ).Finite :=
    Set.Finite.of_finite_image
      (hfin_range.subset (by
        rintro _ ⟨m, _, rfl⟩
        exact ⟨m * step, rfl⟩))
      (hsubseq_inj.injOn)
  exact Set.infinite_univ hfin_univ

/-- Strict positivity of the number-field BSD regulator `0 < numberFieldBsdRegulator W P` for
every `ℤ`-linearly independent tuple `P : Fin r → W.toAffine.Point`. -/
theorem numberFieldBsdRegulator_pos (W : WeierstrassCurve K) [W.IsElliptic] {r : ℕ}
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    0 < numberFieldBsdRegulator W P :=
  (numberFieldBsdHeightMatrix_posDef W hP).det_pos

end NumberFieldCanonicalHeight


/-! ## Section 2: `VariableChange K` Invariance of Number-Field Heights and Regulators -/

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

@[simp]
theorem numberFieldNeronTateHeight_rat_eq (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : W.toAffine.Point) :
    numberFieldNeronTateHeight W P = neronTateHeight W P := rfl

@[simp]
theorem numberFieldBsdRegulator_rat_eq (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {r : ℕ} (P : Fin r → W.toAffine.Point) :
    numberFieldBsdRegulator W P = bsdRegulator W P := rfl

end NumberFieldVariableChange

/-! ## Section 3: Exact Base-Change Scaling of Weil Heights, Canonical Heights, and Regulators -/

section NumberFieldBaseChangeScaling

open scoped Classical

/-- Rewriting weighted sums over `InfinitePlace F` as unweighted sums over complex embeddings
`φ : F →+* ℂ`. -/
theorem sum_infinitePlace_mult_mul_eq_sum_embeddings
    {F : Type*} [Field F] [NumberField F] (g : ℝ → ℝ) (x : F) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * g (w x) = ∑ φ : F →+* ℂ, g ‖φ x‖ := by
  rw [← Finset.univ.sum_fiberwise (fun φ : F →+* ℂ ↦ InfinitePlace.mk φ)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcongr :
      ∑ φ ∈ Finset.univ.filter (fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w), g ‖φ x‖ =
        ∑ _φ ∈ Finset.univ.filter (fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w), g (w x) := by
    refine Finset.sum_congr rfl fun φ hφ ↦ ?_
    have hw : InfinitePlace.mk φ = w := (Finset.mem_filter.mp hφ).2
    rw [← hw, InfinitePlace.apply]
  rw [hcongr, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

private theorem sum_embeddings_algebraMap_eq_finrank_mul
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (g : ℝ → ℝ) (x : K) :
    ∑ φ : L →+* ℂ, g ‖φ (algebraMap K L x)‖ =
      (Module.finrank K L : ℝ) * ∑ τ : K →+* ℂ, g ‖τ x‖ := by
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  rw [← Finset.univ.sum_fiberwise (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hval :
      ∑ φ ∈ Finset.univ.filter (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L) = τ),
          g ‖φ (algebraMap K L x)‖ =
        ∑ _φ ∈ Finset.univ.filter (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L) = τ),
          g ‖τ x‖ := by
    refine Finset.sum_congr rfl fun φ hφ ↦ ?_
    have hτ : φ.comp (algebraMap K L) = τ := (Finset.mem_filter.mp hφ).2
    have hx : φ (algebraMap K L x) = τ x := RingHom.congr_fun hτ x
    rw [hx]
  rw [hval, Finset.sum_const, nsmul_eq_mul]
  congr 1
  let _ : Algebra K ℂ := τ.toAlgebra
  have halg : algebraMap K ℂ = τ := rfl
  let e : (L →ₐ[K] ℂ) ≃ {φ : L →+* ℂ // φ.comp (algebraMap K L) = τ} :=
    { toFun := fun ψ ↦ ⟨ψ.toRingHom, RingHom.ext fun k ↦ (ψ.commutes k).trans (by rw [halg])⟩
      invFun := fun φ ↦
        { φ.1 with
          commutes' := fun k ↦ (RingHom.congr_fun φ.2 k).trans (by rw [halg]) }
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hcard :
      (Finset.univ.filter (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L) = τ)).card =
        Module.finrank K L := by
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, AlgHom.card K L ℂ]
  exact_mod_cast hcard

private theorem ringOfIntegers_algebraMap_injective
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    Function.Injective (algebraMap (𝓞 K) (𝓞 L)) := by
  intro a b hab
  have hsub : algebraMap (𝓞 K) (𝓞 L) (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hmem : a - b ∈ RingHom.ker (algebraMap (𝓞 K) (𝓞 L)) := RingHom.mem_ker.mpr hsub
  rw [NumberField.RingOfIntegers.ker_algebraMap_eq_bot (K := K) (L := L)] at hmem
  exact sub_eq_zero.mp hmem

private theorem ringOfIntegers_module_flat
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    Module.Flat (𝓞 K) (𝓞 L) := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  rintro y ⟨⟨r, hr⟩, hry⟩
  change (r : 𝓞 K) • y = 0 at hry
  have hr_ne : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
  have hmap_ne : algebraMap (𝓞 K) (𝓞 L) r ≠ 0 :=
    fun h0 ↦ hr_ne (ringOfIntegers_algebraMap_injective K L
      (h0.trans (map_zero (algebraMap (𝓞 K) (𝓞 L))).symm))
  rw [Algebra.smul_def] at hry
  exact (mul_eq_zero.mp hry).resolve_left hmap_ne

private theorem sum_finitePlace_posLog_algebraMap_eq_int_finrank_mul
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (x : K) :
    (∑ᶠ w : FinitePlace L, Real.posLog (w (algebraMap K L x))) =
      (Module.finrank (𝓞 K) (𝓞 L) : ℝ) * (∑ᶠ v : FinitePlace K, Real.posLog (v x)) := by
  by_cases hx : x = 0
  · subst hx
    have h0L : (∑ᶠ w : FinitePlace L, Real.posLog (w (algebraMap K L (0 : K)))) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_
      simp
    have h0K : (∑ᶠ v : FinitePlace K, Real.posLog (v (0 : K))) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun v ↦ ?_
      simp
    rw [h0L, h0K, mul_zero]
  · have hxL : algebraMap K L x ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hx
    have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    have : Module.Finite (𝓞 K) (𝓞 L) := Module.IsNoetherian.finite (𝓞 K) (𝓞 L)
    have : Module.Flat (𝓞 K) (𝓞 L) := ringOfIntegers_module_flat K L
    have hsuppK : (fun v : FinitePlace K ↦ Real.posLog (v x)).HasFiniteSupport := by
      refine (FinitePlace.hasFiniteMulSupport hx).subset fun v hv ↦ ?_
      rw [Function.mem_support] at hv
      rw [Function.mem_mulSupport]
      intro h1; apply hv; rw [h1, Real.posLog_one]
    let S_K : Finset (FinitePlace K) := hsuppK.toFinset
    let S_L : Finset (FinitePlace L) := TruthMines.Core.liftFinitePlaceSet L S_K
    have hsumK : (∑ᶠ v : FinitePlace K, Real.posLog (v x)) =
        ∑ v ∈ S_K, Real.posLog (v x) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv ↦ ?_
      exact Finset.mem_coe.mpr (hsuppK.mem_toFinset.mpr hv)
    have hsumL : (∑ᶠ w : FinitePlace L, Real.posLog (w (algebraMap K L x))) =
        ∑ w ∈ S_L, Real.posLog (w (algebraMap K L x)) := by
      refine finsum_eq_sum_of_support_subset _ fun w hw ↦ ?_
      rw [Finset.mem_coe, TruthMines.Core.mem_liftFinitePlaceSet_iff]
      rw [Function.mem_support, TruthMines.Core.finitePlace_algebraMap_eq_pow_restrict] at hw
      refine hsuppK.mem_toFinset.mpr ?_
      rw [Function.mem_support]
      intro hv0
      apply hw
      have hle1 : TruthMines.Core.restrictFinitePlace K w x ≤ 1 := by
        rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _)] at hv0
        exact hv0
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg (pow_nonneg (apply_nonneg _ _) _)]
      exact pow_le_one₀ (apply_nonneg _ _) hle1
    rw [hsumL, hsumK, Finset.mul_sum]
    have hfib : S_L.sum (fun w ↦ Real.posLog (w (algebraMap K L x))) =
        ∑ v ∈ S_K, ∑ w ∈ S_L.filter (fun w ↦ TruthMines.Core.restrictFinitePlace K w = v),
          Real.posLog (w (algebraMap K L x)) := by
      refine (Finset.sum_fiberwise_of_maps_to (fun w hw ↦ ?_) _).symm
      exact (TruthMines.Core.mem_liftFinitePlaceSet_iff S_K w).mp hw
    rw [hfib]
    refine Finset.sum_congr rfl fun v hvS ↦ ?_
    let p : Ideal (𝓞 K) := v.maximalIdeal.asIdeal
    have : p.IsPrime := v.maximalIdeal.isPrime
    have hp_ne : p ≠ ⊥ := v.maximalIdeal.ne_bot
    have hQ_ne_bot : ∀ Q : p.primesOver (𝓞 L), Q.1 ≠ ⊥ := by
      intro Q hbot
      have hover : Q.1.under (𝓞 K) = p := Q.2.2.over.symm
      rw [hbot] at hover
      apply hp_ne
      rw [← hover]
      exact Ideal.comap_bot_of_injective (algebraMap (𝓞 K) (𝓞 L))
        (ringOfIntegers_algebraMap_injective K L)
    let ψ : p.primesOver (𝓞 L) → FinitePlace L :=
      fun Q ↦ FinitePlace.equivHeightOneSpectrum.symm ⟨Q.1, Q.2.1, hQ_ne_bot Q⟩
    have hψ_inj : Function.Injective ψ := by
      intro Q₁ Q₂ h
      have h' := FinitePlace.equivHeightOneSpectrum.symm.injective h
      exact Subtype.ext (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h')
    have hψ_restrict : ∀ Q : p.primesOver (𝓞 L),
        TruthMines.Core.restrictFinitePlace K (ψ Q) = v := by
      intro Q
      dsimp [TruthMines.Core.restrictFinitePlace, ψ]
      have hmax : (FinitePlace.equivHeightOneSpectrum.symm
          ⟨Q.1, Q.2.1, hQ_ne_bot Q⟩).maximalIdeal = ⟨Q.1, Q.2.1, hQ_ne_bot Q⟩ :=
        FinitePlace.equivHeightOneSpectrum.apply_symm_apply _
      have hover : Q.1.under (𝓞 K) = v.maximalIdeal.asIdeal := Q.2.2.over.symm
      have hspec :
          (⟨(FinitePlace.equivHeightOneSpectrum.symm
              ⟨Q.1, Q.2.1, hQ_ne_bot Q⟩).maximalIdeal.asIdeal.under (𝓞 K),
            Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 L)) _,
            Ideal.under_ne_bot (𝓞 K)
              (FinitePlace.equivHeightOneSpectrum.symm ⟨Q.1, Q.2.1, hQ_ne_bot Q⟩).maximalIdeal.ne_bot⟩ :
              IsDedekindDomain.HeightOneSpectrum (𝓞 K)) =
          v.maximalIdeal := by
        ext1
        change (FinitePlace.equivHeightOneSpectrum.symm
          ⟨Q.1, Q.2.1, hQ_ne_bot Q⟩).maximalIdeal.asIdeal.under (𝓞 K) = v.maximalIdeal.asIdeal
        rw [hmax]
        exact hover
      rw [hspec]
      exact FinitePlace.equivHeightOneSpectrum.symm_apply_apply v
    have hfilter_eq :
        S_L.filter (fun w ↦ TruthMines.Core.restrictFinitePlace K w = v) =
          (Finset.univ : Finset (p.primesOver (𝓞 L))).image ψ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hres⟩
        have hover : w.maximalIdeal.asIdeal.under (𝓞 K) = p := by
          have hv_eq : FinitePlace.equivHeightOneSpectrum
              (TruthMines.Core.restrictFinitePlace K w) = v.maximalIdeal :=
            congrArg FinitePlace.equivHeightOneSpectrum hres
          dsimp [TruthMines.Core.restrictFinitePlace] at hv_eq
          rw [FinitePlace.equivHeightOneSpectrum.apply_symm_apply] at hv_eq
          exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hv_eq
        let Q : p.primesOver (𝓞 L) :=
          ⟨w.maximalIdeal.asIdeal, ⟨w.maximalIdeal.isPrime, ⟨hover.symm⟩⟩⟩
        refine ⟨Q, ?_⟩
        dsimp [ψ, Q]
        have hspec : (⟨w.maximalIdeal.asIdeal, w.maximalIdeal.isPrime, hQ_ne_bot Q⟩ :
            IsDedekindDomain.HeightOneSpectrum (𝓞 L)) = w.maximalIdeal := by
          ext1; rfl
        rw [hspec]
        exact FinitePlace.equivHeightOneSpectrum.symm_apply_apply w
      · rintro ⟨Q, rfl⟩
        refine ⟨?_, hψ_restrict Q⟩
        rw [TruthMines.Core.mem_liftFinitePlaceSet_iff, hψ_restrict Q]
        exact hvS
    rw [hfilter_eq, Finset.sum_image (fun Q₁ _ Q₂ _ h ↦ hψ_inj h)]
    have hterm : ∀ Q : p.primesOver (𝓞 L),
        Real.posLog (ψ Q (algebraMap K L x)) =
          ((Q.1.ramificationIdx (𝓞 K) * Q.1.inertiaDeg (𝓞 K) : ℕ) : ℝ) * Real.posLog (v x) := by
      intro Q
      rw [TruthMines.Core.finitePlace_algebraMap_eq_pow_restrict, hψ_restrict Q]
      have hmax : (ψ Q).maximalIdeal.asIdeal = Q.1 := by
        dsimp [ψ]
        exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
          (FinitePlace.equivHeightOneSpectrum.apply_symm_apply ⟨Q.1, Q.2.1, hQ_ne_bot Q⟩)
      rw [hmax]
      have hvx_pos : 0 < v x := lt_of_le_of_ne (apply_nonneg v x)
        (Ne.symm ((map_ne_zero v).mpr hx))
      simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply, Real.log_pow]
      by_cases hv1 : 1 ≤ v x
      · have hlog_nn : 0 ≤ Real.log (v x) := Real.log_nonneg hv1
        rw [max_eq_right hlog_nn,
          max_eq_right (mul_nonneg (Nat.cast_nonneg _) hlog_nn)]
      · push Not at hv1
        have hlog_le : Real.log (v x) ≤ 0 := Real.log_nonpos hvx_pos.le hv1.le
        rw [max_eq_left hlog_le,
          max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlog_le), mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)

private theorem logHeight₁_two_eq_finrank_mul_log_two
    (F : Type*) [Field F] [NumberField F] :
    Height.logHeight₁ (2 : F) = (Module.finrank ℚ F : ℝ) * Real.log 2 ∧
      (∑ᶠ v : FinitePlace F, Real.posLog (v ((2 : F)⁻¹))) =
        (Module.finrank ℚ F : ℝ) * Real.log 2 := by
  have hfin2 : (∑ᶠ v : FinitePlace F, Real.posLog (v (2 : F))) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v ↦ ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v _)]
    have h11 : (2 : F) = (1 : F) + 1 := one_add_one_eq_two.symm
    rw [h11]
    exact (FinitePlace.add_le v 1 1).trans (by simp)
  have harch2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (2 : F)) =
      (Module.finrank ℚ F : ℝ) * Real.log 2 := by
    rw [sum_infinitePlace_mult_mul_eq_sum_embeddings Real.posLog (2 : F)]
    have hval : ∀ φ : F →+* ℂ, Real.posLog ‖φ (2 : F)‖ = Real.log 2 := by
      intro φ
      rw [map_ofNat, Complex.norm_ofNat, Real.posLog_eq_log (by norm_num)]
    simp_rw [hval]
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card F ℂ, nsmul_eq_mul]
  have h2 : Height.logHeight₁ (2 : F) = (Module.finrank ℚ F : ℝ) * Real.log 2 := by
    rw [NumberField.logHeight₁_eq (2 : F), harch2, hfin2, add_zero]
  refine ⟨h2, ?_⟩
  have hinv_eq : Height.logHeight₁ ((2 : F)⁻¹) = (Module.finrank ℚ F : ℝ) * Real.log 2 := by
    rw [Height.logHeight₁_inv, h2]
  have harch_inv : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w ((2 : F)⁻¹)) = 0 := by
    rw [sum_infinitePlace_mult_mul_eq_sum_embeddings Real.posLog ((2 : F)⁻¹)]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    rw [map_inv₀, map_ofNat, norm_inv, Complex.norm_ofNat,
      Real.posLog_eq_zero_iff]
    norm_num
  rw [NumberField.logHeight₁_eq ((2 : F)⁻¹), harch_inv, zero_add] at hinv_eq
  exact hinv_eq

private theorem finrank_ringOfIntegers_eq_finrank
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    Module.finrank (𝓞 K) (𝓞 L) = Module.finrank K L := by
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have h1 := sum_finitePlace_posLog_algebraMap_eq_int_finrank_mul (L := L) ((2 : K)⁻¹)
  have hmap : algebraMap K L ((2 : K)⁻¹) = (2 : L)⁻¹ := by
    simp only [map_inv₀, map_ofNat]
  rw [hmap, (logHeight₁_two_eq_finrank_mul_log_two L).2,
    (logHeight₁_two_eq_finrank_mul_log_two K).2] at h1
  have htower : (Module.finrank ℚ L : ℝ) =
      (Module.finrank K L : ℝ) * (Module.finrank ℚ K : ℝ) := by
    rw [mul_comm]; exact_mod_cast (Module.finrank_mul_finrank ℚ K L).symm
  rw [htower] at h1
  have hpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) * Real.log 2 :=
    mul_pos (TruthMines.Core.finrank_rat_cast_pos K) (Real.log_pos (by norm_num))
  have hreal : (Module.finrank (𝓞 K) (𝓞 L) : ℝ) = (Module.finrank K L : ℝ) :=
    mul_right_cancel₀ hpos.ne' (by linarith)
  exact_mod_cast hreal.symm.symm

private theorem sum_finitePlace_posLog_algebraMap_eq_finrank_mul
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (x : K) :
    (∑ᶠ w : FinitePlace L, Real.posLog (w (algebraMap K L x))) =
      (Module.finrank K L : ℝ) * (∑ᶠ v : FinitePlace K, Real.posLog (v x)) := by
  rw [sum_finitePlace_posLog_algebraMap_eq_int_finrank_mul,
    finrank_ringOfIntegers_eq_finrank K L]

/-- **Exact Weil Height Scaling Under Number-Field Extensions (`K ⊆ L`)**:
`Height.logHeight₁ (algebraMap K L x) = [L : K] * Height.logHeight₁ x`, and consequently
`TruthMines.Core.absoluteLogHeight (algebraMap K L x) = TruthMines.Core.absoluteLogHeight x`. -/
theorem logHeight₁_algebraMap_eq_finrank_mul
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (x : K) :
    Height.logHeight₁ (algebraMap K L x) =
      (Module.finrank K L : ℝ) * Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq (algebraMap K L x), NumberField.logHeight₁_eq x,
    sum_infinitePlace_mult_mul_eq_sum_embeddings Real.posLog (algebraMap K L x),
    sum_infinitePlace_mult_mul_eq_sum_embeddings Real.posLog x,
    sum_embeddings_algebraMap_eq_finrank_mul Real.posLog x,
    sum_finitePlace_posLog_algebraMap_eq_finrank_mul x, mul_add]

/-- Base-change ellipticity instance for `(W.baseChange L).IsElliptic`. -/
instance baseChange_isElliptic {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve R) [W.IsElliptic] : (W.baseChange S).IsElliptic := by
  unfold WeierstrassCurve.baseChange
  infer_instance

/-- Base-change additive homomorphism `W(K) →+ (W.baseChange L)(L)` for any number-field
extension `K ⊆ L`. -/
def baseChangePointHom {K : Type*} [Field K] [DecidableEq K]
    (L : Type*) [Field L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve K) :
    W.toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  (affineCurveEqPointEquiv (F := L) (rfl : Affine.baseChange W.toAffine L =
      (W.baseChange L).toAffine)).toAddMonoidHom.comp
    ((Point.map (W' := W.toAffine) (Algebra.ofId K L)).comp
      (affineCurveEqPointEquiv (F := K)
        (by ext <;> simp [Affine.baseChange] :
          W.toAffine = Affine.baseChange W.toAffine K)).toAddMonoidHom)

theorem baseChangePointHom_some {K : Type*} [Field K] [DecidableEq K]
    (L : Type*) [Field L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve K) {x y : K} (hns : W.toAffine.Nonsingular x y) :
    ∃ hnsL : (W.baseChange L).toAffine.Nonsingular (algebraMap K L x) (algebraMap K L y),
      baseChangePointHom L W (Point.some x y hns) =
        Point.some (algebraMap K L x) (algebraMap K L y) hnsL := by
  have heqK : W.toAffine = Affine.baseChange W.toAffine K := by ext <;> simp [Affine.baseChange]
  have h1 : affineCurveEqPointEquiv (F := K) heqK (Point.some x y hns) =
      Point.some x y (heqK ▸ hns) := rfl
  have h2 := Point.map_some (W' := W.toAffine) (f := Algebra.ofId K L) (heqK ▸ hns)
  exact ⟨_, h2⟩

theorem baseChangePointHom_injective {K : Type*} [Field K] [DecidableEq K]
    (L : Type*) [Field L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve K) :
    Function.Injective (baseChangePointHom L W) := by
  intro P₁ P₂ h
  cases P₁ with
  | zero =>
    cases P₂ with
    | zero => rfl
    | some x₂ y₂ hns₂ =>
      obtain ⟨hnsL₂, hs₂⟩ := baseChangePointHom_some L W hns₂
      change baseChangePointHom L W 0 = _ at h
      rw [map_zero, hs₂] at h
      exact absurd h (by simp)
  | some x₁ y₁ hns₁ =>
    obtain ⟨hnsL₁, hs₁⟩ := baseChangePointHom_some L W hns₁
    cases P₂ with
    | zero =>
      change _ = baseChangePointHom L W 0 at h
      rw [hs₁, map_zero] at h
      exact absurd h (by simp)
    | some x₂ y₂ hns₂ =>
      obtain ⟨hnsL₂, hs₂⟩ := baseChangePointHom_some L W hns₂
      have hinj := Point.some.inj (hs₁.symm.trans (h.trans hs₂))
      rw [Point.some.injEq]
      exact ⟨(algebraMap K L).injective hinj.1, (algebraMap K L).injective hinj.2⟩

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

/-! ## Section 4: Positive-Definite Trace-Positivity Determinant Shift -/

section TracePositivityDeterminantPolynomial

open Polynomial

private def oneAddXSmulMat {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ[X] :=
  (1 : Matrix (Fin r) (Fin r) ℝ[X]) +
    Matrix.of (fun i j ↦ Polynomial.C (M i j) * Polynomial.X)

private theorem coeff_one_det_one_add_X_smul {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    Polynomial.coeff (oneAddXSmulMat M).det 1 = M.trace := by
  classical
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  have hzero_of_ne : ∀ σ : Equiv.Perm (Fin r), σ ≠ 1 →
      Polynomial.coeff (Equiv.Perm.sign σ • ∏ i : Fin r, oneAddXSmulMat M (σ i) i) 1 = 0 := by
    intro σ hσ
    obtain ⟨i₁, hi₁⟩ : ∃ i : Fin r, σ i ≠ i := by
      by_contra hall; push Not at hall
      exact hσ (Equiv.ext hall)
    obtain ⟨i₂, hi₂_ne1, hi₂⟩ : ∃ i₂ : Fin r, i₂ ≠ i₁ ∧ σ i₂ ≠ i₂ :=
      ⟨σ i₁, hi₁, fun hfix ↦ hi₁ (σ.injective hfix)⟩
    have hN_off : ∀ i : Fin r, σ i ≠ i →
        oneAddXSmulMat M (σ i) i = Polynomial.C (M (σ i) i) * Polynomial.X := by
      intro i hi
      dsimp [oneAddXSmulMat]
      rw [Matrix.one_apply_ne hi, zero_add]
    have hdvd : Polynomial.X ^ 2 ∣ ∏ i : Fin r, oneAddXSmulMat M (σ i) i := by
      have h1 := (Finset.mul_prod_erase Finset.univ
        (fun i ↦ oneAddXSmulMat M (σ i) i) (Finset.mem_univ i₁)).symm
      have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ :=
        Finset.mem_erase.mpr ⟨hi₂_ne1, Finset.mem_univ i₂⟩
      have h2 := (Finset.mul_prod_erase (Finset.univ.erase i₁)
        (fun i ↦ oneAddXSmulMat M (σ i) i) hi₂_mem).symm
      rw [h1, h2, hN_off i₁ hi₁, hN_off i₂ hi₂]
      refine ⟨Polynomial.C (M (σ i₁) i₁) * Polynomial.C (M (σ i₂) i₂) *
          ∏ i ∈ (Finset.univ.erase i₁).erase i₂, oneAddXSmulMat M (σ i) i, ?_⟩
      ring
    obtain ⟨R, hR⟩ := hdvd
    have hc1 : Polynomial.coeff (∏ i : Fin r, oneAddXSmulMat M (σ i) i) 1 = 0 := by
      rw [hR, sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simp [hs, hc1]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))
    (fun σ _ hσ ↦ hzero_of_ne σ hσ)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
  have hdiag : ∀ i : Fin r, oneAddXSmulMat M i i = 1 + Polynomial.C (M i i) * Polynomial.X := by
    intro i; simp [oneAddXSmulMat]
  simp_rw [hdiag]
  have hprod_coeff : ∀ S : Finset (Fin r),
      Polynomial.coeff (∏ i ∈ S, (1 + Polynomial.C (M i i) * Polynomial.X)) 0 = 1 ∧
      Polynomial.coeff (∏ i ∈ S, (1 + Polynomial.C (M i i) * Polynomial.X)) 1 =
        ∑ i ∈ S, M i i := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [Polynomial.coeff_one]
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      constructor
      · rw [Polynomial.mul_coeff_zero, ih.1]
        simp
      · have hexp : (1 + Polynomial.C (M a a) * Polynomial.X) *
            (∏ i ∈ S, (1 + Polynomial.C (M i i) * Polynomial.X)) =
            (∏ i ∈ S, (1 + Polynomial.C (M i i) * Polynomial.X)) +
              Polynomial.C (M a a) *
                (Polynomial.X * ∏ i ∈ S, (1 + Polynomial.C (M i i) * Polynomial.X)) := by ring
        rw [hexp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
          ih.1, ih.2, mul_one, add_comm]
  exact (hprod_coeff Finset.univ).2

/-- **Positive-Definite Multi-Embedding Trace-Positivity Determinant Polynomial**:
For any positive-definite `r × r` symmetric matrix `A`, any non-zero scalar `κ ≠ 0`, and any finite
sum of outer products `B i j = ∑ s ∈ S, c s i * c s j` having at least one non-zero vector
`c s₀ ≠ 0` (`s₀ ∈ S`), the univariate determinant polynomial
`det (A + X • (κ • B)) ∈ ℝ[X]` has strictly non-zero linear coefficient (`coeff 1 ≠ 0`) and hence
degree `≥ 1`. -/
theorem coeff_one_ne_zero_and_pos_natDegree_det_add_outerSum
    {r : ℕ} {ι : Type*} (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.PosDef)
    {κ : ℝ} (hκ : κ ≠ 0) (S : Finset ι) (c : ι → Fin r → ℝ)
    (hS_ne : ∃ s₀ ∈ S, c s₀ ≠ 0) :
    let B : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ ∑ s ∈ S, c s i * c s j
    let P_det : ℝ[X] :=
      (A.map Polynomial.C +
        Matrix.of (fun i j ↦ Polynomial.C (κ * B i j) * Polynomial.X)).det
    Polynomial.coeff P_det 1 ≠ 0 ∧ 1 ≤ P_det.natDegree := by
  let B : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ ∑ s ∈ S, c s i * c s j
  change Polynomial.coeff
      (A.map Polynomial.C +
        Matrix.of (fun i j ↦ Polynomial.C (κ * B i j) * Polynomial.X)).det 1 ≠ 0 ∧
    1 ≤ (A.map Polynomial.C +
        Matrix.of (fun i j ↦ Polynomial.C (κ * B i j) * Polynomial.X)).det.natDegree
  have hdetA_pos : 0 < A.det := hA.det_pos
  have : Invertible A.det := invertibleOfNonzero hdetA_pos.ne'
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdetA_pos.ne')
  have hAinv_pos : A⁻¹.PosDef := hA.inv
  let M : Matrix (Fin r) (Fin r) ℝ := κ • (A⁻¹ * B)
  have hAM : A * M = κ • B := by
    dsimp [M]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hAAinv, Matrix.one_mul]
  have hmat_fac :
      A.map Polynomial.C + Matrix.of (fun i j ↦ Polynomial.C (κ * B i j) * Polynomial.X) =
        A.map Polynomial.C * oneAddXSmulMat M := by
    rw [oneAddXSmulMat, Matrix.mul_add, Matrix.mul_one]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
    have hij : κ * B i j = (A * M) i j := by rw [hAM]; rfl
    have hmap_C : Polynomial.C (∑ k : Fin r, A i k * M k j) =
        ∑ k : Fin r, Polynomial.C (A i k * M k j) :=
      map_sum Polynomial.C (fun k : Fin r ↦ A i k * M k j) (Finset.univ : Finset (Fin r))
    have hsm : (∑ k : Fin r, Polynomial.C (A i k * M k j)) * Polynomial.X =
        ∑ k : Fin r, Polynomial.C (A i k * M k j) * Polynomial.X :=
      @Finset.sum_mul (Fin r) (Polynomial ℝ) _ Finset.univ
        (fun k ↦ Polynomial.C (A i k * M k j)) Polynomial.X
    rw [hij, Matrix.mul_apply, hmap_C, hsm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.C_mul, mul_assoc]
  have hdet_fac :
      (A.map Polynomial.C +
        Matrix.of (fun i j ↦ Polynomial.C (κ * B i j) * Polynomial.X)).det =
        Polynomial.C A.det * (oneAddXSmulMat M).det := by
    rw [hmat_fac, Matrix.det_mul]
    congr 1
    exact (RingHom.map_det Polynomial.C A).symm
  have htrace_pos : 0 < (A⁻¹ * B).trace := by
    let aEntry : Fin r → Fin r → ℝ := fun i j ↦ A⁻¹ i j
    have htr_eq : (A⁻¹ * B).trace = ∑ s ∈ S, (c s ⬝ᵥ A⁻¹ *ᵥ c s) := by
      have h1 : (A⁻¹ * B).trace =
          ∑ i : Fin r, ∑ j : Fin r, aEntry i j * (∑ s ∈ S, c s j * c s i) := rfl
      have h2 : ∑ s ∈ S, (c s ⬝ᵥ A⁻¹ *ᵥ c s) =
          ∑ s ∈ S, ∑ i : Fin r, c s i * (∑ j : Fin r, aEntry i j * c s j) := rfl
      rw [h1, h2]
      calc ∑ i : Fin r, ∑ j : Fin r, aEntry i j * (∑ s ∈ S, c s j * c s i)
          = ∑ i : Fin r, ∑ s ∈ S, c s i * (∑ j : Fin r, aEntry i j * c s j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hinner : ∀ j : Fin r,
                  aEntry i j * (∑ s ∈ S, c s j * c s i) =
                    ∑ s ∈ S, c s i * (aEntry i j * c s j) := by
                intro j
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun s _ ↦ by ring
              simp_rw [hinner]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ s ∈ S, ∑ i : Fin r, c s i * (∑ j : Fin r, aEntry i j * c s j) :=
              Finset.sum_comm
    rw [htr_eq]
    obtain ⟨s₀, hs₀, hcs₀⟩ := hS_ne
    have hpos_iff := (Matrix.posDef_iff_dotProduct_mulVec.mp hAinv_pos).2
    refine Finset.sum_pos' (fun s _ ↦ ?_) ⟨s₀, hs₀, ?_⟩
    · by_cases hs : c s = 0
      · simp [hs]
      · exact le_of_lt (by simpa using hpos_iff hs)
    · simpa using hpos_iff hcs₀
  have hcoeff1 :
      Polynomial.coeff
        (A.map Polynomial.C +
          Matrix.of (fun i j ↦ Polynomial.C (κ * B i j) * Polynomial.X)).det 1 =
        A.det * (κ * (A⁻¹ * B).trace) := by
    rw [hdet_fac, Polynomial.coeff_C_mul, coeff_one_det_one_add_X_smul]
    simp [M, Matrix.trace_smul]
  have hc1_ne :
      Polynomial.coeff
        (A.map Polynomial.C +
          Matrix.of (fun i j ↦ Polynomial.C (κ * B i j) * Polynomial.X)).det 1 ≠ 0 := by
    rw [hcoeff1]
    exact mul_ne_zero hdetA_pos.ne' (mul_ne_zero hκ htrace_pos.ne')
  exact ⟨hc1_ne, Polynomial.le_natDegree_of_ne_zero hc1_ne⟩

end TracePositivityDeterminantPolynomial

/-! ## Section 5: Complex-Place Covolume Periods and Scaling Laws -/

section ComplexPlacePeriods

open Classical

/-- Completed-square Weierstrass polynomial `4 x³ + b₂ x² + 2 b₄ x + b₆ = (2 y + a₁ x + a₃)²`
on a Weierstrass curve `W : WeierstrassCurve R`. -/
def weierstrassFourCubic {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

theorem weierstrassFourCubic_short {R : Type*} [CommRing R] (A B x : R) :
    weierstrassFourCubic (shortWeierstrassCurve A B) x = 4 * (x ^ 3 + A * x + B) := by
  simp only [weierstrassFourCubic, shortWeierstrassCurve, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

theorem weierstrassFourCubic_variableChange {F : Type*} [Field F]
    (C : VariableChange F) (W : WeierstrassCurve F) (x' : F) :
    weierstrassFourCubic W (variableChangeX C x') =
      (C.u : F) ^ 6 * weierstrassFourCubic (C • W) x' := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [weierstrassFourCubic, variableChangeX, WeierstrassCurve.variableChange_b₂,
    WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_b₆,
    Units.val_inv_eq_inv_val]
  field_simp [hu]; ring

/-- Complex-place 2-dimensional covolume period `Ω_ℂ(E) = ∫_{E(ℂ)} |ω_E ∧ ω̄_E|` for a complex
Weierstrass curve `E : WeierstrassCurve ℂ`, expressed via the 2-to-1 `x`-coordinate projection
onto `ℂ` with `|dx ∧ dx̄| = 2 d(Re x) d(Im x)`. Note on normalization: T. Dokchitser &
V. Dokchitser (*Ann. of Math.* **172** (2010), Conjecture 2.1; *Doc. Math.* **18** (2013),
Definition 7.2) include an additional factor of `2` at each complex place (defining the local
complex-place period as `2 ∫_{E(ℂ)} |ω_E ∧ ω̄_E| = 2 * complexWeierstrassPeriod E`), giving a
`2 ^ r₂(K)` conversion factor across the `r₂(K)` complex places of a number field `K`. -/
def complexWeierstrassPeriod (E : WeierstrassCurve ℂ) : ℝ :=
  ∫ z : ℂ, 4 / ‖weierstrassFourCubic E z‖

/-- Complex 2-dimensional covolume period `Ω_ℂ(W) = ∫_{W(ℂ)} |ω_W ∧ ω̄_W|` of a rational
Weierstrass curve `W : WeierstrassCurve ℚ` (`= (1 / 2)` times the Dokchitser–Dokchitser
complex-place period convention). -/
def complexPeriod (W : WeierstrassCurve ℚ) : ℝ :=
  complexWeierstrassPeriod (W.map (algebraMap ℚ ℂ))

/-- Real-determinant formula `det_ℝ (w ↦ a * w) = ‖a‖ ^ 2` for complex multiplication on `ℂ`. -/
theorem det_real_mulLeft_complex (a : ℂ) :
    (ContinuousLinearMap.mulLeftRight ℝ ℂ a 1).det = ‖a‖ ^ 2 := by
  change LinearMap.det (ContinuousLinearMap.mulLeftRight ℝ ℂ a 1 : ℂ →ₗ[ℝ] ℂ) = ‖a‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h0 : Complex.basisOneI (0 : Fin 2) = 1 := by simp [Complex.basisOneI]
  have h1 : Complex.basisOneI (1 : Fin 2) = Complex.I := by simp [Complex.basisOneI]
  have hrepr : ∀ z : ℂ,
      (Complex.basisOneI.repr z) 0 = z.re ∧ (Complex.basisOneI.repr z) 1 = z.im := by
    intro z
    exact ⟨rfl, rfl⟩
  simp only [LinearMap.toMatrix_apply, h0, h1, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.mulLeftRight_apply, mul_one]
  rw [(hrepr a).1, (hrepr a).2, (hrepr (a * Complex.I)).1, (hrepr (a * Complex.I)).2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, add_zero]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Scaling of `complexWeierstrassPeriod` under `C : VariableChange ℂ`:
`Ω_ℂ(C • E) = ‖C.u‖ ^ 2 * Ω_ℂ(E)`. -/
theorem complexWeierstrassPeriod_variableChange
    (C : VariableChange ℂ) (E : WeierstrassCurve ℂ) :
    complexWeierstrassPeriod (C • E) = ‖(C.u : ℂ)‖ ^ 2 * complexWeierstrassPeriod E := by
  have hu : (C.u : ℂ) ≠ 0 := C.u.ne_zero
  have hu_norm_pos : 0 < ‖(C.u : ℂ)‖ := norm_pos_iff.mpr hu
  have hu2 : (C.u : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hu
  let L_a : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ ((C.u : ℂ) ^ 2) 1
  let f : ℂ → ℂ := fun z' ↦ variableChangeX C z'
  have hf_eq : ∀ z' : ℂ, f z' = L_a z' + C.r := by
    intro z'; simp [f, L_a, variableChangeX]
  have hf_img : f '' Set.univ = Set.univ := by
    ext w
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    refine ⟨((C.u : ℂ) ^ 2)⁻¹ * (w - C.r), ?_⟩
    dsimp [f, variableChangeX]
    field_simp [hu2]; ring
  have hf_inj : Set.InjOn f Set.univ := by
    intro z₁ _ z₂ _ h
    dsimp [f, variableChangeX] at h
    exact mul_left_cancel₀ hu2 (add_right_cancel h)
  have hf_fder : ∀ z' ∈ (Set.univ : Set ℂ),
      HasFDerivWithinAt f L_a Set.univ z' := by
    intro z' _
    have h1 : HasFDerivAt (fun w : ℂ ↦ L_a w + C.r) L_a z' :=
      (L_a.hasFDerivAt).add_const C.r
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hf_eq)).hasFDerivWithinAt
  have hL_det : |L_a.det| = ‖(C.u : ℂ)‖ ^ 4 := by
    dsimp [L_a]
    rw [det_real_mulLeft_complex, norm_pow, ← pow_mul, abs_of_nonneg (by positivity)]
  let g : ℂ → ℝ := fun z ↦ 4 / ‖weierstrassFourCubic E z‖
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) MeasurableSet.univ hf_fder hf_inj g
  rw [hf_img, Measure.restrict_univ] at hcov
  have hLHS : ∫ z : ℂ, g z = complexWeierstrassPeriod E := rfl
  rw [hLHS] at hcov
  have hpoint : ∀ z' : ℂ,
      |L_a.det| • g (f z') =
        (‖(C.u : ℂ)‖ ^ 2)⁻¹ * (4 / ‖weierstrassFourCubic (C • E) z'‖) := by
    intro z'
    rw [hL_det, smul_eq_mul]
    dsimp [g, f]
    rw [weierstrassFourCubic_variableChange, norm_mul, norm_pow]
    have hu2_ne : ‖(C.u : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 hu_norm_pos.ne'
    have hu6 : ‖(C.u : ℂ)‖ ^ 6 = (‖(C.u : ℂ)‖ ^ 4) * (‖(C.u : ℂ)‖ ^ 2) := by ring
    rw [hu6]
    by_cases h0 : ‖weierstrassFourCubic (C • E) z'‖ = 0
    · simp [h0]
    · field_simp [hu_norm_pos.ne', h0]
  simp_rw [hpoint] at hcov
  rw [MeasureTheory.integral_const_mul] at hcov
  change complexWeierstrassPeriod (C • E) = ‖(C.u : ℂ)‖ ^ 2 * complexWeierstrassPeriod E
  rw [hcov]
  unfold complexWeierstrassPeriod
  field_simp [hu_norm_pos.ne']

theorem complexPeriod_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    complexPeriod (C • W) = ((C.u : ℚ) : ℝ) ^ 2 * complexPeriod W := by
  unfold complexPeriod
  rw [← W.map_variableChange C (algebraMap ℚ ℂ), complexWeierstrassPeriod_variableChange]
  congr 1
  change ‖((C.u : ℚ) : ℂ)‖ ^ 2 = ((C.u : ℚ) : ℝ) ^ 2
  rw [Complex.norm_ratCast, sq_abs]

end ComplexPlacePeriods

end TruthMines.NumberFieldBsdRegulatorAndPeriods

end
