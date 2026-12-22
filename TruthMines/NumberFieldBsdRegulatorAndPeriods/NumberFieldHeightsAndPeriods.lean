module

public import TruthMines.MultiplicativeBsdRegulator.ArchimedeanHeightAndPeriods
public import TruthMines.UniversalBsdRegulatorAndPeriods.RealPeriodAndTwist
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.CanonicalHeight
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.Transport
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

export TruthMines.Core.NumberTheory.EllipticArithmetic (
  numberFieldNeronTateHeight
  nf_naiveHeight_zero_point
  nf_naiveHeight_nonneg_point
  tendsto_numberFieldNeronTateHeight
  numberFieldNeronTateHeight_zero
  numberFieldNeronTateHeight_nonneg
  numberFieldNeronTateHeight_parallelogram
  numberFieldNeronTateHeight_zsmul
  numberFieldNeronTateHeight_nsmul
  exists_naiveHeight_sub_two_numberFieldNeronTateHeight_le
  numberFieldNeronTatePairing
  numberFieldNeronTatePairing_comm
  numberFieldNeronTatePairing_self
  numberFieldNeronTatePairing_zero_left
  numberFieldNeronTatePairing_add_left
  numberFieldNeronTatePairing_neg_left
  numberFieldNeronTatePairing_nsmul_left
  numberFieldNeronTatePairing_zsmul_left
  numberFieldNeronTatePairing_zsmul_right
  numberFieldNeronTatePairing_sum_left
  numberFieldNeronTatePairing_sum_right
  numberFieldBsdHeightMatrix
  numberFieldBsdRegulator
  numberFieldBsdHeightMatrix_isSymm
  numberFieldBsdHeightMatrix_isHermitian
  numberFieldBsdHeightMatrix_quad_zsmul
  numberFieldBsdHeightMatrix_quad_nonneg
  numberFieldBsdHeightMatrix_posDef
  numberFieldBsdRegulator_pos)

/-! ## Section 2: `VariableChange K` Invariance of Number-Field Heights and Regulators -/

section NumberFieldVariableChange

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

export TruthMines.Core.NumberTheory.EllipticArithmetic (
  numberFieldNeronTateHeight_variableChange
  numberFieldNeronTatePairing_variableChange
  numberFieldBsdHeightMatrix_variableChange
  numberFieldBsdRegulator_variableChange
)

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

export TruthMines.Core.NumberTheory.Arith (logHeight₁_algebraMap_eq_finrank_mul)

export TruthMines.Core.NumberTheory.EllipticArithmetic (
  baseChange_isElliptic
  baseChangePointHom
  baseChangePointHom_some
  baseChangePointHom_injective
  naiveHeight_baseChangePointHom
  numberFieldNeronTateHeight_baseChange
  numberFieldNeronTatePairing_baseChange
  numberFieldBsdHeightMatrix_baseChange
  numberFieldBsdRegulator_baseChange
)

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
