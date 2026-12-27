/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.CartanTorusStationaryGapZ4
public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.UnconditionalFloor

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support

open TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Set Filter Topology
open scoped BigOperators Matrix

/-! ## Section 5B: Non-Abelian Cartan Torus Perturbation Bounds `(394)–(395)` -/

/-- Diagonal (`ℍ_∥ = span(1, su2Gen 0)`) projection of a `2 × 2` complex matrix. -/
def parMat (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![A 0 0, 0], ![0, A 1 1]]

/-- Off-diagonal (`ℍ_⊥ = span(su2Gen 1, su2Gen 2)`) projection of a `2 × 2` complex matrix. -/
def perpMat (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, A 0 1], ![A 1 0, 0]]

/-- Normalized quaternion / Frobenius norm `|A| = √((1/2) Re tr(A Aᴴ))` on `M₂(ℂ)`. -/
noncomputable def qNorm (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (quatMatNormSq A)

theorem parMat_add_perpMat (A : Matrix (Fin 2) (Fin 2) ℂ) : parMat A + perpMat A = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parMat, perpMat]

theorem parMat_add (A B : Matrix (Fin 2) (Fin 2) ℂ) : parMat (A + B) = parMat A + parMat B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parMat]

theorem perpMat_add (A B : Matrix (Fin 2) (Fin 2) ℂ) : perpMat (A + B) = perpMat A + perpMat B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [perpMat]

theorem parMat_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) : parMat (A - B) = parMat A - parMat B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parMat]

theorem perpMat_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) : perpMat (A - B) = perpMat A - perpMat B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [perpMat]

theorem parMat_neg (A : Matrix (Fin 2) (Fin 2) ℂ) : parMat (-A) = -parMat A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parMat]

theorem perpMat_neg (A : Matrix (Fin 2) (Fin 2) ℂ) : perpMat (-A) = -perpMat A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [perpMat]

theorem parMat_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : parMat (c • A) = c • parMat A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parMat]

theorem perpMat_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : perpMat (c • A) = c • perpMat A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [perpMat]

@[simp] theorem parMat_one : parMat (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parMat]

@[simp] theorem perpMat_one : perpMat (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [perpMat]

@[simp] theorem parMat_zero : parMat (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parMat]

@[simp] theorem perpMat_zero : perpMat (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [perpMat]

@[simp] theorem parMat_perpMat (A : Matrix (Fin 2) (Fin 2) ℂ) : parMat (perpMat A) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parMat, perpMat]

@[simp] theorem perpMat_parMat (A : Matrix (Fin 2) (Fin 2) ℂ) : perpMat (parMat A) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parMat, perpMat]

@[simp] theorem parMat_idem (A : Matrix (Fin 2) (Fin 2) ℂ) : parMat (parMat A) = parMat A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parMat]

@[simp] theorem perpMat_idem (A : Matrix (Fin 2) (Fin 2) ℂ) : perpMat (perpMat A) = perpMat A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [perpMat]

theorem quatMatInner_parMat_perpMat (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner (parMat A) (perpMat B) = 0 := by
  unfold quatMatInner parMat perpMat
  rw [Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem quatMatInner_perpMat_parMat (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner (perpMat A) (parMat B) = 0 := by
  rw [quatMatInner_comm, quatMatInner_parMat_perpMat]

theorem quatMatInner_add_left (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner (A + B) C = quatMatInner A C + quatMatInner B C := by
  have h := quatMatInner_linearity 1 1 A B C
  simpa using h

theorem quatMatInner_smul_left (r : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner ((r : ℂ) • A) B = r * quatMatInner A B := by
  have h := quatMatInner_linearity r 0 A 0 B
  simpa using h

theorem quatMatInner_neg_left (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner (-A) B = -quatMatInner A B := by
  have h := quatMatInner_smul_left (-1) A B
  simpa using h

theorem quatMatInner_parMat_left (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner (parMat A) B = quatMatInner (parMat A) (parMat B) := by
  conv_lhs => rw [← parMat_add_perpMat B]
  rw [quatMatInner_comm (parMat A), quatMatInner_add_left,
      quatMatInner_comm (parMat B), quatMatInner_comm (perpMat B),
      quatMatInner_parMat_perpMat, add_zero]

theorem quatMatInner_perpMat_left (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner (perpMat A) B = quatMatInner (perpMat A) (perpMat B) := by
  conv_lhs => rw [← parMat_add_perpMat B]
  rw [quatMatInner_comm (perpMat A), quatMatInner_add_left,
      quatMatInner_comm (parMat B), quatMatInner_comm (perpMat B),
      quatMatInner_perpMat_parMat, zero_add]

theorem quatMatNormSq_eq_par_add_perp (A : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatNormSq A = quatMatNormSq (parMat A) + quatMatNormSq (perpMat A) := by
  unfold quatMatNormSq
  conv_lhs => rw [← parMat_add_perpMat A]
  rw [quatMatInner_add_left, quatMatInner_parMat_left, quatMatInner_perpMat_left,
      parMat_add, parMat_idem, parMat_perpMat, add_zero,
      perpMat_add, perpMat_parMat, perpMat_idem, zero_add]

theorem qNorm_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ qNorm A := Real.sqrt_nonneg _

theorem qNorm_sq (A : Matrix (Fin 2) (Fin 2) ℂ) : qNorm A ^ 2 = quatMatNormSq A :=
  Real.sq_sqrt (quatMatNormSq_nonneg A)

@[simp] theorem qNorm_zero : qNorm 0 = 0 := by
  unfold qNorm quatMatNormSq quatMatInner; simp

@[simp] theorem qNorm_one : qNorm 1 = 1 := by
  unfold qNorm quatMatNormSq quatMatInner
  rw [Matrix.trace_fin_two]; simp

theorem qNorm_neg (A : Matrix (Fin 2) (Fin 2) ℂ) : qNorm (-A) = qNorm A := by
  unfold qNorm quatMatNormSq
  rw [quatMatInner_neg_left, quatMatInner_comm A (-A), quatMatInner_neg_left, neg_neg]

theorem qNorm_smul (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    qNorm ((r : ℂ) • A) = |r| * qNorm A := by
  have hsq : quatMatNormSq ((r : ℂ) • A) = r ^ 2 * quatMatNormSq A := by
    unfold quatMatNormSq
    rw [quatMatInner_smul_left, quatMatInner_comm, quatMatInner_smul_left, quatMatInner_comm]
    ring
  unfold qNorm
  rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

theorem qNorm_parMat_le (A : Matrix (Fin 2) (Fin 2) ℂ) : qNorm (parMat A) ≤ qNorm A := by
  unfold qNorm
  refine Real.sqrt_le_sqrt ?_
  rw [quatMatNormSq_eq_par_add_perp A]
  linarith [quatMatNormSq_nonneg (perpMat A)]

theorem qNorm_perpMat_le (A : Matrix (Fin 2) (Fin 2) ℂ) : qNorm (perpMat A) ≤ qNorm A := by
  unfold qNorm
  refine Real.sqrt_le_sqrt ?_
  rw [quatMatNormSq_eq_par_add_perp A]
  linarith [quatMatNormSq_nonneg (parMat A)]

theorem qNorm_add_le (A B : Matrix (Fin 2) (Fin 2) ℂ) : qNorm (A + B) ≤ qNorm A + qNorm B := by
  have hexp : quatMatNormSq (A + B) =
      quatMatNormSq A + 2 * quatMatInner A B + quatMatNormSq B := by
    unfold quatMatNormSq
    rw [quatMatInner_add_left, quatMatInner_comm A (A + B), quatMatInner_add_left,
        quatMatInner_comm B (A + B), quatMatInner_add_left, quatMatInner_comm B A]
    ring
  have hcs : quatMatInner A B ≤ qNorm A * qNorm B :=
    le_trans (le_abs_self _) (quatMatInner_le_sqrt_mul A B)
  have hsq_le : quatMatNormSq (A + B) ≤ (qNorm A + qNorm B) ^ 2 := by
    calc quatMatNormSq (A + B)
        ≤ quatMatNormSq A + 2 * (qNorm A * qNorm B) + quatMatNormSq B := by linarith
      _ = qNorm A ^ 2 + 2 * (qNorm A * qNorm B) + qNorm B ^ 2 := by rw [qNorm_sq, qNorm_sq]
      _ = (qNorm A + qNorm B) ^ 2 := by ring
  calc qNorm (A + B) = Real.sqrt (quatMatNormSq (A + B)) := rfl
    _ ≤ Real.sqrt ((qNorm A + qNorm B) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = qNorm A + qNorm B := Real.sqrt_sq (add_nonneg (qNorm_nonneg A) (qNorm_nonneg B))

theorem qNorm_sub_le (A B : Matrix (Fin 2) (Fin 2) ℂ) : qNorm (A - B) ≤ qNorm A + qNorm B := by
  rw [sub_eq_add_neg, ← qNorm_neg B]
  exact qNorm_add_le A (-B)

theorem qNorm_mul_left_unitary (M : SUN 2) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    qNorm (M.1 * A) = qNorm A := by
  unfold qNorm quatMatNormSq
  rw [quatMatInner_mul_left_unitary]

theorem qNorm_mul_right_unitary (A : Matrix (Fin 2) (Fin 2) ℂ) (M : SUN 2) :
    qNorm (A * M.1) = qNorm A := by
  unfold qNorm quatMatNormSq
  rw [quatMatInner_mul_right_unitary]

theorem qNorm_sun2 (M : SUN 2) : qNorm M.1 = 1 := by
  simpa using qNorm_mul_left_unitary M 1

theorem isQuatMat_zero : IsQuatMat (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor <;> simp

theorem isQuatMat_parMat {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuatMat A) :
    IsQuatMat (parMat A) :=
  ⟨by simp [parMat, hA.1], by simp [parMat]⟩

theorem isQuatMat_perpMat {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuatMat A) :
    IsQuatMat (perpMat A) :=
  ⟨by simp [perpMat], by simp [perpMat, hA.2]⟩

theorem qNorm_mul_of_isQuatMat {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsQuatMat A) (hB : IsQuatMat B) :
    qNorm (A * B) = qNorm A * qNorm B := by
  unfold qNorm
  rw [quatMatNormSq_mul_of_isQuatMat hA hB, Real.sqrt_mul (quatMatNormSq_nonneg A)]

theorem diag_parMat_perpMat {T : SUN 2} (hT : IsCartanDiagSU2 T) :
    parMat T.1 = T.1 ∧ perpMat T.1 = 0 ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        parMat (A * T.1) = parMat A * T.1 ∧ perpMat (A * T.1) = perpMat A * T.1 ∧
        parMat (T.1 * A) = T.1 * parMat A ∧ perpMat (T.1 * A) = T.1 * perpMat A) := by
  obtain ⟨h01, h10⟩ := (isCartanDiagSU2_iff_offDiag_zero T).mp hT
  refine ⟨?_, ?_, fun A => ⟨?_, ?_, ?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [parMat, h01, h10]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [perpMat, h01, h10]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [parMat, Matrix.mul_apply, Fin.sum_univ_two, h01, h10]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [perpMat, Matrix.mul_apply, Fin.sum_univ_two, h01, h10]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [parMat, Matrix.mul_apply, Fin.sum_univ_two, h01, h10]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [perpMat, Matrix.mul_apply, Fin.sum_univ_two, h01, h10]

theorem antiHerm_inner_props {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Zᴴ = -Z) :
    Z.trace.re = 0 ∧ quatMatInner Z 1 = 0 ∧
      (∀ P : SUN 2,
        quatMatInner Z ((P⁻¹).1 - 1) = -quatMatInner Z (P.1 - 1) ∧
        quatMatInner (Z * P.1) (P.1 - 1) = quatMatInner Z (P.1 - 1) ∧
        quatMatInner (P.1 * Z) (P.1 - 1) = quatMatInner Z (P.1 - 1) ∧
        (P.1 * Z * (P⁻¹).1)ᴴ = -(P.1 * Z * (P⁻¹).1)) := by
  have htr0 : Z.trace.re = 0 := by
    have h1 : (Zᴴ).trace.re = Z.trace.re := by rw [Matrix.trace_conjTranspose]; simp
    rw [hZ, Matrix.trace_neg, Complex.neg_re] at h1
    linarith
  have hin1 : quatMatInner Z 1 = 0 := by
    unfold quatMatInner; simp [htr0]
  refine ⟨htr0, hin1, fun P => ?_⟩
  have hinv : (P⁻¹).1 = (P.1)ᴴ := rfl
  have hPP : P.1 * (P.1)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp P.2).1
  have hP'P : (P.1)ᴴ * P.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp P.2).1
  have hbase : quatMatInner Z (P.1 - 1) = -(Z * P.1).trace.re / 2 := by
    unfold quatMatInner
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.mul_one,
        Matrix.trace_sub, Complex.sub_re, htr0, sub_zero]
    have hc : (Z * (P.1)ᴴ)ᴴ = -(P.1 * Z) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hZ, Matrix.mul_neg]
    have hre : (Z * (P.1)ᴴ).trace.re = -(Z * P.1).trace.re := by
      have h2 : ((Z * (P.1)ᴴ)ᴴ).trace.re = (Z * (P.1)ᴴ).trace.re := by
        rw [Matrix.trace_conjTranspose]; simp
      rw [hc, Matrix.trace_neg, Complex.neg_re, Matrix.trace_mul_comm P.1 Z] at h2
      linarith
    linarith
  have h1 : quatMatInner Z ((P⁻¹).1 - 1) = -quatMatInner Z (P.1 - 1) := by
    rw [hbase]
    unfold quatMatInner
    rw [hinv, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
        Complex.sub_re, htr0, sub_zero]
    ring
  have h2 : quatMatInner (Z * P.1) (P.1 - 1) = quatMatInner Z (P.1 - 1) := by
    rw [hbase]
    unfold quatMatInner
    have hsimp : Z * P.1 * (P.1 - 1)ᴴ = Z - Z * P.1 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.mul_one,
          Matrix.mul_assoc Z P.1 (P.1)ᴴ, hPP, Matrix.mul_one]
    rw [hsimp, Matrix.trace_sub, Complex.sub_re, htr0, zero_sub]
  have h3 : quatMatInner (P.1 * Z) (P.1 - 1) = quatMatInner Z (P.1 - 1) := by
    rw [hbase]
    unfold quatMatInner
    have hsimp : P.1 * Z * (P.1 - 1)ᴴ = P.1 * Z * (P.1)ᴴ - P.1 * Z := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.mul_one]
    have htr_conj : (P.1 * Z * (P.1)ᴴ).trace.re = 0 := by
      have hm : P.1 * Z * (P.1)ᴴ = P.1 * (Z * (P.1)ᴴ) := Matrix.mul_assoc _ _ _
      rw [hm, Matrix.trace_mul_comm P.1 (Z * (P.1)ᴴ),
          Matrix.mul_assoc Z (P.1)ᴴ P.1, hP'P, Matrix.mul_one, htr0]
    rw [hsimp, Matrix.trace_sub, Complex.sub_re, htr_conj, zero_sub, Matrix.trace_mul_comm P.1 Z]
  have h4 : (P.1 * Z * (P⁻¹).1)ᴴ = -(P.1 * Z * (P⁻¹).1) := by
    rw [hinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hZ]
    simp [Matrix.mul_assoc]
  exact ⟨h1, h2, h3, h4⟩

theorem antiHerm_perpMat_of_isQuatMat {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuatMat A) :
    (perpMat A)ᴴ = -perpMat A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [perpMat, hA.2]

theorem su2Gen0_props :
    (su2Gen 0)ᴴ = -su2Gen 0 ∧ IsQuatMat (su2Gen 0) ∧
      parMat (su2Gen 0) = su2Gen 0 ∧ perpMat (su2Gen 0) = 0 ∧ qNorm (su2Gen 0) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [su2Gen]
  · constructor <;> simp [su2Gen]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [parMat, su2Gen]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [perpMat, su2Gen]
  · unfold qNorm quatMatNormSq quatMatInner su2Gen
    rw [Matrix.trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem quatMatInner_su2Gen0_eq_su2Im0 (M : SUN 2) :
    quatMatInner (su2Gen 0) (M.1 - 1) = su2Im 0 M := by
  unfold quatMatInner su2Im su2Gen
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, ↓reduceIte, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, su2_entry_one_one M, Complex.add_re, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Single-link conjugation error `Q σ₀ Q⁻¹ - σ₀` on `SU(2)`. -/
def conjSu2Gen0Err (Q : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Q.1 * su2Gen 0 * (Q⁻¹).1 - su2Gen 0

theorem conjSu2Gen0Err_bounds (Q : SUN 2) :
    qNorm (parMat (conjSu2Gen0Err Q)) = 2 * qNorm (perpMat Q.1) ^ 2 ∧
      qNorm (perpMat (conjSu2Gen0Err Q)) ≤ 2 * qNorm (perpMat Q.1) := by
  have hnorm := su2_normSq_entries Q
  have h11 := su2_entry_one_one Q
  have h10 := su2_entry_one_zero Q
  have hperp_sq : quatMatNormSq (perpMat Q.1) = (Q.1 0 1).re ^ 2 + (Q.1 0 1).im ^ 2 := by
    unfold quatMatNormSq quatMatInner perpMat
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, h10,
      Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.zero_re,
      Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hpar_err : quatMatNormSq (parMat (conjSu2Gen0Err Q)) =
      (2 * ((Q.1 0 1).re ^ 2 + (Q.1 0 1).im ^ 2)) ^ 2 := by
    unfold quatMatNormSq quatMatInner parMat conjSu2Gen0Err su2Gen
    change (((Matrix.of ![![(Q.1 * Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] * (Q.1)ᴴ -
        Matrix.of ![![Complex.I, 0], ![0, -Complex.I]]) 0 0, 0],
        ![0, (Q.1 * Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] * (Q.1)ᴴ -
        Matrix.of ![![Complex.I, 0], ![0, -Complex.I]]) 1 1]]) *
      (Matrix.of ![![(Q.1 * Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] * (Q.1)ᴴ -
        Matrix.of ![![Complex.I, 0], ![0, -Complex.I]]) 0 0, 0],
        ![0, (Q.1 * Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] * (Q.1)ᴴ -
        Matrix.of ![![Complex.I, 0], ![0, -Complex.I]]) 1 1]])ᴴ).trace).re / 2 = _
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, h11, h10,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith [hnorm]
  have hperp_err : quatMatNormSq (perpMat (conjSu2Gen0Err Q)) =
      4 * ((Q.1 0 0).re ^ 2 + (Q.1 0 0).im ^ 2) * ((Q.1 0 1).re ^ 2 + (Q.1 0 1).im ^ 2) := by
    unfold quatMatNormSq quatMatInner perpMat conjSu2Gen0Err su2Gen
    change (((Matrix.of ![![0, (Q.1 * Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] * (Q.1)ᴴ -
        Matrix.of ![![Complex.I, 0], ![0, -Complex.I]]) 0 1],
        ![(Q.1 * Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] * (Q.1)ᴴ -
        Matrix.of ![![Complex.I, 0], ![0, -Complex.I]]) 1 0, 0]]) *
      (Matrix.of ![![0, (Q.1 * Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] * (Q.1)ᴴ -
        Matrix.of ![![Complex.I, 0], ![0, -Complex.I]]) 0 1],
        ![(Q.1 * Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] * (Q.1)ᴴ -
        Matrix.of ![![Complex.I, 0], ![0, -Complex.I]]) 1 0, 0]])ᴴ).trace).re / 2 = _
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, h11, h10,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  constructor
  · rw [qNorm_sq, ← hperp_sq] at *
    unfold qNorm
    rw [hpar_err, ← hperp_sq, Real.sqrt_sq (mul_nonneg (by norm_num) (quatMatNormSq_nonneg _))]
  · have hle : quatMatNormSq (perpMat (conjSu2Gen0Err Q)) ≤ (2 * qNorm (perpMat Q.1)) ^ 2 := by
      rw [mul_pow, qNorm_sq, hperp_err, hperp_sq]
      have hu_le : (Q.1 0 0).re ^ 2 + (Q.1 0 0).im ^ 2 ≤ 1 := by
        nlinarith [hnorm, sq_nonneg (Q.1 0 1).re, sq_nonneg (Q.1 0 1).im]
      have hv_nn : 0 ≤ (Q.1 0 1).re ^ 2 + (Q.1 0 1).im ^ 2 := by positivity
      nlinarith
    calc qNorm (perpMat (conjSu2Gen0Err Q))
        = Real.sqrt (quatMatNormSq (perpMat (conjSu2Gen0Err Q))) := rfl
      _ ≤ Real.sqrt ((2 * qNorm (perpMat Q.1)) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 2 * qNorm (perpMat Q.1) := Real.sqrt_sq (mul_nonneg (by norm_num) (qNorm_nonneg _))

/-- Finite plaquette box `{ p : PlaquetteZ4 | p.1.1 ∈ siteCube M }`. -/
def plaqCube (M : ℕ) : Finset PlaquetteZ4 :=
  (siteCube M ×ˢ (Finset.univ : Finset AxisPair4)).map plaqEquivSitePairZ4.symm.toEmbedding

theorem mem_plaqCube_iff (M : ℕ) (p : PlaquetteZ4) :
    p ∈ plaqCube M ↔ p.1.1 ∈ siteCube M := by
  unfold plaqCube
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨x, u⟩, hmem, rfl⟩
    exact (Finset.mem_product.mp hmem).1
  · intro hx
    refine ⟨plaqEquivSitePairZ4 p, ?_, plaqEquivSitePairZ4.symm_apply_apply p⟩
    exact Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩

theorem sum_plaqCube_eq (M : ℕ) (G : PlaquetteZ4 → ℝ) :
    (∑ p ∈ plaqCube M, G p) =
      ∑ u : AxisPair4, ∑ x ∈ siteCube M, G (plaqEquivSitePairZ4.symm (x, u)) := by
  unfold plaqCube
  rw [Finset.sum_map, Finset.sum_product_right]
  rfl

/-- Four-slot oriented plaquette pairing of an anti-Hermitian link matrix field `Z` against
`P_p - I₂`. -/
noncomputable def plaqPairTerm (U : LinkField (SUN 2))
    (Z : LinkZ4 → Matrix (Fin 2) (Fin 2) ℂ) (p : PlaquetteZ4) : ℝ :=
  let D := (plaquetteHolonomyZ4 U p).1 - 1
  let e1 : LinkZ4 := (p.1.1, p.1.2.1)
  let e2 : LinkZ4 := (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)
  let e3 : LinkZ4 := (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)
  let e4 : LinkZ4 := (p.1.1, p.1.2.2)
  quatMatInner (Z e1) D +
    quatMatInner ((U e1).1 * Z e2 * ((U e1)⁻¹).1) D -
    quatMatInner ((U e4).1 * Z e3 * ((U e4)⁻¹).1) D -
    quatMatInner (Z e4) D

private theorem star_antiHerm_inner_eq_zero {U : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U) (x₀ : SiteZ4) (μ₀ : Fin 4)
    {Z₀ : Matrix (Fin 2) (Fin 2) ℂ} (hZ₀ : Z₀ᴴ = -Z₀) :
    (∑ ν ∈ Finset.univ.erase μ₀,
      (quatMatInner Z₀ ((orientedPlaquetteZ4 U x₀ μ₀ ν).1 - 1) +
        quatMatInner Z₀ ((backwardPlaquetteZ4 U x₀ μ₀ ν).1 - 1))) = 0 := by
  have h1 := sum_star_one_sub_plaquette_eq_scalar hstat x₀ μ₀
  have hin1 : quatMatInner Z₀ 1 = 0 := (antiHerm_inner_props hZ₀).2.1
  have hpair := congrArg (fun M => quatMatInner M Z₀) h1
  rw [quatMatInner_sum_left] at hpair
  let R : ℝ := ∑ ν ∈ Finset.univ.erase μ₀,
    ((1 - su2Re (orientedPlaquetteZ4 U x₀ μ₀ ν)) +
      (1 - su2Re (backwardPlaquetteZ4 U x₀ μ₀ ν)))
  have hR_eq : (((∑ ν ∈ Finset.univ.erase μ₀,
      ((1 - (su2Re (orientedPlaquetteZ4 U x₀ μ₀ ν) : ℂ)) +
        (1 - (su2Re (backwardPlaquetteZ4 U x₀ μ₀ ν) : ℂ))))) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (R : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    congr 1; dsimp [R]; push_cast; rfl
  have hrhs : quatMatInner ((R : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) Z₀ = 0 := by
    rw [quatMatInner_smul_left, quatMatInner_comm, hin1, mul_zero]
  rw [hR_eq, hrhs] at hpair
  have hterm : ∀ ν ∈ Finset.univ.erase μ₀,
      quatMatInner Z₀ ((orientedPlaquetteZ4 U x₀ μ₀ ν).1 - 1) +
        quatMatInner Z₀ ((backwardPlaquetteZ4 U x₀ μ₀ ν).1 - 1) =
      -quatMatInner (((1 : Matrix (Fin 2) (Fin 2) ℂ) - (orientedPlaquetteZ4 U x₀ μ₀ ν).1) +
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (backwardPlaquetteZ4 U x₀ μ₀ ν).1)) Z₀ := by
    intro ν _
    rw [quatMatInner_comm Z₀ ((orientedPlaquetteZ4 U x₀ μ₀ ν).1 - 1),
        quatMatInner_comm Z₀ ((backwardPlaquetteZ4 U x₀ μ₀ ν).1 - 1),
        quatMatInner_add_left, quatMatInner_sub_left, quatMatInner_sub_left,
        quatMatInner_sub_left, quatMatInner_sub_left]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, hpair, neg_zero]

private theorem singleLink_lt_terms (U : LinkField (SUN 2)) (x₀ : SiteZ4) {μ₀ ν : Fin 4}
    (hlt : μ₀ < ν) {Z₀ : Matrix (Fin 2) (Fin 2) ℂ} (hZ₀ : Z₀ᴴ = -Z₀) :
    quatMatInner Z₀ ((plaquetteHolonomyZ4 U (mkPlaq x₀ μ₀ ν hlt)).1 - 1) =
      quatMatInner Z₀ ((orientedPlaquetteZ4 U x₀ μ₀ ν).1 - 1) ∧
    -quatMatInner ((U (unShiftSiteZ4 x₀ ν, ν)).1 * Z₀ * ((U (unShiftSiteZ4 x₀ ν, ν))⁻¹).1)
        ((plaquetteHolonomyZ4 U (mkPlaq (unShiftSiteZ4 x₀ ν) μ₀ ν hlt)).1 - 1) =
      quatMatInner Z₀ ((backwardPlaquetteZ4 U x₀ μ₀ ν).1 - 1) := by
  refine ⟨rfl, ?_⟩
  let y := unShiftSiteZ4 x₀ ν
  have hy : shiftSiteZ4 y ν = x₀ := shiftSiteZ4_unShiftSiteZ4 x₀ ν
  have hZconj : ((U (y, ν)).1 * Z₀ * ((U (y, ν))⁻¹).1)ᴴ =
      -((U (y, ν)).1 * Z₀ * ((U (y, ν))⁻¹).1) :=
    ((antiHerm_inner_props hZ₀).2.2 (U (y, ν))).2.2.2
  have hinv := ((antiHerm_inner_props hZconj).2.2
    (plaquetteHolonomyZ4 U (mkPlaq y μ₀ ν hlt))).1
  have hbwd : backwardPlaquetteZ4 U x₀ μ₀ ν =
      (U (y, ν))⁻¹ * (plaquetteHolonomyZ4 U (mkPlaq y μ₀ ν hlt))⁻¹ * U (y, ν) := by
    unfold backwardPlaquetteZ4 plaquetteHolonomyZ4 mkPlaq
    dsimp only
    change U (x₀, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹ * U (y, ν) =
      (U (y, ν))⁻¹ * (U (y, μ₀) * U (shiftSiteZ4 y μ₀, ν) *
        (U (shiftSiteZ4 y ν, μ₀))⁻¹ * (U (y, ν))⁻¹)⁻¹ * U (y, ν)
    rw [hy]; group
  have hmat : (backwardPlaquetteZ4 U x₀ μ₀ ν).1 - 1 =
      ((U (y, ν))⁻¹).1 * ((plaquetteHolonomyZ4 U (mkPlaq y μ₀ ν hlt))⁻¹.1 - 1) * (U (y, ν)).1 := by
    rw [hbwd]
    have hUU : ((U (y, ν))⁻¹ * U (y, ν)).1 = 1 := by simp
    change ((U (y, ν))⁻¹).1 * ((plaquetteHolonomyZ4 U (mkPlaq y μ₀ ν hlt))⁻¹).1 * (U (y, ν)).1 - 1 = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hUU]
    rfl
  conv_rhs =>
    rw [hmat, ← quatMatInner_mul_left_unitary (U (y, ν)),
        ← quatMatInner_mul_right_unitary _ _ ((U (y, ν))⁻¹)]
  have h1 : (U (y, ν)).1 * (((U (y, ν))⁻¹).1 *
      ((plaquetteHolonomyZ4 U (mkPlaq y μ₀ ν hlt))⁻¹.1 - 1) * (U (y, ν)).1) *
      ((U (y, ν))⁻¹).1 =
      (plaquetteHolonomyZ4 U (mkPlaq y μ₀ ν hlt))⁻¹.1 - 1 := by
    have hL : (U (y, ν)).1 * ((U (y, ν))⁻¹).1 = 1 := by
      change (U (y, ν) * (U (y, ν))⁻¹).1 = 1; simp
    calc (U (y, ν)).1 * (((U (y, ν))⁻¹).1 *
            ((plaquetteHolonomyZ4 U (mkPlaq y μ₀ ν hlt))⁻¹.1 - 1) * (U (y, ν)).1) *
            ((U (y, ν))⁻¹).1
        = ((U (y, ν)).1 * ((U (y, ν))⁻¹).1) *
            ((plaquetteHolonomyZ4 U (mkPlaq y μ₀ ν hlt))⁻¹.1 - 1) *
            ((U (y, ν)).1 * ((U (y, ν))⁻¹).1) := by simp [Matrix.mul_assoc]
      _ = (plaquetteHolonomyZ4 U (mkPlaq y μ₀ ν hlt))⁻¹.1 - 1 := by rw [hL]; simp
  dsimp only [y] at h1 hinv ⊢
  rw [h1, hinv]

private theorem singleLink_gt_terms (U : LinkField (SUN 2)) (x₀ : SiteZ4) {μ₀ ν : Fin 4}
    (hgt : ν < μ₀) {Z₀ : Matrix (Fin 2) (Fin 2) ℂ} (hZ₀ : Z₀ᴴ = -Z₀) :
    -quatMatInner Z₀ ((plaquetteHolonomyZ4 U (mkPlaq x₀ ν μ₀ hgt)).1 - 1) =
      quatMatInner Z₀ ((orientedPlaquetteZ4 U x₀ μ₀ ν).1 - 1) ∧
    quatMatInner ((U (unShiftSiteZ4 x₀ ν, ν)).1 * Z₀ * ((U (unShiftSiteZ4 x₀ ν, ν))⁻¹).1)
        ((plaquetteHolonomyZ4 U (mkPlaq (unShiftSiteZ4 x₀ ν) ν μ₀ hgt)).1 - 1) =
      quatMatInner Z₀ ((backwardPlaquetteZ4 U x₀ μ₀ ν).1 - 1) := by
  have hor : orientedPlaquetteZ4 U x₀ μ₀ ν = (plaquetteHolonomyZ4 U (mkPlaq x₀ ν μ₀ hgt))⁻¹ := by
    unfold orientedPlaquetteZ4 plaquetteHolonomyZ4 mkPlaq
    dsimp only; group
  have h1 : -quatMatInner Z₀ ((plaquetteHolonomyZ4 U (mkPlaq x₀ ν μ₀ hgt)).1 - 1) =
      quatMatInner Z₀ ((orientedPlaquetteZ4 U x₀ μ₀ ν).1 - 1) := by
    rw [hor, ((antiHerm_inner_props hZ₀).2.2 _).1]
  refine ⟨h1, ?_⟩
  let y := unShiftSiteZ4 x₀ ν
  have hy : shiftSiteZ4 y ν = x₀ := shiftSiteZ4_unShiftSiteZ4 x₀ ν
  have hbwd : backwardPlaquetteZ4 U x₀ μ₀ ν =
      (U (y, ν))⁻¹ * plaquetteHolonomyZ4 U (mkPlaq y ν μ₀ hgt) * U (y, ν) := by
    unfold backwardPlaquetteZ4 plaquetteHolonomyZ4 mkPlaq
    dsimp only
    change U (x₀, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹ * U (y, ν) =
      (U (y, ν))⁻¹ * (U (y, ν) * U (shiftSiteZ4 y ν, μ₀) *
        (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹) * U (y, ν)
    rw [hy]; group
  have hmat : (backwardPlaquetteZ4 U x₀ μ₀ ν).1 - 1 =
      ((U (y, ν))⁻¹).1 * ((plaquetteHolonomyZ4 U (mkPlaq y ν μ₀ hgt)).1 - 1) * (U (y, ν)).1 := by
    rw [hbwd]
    have hUU : ((U (y, ν))⁻¹ * U (y, ν)).1 = 1 := by simp
    change ((U (y, ν))⁻¹).1 * (plaquetteHolonomyZ4 U (mkPlaq y ν μ₀ hgt)).1 * (U (y, ν)).1 - 1 = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hUU]
    rfl
  conv_rhs =>
    rw [hmat, ← quatMatInner_mul_left_unitary (U (y, ν)),
        ← quatMatInner_mul_right_unitary _ _ ((U (y, ν))⁻¹)]
  have h2 : (U (y, ν)).1 * (((U (y, ν))⁻¹).1 *
      ((plaquetteHolonomyZ4 U (mkPlaq y ν μ₀ hgt)).1 - 1) * (U (y, ν)).1) *
      ((U (y, ν))⁻¹).1 =
      (plaquetteHolonomyZ4 U (mkPlaq y ν μ₀ hgt)).1 - 1 := by
    have hL : (U (y, ν)).1 * ((U (y, ν))⁻¹).1 = 1 := by
      change (U (y, ν) * (U (y, ν))⁻¹).1 = 1; simp
    calc (U (y, ν)).1 * (((U (y, ν))⁻¹).1 *
            ((plaquetteHolonomyZ4 U (mkPlaq y ν μ₀ hgt)).1 - 1) * (U (y, ν)).1) *
            ((U (y, ν))⁻¹).1
        = ((U (y, ν)).1 * ((U (y, ν))⁻¹).1) *
            ((plaquetteHolonomyZ4 U (mkPlaq y ν μ₀ hgt)).1 - 1) *
            ((U (y, ν)).1 * ((U (y, ν))⁻¹).1) := by simp [Matrix.mul_assoc]
      _ = (plaquetteHolonomyZ4 U (mkPlaq y ν μ₀ hgt)).1 - 1 := by rw [hL]; simp
  dsimp only [y] at h2 ⊢
  rw [h2]

private theorem stationary_singleLink_plaquette_pairing {U : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U) {K : ℕ} {x₀ : SiteZ4} (hx₀ : x₀ ∈ siteCube K)
    (μ₀ : Fin 4) {Z₀ : Matrix (Fin 2) (Fin 2) ℂ} (hZ₀ : Z₀ᴴ = -Z₀) :
    (∑ p ∈ plaqCube (K + 1),
      plaqPairTerm U (fun e => if e = (x₀, μ₀) then Z₀ else 0) p) = 0 := by
  have hx₀_K1 : x₀ ∈ siteCube (K + 1) := by
    rw [mem_siteCube_iff] at hx₀ ⊢; omega
  have hun_K1 : ∀ α : Fin 4, unShiftSiteZ4 x₀ α ∈ siteCube (K + 1) := by
    intro α
    rw [mem_siteCube_iff] at hx₀ ⊢
    have h1 := abs_supNormSiteZ4_shift_le (unShiftSiteZ4 x₀ α) α
    rw [shiftSiteZ4_unShiftSiteZ4 x₀ α] at h1
    have h2 := (abs_le.mp h1).1
    have hx_r : (supNormSiteZ4 x₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hx₀
    have hu_r : (supNormSiteZ4 (unShiftSiteZ4 x₀ α) : ℝ) ≤ (K : ℝ) + 1 := by linarith
    exact_mod_cast hu_r
  rw [sum_plaqCube_eq (K + 1)]
  let Z : LinkZ4 → Matrix (Fin 2) (Fin 2) ℂ := fun e => if e = (x₀, μ₀) then Z₀ else 0
  have hu_eval : ∀ u : AxisPair4,
      (∑ x ∈ siteCube (K + 1), plaqPairTerm U Z (plaqEquivSitePairZ4.symm (x, u))) =
        (if u.1.1 = μ₀ then
          quatMatInner Z₀ ((plaquetteHolonomyZ4 U (mkPlaq x₀ u.1.1 u.1.2 u.2)).1 - 1) -
            quatMatInner ((U (unShiftSiteZ4 x₀ u.1.2, u.1.2)).1 * Z₀ *
              ((U (unShiftSiteZ4 x₀ u.1.2, u.1.2))⁻¹).1)
              ((plaquetteHolonomyZ4 U (mkPlaq (unShiftSiteZ4 x₀ u.1.2) u.1.1 u.1.2 u.2)).1 - 1)
         else 0) +
        (if u.1.2 = μ₀ then
          quatMatInner ((U (unShiftSiteZ4 x₀ u.1.1, u.1.1)).1 * Z₀ *
              ((U (unShiftSiteZ4 x₀ u.1.1, u.1.1))⁻¹).1)
              ((plaquetteHolonomyZ4 U (mkPlaq (unShiftSiteZ4 x₀ u.1.1) u.1.1 u.1.2 u.2)).1 - 1) -
            quatMatInner Z₀ ((plaquetteHolonomyZ4 U (mkPlaq x₀ u.1.1 u.1.2 u.2)).1 - 1)
         else 0) := by
    intro u
    unfold plaqPairTerm
    dsimp [plaqEquivSitePairZ4]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hq0 : ∀ D : Matrix (Fin 2) (Fin 2) ℂ, quatMatInner 0 D = 0 := by
      intro D; unfold quatMatInner; simp
    have s1 : (∑ x ∈ siteCube (K + 1),
        quatMatInner (Z (x, u.1.1)) ((plaquetteHolonomyZ4 U ⟨(x, u.1.1, u.1.2), u.2⟩).1 - 1)) =
        if u.1.1 = μ₀ then
          quatMatInner Z₀ ((plaquetteHolonomyZ4 U (mkPlaq x₀ u.1.1 u.1.2 u.2)).1 - 1) else 0 := by
      rw [Finset.sum_eq_single x₀]
      · dsimp [Z, mkPlaq]
        by_cases hμ : u.1.1 = μ₀ <;> simp [hμ, hq0]
      · intro x _ hne
        have hne_p : (x, u.1.1) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).1
        dsimp [Z]; simp only [hne_p, ↓reduceIte, hq0]
      · intro h; exact absurd hx₀_K1 h
    have s4 : (∑ x ∈ siteCube (K + 1),
        quatMatInner (Z (x, u.1.2)) ((plaquetteHolonomyZ4 U ⟨(x, u.1.1, u.1.2), u.2⟩).1 - 1)) =
        if u.1.2 = μ₀ then
          quatMatInner Z₀ ((plaquetteHolonomyZ4 U (mkPlaq x₀ u.1.1 u.1.2 u.2)).1 - 1) else 0 := by
      rw [Finset.sum_eq_single x₀]
      · dsimp [Z, mkPlaq]
        by_cases hμ : u.1.2 = μ₀ <;> simp [hμ, hq0]
      · intro x _ hne
        have hne_p : (x, u.1.2) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).1
        dsimp [Z]; simp only [hne_p, ↓reduceIte, hq0]
      · intro h; exact absurd hx₀_K1 h
    have s2 : (∑ x ∈ siteCube (K + 1),
        quatMatInner ((U (x, u.1.1)).1 * Z (shiftSiteZ4 x u.1.1, u.1.2) * ((U (x, u.1.1))⁻¹).1)
          ((plaquetteHolonomyZ4 U ⟨(x, u.1.1, u.1.2), u.2⟩).1 - 1)) =
        if u.1.2 = μ₀ then
          quatMatInner ((U (unShiftSiteZ4 x₀ u.1.1, u.1.1)).1 * Z₀ *
            ((U (unShiftSiteZ4 x₀ u.1.1, u.1.1))⁻¹).1)
            ((plaquetteHolonomyZ4 U (mkPlaq (unShiftSiteZ4 x₀ u.1.1) u.1.1 u.1.2 u.2)).1 - 1)
        else 0 := by
      rw [Finset.sum_eq_single (unShiftSiteZ4 x₀ u.1.1)]
      · dsimp [Z, mkPlaq]
        rw [shiftSiteZ4_unShiftSiteZ4 x₀ u.1.1]
        by_cases hμ : u.1.2 = μ₀ <;> simp [hμ, hq0]
      · intro x _ hne
        have hne_sh : shiftSiteZ4 x u.1.1 ≠ x₀ := fun h =>
          hne (by rw [← h, unShiftSiteZ4_shiftSiteZ4])
        have hne_p : (shiftSiteZ4 x u.1.1, u.1.2) ≠ (x₀, μ₀) := fun h => hne_sh (Prod.mk.inj h).1
        dsimp [Z]; simp only [hne_p, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul, hq0]
      · intro h; exact absurd (hun_K1 u.1.1) h
    have s3 : (∑ x ∈ siteCube (K + 1),
        quatMatInner ((U (x, u.1.2)).1 * Z (shiftSiteZ4 x u.1.2, u.1.1) * ((U (x, u.1.2))⁻¹).1)
          ((plaquetteHolonomyZ4 U ⟨(x, u.1.1, u.1.2), u.2⟩).1 - 1)) =
        if u.1.1 = μ₀ then
          quatMatInner ((U (unShiftSiteZ4 x₀ u.1.2, u.1.2)).1 * Z₀ *
            ((U (unShiftSiteZ4 x₀ u.1.2, u.1.2))⁻¹).1)
            ((plaquetteHolonomyZ4 U (mkPlaq (unShiftSiteZ4 x₀ u.1.2) u.1.1 u.1.2 u.2)).1 - 1)
        else 0 := by
      rw [Finset.sum_eq_single (unShiftSiteZ4 x₀ u.1.2)]
      · dsimp [Z, mkPlaq]
        rw [shiftSiteZ4_unShiftSiteZ4 x₀ u.1.2]
        by_cases hμ : u.1.1 = μ₀ <;> simp [hμ, hq0]
      · intro x _ hne
        have hne_sh : shiftSiteZ4 x u.1.2 ≠ x₀ := fun h =>
          hne (by rw [← h, unShiftSiteZ4_shiftSiteZ4])
        have hne_p : (shiftSiteZ4 x u.1.2, u.1.1) ≠ (x₀, μ₀) := fun h => hne_sh (Prod.mk.inj h).1
        dsimp [Z]; simp only [hne_p, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul, hq0]
      · intro h; exact absurd (hun_K1 u.1.2) h
    rw [s1, s2, s3, s4]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun u _ => hu_eval u, ← fin6EquivAxisPair4.sum_comp, Fin.sum_univ_six]
  have h_erase : ∀ (α : Fin 4) (F : Fin 4 → ℝ),
      (∑ ν ∈ Finset.univ.erase α, F ν) = (∑ ν : Fin 4, F ν) - F α := by
    intro α F
    have h := Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) F (Finset.mem_univ α)
    linarith
  fin_cases μ₀
  · have hel := star_antiHerm_inner_eq_zero hstat x₀ 0 hZ₀
    rw [h_erase 0, Fin.sum_univ_four] at hel
    dsimp [fin6EquivAxisPair4, fin6ToAxisPair4]
    have t1 := singleLink_lt_terms U x₀ (by decide : (0 : Fin 4) < 1) hZ₀
    have t2 := singleLink_lt_terms U x₀ (by decide : (0 : Fin 4) < 2) hZ₀
    have t3 := singleLink_lt_terms U x₀ (by decide : (0 : Fin 4) < 3) hZ₀
    linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, hel]
  · have hel := star_antiHerm_inner_eq_zero hstat x₀ 1 hZ₀
    rw [h_erase 1, Fin.sum_univ_four] at hel
    dsimp [fin6EquivAxisPair4, fin6ToAxisPair4]
    have t0 := singleLink_gt_terms U x₀ (by decide : (0 : Fin 4) < 1) hZ₀
    have t2 := singleLink_lt_terms U x₀ (by decide : (1 : Fin 4) < 2) hZ₀
    have t3 := singleLink_lt_terms U x₀ (by decide : (1 : Fin 4) < 3) hZ₀
    linarith [t0.1, t0.2, t2.1, t2.2, t3.1, t3.2, hel]
  · have hel := star_antiHerm_inner_eq_zero hstat x₀ 2 hZ₀
    rw [h_erase 2, Fin.sum_univ_four] at hel
    dsimp [fin6EquivAxisPair4, fin6ToAxisPair4]
    have t0 := singleLink_gt_terms U x₀ (by decide : (0 : Fin 4) < 2) hZ₀
    have t1 := singleLink_gt_terms U x₀ (by decide : (1 : Fin 4) < 2) hZ₀
    have t3 := singleLink_lt_terms U x₀ (by decide : (2 : Fin 4) < 3) hZ₀
    linarith [t0.1, t0.2, t1.1, t1.2, t3.1, t3.2, hel]
  · have hel := star_antiHerm_inner_eq_zero hstat x₀ 3 hZ₀
    rw [h_erase 3, Fin.sum_univ_four] at hel
    dsimp [fin6EquivAxisPair4, fin6ToAxisPair4]
    have t0 := singleLink_gt_terms U x₀ (by decide : (0 : Fin 4) < 3) hZ₀
    have t1 := singleLink_gt_terms U x₀ (by decide : (1 : Fin 4) < 3) hZ₀
    have t2 := singleLink_gt_terms U x₀ (by decide : (2 : Fin 4) < 3) hZ₀
    linarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, hel]

/-- **Finite-Support Euler–Lagrange Plaquette Rearrangement Theorem on `ℤ⁴`**:
For any exact stationary `SU(2)` field `U` and any anti-Hermitian link matrix field `Z` supported
on `{ e : LinkZ4 | e.1 ∈ siteCube K }`, the sum of `plaqPairTerm U Z p` over `plaqCube (K + 1)`
vanishes identically. -/
theorem stationary_link_plaquette_pairing_finset {U : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U)
    (Z : LinkZ4 → Matrix (Fin 2) (Fin 2) ℂ)
    (hanti : ∀ e : LinkZ4, (Z e)ᴴ = -Z e)
    {K : ℕ} (hsupp : ∀ e : LinkZ4, e.1 ∉ siteCube K → Z e = 0) :
    (∑ p ∈ plaqCube (K + 1), plaqPairTerm U Z p) = 0 := by
  let SL : Finset LinkZ4 := siteCube K ×ˢ (Finset.univ : Finset (Fin 4))
  have hZ_decomp : ∀ e : LinkZ4, Z e = ∑ e₀ ∈ SL, if e = e₀ then Z e₀ else 0 := by
    intro e
    by_cases he : e ∈ SL
    · rw [Finset.sum_eq_single e
        (fun e₀ _ hne => by have hne' : e ≠ e₀ := Ne.symm hne; simp [hne'])
        (fun h => absurd he h)]
      simp
    · have hnotK : e.1 ∉ siteCube K := fun hk =>
        he (Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩)
      rw [hsupp e hnotK]
      symm
      refine Finset.sum_eq_zero fun e₀ he₀ => ?_
      have hne : e ≠ e₀ := fun h => he (h ▸ he₀)
      simp [hne]
  have hlin : ∀ p : PlaquetteZ4,
      plaqPairTerm U Z p =
        ∑ e₀ ∈ SL, plaqPairTerm U (fun e => if e = e₀ then Z e₀ else 0) p := by
    intro p
    unfold plaqPairTerm
    dsimp only
    conv_lhs =>
      rw [hZ_decomp (p.1.1, p.1.2.1),
          hZ_decomp (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2),
          hZ_decomp (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1),
          hZ_decomp (p.1.1, p.1.2.2)]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
        quatMatInner_sum_left, quatMatInner_sum_left,
        quatMatInner_sum_left, quatMatInner_sum_left]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun p _ => hlin p, Finset.sum_comm]
  refine Finset.sum_eq_zero fun e₀ he₀ => ?_
  have hx₀ : e₀.1 ∈ siteCube K := (Finset.mem_product.mp he₀).1
  exact stationary_singleLink_plaquette_pairing hstat hx₀ e₀.2 (hanti e₀)


/-- Chordal link distance `d_e = |U_e - T_e|` to a reference Cartan torus configuration `T`. -/
noncomputable def torusLinkDist (U T : LinkField (SUN 2)) (e : LinkZ4) : ℝ :=
  qNorm ((U e).1 - (T e).1)

/-- Off-diagonal link tangent matrix `W_e = (U_e T_e⁻¹)_⊥ ∈ ℍ_⊥`. -/
def WMat (U T : LinkField (SUN 2)) (e : LinkZ4) : Matrix (Fin 2) (Fin 2) ℂ :=
  perpMat ((U e).1 * ((T e)⁻¹).1)

/-- Sum `η_p = ∑_{e ∈ ∂p} d_e` of the 4 boundary link distances of plaquette `p`. -/
noncomputable def plaqEta (U T : LinkField (SUN 2)) (p : PlaquetteZ4) : ℝ :=
  torusLinkDist U T (p.1.1, p.1.2.1) +
    torusLinkDist U T (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) +
    torusLinkDist U T (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) +
    torusLinkDist U T (p.1.1, p.1.2.2)

theorem torusLinkDist_nonneg (U T : LinkField (SUN 2)) (e : LinkZ4) :
    0 ≤ torusLinkDist U T e := qNorm_nonneg _

theorem plaqEta_nonneg (U T : LinkField (SUN 2)) (p : PlaquetteZ4) :
    0 ≤ plaqEta U T p :=
  add_nonneg (add_nonneg (add_nonneg (torusLinkDist_nonneg U T _) (torusLinkDist_nonneg U T _))
    (torusLinkDist_nonneg U T _)) (torusLinkDist_nonneg U T _)

theorem torusLink_factor_bounds {U T : LinkField (SUN 2)} (e : LinkZ4)
    (hTe : IsCartanDiagSU2 (T e))
    (hIm0 : su2Im 0 ((T e)⁻¹ * U e) = 0) :
    let F : SUN 2 := U e * (T e)⁻¹
    let d : ℝ := torusLinkDist U T e
    let W : Matrix (Fin 2) (Fin 2) ℂ := WMat U T e
    (Wᴴ = -W) ∧
      qNorm W ≤ d ∧
      qNorm (perpMat (U e).1) ≤ d ∧
      (∀ (S : SUN 2), IsCartanDiagSU2 S →
        let Apos : SUN 2 := S * F * S⁻¹
        let Aneg : SUN 2 := S * F⁻¹ * S⁻¹
        qNorm (Apos.1 - 1) = d ∧
          qNorm (parMat (Apos.1 - 1)) = d ^ 2 / 2 ∧
          perpMat (Apos.1 - 1) = S.1 * W * (S⁻¹).1 ∧
          qNorm (perpMat (Apos.1 - 1)) ≤ d ∧
          qNorm (Aneg.1 - 1) = d ∧
          qNorm (parMat (Aneg.1 - 1)) = d ^ 2 / 2 ∧
          perpMat (Aneg.1 - 1) = -(S.1 * W * (S⁻¹).1) ∧
          qNorm (perpMat (Aneg.1 - 1)) ≤ d) := by
  intro F d W
  let E : SUN 2 := (T e)⁻¹ * U e
  have hW_anti : Wᴴ = -W :=
    antiHerm_perpMat_of_isQuatMat (isQuatMat_sun2 F)
  have hF_conj : F = T e * E * (T e)⁻¹ := by dsimp [F, E]; group
  have hRe_eq : su2Re F = su2Re E := by
    rw [hF_conj]
    unfold su2Re
    have htr : ((T e * E * (T e)⁻¹).1).trace = E.1.trace := by
      change ((T e).1 * E.1 * ((T e)⁻¹).1).trace = E.1.trace
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (T e).1 (E.1 * ((T e)⁻¹).1),
          Matrix.mul_assoc E.1 ((T e)⁻¹).1 (T e).1]
      have h1 : ((T e)⁻¹).1 * (T e).1 = 1 := by change ((T e)⁻¹ * T e).1 = 1; simp
      rw [h1, Matrix.mul_one]
    rw [htr]
  have hd_sq : d ^ 2 = 2 * (1 - su2Re E) := by
    dsimp [d, torusLinkDist]
    rw [qNorm_sq, quatMatNormSq_sub_unitary (U e) (T e), ← hRe_eq]
  have hE00 : E.1 0 0 = (su2Re E : ℂ) := by
    apply Complex.ext
    · exact (su2Re_eq_entry E).symm
    · simp only [Complex.ofReal_im]; rw [← su2Im_zero_eq_entry E]; exact hIm0
  have hF00 : F.1 0 0 = (su2Re E : ℂ) := by
    rw [hF_conj]
    obtain ⟨t01, t10⟩ := (isCartanDiagSU2_iff_offDiag_zero (T e)).mp hTe
    obtain ⟨i01, i10⟩ := (isCartanDiagSU2_iff_offDiag_zero (T e)⁻¹).mp hTe.inv
    have hti : (T e).1 0 0 * ((T e)⁻¹).1 0 0 = 1 := by
      have hmul : ((T e * (T e)⁻¹).1) 0 0 = 1 := by simp
      change ((T e).1 * ((T e)⁻¹).1) 0 0 = 1 at hmul
      simp only [Matrix.mul_apply, Fin.sum_univ_two, t01, zero_mul, add_zero] at hmul
      exact hmul
    change ((T e).1 * E.1 * ((T e)⁻¹).1) 0 0 = (su2Re E : ℂ)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, t01, i10, zero_mul, mul_zero, add_zero, hE00]
    calc (T e).1 0 0 * (su2Re E : ℂ) * ((T e)⁻¹).1 0 0
        = ((T e).1 0 0 * ((T e)⁻¹).1 0 0) * (su2Re E : ℂ) := by ring
      _ = (su2Re E : ℂ) := by rw [hti, one_mul]
  have hparF : parMat F.1 = (su2Re E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h11 := su2_entry_one_one F
    rw [hF00] at h11
    ext i j; fin_cases i <;> fin_cases j <;> simp [parMat, hF00, h11]
  have hparFinv : parMat (F⁻¹).1 = (su2Re E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h11 := su2_entry_one_one F
    rw [hF00] at h11
    change parMat (F.1)ᴴ = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [parMat, hF00, h11]
  have hperpFinv : perpMat (F⁻¹).1 = -W := by
    have h10 := su2_entry_one_zero F
    change perpMat (F.1)ᴴ = -perpMat F.1
    ext i j; fin_cases i <;> fin_cases j <;> simp [perpMat, h10]
  have hF_norm : qNorm (F.1 - 1) = d := by
    dsimp [d, torusLinkDist, F]
    have h : (U e).1 - (T e).1 = ((U e * (T e)⁻¹).1 - 1) * (T e).1 := by
      change (U e).1 - (T e).1 = ((U e).1 * ((T e)⁻¹).1 - 1) * (T e).1
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      have h1 : ((T e)⁻¹).1 * (T e).1 = 1 := by change ((T e)⁻¹ * T e).1 = 1; simp
      rw [h1, Matrix.mul_one]
    rw [h, qNorm_mul_right_unitary]
    rfl
  have hW_le : qNorm W ≤ d := by
    have h : W = perpMat (F.1 - 1) := by rw [perpMat_sub, perpMat_one, sub_zero]; rfl
    rw [h, ← hF_norm]
    exact qNorm_perpMat_le _
  have hUperp_le : qNorm (perpMat (U e).1) ≤ d := by
    have hUeq : (U e).1 = F.1 * (T e).1 := by
      change (U e).1 = (U e).1 * ((T e)⁻¹).1 * (T e).1
      rw [Matrix.mul_assoc]
      have h1 : ((T e)⁻¹).1 * (T e).1 = 1 := by change ((T e)⁻¹ * T e).1 = 1; simp
      rw [h1, Matrix.mul_one]
    rw [hUeq, ((diag_parMat_perpMat hTe).2.2 F.1).2.1, qNorm_mul_right_unitary]
    exact hW_le
  refine ⟨hW_anti, hW_le, hUperp_le, fun S hS => ?_⟩
  intro Apos Aneg
  have hS_props := diag_parMat_perpMat hS
  have hSinv_props := diag_parMat_perpMat hS.inv
  have hSSinv : S.1 * (S⁻¹).1 = 1 := by change (S * S⁻¹).1 = 1; simp
  have hApos_sub : Apos.1 - 1 = S.1 * (F.1 - 1) * (S⁻¹).1 := by
    change S.1 * F.1 * (S⁻¹).1 - 1 = S.1 * (F.1 - 1) * (S⁻¹).1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSSinv]
  have hAneg_sub : Aneg.1 - 1 = S.1 * ((F⁻¹).1 - 1) * (S⁻¹).1 := by
    change S.1 * (F⁻¹).1 * (S⁻¹).1 - 1 = S.1 * ((F⁻¹).1 - 1) * (S⁻¹).1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSSinv]
  have hpos_norm : qNorm (Apos.1 - 1) = d := by
    rw [hApos_sub, Matrix.mul_assoc, qNorm_mul_left_unitary, qNorm_mul_right_unitary, hF_norm]
  have hFinv_norm : qNorm ((F⁻¹).1 - 1) = d := by
    have h1 : (F⁻¹).1 - 1 = -(F⁻¹).1 * (F.1 - 1) := by
      rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_one]
      have h2 : (F⁻¹).1 * F.1 = 1 := by change (F⁻¹ * F).1 = 1; simp
      rw [h2]; abel
    rw [h1, Matrix.neg_mul, qNorm_neg, qNorm_mul_left_unitary, hF_norm]
  have hneg_norm : qNorm (Aneg.1 - 1) = d := by
    rw [hAneg_sub, Matrix.mul_assoc, qNorm_mul_left_unitary, qNorm_mul_right_unitary, hFinv_norm]
  have hpar_pos : parMat (Apos.1 - 1) = ((-(d ^ 2 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hApos_sub, (hSinv_props.2.2 (S.1 * (F.1 - 1))).1, (hS_props.2.2 (F.1 - 1)).2.2.1,
        parMat_sub, hparF, parMat_one]
    have hsc : (su2Re E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 =
        ((-(d ^ 2 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hre : su2Re E - 1 = -(d ^ 2 / 2) := by linarith [hd_sq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [← hre]
    rw [hsc]; simp [hSSinv]
  have hpar_neg : parMat (Aneg.1 - 1) = ((-(d ^ 2 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hAneg_sub, (hSinv_props.2.2 (S.1 * ((F⁻¹).1 - 1))).1, (hS_props.2.2 ((F⁻¹).1 - 1)).2.2.1,
        parMat_sub, hparFinv, parMat_one]
    have hsc : (su2Re E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 =
        ((-(d ^ 2 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hre : su2Re E - 1 = -(d ^ 2 / 2) := by linarith [hd_sq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [← hre]
    rw [hsc]; simp [hSSinv]
  have hpar_pos_norm : qNorm (parMat (Apos.1 - 1)) = d ^ 2 / 2 := by
    rw [hpar_pos, qNorm_smul, qNorm_one, mul_one, abs_neg, abs_of_nonneg (by positivity)]
  have hpar_neg_norm : qNorm (parMat (Aneg.1 - 1)) = d ^ 2 / 2 := by
    rw [hpar_neg, qNorm_smul, qNorm_one, mul_one, abs_neg, abs_of_nonneg (by positivity)]
  have hperp_pos : perpMat (Apos.1 - 1) = S.1 * W * (S⁻¹).1 := by
    rw [hApos_sub, (hSinv_props.2.2 (S.1 * (F.1 - 1))).2.1, (hS_props.2.2 (F.1 - 1)).2.2.2,
        perpMat_sub, perpMat_one, sub_zero]
    rfl
  have hperp_neg : perpMat (Aneg.1 - 1) = -(S.1 * W * (S⁻¹).1) := by
    rw [hAneg_sub, (hSinv_props.2.2 (S.1 * ((F⁻¹).1 - 1))).2.1,
        (hS_props.2.2 ((F⁻¹).1 - 1)).2.2.2, perpMat_sub, hperpFinv, perpMat_one, sub_zero]
    simp
  have hperp_pos_le : qNorm (perpMat (Apos.1 - 1)) ≤ d := by
    rw [hperp_pos, Matrix.mul_assoc, qNorm_mul_left_unitary, qNorm_mul_right_unitary]
    exact hW_le
  have hperp_neg_le : qNorm (perpMat (Aneg.1 - 1)) ≤ d := by
    rw [hperp_neg, qNorm_neg, Matrix.mul_assoc, qNorm_mul_left_unitary, qNorm_mul_right_unitary]
    exact hW_le
  exact ⟨hpos_norm, hpar_pos_norm, hperp_pos, hperp_pos_le,
    hneg_norm, hpar_neg_norm, hperp_neg, hperp_neg_le⟩

private theorem four_unitary_plaquette_perturbation
    (A₁ A₂ A₃ A₄ P₀ : SUN 2) (hP₀ : IsCartanDiagSU2 P₀)
    {d₁ d₂ d₃ d₄ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃) (hd₄ : 0 ≤ d₄)
    (h1 : qNorm (A₁.1 - 1) = d₁) (hp1 : qNorm (parMat (A₁.1 - 1)) = d₁ ^ 2 / 2)
    (h2 : qNorm (A₂.1 - 1) = d₂) (hp2 : qNorm (parMat (A₂.1 - 1)) = d₂ ^ 2 / 2)
    (h3 : qNorm (A₃.1 - 1) = d₃) (hp3 : qNorm (parMat (A₃.1 - 1)) = d₃ ^ 2 / 2)
    (h4 : qNorm (A₄.1 - 1) = d₄) (hp4 : qNorm (parMat (A₄.1 - 1)) = d₄ ^ 2 / 2) :
    let P : SUN 2 := A₁ * A₂ * A₃ * A₄ * P₀
    let η : ℝ := d₁ + d₂ + d₃ + d₄
    let V₁ := perpMat (A₁.1 - 1)
    let V₂ := perpMat (A₂.1 - 1)
    let V₃ := perpMat (A₃.1 - 1)
    let V₄ := perpMat (A₄.1 - 1)
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      (V₁ * A₁.1 * A₂.1 * A₃.1 * A₄.1 +
        A₁.1 * V₂ * A₂.1 * A₃.1 * A₄.1 +
        A₁.1 * A₂.1 * A₃.1 * V₃ * A₄.1 +
        A₁.1 * A₂.1 * A₃.1 * A₄.1 * V₄) * P₀.1
    qNorm (parMat P.1 - P₀.1) ≤ η ^ 2 / 2 ∧
      qNorm (M - perpMat P.1) ≤ (3 / 2) * η ^ 2 := by
  intro P η V₁ V₂ V₃ V₄ M
  have qA1 := isQuatMat_sun2 A₁
  have qA2 := isQuatMat_sun2 A₂
  have qA3 := isQuatMat_sun2 A₃
  have qA4 := isQuatMat_sun2 A₄
  have q1 : IsQuatMat (1 : Matrix (Fin 2) (Fin 2) ℂ) := by constructor <;> simp
  have qV1 : IsQuatMat V₁ := isQuatMat_perpMat (isQuatMat_sub qA1 q1)
  have qV2 : IsQuatMat V₂ := isQuatMat_perpMat (isQuatMat_sub qA2 q1)
  have qV3 : IsQuatMat V₃ := isQuatMat_perpMat (isQuatMat_sub qA3 q1)
  have qV4 : IsQuatMat V₄ := isQuatMat_perpMat (isQuatMat_sub qA4 q1)
  have hV1 : qNorm V₁ ≤ d₁ := by rw [← h1]; exact qNorm_perpMat_le _
  have hV2 : qNorm V₂ ≤ d₂ := by rw [← h2]; exact qNorm_perpMat_le _
  have hV3 : qNorm V₃ ≤ d₃ := by rw [← h3]; exact qNorm_perpMat_le _
  have hV4 : qNorm V₄ ≤ d₄ := by rw [← h4]; exact qNorm_perpMat_le _
  have h12 : qNorm (A₁.1 * A₂.1 - 1) ≤ d₁ + d₂ := by
    have hid : A₁.1 * A₂.1 - 1 = (A₁.1 - 1) * A₂.1 + (A₂.1 - 1) := by
      simp [Matrix.sub_mul]
    rw [hid]
    calc qNorm ((A₁.1 - 1) * A₂.1 + (A₂.1 - 1))
        ≤ qNorm ((A₁.1 - 1) * A₂.1) + qNorm (A₂.1 - 1) := qNorm_add_le _ _
      _ = d₁ + d₂ := by rw [qNorm_mul_right_unitary, h1, h2]
  have h123 : qNorm (A₁.1 * A₂.1 * A₃.1 - 1) ≤ d₁ + d₂ + d₃ := by
    have hid : A₁.1 * A₂.1 * A₃.1 - 1 = (A₁.1 * A₂.1 - 1) * A₃.1 + (A₃.1 - 1) := by
      simp [Matrix.sub_mul]
    rw [hid]
    calc qNorm ((A₁.1 * A₂.1 - 1) * A₃.1 + (A₃.1 - 1))
        ≤ qNorm ((A₁.1 * A₂.1 - 1) * A₃.1) + qNorm (A₃.1 - 1) := qNorm_add_le _ _
      _ ≤ (d₁ + d₂) + d₃ := by rw [qNorm_mul_right_unitary, h3]; linarith
  have h1234 : qNorm (A₁.1 * A₂.1 * A₃.1 * A₄.1 - 1) ≤ d₁ + d₂ + d₃ + d₄ := by
    have hid : A₁.1 * A₂.1 * A₃.1 * A₄.1 - 1 =
        (A₁.1 * A₂.1 * A₃.1 - 1) * A₄.1 + (A₄.1 - 1) := by
      simp [Matrix.sub_mul]
    rw [hid]
    calc qNorm ((A₁.1 * A₂.1 * A₃.1 - 1) * A₄.1 + (A₄.1 - 1))
        ≤ qNorm ((A₁.1 * A₂.1 * A₃.1 - 1) * A₄.1) + qNorm (A₄.1 - 1) := qNorm_add_le _ _
      _ ≤ d₁ + d₂ + d₃ + d₄ := by rw [qNorm_mul_right_unitary, h4]; linarith
  have h34 : qNorm (A₃.1 * A₄.1 - 1) ≤ d₃ + d₄ := by
    have hid : A₃.1 * A₄.1 - 1 = (A₃.1 - 1) * A₄.1 + (A₄.1 - 1) := by
      simp [Matrix.sub_mul]
    rw [hid]
    calc qNorm ((A₃.1 - 1) * A₄.1 + (A₄.1 - 1))
        ≤ qNorm ((A₃.1 - 1) * A₄.1) + qNorm (A₄.1 - 1) := qNorm_add_le _ _
      _ = d₃ + d₄ := by rw [qNorm_mul_right_unitary, h3, h4]
  have h234 : qNorm (A₂.1 * (A₃.1 * A₄.1) - 1) ≤ d₂ + d₃ + d₄ := by
    have hid : A₂.1 * (A₃.1 * A₄.1) - 1 = A₂.1 * (A₃.1 * A₄.1 - 1) + (A₂.1 - 1) := by
      simp [Matrix.mul_sub]
    rw [hid]
    calc qNorm (A₂.1 * (A₃.1 * A₄.1 - 1) + (A₂.1 - 1))
        ≤ qNorm (A₂.1 * (A₃.1 * A₄.1 - 1)) + qNorm (A₂.1 - 1) := qNorm_add_le _ _
      _ ≤ d₂ + d₃ + d₄ := by rw [qNorm_mul_left_unitary, h2]; linarith
  let R : Matrix (Fin 2) (Fin 2) ℂ :=
    (A₁.1 - 1) * (A₂.1 - 1) + (A₁.1 * A₂.1 - 1) * (A₃.1 - 1) +
      (A₁.1 * A₂.1 * A₃.1 - 1) * (A₄.1 - 1)
  have htel : A₁.1 * A₂.1 * A₃.1 * A₄.1 - 1 =
      (A₁.1 - 1) + (A₂.1 - 1) + (A₃.1 - 1) + (A₄.1 - 1) + R := by
    dsimp [R]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hR_le : qNorm R ≤ d₁ * d₂ + (d₁ + d₂) * d₃ + (d₁ + d₂ + d₃) * d₄ := by
    dsimp [R]
    have m1 : qNorm ((A₁.1 - 1) * (A₂.1 - 1)) = d₁ * d₂ := by
      rw [qNorm_mul_of_isQuatMat (isQuatMat_sub qA1 q1) (isQuatMat_sub qA2 q1), h1, h2]
    have m2 : qNorm ((A₁.1 * A₂.1 - 1) * (A₃.1 - 1)) ≤ (d₁ + d₂) * d₃ := by
      rw [qNorm_mul_of_isQuatMat (isQuatMat_sub (isQuatMat_mul qA1 qA2) q1) (isQuatMat_sub qA3 q1), h3]
      exact mul_le_mul_of_nonneg_right h12 hd₃
    have m3 : qNorm ((A₁.1 * A₂.1 * A₃.1 - 1) * (A₄.1 - 1)) ≤ (d₁ + d₂ + d₃) * d₄ := by
      rw [qNorm_mul_of_isQuatMat
        (isQuatMat_sub (isQuatMat_mul (isQuatMat_mul qA1 qA2) qA3) q1) (isQuatMat_sub qA4 q1), h4]
      exact mul_le_mul_of_nonneg_right h123 hd₄
    have htri2 := qNorm_add_le ((A₁.1 - 1) * (A₂.1 - 1)) ((A₁.1 * A₂.1 - 1) * (A₃.1 - 1))
    calc qNorm ((A₁.1 - 1) * (A₂.1 - 1) + (A₁.1 * A₂.1 - 1) * (A₃.1 - 1) +
            (A₁.1 * A₂.1 * A₃.1 - 1) * (A₄.1 - 1))
        ≤ qNorm ((A₁.1 - 1) * (A₂.1 - 1) + (A₁.1 * A₂.1 - 1) * (A₃.1 - 1)) +
            qNorm ((A₁.1 * A₂.1 * A₃.1 - 1) * (A₄.1 - 1)) := qNorm_add_le _ _
      _ ≤ qNorm ((A₁.1 - 1) * (A₂.1 - 1)) + qNorm ((A₁.1 * A₂.1 - 1) * (A₃.1 - 1)) +
            qNorm ((A₁.1 * A₂.1 * A₃.1 - 1) * (A₄.1 - 1)) := by linarith [htri2]
      _ ≤ d₁ * d₂ + (d₁ + d₂) * d₃ + (d₁ + d₂ + d₃) * d₄ := by linarith
  have hP0_props := diag_parMat_perpMat hP₀
  -- 1. Bound `qNorm (parMat P.1 - P₀.1)`:
  have hC_bound : qNorm (parMat P.1 - P₀.1) ≤ η ^ 2 / 2 := by
    have hP_sub : parMat P.1 - P₀.1 = parMat (A₁.1 * A₂.1 * A₃.1 * A₄.1 - 1) * P₀.1 := by
      change parMat ((A₁.1 * A₂.1 * A₃.1 * A₄.1) * P₀.1) - P₀.1 = _
      rw [(hP0_props.2.2 _).1, parMat_sub, parMat_one, Matrix.sub_mul, Matrix.one_mul]
    rw [hP_sub, qNorm_mul_right_unitary, htel, parMat_add, parMat_add, parMat_add, parMat_add]
    have hsum5 : qNorm (parMat (A₁.1 - 1) + parMat (A₂.1 - 1) + parMat (A₃.1 - 1) +
        parMat (A₄.1 - 1) + parMat R) ≤
        qNorm (parMat (A₁.1 - 1)) + qNorm (parMat (A₂.1 - 1)) +
          qNorm (parMat (A₃.1 - 1)) + qNorm (parMat (A₄.1 - 1)) + qNorm (parMat R) := by
      have a1 := qNorm_add_le (parMat (A₁.1 - 1) + parMat (A₂.1 - 1) + parMat (A₃.1 - 1) + parMat (A₄.1 - 1)) (parMat R)
      have a2 := qNorm_add_le (parMat (A₁.1 - 1) + parMat (A₂.1 - 1) + parMat (A₃.1 - 1)) (parMat (A₄.1 - 1))
      have a3 := qNorm_add_le (parMat (A₁.1 - 1) + parMat (A₂.1 - 1)) (parMat (A₃.1 - 1))
      have a4 := qNorm_add_le (parMat (A₁.1 - 1)) (parMat (A₂.1 - 1))
      linarith
    have hparR : qNorm (parMat R) ≤ qNorm R := qNorm_parMat_le R
    rw [hp1, hp2, hp3, hp4] at hsum5
    dsimp [η]
    nlinarith
  -- 2. Bound `qNorm (M - perpMat P.1)`:
  have hM_bound : qNorm (M - perpMat P.1) ≤ (3 / 2) * η ^ 2 := by
    have hB_eq : perpMat P.1 = (V₁ + V₂ + V₃ + V₄ + perpMat R) * P₀.1 := by
      change perpMat ((A₁.1 * A₂.1 * A₃.1 * A₄.1) * P₀.1) = _
      have h0 : perpMat (A₁.1 * A₂.1 * A₃.1 * A₄.1) =
          perpMat (A₁.1 * A₂.1 * A₃.1 * A₄.1 - 1) := by
        rw [perpMat_sub, perpMat_one, sub_zero]
      rw [(hP0_props.2.2 _).2.1, h0, htel, perpMat_add, perpMat_add, perpMat_add, perpMat_add]
    let E₁ := V₁ * (A₁.1 * A₂.1 * A₃.1 * A₄.1 - 1)
    let E₂ := (A₁.1 - 1) * V₂ * (A₂ * A₃ * A₄).1 + V₂ * (A₂.1 * (A₃.1 * A₄.1) - 1)
    let E₃ := (A₁.1 * A₂.1 * A₃.1 - 1) * V₃ * A₄.1 + V₃ * (A₄.1 - 1)
    let E₄ := (A₁.1 * A₂.1 * A₃.1 * A₄.1 - 1) * V₄
    have hM_sub : M - perpMat P.1 = ((E₁ + E₂ + E₃ + E₄) - perpMat R) * P₀.1 := by
      rw [hB_eq, ← Matrix.sub_mul]
      congr 1
      dsimp [E₁, E₂, E₃, E₄]
      change (V₁ * A₁.1 * A₂.1 * A₃.1 * A₄.1 + A₁.1 * V₂ * A₂.1 * A₃.1 * A₄.1 +
          A₁.1 * A₂.1 * A₃.1 * V₃ * A₄.1 + A₁.1 * A₂.1 * A₃.1 * A₄.1 * V₄) -
        (V₁ + V₂ + V₃ + V₄ + perpMat R) =
        (V₁ * (A₁.1 * A₂.1 * A₃.1 * A₄.1 - 1) +
          ((A₁.1 - 1) * V₂ * (A₂.1 * A₃.1 * A₄.1) + V₂ * (A₂.1 * (A₃.1 * A₄.1) - 1)) +
          ((A₁.1 * A₂.1 * A₃.1 - 1) * V₃ * A₄.1 + V₃ * (A₄.1 - 1)) +
          (A₁.1 * A₂.1 * A₃.1 * A₄.1 - 1) * V₄) - perpMat R
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [hM_sub, qNorm_mul_right_unitary]
    have q1234 := isQuatMat_sub (isQuatMat_mul (isQuatMat_mul (isQuatMat_mul qA1 qA2) qA3) qA4) q1
    have bE1 : qNorm E₁ ≤ d₁ * (d₁ + d₂ + d₃ + d₄) := by
      dsimp [E₁]; rw [qNorm_mul_of_isQuatMat qV1 q1234]
      exact mul_le_mul hV1 h1234 (qNorm_nonneg _) hd₁
    have bE2 : qNorm E₂ ≤ d₁ * d₂ + d₂ * (d₂ + d₃ + d₄) := by
      dsimp [E₂]
      have b2a : qNorm ((A₁.1 - 1) * V₂ * (A₂ * A₃ * A₄).1) ≤ d₁ * d₂ := by
        rw [qNorm_mul_right_unitary, qNorm_mul_of_isQuatMat (isQuatMat_sub qA1 q1) qV2, h1]
        exact mul_le_mul_of_nonneg_left hV2 hd₁
      have b2b : qNorm (V₂ * (A₂.1 * (A₃.1 * A₄.1) - 1)) ≤ d₂ * (d₂ + d₃ + d₄) := by
        rw [qNorm_mul_of_isQuatMat qV2
          (isQuatMat_sub (isQuatMat_mul qA2 (isQuatMat_mul qA3 qA4)) q1)]
        exact mul_le_mul hV2 h234 (qNorm_nonneg _) hd₂
      exact le_trans (qNorm_add_le _ _) (add_le_add b2a b2b)
    have bE3 : qNorm E₃ ≤ (d₁ + d₂ + d₃) * d₃ + d₃ * d₄ := by
      dsimp [E₃]
      have b3a : qNorm ((A₁.1 * A₂.1 * A₃.1 - 1) * V₃ * A₄.1) ≤ (d₁ + d₂ + d₃) * d₃ := by
        rw [qNorm_mul_right_unitary,
            qNorm_mul_of_isQuatMat (isQuatMat_sub (isQuatMat_mul (isQuatMat_mul qA1 qA2) qA3) q1) qV3]
        exact mul_le_mul h123 hV3 (qNorm_nonneg _) (by linarith)
      have b3b : qNorm (V₃ * (A₄.1 - 1)) ≤ d₃ * d₄ := by
        rw [qNorm_mul_of_isQuatMat qV3 (isQuatMat_sub qA4 q1), h4]
        exact mul_le_mul_of_nonneg_right hV3 hd₄
      exact le_trans (qNorm_add_le _ _) (add_le_add b3a b3b)
    have bE4 : qNorm E₄ ≤ (d₁ + d₂ + d₃ + d₄) * d₄ := by
      dsimp [E₄]; rw [qNorm_mul_of_isQuatMat q1234 qV4]
      exact mul_le_mul h1234 hV4 (qNorm_nonneg _) (by linarith)
    have bR : qNorm (perpMat R) ≤ qNorm R := qNorm_perpMat_le R
    have htri : qNorm ((E₁ + E₂ + E₃ + E₄) - perpMat R) ≤
        qNorm E₁ + qNorm E₂ + qNorm E₃ + qNorm E₄ + qNorm (perpMat R) := by
      have s1 := qNorm_sub_le (E₁ + E₂ + E₃ + E₄) (perpMat R)
      have s2 := qNorm_add_le (E₁ + E₂ + E₃) E₄
      have s3 := qNorm_add_le (E₁ + E₂) E₃
      have s4 := qNorm_add_le E₁ E₂
      linarith
    dsimp [η]
    nlinarith
  exact ⟨hC_bound, hM_bound⟩

/-- **Pointwise Plaquette Torus-Perturbation Estimates**:
Under `IsInCartanTorusZ4 T` and `su2Im 0 ((T e)⁻¹ * U e) = 0`,
every plaquette `p` satisfies `|parMat P_p - P_p(0)| ≤ η_p² / 2` and
`|perpMat P_p|² ≤ plaqPairTerm U (WMat U T) p + (3 / 2) * η_p² * |P_p - 1|`. -/
theorem torus_perturbation_plaquette_pointwise {U T : LinkField (SUN 2)}
    (hT : IsInCartanTorusZ4 T)
    (hIm0 : ∀ e : LinkZ4, su2Im 0 ((T e)⁻¹ * U e) = 0)
    (p : PlaquetteZ4) :
    qNorm (parMat (plaquetteHolonomyZ4 U p).1 - (plaquetteHolonomyZ4 T p).1) ≤
        plaqEta U T p ^ 2 / 2 ∧
      quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1) ≤
        plaqPairTerm U (WMat U T) p +
          (3 / 2) * plaqEta U T p ^ 2 * qNorm ((plaquetteHolonomyZ4 U p).1 - 1) := by
  let e₁ : LinkZ4 := (p.1.1, p.1.2.1)
  let e₂ : LinkZ4 := (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)
  let e₃ : LinkZ4 := (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)
  let e₄ : LinkZ4 := (p.1.1, p.1.2.2)
  let S₀ : SUN 2 := 1
  let S₁ : SUN 2 := T e₁
  let S₃ : SUN 2 := T e₁ * T e₂ * (T e₃)⁻¹
  let P₀ : SUN 2 := plaquetteHolonomyZ4 T p
  have hS₀ : IsCartanDiagSU2 S₀ := isCartanDiagSU2_one
  have hS₁ : IsCartanDiagSU2 S₁ := hT e₁
  have hS₃ : IsCartanDiagSU2 S₃ :=
    (((hT e₁).mul (hT e₂)).1.mul (hT e₃).inv).1
  have hP₀ : IsCartanDiagSU2 P₀ := isCartanDiagSU2_plaquetteHolonomyZ4 hT p
  have f1 := torusLink_factor_bounds e₁ (hT e₁) (hIm0 e₁)
  have f2 := torusLink_factor_bounds e₂ (hT e₂) (hIm0 e₂)
  have f3 := torusLink_factor_bounds e₃ (hT e₃) (hIm0 e₃)
  have f4 := torusLink_factor_bounds e₄ (hT e₄) (hIm0 e₄)
  let F₁ : SUN 2 := U e₁ * (T e₁)⁻¹
  let F₂ : SUN 2 := U e₂ * (T e₂)⁻¹
  let F₃ : SUN 2 := U e₃ * (T e₃)⁻¹
  let F₄ : SUN 2 := U e₄ * (T e₄)⁻¹
  let A₁ : SUN 2 := S₀ * F₁ * S₀⁻¹
  let A₂ : SUN 2 := S₁ * F₂ * S₁⁻¹
  let A₃ : SUN 2 := S₃ * F₃⁻¹ * S₃⁻¹
  let A₄ : SUN 2 := P₀ * F₄⁻¹ * P₀⁻¹
  have g1 := f1.2.2.2 S₀ hS₀
  have g2 := f2.2.2.2 S₁ hS₁
  have g3 := f3.2.2.2 S₃ hS₃
  have g4 := f4.2.2.2 P₀ hP₀
  have hP_eq : A₁ * A₂ * A₃ * A₄ * P₀ = plaquetteHolonomyZ4 U p := by
    dsimp [A₁, A₂, A₃, A₄, F₁, F₂, F₃, F₄, S₀, S₁, S₃, P₀, e₁, e₂, e₃, e₄]
    unfold plaquetteHolonomyZ4
    group
  have hfour := four_unitary_plaquette_perturbation A₁ A₂ A₃ A₄ P₀ hP₀
    (torusLinkDist_nonneg U T e₁) (torusLinkDist_nonneg U T e₂)
    (torusLinkDist_nonneg U T e₃) (torusLinkDist_nonneg U T e₄)
    g1.1 g1.2.1 g2.1 g2.2.1 g3.2.2.2.2.1 g3.2.2.2.2.2.1 g4.2.2.2.2.1 g4.2.2.2.2.2.1
  dsimp only at hfour
  have hη_eq : torusLinkDist U T e₁ + torusLinkDist U T e₂ +
      torusLinkDist U T e₃ + torusLinkDist U T e₄ = plaqEta U T p := rfl
  rw [hP_eq, hη_eq] at hfour
  refine ⟨hfour.1, ?_⟩
  let V₁ := perpMat (A₁.1 - 1)
  let V₂ := perpMat (A₂.1 - 1)
  let V₃ := perpMat (A₃.1 - 1)
  let V₄ := perpMat (A₄.1 - 1)
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    (V₁ * A₁.1 * A₂.1 * A₃.1 * A₄.1 +
      A₁.1 * V₂ * A₂.1 * A₃.1 * A₄.1 +
      A₁.1 * A₂.1 * A₃.1 * V₃ * A₄.1 +
      A₁.1 * A₂.1 * A₃.1 * A₄.1 * V₄) * P₀.1
  let Pp : SUN 2 := plaquetteHolonomyZ4 U p
  have hM_eq_slots :
      M = WMat U T e₁ * Pp.1 +
        ((U e₁).1 * WMat U T e₂ * ((U e₁)⁻¹).1) * Pp.1 -
        Pp.1 * ((U e₄).1 * WMat U T e₃ * ((U e₄)⁻¹).1) -
        Pp.1 * WMat U T e₄ := by
    dsimp [M, V₁, V₂, V₃, V₄]
    rw [g1.2.2.1, g2.2.2.1, g3.2.2.2.2.2.2.1, g4.2.2.2.2.2.2.1]
    have t1 : (S₀.1 * WMat U T e₁ * (S₀⁻¹).1 * A₁.1 * A₂.1 * A₃.1 * A₄.1) * P₀.1 =
        WMat U T e₁ * Pp.1 := by
      have hp : (A₁ * A₂ * A₃ * A₄ * P₀).1 = Pp.1 := congrArg Subtype.val hP_eq
      dsimp [S₀]; simp only [ inv_one, Submonoid.coe_one, Matrix.one_mul, Matrix.mul_one]
      rw [← hp]; change WMat U T e₁ * A₁.1 * A₂.1 * A₃.1 * A₄.1 * P₀.1 =
        WMat U T e₁ * (A₁.1 * A₂.1 * A₃.1 * A₄.1 * P₀.1)
      simp [Matrix.mul_assoc]
    have t2 : (A₁.1 * (S₁.1 * WMat U T e₂ * (S₁⁻¹).1) * A₂.1 * A₃.1 * A₄.1) * P₀.1 =
        ((U e₁).1 * WMat U T e₂ * ((U e₁)⁻¹).1) * Pp.1 := by
      have hl : A₁ * S₁ = U e₁ := by dsimp [A₁, F₁, S₀, S₁]; group
      have hr : S₁⁻¹ * A₂ * A₃ * A₄ * P₀ = (U e₁)⁻¹ * Pp := by
        dsimp [Pp]; rw [← hP_eq, ← hl]; group
      have hlv : A₁.1 * S₁.1 = (U e₁).1 := congrArg Subtype.val hl
      have hrv : (S₁⁻¹).1 * A₂.1 * A₃.1 * A₄.1 * P₀.1 = ((U e₁)⁻¹).1 * Pp.1 :=
        congrArg Subtype.val hr
      calc (A₁.1 * (S₁.1 * WMat U T e₂ * (S₁⁻¹).1) * A₂.1 * A₃.1 * A₄.1) * P₀.1
          = (A₁.1 * S₁.1) * WMat U T e₂ * ((S₁⁻¹).1 * A₂.1 * A₃.1 * A₄.1 * P₀.1) := by
              simp [Matrix.mul_assoc]
        _ = ((U e₁).1 * WMat U T e₂ * ((U e₁)⁻¹).1) * Pp.1 := by
              rw [hlv, hrv]; simp [Matrix.mul_assoc]
    have t3 : (A₁.1 * A₂.1 * A₃.1 * -(S₃.1 * WMat U T e₃ * (S₃⁻¹).1) * A₄.1) * P₀.1 =
        -(Pp.1 * ((U e₄).1 * WMat U T e₃ * ((U e₄)⁻¹).1)) := by
      have hl : A₁ * A₂ * A₃ * S₃ = Pp * U e₄ := by
        dsimp [Pp]; rw [← hP_eq]
        dsimp [A₁, A₂, A₃, A₄, F₁, F₂, F₃, F₄, S₀, S₁, S₃, P₀, e₁, e₂, e₃, e₄]
        unfold plaquetteHolonomyZ4; group
      have hr : S₃⁻¹ * A₄ * P₀ = (U e₄)⁻¹ := by
        dsimp [A₄, F₄, S₃, P₀, e₁, e₂, e₃, e₄]; unfold plaquetteHolonomyZ4; group
      have hlv : A₁.1 * A₂.1 * A₃.1 * S₃.1 = Pp.1 * (U e₄).1 := congrArg Subtype.val hl
      have hrv : (S₃⁻¹).1 * A₄.1 * P₀.1 = ((U e₄)⁻¹).1 := congrArg Subtype.val hr
      calc (A₁.1 * A₂.1 * A₃.1 * -(S₃.1 * WMat U T e₃ * (S₃⁻¹).1) * A₄.1) * P₀.1
          = -((A₁.1 * A₂.1 * A₃.1 * S₃.1) * WMat U T e₃ * ((S₃⁻¹).1 * A₄.1 * P₀.1)) := by
              simp [Matrix.mul_assoc]
        _ = -(Pp.1 * ((U e₄).1 * WMat U T e₃ * ((U e₄)⁻¹).1)) := by
              rw [hlv, hrv]; simp [Matrix.mul_assoc]
    have t4 : (A₁.1 * A₂.1 * A₃.1 * A₄.1 * -(P₀.1 * WMat U T e₄ * (P₀⁻¹).1)) * P₀.1 =
        -(Pp.1 * WMat U T e₄) := by
      have hp : A₁.1 * A₂.1 * A₃.1 * A₄.1 * P₀.1 = Pp.1 := congrArg Subtype.val hP_eq
      have hpi : (P₀⁻¹).1 * P₀.1 = 1 := by change (P₀⁻¹ * P₀).1 = 1; simp
      calc (A₁.1 * A₂.1 * A₃.1 * A₄.1 * -(P₀.1 * WMat U T e₄ * (P₀⁻¹).1)) * P₀.1
          = -((A₁.1 * A₂.1 * A₃.1 * A₄.1 * P₀.1) * WMat U T e₄ * ((P₀⁻¹).1 * P₀.1)) := by
              simp [Matrix.mul_assoc]
        _ = -(Pp.1 * WMat U T e₄) := by rw [hp, hpi, Matrix.mul_one]
    simp only [Matrix.add_mul]
    rw [t1, t2, t3, t4]
    abel
  have hM_pair : quatMatInner M (Pp.1 - 1) = plaqPairTerm U (WMat U T) p := by
    rw [hM_eq_slots, quatMatInner_sub_left, quatMatInner_sub_left, quatMatInner_add_left]
    have a1 := ((antiHerm_inner_props f1.1).2.2 Pp).2.1
    have hZ2 : ((U e₁).1 * WMat U T e₂ * ((U e₁)⁻¹).1)ᴴ =
        -((U e₁).1 * WMat U T e₂ * ((U e₁)⁻¹).1) :=
      ((antiHerm_inner_props f2.1).2.2 (U e₁)).2.2.2
    have a2 := ((antiHerm_inner_props hZ2).2.2 Pp).2.1
    have hZ3 : ((U e₄).1 * WMat U T e₃ * ((U e₄)⁻¹).1)ᴴ =
        -((U e₄).1 * WMat U T e₃ * ((U e₄)⁻¹).1) :=
      ((antiHerm_inner_props f3.1).2.2 (U e₄)).2.2.2
    have a3 := ((antiHerm_inner_props hZ3).2.2 Pp).2.2.1
    have a4 := ((antiHerm_inner_props f4.1).2.2 Pp).2.2.1
    rw [a1, a2, a3, a4]
    rfl
  have hB_sq : quatMatNormSq (perpMat Pp.1) = quatMatInner (perpMat Pp.1) (Pp.1 - 1) := by
    rw [quatMatInner_perpMat_left, perpMat_sub, perpMat_one, sub_zero]
    rfl
  have hsplit : quatMatInner (perpMat Pp.1) (Pp.1 - 1) =
      quatMatInner M (Pp.1 - 1) - quatMatInner (M - perpMat Pp.1) (Pp.1 - 1) := by
    rw [quatMatInner_sub_left]; ring
  have hcs := quatMatInner_le_sqrt_mul (M - perpMat Pp.1) (Pp.1 - 1)
  have hneg_le : -quatMatInner (M - perpMat Pp.1) (Pp.1 - 1) ≤
      qNorm (M - perpMat Pp.1) * qNorm (Pp.1 - 1) :=
    le_trans (neg_le_abs _) hcs
  have hmul_le : qNorm (M - perpMat Pp.1) * qNorm (Pp.1 - 1) ≤
      (3 / 2) * plaqEta U T p ^ 2 * qNorm (Pp.1 - 1) :=
    mul_le_mul_of_nonneg_right hfour.2 (qNorm_nonneg _)
  linarith
/-! ### Global `ℓ²` / `ℓ⁴` Cartan Torus Perturbation Bounds and Flatness Collapse (`(394)–(395)`) -/

theorem qNorm_plaq_sub_one_sq (U : LinkField (SUN 2)) (p : PlaquetteZ4) :
    qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2 = 2 * plaquetteDefectZ4 U p := by
  rw [qNorm_sq]
  have h := quatMatNormSq_sub_unitary (plaquetteHolonomyZ4 U p) (1 : SUN 2)
  simp only [Submonoid.coe_one, inv_one, mul_one] at h
  rw [h, plaquetteDefectZ4_su2_eq]

theorem summable_qNorm_plaq_sub_one_sq {U : LinkField (SUN 2)}
    (hfin : HasFiniteWilsonActionZ4 U) :
    Summable (fun p : PlaquetteZ4 => qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2) ∧
      (∑' p : PlaquetteZ4, qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2) =
        2 * wilsonDefectActionZ4 U := by
  simp_rw [qNorm_plaq_sub_one_sq]
  exact ⟨hfin.mul_left 2, tsum_mul_left⟩

private theorem tsum_link_eq_sum_dirs_sec5b {F : LinkZ4 → ℝ} (hF : Summable F) :
    (∑' e : LinkZ4, F e) = ∑ μ : Fin 4, ∑' x : SiteZ4, F (x, μ) := by
  have hu_hasSum : ∀ μ : Fin 4,
      HasSum (fun e : LinkZ4 => if e.2 = μ then F e else 0) (∑' x : SiteZ4, F (x, μ)) := by
    intro μ
    have hgμ : Summable (fun x : SiteZ4 => F (x, μ)) :=
      hF.comp_injective fun x y h => (Prod.mk.inj h).1
    change Filter.Tendsto (fun T : Finset LinkZ4 => ∑ e ∈ T, if e.2 = μ then F e else 0)
      Filter.atTop (nhds (∑' x : SiteZ4, F (x, μ)))
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hhs : Filter.Tendsto (fun S : Finset SiteZ4 => ∑ x ∈ S, F (x, μ))
        Filter.atTop (nhds (∑' x : SiteZ4, F (x, μ))) := hgμ.hasSum
    have hmem := hhs.eventually (Metric.ball_mem_nhds _ hδ)
    rw [Filter.eventually_atTop] at hmem
    obtain ⟨S₀, hS₀⟩ := hmem
    rw [Filter.eventually_atTop]
    refine ⟨S₀.image (fun x => (x, μ)), fun T hT => ?_⟩
    let SX : Finset SiteZ4 := (T.filter fun e => e.2 = μ).image Prod.fst
    have hsub : S₀ ⊆ SX := fun x hx =>
      Finset.mem_image.mpr ⟨(x, μ),
        Finset.mem_filter.mpr ⟨hT (Finset.mem_image.mpr ⟨x, hx, rfl⟩), rfl⟩, rfl⟩
    have hsum_eq : (∑ e ∈ T, if e.2 = μ then F e else 0) = ∑ x ∈ SX, F (x, μ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ => e.1)
        (fun e he => Finset.mem_image.mpr ⟨e, he, rfl⟩)
        (fun e₁ he₁ e₂ he₂ h1 => Prod.ext h1
          ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm))
        (fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨e, he, rfl⟩)
        (fun ⟨x, ν⟩ he => by
          have hν : ν = μ := (Finset.mem_filter.mp he).2
          subst hν; rfl)
    rw [hsum_eq]
    exact hS₀ SX hsub
  have hpt : F = fun e : LinkZ4 => ∑ μ : Fin 4, if e.2 = μ then F e else 0 := by
    funext ⟨x, ν⟩
    rw [Finset.sum_eq_single ν (fun μ _ hμν => by simp [Ne.symm hμν])
      (fun h => absurd (Finset.mem_univ ν) h)]
    simp
  conv_lhs => rw [hpt]
  rw [Summable.tsum_finsetSum (fun μ _ => (hu_hasSum μ).summable)]
  exact Finset.sum_congr rfl fun μ _ => (hu_hasSum μ).tsum_eq

/-- Exact link-plaquette boundary incidence identities on `ℤ⁴`:
every link appears once in `{e₁(p), e₄(p)}` across 3 coordinate planes and once in
`{e₂(p), e₃(p)}` across 3 shifted coordinate planes, totalling 6 plaquette incidences per link. -/
theorem plaq_link_incidence_tsum {f : LinkZ4 → ℝ}
    (hf_nn : ∀ e : LinkZ4, 0 ≤ f e) (hf : Summable f) :
    Summable (fun p : PlaquetteZ4 => f (p.1.1, p.1.2.1)) ∧
      Summable (fun p : PlaquetteZ4 => f (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)) ∧
      Summable (fun p : PlaquetteZ4 => f (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)) ∧
      Summable (fun p : PlaquetteZ4 => f (p.1.1, p.1.2.2)) ∧
      (∑' p : PlaquetteZ4, f (p.1.1, p.1.2.1)) +
          (∑' p : PlaquetteZ4, f (p.1.1, p.1.2.2)) = 3 * (∑' e : LinkZ4, f e) ∧
      (∑' p : PlaquetteZ4, f (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)) +
          (∑' p : PlaquetteZ4, f (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)) =
        3 * (∑' e : LinkZ4, f e) := by
  have hf_dir : ∀ μ : Fin 4, Summable (fun x : SiteZ4 => f (x, μ)) :=
    fun μ => hf.comp_injective fun x y h => (Prod.mk.inj h).1
  have s1 : Summable (fun p : PlaquetteZ4 => f (p.1.1, p.1.2.1)) := by
    rw [summable_plaq_iff_planes (fun _ => hf_nn _)]
    intro u; exact hf_dir u.1.1
  have s2 : Summable (fun p : PlaquetteZ4 => f (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)) := by
    rw [summable_plaq_iff_planes (fun _ => hf_nn _)]
    intro u; exact (hf_dir u.1.2).comp_injective (shiftEquivZ4 u.1.1).injective
  have s3 : Summable (fun p : PlaquetteZ4 => f (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)) := by
    rw [summable_plaq_iff_planes (fun _ => hf_nn _)]
    intro u; exact (hf_dir u.1.1).comp_injective (shiftEquivZ4 u.1.2).injective
  have s4 : Summable (fun p : PlaquetteZ4 => f (p.1.1, p.1.2.2)) := by
    rw [summable_plaq_iff_planes (fun _ => hf_nn _)]
    intro u; exact hf_dir u.1.2
  have h14 : (∑' p : PlaquetteZ4, f (p.1.1, p.1.2.1)) +
      (∑' p : PlaquetteZ4, f (p.1.1, p.1.2.2)) = 3 * (∑' e : LinkZ4, f e) := by
    rw [tsum_plaq_eq_sum_planes s1, tsum_plaq_eq_sum_planes s4, ← Finset.sum_add_distrib,
        ← fin6EquivAxisPair4.sum_comp, Fin.sum_univ_six,
        tsum_link_eq_sum_dirs_sec5b hf, Fin.sum_univ_four]
    dsimp [fin6EquivAxisPair4, fin6ToAxisPair4, plaqEquivSitePairZ4]
    ring
  have h23 : (∑' p : PlaquetteZ4, f (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)) +
      (∑' p : PlaquetteZ4, f (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)) =
      3 * (∑' e : LinkZ4, f e) := by
    rw [tsum_plaq_eq_sum_planes s2, tsum_plaq_eq_sum_planes s3, ← Finset.sum_add_distrib]
    have hsh : ∀ u : AxisPair4,
        (∑' x : SiteZ4, f (shiftSiteZ4 (plaqEquivSitePairZ4.symm (x, u)).1.1
          (plaqEquivSitePairZ4.symm (x, u)).1.2.1, (plaqEquivSitePairZ4.symm (x, u)).1.2.2)) +
        (∑' x : SiteZ4, f (shiftSiteZ4 (plaqEquivSitePairZ4.symm (x, u)).1.1
          (plaqEquivSitePairZ4.symm (x, u)).1.2.2, (plaqEquivSitePairZ4.symm (x, u)).1.2.1)) =
        (∑' y : SiteZ4, f (y, u.1.2)) + (∑' y : SiteZ4, f (y, u.1.1)) := by
      intro u
      have a1 : (∑' x : SiteZ4, f (shiftSiteZ4 x u.1.1, u.1.2)) = ∑' y : SiteZ4, f (y, u.1.2) :=
        (shiftEquivZ4 u.1.1).tsum_eq (fun y => f (y, u.1.2))
      have a2 : (∑' x : SiteZ4, f (shiftSiteZ4 x u.1.2, u.1.1)) = ∑' y : SiteZ4, f (y, u.1.1) :=
        (shiftEquivZ4 u.1.2).tsum_eq (fun y => f (y, u.1.1))
      dsimp [plaqEquivSitePairZ4]
      rw [a1, a2]
    rw [Finset.sum_congr rfl fun u _ => hsh u,
        ← fin6EquivAxisPair4.sum_comp, Fin.sum_univ_six,
        tsum_link_eq_sum_dirs_sec5b hf, Fin.sum_univ_four]
    dsimp [fin6EquivAxisPair4, fin6ToAxisPair4]
    ring
  exact ⟨s1, s2, s3, s4, h14, h23⟩

/-- `∑' p, plaqEta U T p ^ 4 ≤ 384 * ∑' e, torusLinkDist U T e ^ 4`. -/
theorem tsum_plaqEta_fourth_le_384 {U T : LinkField (SUN 2)}
    (hd4 : Summable (fun e : LinkZ4 => torusLinkDist U T e ^ 4)) :
    Summable (fun p : PlaquetteZ4 => plaqEta U T p ^ 4) ∧
      (∑' p : PlaquetteZ4, plaqEta U T p ^ 4) ≤
        384 * (∑' e : LinkZ4, torusLinkDist U T e ^ 4) := by
  obtain ⟨s1, s2, s3, s4, h14, h23⟩ :=
    plaq_link_incidence_tsum (f := fun e => torusLinkDist U T e ^ 4) (fun _ => by positivity) hd4
  have hsq4 : ∀ a b c d : ℝ,
      (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := fun a b c d => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
      sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  have hpow4 : ∀ a b c d : ℝ,
      (a + b + c + d) ^ 4 ≤ 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := fun a b c d => by
    have u1 := hsq4 a b c d
    have u2 := hsq4 (a ^ 2) (b ^ 2) (c ^ 2) (d ^ 2)
    have u1_sq : ((a + b + c + d) ^ 2) ^ 2 ≤ (4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) u1 2
    calc (a + b + c + d) ^ 4 = ((a + b + c + d) ^ 2) ^ 2 := by ring
      _ ≤ (4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) ^ 2 := u1_sq
      _ = 16 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 := by ring
      _ ≤ 16 * (4 * ((a ^ 2) ^ 2 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2 + (d ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left u2 (by norm_num)
      _ = 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by ring
  have s_dom : Summable (fun p : PlaquetteZ4 =>
      64 * (torusLinkDist U T (p.1.1, p.1.2.1) ^ 4 +
        torusLinkDist U T (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) ^ 4 +
        torusLinkDist U T (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) ^ 4 +
        torusLinkDist U T (p.1.1, p.1.2.2) ^ 4)) :=
    (((s1.add s2).add s3).add s4).mul_left 64
  have hpt : ∀ p : PlaquetteZ4, plaqEta U T p ^ 4 ≤
      64 * (torusLinkDist U T (p.1.1, p.1.2.1) ^ 4 +
        torusLinkDist U T (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) ^ 4 +
        torusLinkDist U T (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) ^ 4 +
        torusLinkDist U T (p.1.1, p.1.2.2) ^ 4) := fun p => hpow4 _ _ _ _
  have s_eta : Summable (fun p : PlaquetteZ4 => plaqEta U T p ^ 4) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt s_dom
  refine ⟨s_eta, ?_⟩
  have hle1 := s_eta.tsum_le_tsum hpt s_dom
  rw [tsum_mul_left, ((s1.add s2).add s3).tsum_add s4,
      (s1.add s2).tsum_add s3, s1.tsum_add s2] at hle1
  linarith only [hle1, h14, h23]

/-- Parallel plaquette defect `‖C‖₂ ≤ 1 / 1000` and induced reference torus action bound
`wilsonDefectActionZ4 T ≤ 54 / 5`. -/
theorem torus_perturbation_C_and_action_bounds {U T : LinkField (SUN 2)}
    (hfin : HasFiniteWilsonActionZ4 U)
    (hS : wilsonDefectActionZ4 U ≤ 12 * Real.pi ^ 2 / 11)
    (hT : IsInCartanTorusZ4 T)
    (hIm0 : ∀ e : LinkZ4, su2Im 0 ((T e)⁻¹ * U e) = 0)
    (hd4_sum : Summable (fun e : LinkZ4 => torusLinkDist U T e ^ 4))
    (hd4_le : (∑' e : LinkZ4, torusLinkDist U T e ^ 4) ≤ (1 / 100 : ℝ) ^ 4) :
    Summable (fun p : PlaquetteZ4 =>
      qNorm (parMat (plaquetteHolonomyZ4 U p).1 - (plaquetteHolonomyZ4 T p).1) ^ 2) ∧
      Real.sqrt (∑' p : PlaquetteZ4,
        qNorm (parMat (plaquetteHolonomyZ4 U p).1 - (plaquetteHolonomyZ4 T p).1) ^ 2) ≤
        1 / 1000 ∧
      Real.sqrt (2 * wilsonDefectActionZ4 U) ≤ 4641 / 1000 ∧
      HasFiniteWilsonActionZ4 T ∧
      wilsonDefectActionZ4 T ≤ 54 / 5 := by
  obtain ⟨s_eta4, heta4_le⟩ := tsum_plaqEta_fourth_le_384 hd4_sum
  have heta4_num : (∑' p : PlaquetteZ4, plaqEta U T p ^ 4) ≤ (49 / 25000 : ℝ) ^ 2 := by
    calc (∑' p : PlaquetteZ4, plaqEta U T p ^ 4)
        ≤ 384 * (1 / 100 : ℝ) ^ 4 := le_trans heta4_le (mul_le_mul_of_nonneg_left hd4_le (by norm_num))
      _ ≤ (49 / 25000 : ℝ) ^ 2 := by norm_num
  let cFn (p : PlaquetteZ4) : ℝ :=
    qNorm (parMat (plaquetteHolonomyZ4 U p).1 - (plaquetteHolonomyZ4 T p).1)
  have hc_pt : ∀ p : PlaquetteZ4, cFn p ^ 2 ≤ (1 / 4 : ℝ) * plaqEta U T p ^ 4 := fun p => by
    have h1 := (torus_perturbation_plaquette_pointwise hT hIm0 p).1
    have hsq := pow_le_pow_left₀ (qNorm_nonneg _) h1 2
    have hrew : (plaqEta U T p ^ 2 / 2) ^ 2 = (1 / 4 : ℝ) * plaqEta U T p ^ 4 := by ring
    rw [hrew] at hsq
    exact hsq
  have hc2_sum : Summable (fun p : PlaquetteZ4 => cFn p ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hc_pt (s_eta4.mul_left (1 / 4))
  have hc2_le : (∑' p : PlaquetteZ4, cFn p ^ 2) ≤ (1 / 1000 : ℝ) ^ 2 := by
    calc (∑' p : PlaquetteZ4, cFn p ^ 2)
        ≤ ∑' p : PlaquetteZ4, (1 / 4 : ℝ) * plaqEta U T p ^ 4 :=
          hc2_sum.tsum_le_tsum hc_pt (s_eta4.mul_left (1 / 4))
      _ = (1 / 4 : ℝ) * ∑' p : PlaquetteZ4, plaqEta U T p ^ 4 := tsum_mul_left
      _ ≤ (1 / 4 : ℝ) * (49 / 25000 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left heta4_num (by norm_num)
      _ ≤ (1 / 1000 : ℝ) ^ 2 := by norm_num
  have hC_sqrt : Real.sqrt (∑' p : PlaquetteZ4, cFn p ^ 2) ≤ 1 / 1000 := by
    calc Real.sqrt (∑' p : PlaquetteZ4, cFn p ^ 2)
        ≤ Real.sqrt ((1 / 1000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hc2_le
      _ = 1 / 1000 := Real.sqrt_sq (by norm_num)
  have hD_sq_le : 2 * wilsonDefectActionZ4 U ≤ (4641 / 1000 : ℝ) ^ 2 := by
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := sq_lt_sq' (by linarith only [hpi_pos]) hpi
    linarith only [hS, hpi2]
  have hD_sqrt : Real.sqrt (2 * wilsonDefectActionZ4 U) ≤ 4641 / 1000 := by
    calc Real.sqrt (2 * wilsonDefectActionZ4 U)
        ≤ Real.sqrt ((4641 / 1000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hD_sq_le
      _ = 4641 / 1000 := Real.sqrt_sq (by norm_num)
  have hmat2 : ∀ M N : Matrix (Fin 2) (Fin 2) ℂ,
      qNorm (N - 1) ≤ qNorm (M - 1) + qNorm (parMat M - N) := fun M N => by
    have hdecomp : N - 1 = parMat (M - 1) - (parMat M - N) := by
      rw [parMat_sub, parMat_one]; abel
    rw [hdecomp]
    have u1 := qNorm_sub_le (parMat (M - 1)) (parMat M - N)
    have u2 := qNorm_parMat_le (M - 1)
    linarith only [u1, u2]
  have hT_pt : ∀ p : PlaquetteZ4,
      qNorm ((plaquetteHolonomyZ4 T p).1 - 1) ≤
        qNorm ((plaquetteHolonomyZ4 U p).1 - 1) + cFn p :=
    fun p => hmat2 (plaquetteHolonomyZ4 U p).1 (plaquetteHolonomyZ4 T p).1
  obtain ⟨s_du2, hdu2_eq⟩ := summable_qNorm_plaq_sub_one_sq hfin
  have s_prod := (tsum_mul_abs_le_sqrt_tsum_sq s_du2 hc2_sum).2
  have hT_sq_pt : ∀ p : PlaquetteZ4,
      2 * plaquetteDefectZ4 T p ≤
        qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2 +
          2 * (qNorm ((plaquetteHolonomyZ4 U p).1 - 1) * cFn p) + cFn p ^ 2 := fun p => by
    rw [← qNorm_plaq_sub_one_sq T p]
    have h1 := pow_le_pow_left₀ (qNorm_nonneg _) (hT_pt p) 2
    have hr : (qNorm ((plaquetteHolonomyZ4 U p).1 - 1) + cFn p) ^ 2 =
        qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2 +
          2 * (qNorm ((plaquetteHolonomyZ4 U p).1 - 1) * cFn p) + cFn p ^ 2 := by ring
    rwa [hr] at h1
  have s_rhs : Summable (fun p : PlaquetteZ4 =>
      qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2 +
        2 * (qNorm ((plaquetteHolonomyZ4 U p).1 - 1) * cFn p) + cFn p ^ 2) :=
    (s_du2.add (s_prod.1.mul_left 2)).add hc2_sum
  have s_2defT : Summable (fun p : PlaquetteZ4 => 2 * plaquetteDefectZ4 T p) :=
    Summable.of_nonneg_of_le
      (fun p => by rw [← qNorm_plaq_sub_one_sq T p]; positivity)
      hT_sq_pt s_rhs
  have hT_fin : HasFiniteWilsonActionZ4 T := by
    have h := s_2defT.mul_left (1 / 2 : ℝ)
    exact h.congr fun p => by ring
  have hprod_le : (∑' p : PlaquetteZ4, qNorm ((plaquetteHolonomyZ4 U p).1 - 1) * cFn p) ≤
      (4641 / 1000) * (1 / 1000) := by
    calc (∑' p : PlaquetteZ4, qNorm ((plaquetteHolonomyZ4 U p).1 - 1) * cFn p)
        ≤ Real.sqrt (∑' p, qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2) *
            Real.sqrt (∑' p, cFn p ^ 2) := le_trans (le_abs_self _) s_prod.2
      _ ≤ (4641 / 1000) * (1 / 1000) := by
            rw [hdu2_eq]
            exact mul_le_mul hD_sqrt hC_sqrt (Real.sqrt_nonneg _) (by norm_num)
  have h2ST_le : 2 * wilsonDefectActionZ4 T ≤
      2 * wilsonDefectActionZ4 U + 2 * ((4641 / 1000) * (1 / 1000)) + (1 / 1000) ^ 2 := by
    have h1 := s_2defT.tsum_le_tsum hT_sq_pt s_rhs
    rw [tsum_mul_left] at h1
    rw [(s_du2.add (s_prod.1.mul_left 2)).tsum_add hc2_sum,
        s_du2.tsum_add (s_prod.1.mul_left 2), tsum_mul_left, hdu2_eq] at h1
    change 2 * wilsonDefectActionZ4 T ≤ _ at h1
    linarith only [h1, hprod_le, hc2_le]
  have hST_le : wilsonDefectActionZ4 T ≤ 54 / 5 := by linarith only [h2ST_le, hD_sq_le]
  exact ⟨hc2_sum, hC_sqrt, hD_sqrt, hT_fin, hST_le⟩

private noncomputable def tentCutoffZ4 (N : ℕ) (x : SiteZ4) : ℝ :=
  max 0 (min 1 (((2 * (N : ℝ) + 2) - (supNormSiteZ4 x : ℝ)) / ((N : ℝ) + 1)))

private theorem tentCutoffZ4_props (N : ℕ) :
    (∀ x : SiteZ4, 0 ≤ tentCutoffZ4 N x ∧ tentCutoffZ4 N x ≤ 1) ∧
      (∀ x ∈ siteCube (N + 1), tentCutoffZ4 N x = 1) ∧
      (∀ x : SiteZ4, x ∉ siteCube (2 * N + 2) → tentCutoffZ4 N x = 0) ∧
      (∀ (x : SiteZ4) (μ : Fin 4),
        |tentCutoffZ4 N (shiftSiteZ4 x μ) - tentCutoffZ4 N x| ≤ 1 / ((N : ℝ) + 1)) := by
  have hden : 0 < (N : ℝ) + 1 := by positivity
  refine ⟨fun x => ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_siteCube_iff] at hx
    have hxr : (supNormSiteZ4 x : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hx
    have hge1 : 1 ≤ ((2 * (N : ℝ) + 2) - (supNormSiteZ4 x : ℝ)) / ((N : ℝ) + 1) :=
      (one_le_div hden).mpr (by linarith only [hxr])
    unfold tentCutoffZ4
    rw [min_eq_left hge1, max_eq_right (by norm_num)]
  · intro x hx
    rw [mem_siteCube_iff, not_le] at hx
    have hge : 2 * N + 3 ≤ supNormSiteZ4 x := by omega
    have hxr : 2 * (N : ℝ) + 3 ≤ (supNormSiteZ4 x : ℝ) := by exact_mod_cast hge
    have hle0 : ((2 * (N : ℝ) + 2) - (supNormSiteZ4 x : ℝ)) / ((N : ℝ) + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [hxr]) (le_of_lt hden)
    unfold tentCutoffZ4
    rw [min_eq_right (by linarith only [hle0]), max_eq_left hle0]
  · intro x μ
    have hclamp : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
      intro a b
      rw [max_def, max_def, min_def, min_def]
      split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    unfold tentCutoffZ4
    refine le_trans (hclamp _ _) ?_
    have hdiff : ((2 * (N : ℝ) + 2) - (supNormSiteZ4 (shiftSiteZ4 x μ) : ℝ)) / ((N : ℝ) + 1) -
        ((2 * (N : ℝ) + 2) - (supNormSiteZ4 x : ℝ)) / ((N : ℝ) + 1) =
        -((supNormSiteZ4 (shiftSiteZ4 x μ) : ℝ) - (supNormSiteZ4 x : ℝ)) / ((N : ℝ) + 1) := by ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos hden]
    exact div_le_div_of_nonneg_right (abs_supNormSiteZ4_shift_le x μ) (le_of_lt hden)

private theorem card_plaqCube (M : ℕ) : (plaqCube M).card = 6 * (2 * M + 1) ^ 4 := by
  unfold plaqCube siteCube
  rw [Finset.card_map, Finset.card_product, Finset.card_univ,
      Fintype.card_congr fin6EquivAxisPair4.symm, Fintype.card_fin,
      Fintype.card_piFinset_const, Int.card_Icc]
  have hlen : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
  rw [hlen]; ring

/-- Off-diagonal plaquette holonomy bound `‖B‖₂ ≤ 3 / 25` via tent-cutoff Euler–Lagrange testing. -/
theorem torus_perturbation_B_l2_bound {U T : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U)
    (hS : wilsonDefectActionZ4 U ≤ 12 * Real.pi ^ 2 / 11)
    (hT : IsInCartanTorusZ4 T)
    (hIm0 : ∀ e : LinkZ4, su2Im 0 ((T e)⁻¹ * U e) = 0)
    (hd4_sum : Summable (fun e : LinkZ4 => torusLinkDist U T e ^ 4))
    (hd4_le : (∑' e : LinkZ4, torusLinkDist U T e ^ 4) ≤ (1 / 100 : ℝ) ^ 4) :
    Summable (fun p : PlaquetteZ4 => quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1)) ∧
      Real.sqrt (∑' p : PlaquetteZ4, quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1)) ≤
        3 / 25 := by
  obtain ⟨s_eta4, heta4_le⟩ := tsum_plaqEta_fourth_le_384 hd4_sum
  have heta4_num : (∑' p : PlaquetteZ4, plaqEta U T p ^ 4) ≤ (49 / 25000 : ℝ) ^ 2 := by
    calc (∑' p : PlaquetteZ4, plaqEta U T p ^ 4)
        ≤ 384 * (1 / 100 : ℝ) ^ 4 := le_trans heta4_le (mul_le_mul_of_nonneg_left hd4_le (by norm_num))
      _ ≤ (49 / 25000 : ℝ) ^ 2 := by norm_num
  have hC_act := torus_perturbation_C_and_action_bounds hstat.1 hS hT hIm0 hd4_sum hd4_le
  obtain ⟨s_du2, hdu2_eq⟩ := summable_qNorm_plaq_sub_one_sq hstat.1
  have s_eta2_sq : Summable (fun p : PlaquetteZ4 => (plaqEta U T p ^ 2) ^ 2) := by
    simpa [← pow_mul] using s_eta4
  have s_main := (tsum_mul_abs_le_sqrt_tsum_sq s_eta2_sq s_du2).2
  have hmain_le : (3 / 2 : ℝ) *
      (∑' p : PlaquetteZ4, plaqEta U T p ^ 2 * qNorm ((plaquetteHolonomyZ4 U p).1 - 1)) ≤
      (3 / 2 : ℝ) * (49 / 25000) * (4641 / 1000) := by
    have h1 : (∑' p : PlaquetteZ4, plaqEta U T p ^ 2 * qNorm ((plaquetteHolonomyZ4 U p).1 - 1)) ≤
        Real.sqrt (∑' p, (plaqEta U T p ^ 2) ^ 2) *
          Real.sqrt (∑' p, qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2) :=
      le_trans (le_abs_self _) s_main.2
    have hpow22 : (fun p : PlaquetteZ4 => (plaqEta U T p ^ 2) ^ 2) =
        fun p => plaqEta U T p ^ 4 := funext fun _ => by ring
    rw [hpow22, hdu2_eq] at h1
    have hs1 : Real.sqrt (∑' p, plaqEta U T p ^ 4) ≤ 49 / 25000 :=
      le_trans (Real.sqrt_le_sqrt heta4_num) (le_of_eq (Real.sqrt_sq (by norm_num)))
    have hm := mul_le_mul hs1 hC_act.2.2.1 (Real.sqrt_nonneg _) (by norm_num)
    linarith only [h1, hm]
  have hfin_bound : ∀ F : Finset PlaquetteZ4,
      (∑ p ∈ F, quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1)) ≤ (3 / 25 : ℝ) ^ 2 := by
    intro F
    have hhas : Filter.Tendsto (fun S : Finset PlaquetteZ4 =>
        ∑ p ∈ S, qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2) Filter.atTop
        (nhds (∑' p : PlaquetteZ4, qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2)) := s_du2.hasSum
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨S_ε, hS_ε⟩ := hhas (1 / 10 ^ 10 : ℝ) (by positivity)
    let N : ℕ := (F ∪ S_ε).sup (fun p => supNormSiteZ4 p.1.1)
    have hF_sub : F ⊆ plaqCube N := fun p hp =>
      (mem_plaqCube_iff N p).mpr ((mem_siteCube_iff N p.1.1).mpr
        (Finset.le_sup (f := fun q : PlaquetteZ4 => supNormSiteZ4 q.1.1)
          (Finset.mem_union_left S_ε hp)))
    have hSε_sub : S_ε ⊆ plaqCube N := fun p hp =>
      (mem_plaqCube_iff N p).mpr ((mem_siteCube_iff N p.1.1).mpr
        (Finset.le_sup (f := fun q : PlaquetteZ4 => supNormSiteZ4 q.1.1)
          (Finset.mem_union_right F hp)))
    let B_out : Finset PlaquetteZ4 := plaqCube (2 * N + 3)
    have hN_sub_out : plaqCube N ⊆ B_out := fun p hp => by
      rw [mem_plaqCube_iff, mem_siteCube_iff] at hp ⊢; omega
    let χ := tentCutoffZ4 N
    have hχ := tentCutoffZ4_props N
    let Z_N (e : LinkZ4) : Matrix (Fin 2) (Fin 2) ℂ := (χ e.1 : ℂ) • WMat U T e
    have hZ_anti : ∀ e : LinkZ4, (Z_N e)ᴴ = -Z_N e := fun e => by
      dsimp [Z_N]
      simp [(torusLink_factor_bounds e (hT e) (hIm0 e)).1]
    have hZ_supp : ∀ e : LinkZ4, e.1 ∉ siteCube (2 * N + 2) → Z_N e = 0 := fun e he => by
      dsimp [Z_N, χ]; rw [hχ.2.2.1 e.1 he]; simp
    have hpair0 : (∑ p ∈ B_out, plaqPairTerm U Z_N p) = 0 :=
      stationary_link_plaquette_pairing_finset hstat Z_N hZ_anti hZ_supp
    let commErr (p : PlaquetteZ4) : ℝ :=
      (χ (shiftSiteZ4 p.1.1 p.1.2.1) - χ p.1.1) *
        quatMatInner ((U (p.1.1, p.1.2.1)).1 * WMat U T (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) *
          ((U (p.1.1, p.1.2.1))⁻¹).1)
          ((plaquetteHolonomyZ4 U p).1 - 1) -
      (χ (shiftSiteZ4 p.1.1 p.1.2.2) - χ p.1.1) *
        quatMatInner ((U (p.1.1, p.1.2.2)).1 * WMat U T (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) *
          ((U (p.1.1, p.1.2.2))⁻¹).1)
          ((plaquetteHolonomyZ4 U p).1 - 1)
    have hZ_decomp : ∀ p : PlaquetteZ4,
        plaqPairTerm U Z_N p = χ p.1.1 * plaqPairTerm U (WMat U T) p + commErr p := by
      intro p
      unfold plaqPairTerm
      dsimp only [Z_N, commErr]
      simp only [Matrix.smul_mul, Matrix.mul_smul, quatMatInner_smul_left]
      ring
    have hcomm_zero_in : ∀ p ∈ plaqCube N, commErr p = 0 := by
      intro p hp
      have hxN : supNormSiteZ4 p.1.1 ≤ N := (mem_siteCube_iff N p.1.1).mp ((mem_plaqCube_iff N p).mp hp)
      have hsh_in : ∀ α : Fin 4, shiftSiteZ4 p.1.1 α ∈ siteCube (N + 1) := fun α => by
        rw [mem_siteCube_iff]
        have h1 := (abs_le.mp (abs_supNormSiteZ4_shift_le p.1.1 α)).2
        have hxr : (supNormSiteZ4 p.1.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxN
        have hsr : ((supNormSiteZ4 (shiftSiteZ4 p.1.1 α) : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
          linarith only [h1, hxr]
        exact_mod_cast hsr
      have hx1 : p.1.1 ∈ siteCube (N + 1) := (mem_siteCube_iff _ _).mpr (by omega)
      dsimp [commErr, χ]
      rw [hχ.2.1 _ (hsh_in _), hχ.2.1 _ (hsh_in _), hχ.2.1 _ hx1]
      ring
    have hcomm_abs : ∀ p : PlaquetteZ4,
        |commErr p| ≤ (1 / ((N : ℝ) + 1)) *
          (plaqEta U T p * qNorm ((plaquetteHolonomyZ4 U p).1 - 1)) := by
      intro p
      dsimp [commErr]
      have l1 := hχ.2.2.2 p.1.1 p.1.2.1
      have l2 := hχ.2.2.2 p.1.1 p.1.2.2
      have hn1 : qNorm ((U (p.1.1, p.1.2.1)).1 * WMat U T (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) *
          ((U (p.1.1, p.1.2.1))⁻¹).1) =
          qNorm (WMat U T (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)) := by
        rw [Matrix.mul_assoc, qNorm_mul_left_unitary, qNorm_mul_right_unitary]
      have cs1 : |quatMatInner
          ((U (p.1.1, p.1.2.1)).1 * WMat U T (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) *
            ((U (p.1.1, p.1.2.1))⁻¹).1)
          ((plaquetteHolonomyZ4 U p).1 - 1)| ≤
          qNorm (WMat U T (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)) *
          qNorm ((plaquetteHolonomyZ4 U p).1 - 1) := by
        rw [← hn1]; exact quatMatInner_le_sqrt_mul _ _
      have hn2 : qNorm ((U (p.1.1, p.1.2.2)).1 * WMat U T (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) *
          ((U (p.1.1, p.1.2.2))⁻¹).1) =
          qNorm (WMat U T (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)) := by
        rw [Matrix.mul_assoc, qNorm_mul_left_unitary, qNorm_mul_right_unitary]
      have cs2 : |quatMatInner
          ((U (p.1.1, p.1.2.2)).1 * WMat U T (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) *
            ((U (p.1.1, p.1.2.2))⁻¹).1)
          ((plaquetteHolonomyZ4 U p).1 - 1)| ≤
          qNorm (WMat U T (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)) *
          qNorm ((plaquetteHolonomyZ4 U p).1 - 1) := by
        rw [← hn2]; exact quatMatInner_le_sqrt_mul _ _
      have w2 := (torusLink_factor_bounds (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) (hT _) (hIm0 _)).2.1
      have w3 := (torusLink_factor_bounds (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) (hT _) (hIm0 _)).2.1
      have t1 : |(χ (shiftSiteZ4 p.1.1 p.1.2.1) - χ p.1.1) *
          quatMatInner ((U (p.1.1, p.1.2.1)).1 * WMat U T (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) *
            ((U (p.1.1, p.1.2.1))⁻¹).1)
            ((plaquetteHolonomyZ4 U p).1 - 1)| ≤
          (1 / ((N : ℝ) + 1)) *
            (torusLinkDist U T (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) *
              qNorm ((plaquetteHolonomyZ4 U p).1 - 1)) := by
        rw [abs_mul]
        exact mul_le_mul l1
          (le_trans cs1 (mul_le_mul_of_nonneg_right w2 (qNorm_nonneg _)))
          (abs_nonneg _) (by positivity)
      have t2 : |(χ (shiftSiteZ4 p.1.1 p.1.2.2) - χ p.1.1) *
          quatMatInner ((U (p.1.1, p.1.2.2)).1 * WMat U T (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) *
            ((U (p.1.1, p.1.2.2))⁻¹).1)
            ((plaquetteHolonomyZ4 U p).1 - 1)| ≤
          (1 / ((N : ℝ) + 1)) *
            (torusLinkDist U T (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) *
              qNorm ((plaquetteHolonomyZ4 U p).1 - 1)) := by
        rw [abs_mul]
        exact mul_le_mul l2
          (le_trans cs2 (mul_le_mul_of_nonneg_right w3 (qNorm_nonneg _)))
          (abs_nonneg _) (by positivity)
      have htri := abs_sub
        ((χ (shiftSiteZ4 p.1.1 p.1.2.1) - χ p.1.1) *
          quatMatInner ((U (p.1.1, p.1.2.1)).1 * WMat U T (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) *
            ((U (p.1.1, p.1.2.1))⁻¹).1)
            ((plaquetteHolonomyZ4 U p).1 - 1))
        ((χ (shiftSiteZ4 p.1.1 p.1.2.2) - χ p.1.1) *
          quatMatInner ((U (p.1.1, p.1.2.2)).1 * WMat U T (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) *
            ((U (p.1.1, p.1.2.2))⁻¹).1)
            ((plaquetteHolonomyZ4 U p).1 - 1))
      have hd1 := torusLinkDist_nonneg U T (p.1.1, p.1.2.1)
      have hd4 := torusLinkDist_nonneg U T (p.1.1, p.1.2.2)
      have hq := qNorm_nonneg ((plaquetteHolonomyZ4 U p).1 - 1)
      have hinv_nn : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
      have hle_eta : torusLinkDist U T (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) +
          torusLinkDist U T (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) ≤ plaqEta U T p := by
        unfold plaqEta; linarith only [hd1, hd4]
      have hmul_eta := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hle_eta hq) hinv_nn
      linarith only [htri, t1, t2, hmul_eta]
    have hpt_out : ∀ p : PlaquetteZ4,
        χ p.1.1 * quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1) ≤
          plaqPairTerm U Z_N p + |commErr p| +
            (3 / 2 : ℝ) * (plaqEta U T p ^ 2 * qNorm ((plaquetteHolonomyZ4 U p).1 - 1)) := by
      intro p
      have hp := (torus_perturbation_plaquette_pointwise hT hIm0 p).2
      have hχ0 := (hχ.1 p.1.1).1
      have hχ1 := (hχ.1 p.1.1).2
      have hm := mul_le_mul_of_nonneg_left hp hχ0
      have hzd := hZ_decomp p
      have hprod_nn : 0 ≤ plaqEta U T p ^ 2 * qNorm ((plaquetteHolonomyZ4 U p).1 - 1) :=
        mul_nonneg (sq_nonneg _) (qNorm_nonneg _)
      have hχ_prod := mul_le_mul_of_nonneg_right hχ1
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hprod_nn)
      have habs := neg_le_abs (commErr p)
      linarith only [hm, hzd, hχ_prod, habs]
    have hsum_out := Finset.sum_le_sum fun p (_ : p ∈ B_out) => hpt_out p
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hpair0, zero_add] at hsum_out
    have hF_le_N : (∑ p ∈ F, quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1)) ≤
        ∑ p ∈ B_out, χ p.1.1 * quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1) := by
      calc (∑ p ∈ F, quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1))
          ≤ ∑ p ∈ plaqCube N, quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ => quatMatNormSq_nonneg _
        _ = ∑ p ∈ plaqCube N, χ p.1.1 * quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1) :=
            Finset.sum_congr rfl fun p hp => by
              have hxN := (mem_siteCube_iff N p.1.1).mp ((mem_plaqCube_iff N p).mp hp)
              dsimp [χ]; rw [hχ.2.1 p.1.1 ((mem_siteCube_iff (N + 1) p.1.1).mpr (by omega)), one_mul]
        _ ≤ ∑ p ∈ B_out, χ p.1.1 * quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hN_sub_out fun p _ _ =>
              mul_nonneg (hχ.1 p.1.1).1 (quatMatNormSq_nonneg _)
    let S_ann : Finset PlaquetteZ4 := B_out \ plaqCube N
    have hcomm_sum_eq : (∑ p ∈ B_out, |commErr p|) = ∑ p ∈ S_ann, |commErr p| := by
      have hs := Finset.sum_sdiff hN_sub_out (f := fun p => |commErr p|)
      have hz : (∑ p ∈ plaqCube N, |commErr p|) = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [hcomm_zero_in p hp, abs_zero]
      linarith only [hs, hz]
    have hann_le : (∑ p ∈ S_ann, |commErr p|) ≤ 1 / 2000 := by
      have h1 : (∑ p ∈ S_ann, |commErr p|) ≤
          (1 / ((N : ℝ) + 1)) * ∑ p ∈ S_ann, plaqEta U T p * qNorm ((plaquetteHolonomyZ4 U p).1 - 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun p _ => hcomm_abs p
      have hdisj : Disjoint S_ann (plaqCube N) := Finset.sdiff_disjoint
      have htail_du2 : (∑ p ∈ S_ann, qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2) ≤ 1 / 10 ^ 10 := by
        have hd := hS_ε (plaqCube N) hSε_sub
        rw [Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (s_du2.sum_le_tsum _ fun _ _ => sq_nonneg _))] at hd
        have hu := s_du2.sum_le_tsum (S_ann ∪ plaqCube N) fun _ _ => sq_nonneg _
        rw [Finset.sum_union hdisj] at hu
        linarith only [hd, hu]
      have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq S_ann
        (fun p => plaqEta U T p) (fun p => qNorm ((plaquetteHolonomyZ4 U p).1 - 1))
      have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq S_ann
        (fun _ => (1 : ℝ)) (fun p => plaqEta U T p ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs2
      have hpow22 : (∑ p ∈ S_ann, (plaqEta U T p ^ 2) ^ 2) ≤ (49 / 25000 : ℝ) ^ 2 := by
        have heq : (∑ p ∈ S_ann, (plaqEta U T p ^ 2) ^ 2) = ∑ p ∈ S_ann, plaqEta U T p ^ 4 :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]
        exact le_trans (s_eta4.sum_le_tsum S_ann fun _ _ => by positivity) heta4_num
      have hcard_le : (S_ann.card : ℝ) ≤ 14406 * ((N : ℝ) + 1) ^ 4 := by
        have hc1 : S_ann.card ≤ B_out.card := Finset.card_le_card Finset.sdiff_subset
        have hc2 : B_out.card = 6 * (4 * N + 7) ^ 4 := by
          dsimp [B_out]; rw [card_plaqCube]; ring_nf
        have hc3 : 4 * N + 7 ≤ 7 * (N + 1) := by omega
        have hc4 : B_out.card ≤ 6 * (7 * (N + 1)) ^ 4 := by
          rw [hc2]; exact Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hc3 4)
        have hc5 : (S_ann.card : ℝ) ≤ ((6 * (7 * (N + 1)) ^ 4 : ℕ) : ℝ) := by
          exact_mod_cast le_trans hc1 hc4
        push_cast at hc5
        have hr : (6 : ℝ) * (7 * ((N : ℝ) + 1)) ^ 4 = 14406 * ((N : ℝ) + 1) ^ 4 := by ring
        rwa [hr] at hc5
      let A : ℝ := (1 / ((N : ℝ) + 1)) *
        ∑ p ∈ S_ann, plaqEta U T p * qNorm ((plaquetteHolonomyZ4 U p).1 - 1)
      have hA4 : A ^ 4 ≤ (1 / 2000 : ℝ) ^ 4 := by
        have hden_pos : 0 < ((N : ℝ) + 1) ^ 4 := by positivity
        have hsum_sq := pow_le_pow_left₀ (by positivity) hcs1 2
        have h4 : (∑ p ∈ S_ann, plaqEta U T p * qNorm ((plaquetteHolonomyZ4 U p).1 - 1)) ^ 4 ≤
            (S_ann.card : ℝ) * (49 / 25000 : ℝ) ^ 2 * (1 / 10 ^ 10 : ℝ) ^ 2 := by
          have m1 : (∑ p ∈ S_ann, plaqEta U T p ^ 2) ^ 2 ≤ (S_ann.card : ℝ) * (49 / 25000 : ℝ) ^ 2 :=
            le_trans hcs2 (mul_le_mul_of_nonneg_left hpow22 (Nat.cast_nonneg _))
          have m2 : (∑ p ∈ S_ann, qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2) ^ 2 ≤ (1 / 10 ^ 10 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) htail_du2 2
          calc (∑ p ∈ S_ann, plaqEta U T p * qNorm ((plaquetteHolonomyZ4 U p).1 - 1)) ^ 4
              = ((∑ p ∈ S_ann, plaqEta U T p * qNorm ((plaquetteHolonomyZ4 U p).1 - 1)) ^ 2) ^ 2 := by ring
            _ ≤ ((∑ p ∈ S_ann, plaqEta U T p ^ 2) *
                  (∑ p ∈ S_ann, qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2)) ^ 2 := hsum_sq
            _ = (∑ p ∈ S_ann, plaqEta U T p ^ 2) ^ 2 *
                  (∑ p ∈ S_ann, qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2) ^ 2 := by ring
            _ ≤ ((S_ann.card : ℝ) * (49 / 25000 : ℝ) ^ 2) * (1 / 10 ^ 10 : ℝ) ^ 2 :=
                  mul_le_mul m1 m2 (sq_nonneg _) (by positivity)
            _ = (S_ann.card : ℝ) * (49 / 25000 : ℝ) ^ 2 * (1 / 10 ^ 10 : ℝ) ^ 2 := by ring
        calc A ^ 4
            = (1 / ((N : ℝ) + 1) ^ 4) *
                (∑ p ∈ S_ann, plaqEta U T p * qNorm ((plaquetteHolonomyZ4 U p).1 - 1)) ^ 4 := by
                dsimp [A]; rw [mul_pow, one_div_pow]
          _ ≤ (1 / ((N : ℝ) + 1) ^ 4) *
                ((14406 * ((N : ℝ) + 1) ^ 4) * (49 / 25000 : ℝ) ^ 2 * (1 / 10 ^ 10 : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (le_trans h4 (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hcard_le (by norm_num)) (by norm_num)))
                  (by positivity)
          _ = 14406 * (49 / 25000 : ℝ) ^ 2 * (1 / 10 ^ 10 : ℝ) ^ 2 := by
                field_simp [ne_of_gt hden_pos]
          _ ≤ (1 / 2000 : ℝ) ^ 4 := by norm_num
      have hA_le : A ≤ 1 / 2000 := by
        by_contra hgt; rw [not_le] at hgt
        have hlt4 : (1 / 2000 : ℝ) ^ 4 < A ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by decide)
        linarith only [hA4, hlt4]
      exact le_trans h1 hA_le
    have hmain_fin : (∑ p ∈ B_out,
        (3 / 2 : ℝ) * (plaqEta U T p ^ 2 * qNorm ((plaquetteHolonomyZ4 U p).1 - 1))) ≤
        (3 / 2 : ℝ) * (49 / 25000) * (4641 / 1000) := by
      rw [← Finset.mul_sum]
      refine le_trans (mul_le_mul_of_nonneg_left
        (s_main.1.sum_le_tsum B_out fun _ _ => mul_nonneg (sq_nonneg _) (qNorm_nonneg _))
        (by norm_num)) hmain_le
    rw [hcomm_sum_eq] at hsum_out
    have hnum_b : (1 / 2000 : ℝ) + (3 / 2 : ℝ) * (49 / 25000) * (4641 / 1000) ≤ (3 / 25 : ℝ) ^ 2 := by
      norm_num
    linarith only [hF_le_N, hsum_out, hann_le, hmain_fin, hnum_b]
  have s_B2 : Summable (fun p : PlaquetteZ4 => quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1)) :=
    summable_of_sum_le (fun _ => quatMatNormSq_nonneg _) hfin_bound
  have htsum_B2 : (∑' p : PlaquetteZ4, quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1)) ≤
      (3 / 25 : ℝ) ^ 2 := s_B2.tsum_le_of_sum_le hfin_bound
  refine ⟨s_B2, ?_⟩
  calc Real.sqrt (∑' p : PlaquetteZ4, quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1))
      ≤ Real.sqrt ((3 / 25 : ℝ) ^ 2) := Real.sqrt_le_sqrt htsum_B2
    _ = 3 / 25 := Real.sqrt_sq (by norm_num)

/-- Approximate Cartan stationarity residual bound `‖(I - P)(sin θ)‖₂ ≤ 1 / 100` via the
4D Loomis–Whitney Coulomb primitive `coulomb_primitive_closed_plaqZ4`. -/
theorem torus_perturbation_closedProj_sin_bound {U T : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U)
    (hS : wilsonDefectActionZ4 U ≤ 12 * Real.pi ^ 2 / 11)
    (hT : IsInCartanTorusZ4 T)
    (hIm0 : ∀ e : LinkZ4, su2Im 0 ((T e)⁻¹ * U e) = 0)
    (hd4_sum : Summable (fun e : LinkZ4 => torusLinkDist U T e ^ 4))
    (hd4_le : (∑' e : LinkZ4, torusLinkDist U T e ^ 4) ≤ (1 / 100 : ℝ) ^ 4) :
    Real.sqrt (∑' p : PlaquetteZ4,
      closedProjOperatorPlaqZ4 (fun q => Real.sin (cartanPlaqAngleZ4 T q)) p ^ 2) ≤ 1 / 100 := by
  have hC_act := torus_perturbation_C_and_action_bounds hstat.1 hS hT hIm0 hd4_sum hd4_le
  have hB := torus_perturbation_B_l2_bound hstat hS hT hIm0 hd4_sum hd4_le
  obtain ⟨s_du2, hdu2_eq⟩ := summable_qNorm_plaq_sub_one_sq hstat.1
  let θ : PlaquetteZ4 → ℝ := cartanPlaqAngleZ4 T
  let g : PlaquetteZ4 → ℝ := closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q))
  have hsin_l2 : Summable (fun q : PlaquetteZ4 => Real.sin (θ q) ^ 2) :=
    (summable_sq_cartanPlaqAngleZ4 hT hC_act.2.2.2.1).2.2
  have hg_l2 : Summable (fun p : PlaquetteZ4 => g p ^ 2) :=
    summable_sq_closedProjOperatorPlaqZ4 hsin_l2
  have hd2_g : ∀ c : Cube3Z4, d2Z4 g c = 0 := d2Z4_closedProjOperatorPlaqZ4 hsin_l2
  let G : ℝ := Real.sqrt (∑' p : PlaquetteZ4, g p ^ 2)
  change G ≤ 1 / 100
  by_contra hgt
  rw [not_le] at hgt
  have hG_pos : 0 < G := by linarith only [hgt]
  have hg2_nn : 0 ≤ ∑' p : PlaquetteZ4, g p ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hd_pt_le : ∀ e : LinkZ4, torusLinkDist U T e ≤ 1 / 100 := fun e => by
    have h1 : torusLinkDist U T e ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by
      have hs := hd4_sum.sum_le_tsum ({e} : Finset LinkZ4) fun _ _ => by positivity
      simpa using le_trans hs hd4_le
    by_contra hlt; rw [not_le] at hlt
    have h2 : (1 / 100 : ℝ) ^ 4 < torusLinkDist U T e ^ 4 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by decide)
    linarith only [h1, h2]
  obtain ⟨r_ε, hr_pos, hr_spec⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (tendsto_tsum_sq_eps_convGreenEpsPlaqZ4_zero hg_l2)
      (((1 / 1000) * G) ^ 2) (by positivity)
  let ε : ℝ := r_ε / 2
  have hε : 0 < ε := half_pos hr_pos
  have heps_small : (∑' p : PlaquetteZ4, (ε * convGreenEpsPlaqZ4 ε g p) ^ 2) <
      ((1 / 1000) * G) ^ 2 := by
    have hd := hr_spec hε (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; dsimp [ε]; linarith only [hr_pos])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)] at hd
    exact hd
  have hprim := coulomb_primitive_closed_plaqZ4 hg_l2 hd2_g hε
  let u : PlaquetteZ4 → ℝ := convGreenEpsPlaqZ4 ε g
  let a : LinkZ4 → ℝ := d1StarZ4 u
  have ha_l2 : Summable (fun e : LinkZ4 => a e ^ 2) := hprim.1
  have hd1_eq : ∀ p : PlaquetteZ4, g p - d1Z4 a p = ε * u p := hprim.2.1
  have hd1_l2_le : (∑' p : PlaquetteZ4, d1Z4 a p ^ 2) ≤ G ^ 2 := by
    dsimp [G]; rw [Real.sq_sqrt hg2_nn]; exact hprim.2.2.1
  have ha4_sum : Summable (fun e : LinkZ4 => a e ^ 4) := hprim.2.2.2.1
  have ha4_le : (∑' e : LinkZ4, a e ^ 4) ≤ (3 / 4 : ℝ) ^ 4 * G ^ 4 := by
    have h2 : G ^ 2 = ∑' p : PlaquetteZ4, g p ^ 2 := Real.sq_sqrt hg2_nn
    have h4 : (∑' p : PlaquetteZ4, g p ^ 2) ^ 2 = G ^ 4 := by rw [← h2]; ring
    rw [← h4]; exact hprim.2.2.2.2
  have hsu2_sub_one : ∀ M : SUN 2,
      quatMatInner (su2Gen 0) (M.1 - 1) = su2Im 0 M := quatMatInner_su2Gen0_eq_su2Im0
  let σ (p : PlaquetteZ4) : ℝ := su2Im 0 (plaquetteHolonomyZ4 U p)
  have hσ_pt : ∀ p : PlaquetteZ4, |σ p| ≤ qNorm ((plaquetteHolonomyZ4 U p).1 - 1) := fun p => by
    dsimp [σ]
    rw [← hsu2_sub_one (plaquetteHolonomyZ4 U p)]
    have hcs : |quatMatInner (su2Gen 0) ((plaquetteHolonomyZ4 U p).1 - 1)| ≤
        qNorm (su2Gen 0) * qNorm ((plaquetteHolonomyZ4 U p).1 - 1) :=
      quatMatInner_le_sqrt_mul (su2Gen 0) ((plaquetteHolonomyZ4 U p).1 - 1)
    rw [su2Gen0_props.2.2.2.2, one_mul] at hcs
    exact hcs
  have hσ_l2 : Summable (fun p : PlaquetteZ4 => σ p ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun p => by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hσ_pt p) 2
        rwa [sq_abs] at h) s_du2
  have hds_l2 : Summable (fun e : LinkZ4 => d1StarZ4 σ e ^ 2) :=
    summable_sq_d1StarZ4_of_l2 hσ_l2
  let crossTerm (p : PlaquetteZ4) : ℝ :=
    |a (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)| * torusLinkDist U T (p.1.1, p.1.2.1) +
      |a (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)| * torusLinkDist U T (p.1.1, p.1.2.2)
  have hcross_l2 : Summable (fun p : PlaquetteZ4 => crossTerm p ^ 2) ∧
      Real.sqrt (∑' p : PlaquetteZ4, crossTerm p ^ 2) ≤ (19 / 1000 : ℝ) * G := by
    obtain ⟨_, sa2, sa3, _, _, ha23⟩ :=
      plaq_link_incidence_tsum (f := fun e => a e ^ 4) (fun _ => by positivity) ha4_sum
    obtain ⟨sd1, _, _, sd4, hd14, _⟩ :=
      plaq_link_incidence_tsum (f := fun e => torusLinkDist U T e ^ 4) (fun _ => by positivity) hd4_sum
    have sa2_sq : Summable (fun p : PlaquetteZ4 => (a (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) ^ 2) ^ 2) := by
      simpa [← pow_mul] using sa2
    have sd1_sq : Summable (fun p : PlaquetteZ4 => (torusLinkDist U T (p.1.1, p.1.2.1) ^ 2) ^ 2) := by
      simpa [← pow_mul] using sd1
    have sa3_sq : Summable (fun p : PlaquetteZ4 => (a (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) ^ 2) ^ 2) := by
      simpa [← pow_mul] using sa3
    have sd4_sq : Summable (fun p : PlaquetteZ4 => (torusLinkDist U T (p.1.1, p.1.2.2) ^ 2) ^ 2) := by
      simpa [← pow_mul] using sd4
    have cs1 := (tsum_mul_abs_le_sqrt_tsum_sq sa2_sq sd1_sq).2
    have cs2 := (tsum_mul_abs_le_sqrt_tsum_sq sa3_sq sd4_sq).2
    have hpt_cr : ∀ p : PlaquetteZ4, crossTerm p ^ 2 ≤
        2 * (a (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) ^ 2 * torusLinkDist U T (p.1.1, p.1.2.1) ^ 2 +
          a (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) ^ 2 * torusLinkDist U T (p.1.1, p.1.2.2) ^ 2) := by
      intro p; dsimp [crossTerm]
      have u1 : |a (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)| ^ 2 =
          a (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) ^ 2 := sq_abs _
      have u2 : |a (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)| ^ 2 =
          a (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) ^ 2 := sq_abs _
      have hsq0 := sq_nonneg
        (|a (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)| * torusLinkDist U T (p.1.1, p.1.2.1) -
         |a (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)| * torusLinkDist U T (p.1.1, p.1.2.2))
      nlinarith only [u1, u2, hsq0]
    have s_dom_cr := (cs1.1.add cs2.1).mul_left 2
    have s_cr2 : Summable (fun p : PlaquetteZ4 => crossTerm p ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt_cr s_dom_cr
    refine ⟨s_cr2, ?_⟩
    have hpow_rw : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
    simp_rw [hpow_rw] at cs1 cs2
    have hcs_2d : ∀ x1 x2 y1 y2 : ℝ, 0 ≤ x1 → 0 ≤ x2 → 0 ≤ y1 → 0 ≤ y2 →
        Real.sqrt x1 * Real.sqrt y1 + Real.sqrt x2 * Real.sqrt y2 ≤
          Real.sqrt (x1 + x2) * Real.sqrt (y1 + y2) := by
      intro x1 x2 y1 y2 px1 px2 py1 py2
      rw [← Real.sqrt_mul px1, ← Real.sqrt_mul px2, ← Real.sqrt_mul (add_nonneg px1 px2)]
      have hsq_le : (Real.sqrt (x1 * y1) + Real.sqrt (x2 * y2)) ^ 2 ≤ (x1 + x2) * (y1 + y2) := by
        have r1 := Real.sq_sqrt (mul_nonneg px1 py1)
        have r2 := Real.sq_sqrt (mul_nonneg px2 py2)
        have r12 : 2 * (Real.sqrt (x1 * y1) * Real.sqrt (x2 * y2)) ≤ x1 * y2 + x2 * y1 := by
          have hsub := sq_nonneg (Real.sqrt (x1 * y2) - Real.sqrt (x2 * y1))
          have s1 := Real.sq_sqrt (mul_nonneg px1 py2)
          have s2 := Real.sq_sqrt (mul_nonneg px2 py1)
          have s3 : Real.sqrt (x1 * y2) * Real.sqrt (x2 * y1) =
              Real.sqrt (x1 * y1) * Real.sqrt (x2 * y2) := by
            rw [← Real.sqrt_mul (mul_nonneg px1 py2), ← Real.sqrt_mul (mul_nonneg px1 py1)]
            congr 1; ring
          nlinarith only [hsub, s1, s2, s3]
        nlinarith only [r1, r2, r12]
      calc Real.sqrt (x1 * y1) + Real.sqrt (x2 * y2)
          = Real.sqrt ((Real.sqrt (x1 * y1) + Real.sqrt (x2 * y2)) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((x1 + x2) * (y1 + y2)) := Real.sqrt_le_sqrt hsq_le
    have hsum_cr : (∑' p : PlaquetteZ4, crossTerm p ^ 2) ≤ ((19 / 1000 : ℝ) * G) ^ 2 := by
      have h1 := s_cr2.tsum_le_tsum hpt_cr s_dom_cr
      rw [tsum_mul_left, cs1.1.tsum_add cs2.1] at h1
      have b1 := le_trans (le_abs_self _) cs1.2
      have b2 := le_trans (le_abs_self _) cs2.2
      let X1 : ℝ := ∑' p : PlaquetteZ4, a (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) ^ 4
      let X2 : ℝ := ∑' p : PlaquetteZ4, a (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) ^ 4
      let Y1 : ℝ := ∑' p : PlaquetteZ4, torusLinkDist U T (p.1.1, p.1.2.1) ^ 4
      let Y2 : ℝ := ∑' p : PlaquetteZ4, torusLinkDist U T (p.1.1, p.1.2.2) ^ 4
      have pX1 : 0 ≤ X1 := tsum_nonneg fun p => by positivity
      have pX2 : 0 ≤ X2 := tsum_nonneg fun p => by positivity
      have pY1 : 0 ≤ Y1 := tsum_nonneg fun p => by positivity
      have pY2 : 0 ≤ Y2 := tsum_nonneg fun p => by positivity
      have b12 := hcs_2d X1 X2 Y1 Y2 pX1 pX2 pY1 pY2
      dsimp [X1, X2, Y1, Y2] at b12
      rw [ha23, hd14] at b12
      have hrootA : Real.sqrt (3 * ∑' e : LinkZ4, a e ^ 4) ≤
          Real.sqrt (3 * ((3 / 4 : ℝ) ^ 4 * G ^ 4)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha4_le (by norm_num))
      have hrootD : Real.sqrt (3 * ∑' e : LinkZ4, torusLinkDist U T e ^ 4) ≤
          Real.sqrt (3 * (1 / 100 : ℝ) ^ 4) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd4_le (by norm_num))
      have hprodAD : Real.sqrt (3 * ((3 / 4 : ℝ) ^ 4 * G ^ 4)) * Real.sqrt (3 * (1 / 100 : ℝ) ^ 4) =
          (27 / 160000 : ℝ) * G ^ 2 := by
        rw [← Real.sqrt_mul (by positivity)]
        have hrw : (3 * ((3 / 4 : ℝ) ^ 4 * G ^ 4)) * (3 * (1 / 100 : ℝ) ^ 4) =
            ((27 / 160000 : ℝ) * G ^ 2) ^ 2 := by ring
        rw [hrw, Real.sqrt_sq (by positivity)]
      have hcomb : (∑' (p : PlaquetteZ4), a (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) ^ 2 *
            torusLinkDist U T (p.1.1, p.1.2.1) ^ 2) +
          (∑' (p : PlaquetteZ4), a (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) ^ 2 *
            torusLinkDist U T (p.1.1, p.1.2.2) ^ 2) ≤ (27 / 160000 : ℝ) * G ^ 2 := by
        calc _ ≤ Real.sqrt (3 * ∑' e, a e ^ 4) * Real.sqrt (3 * ∑' e, torusLinkDist U T e ^ 4) :=
              by linarith only [b1, b2, b12]
          _ ≤ Real.sqrt (3 * ((3 / 4 : ℝ) ^ 4 * G ^ 4)) * Real.sqrt (3 * (1 / 100 : ℝ) ^ 4) :=
              mul_le_mul hrootA hrootD (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = (27 / 160000 : ℝ) * G ^ 2 := hprodAD
      calc (∑' p : PlaquetteZ4, crossTerm p ^ 2)
          ≤ 2 * ((27 / 160000 : ℝ) * G ^ 2) := by linarith only [h1, hcomb]
        _ ≤ ((19 / 1000 : ℝ) * G) ^ 2 := by
            have hG2_nn : 0 ≤ G ^ 2 := sq_nonneg G
            nlinarith only [hG2_nn]
    calc Real.sqrt (∑' p : PlaquetteZ4, crossTerm p ^ 2)
        ≤ Real.sqrt (((19 / 1000 : ℝ) * G) ^ 2) := Real.sqrt_le_sqrt hsum_cr
      _ = (19 / 1000 : ℝ) * G := Real.sqrt_sq (by positivity)
  have hconj_eq : ∀ Q : SUN 2,
      Q.1 * su2Gen 0 * ((Q⁻¹).1) = su2Gen 0 + conjSu2Gen0Err Q := fun Q => by
    unfold conjSu2Gen0Err
    change Q.1 * su2Gen 0 * (Q.1)ᴴ = su2Gen 0 + (Q.1 * su2Gen 0 * (Q.1)ᴴ - su2Gen 0)
    exact (add_sub_cancel (su2Gen 0) _).symm
  have hK_uniform : ∀ K : ℕ,
      |∑' p : PlaquetteZ4, d1Z4 (fun e => if e.1 ∈ siteCube K then a e else 0) p * σ p| ≤
        (7 / 1000 : ℝ) * G := by
    intro K
    let a_K (e : LinkZ4) : ℝ := if e.1 ∈ siteCube K then a e else 0
    let Z_K (e : LinkZ4) : Matrix (Fin 2) (Fin 2) ℂ := (a_K e : ℂ) • su2Gen 0
    have hZK_anti : ∀ e : LinkZ4, (Z_K e)ᴴ = -Z_K e := fun e => by
      dsimp [Z_K]; simp [su2Gen0_props.1]
    have hZK_supp : ∀ e : LinkZ4, e.1 ∉ siteCube K → Z_K e = 0 := fun e he => by
      dsimp [Z_K, a_K]; simp [he]
    have hpair0 := stationary_link_plaquette_pairing_finset hstat Z_K hZK_anti hZK_supp
    have haK_zero_out : ∀ p : PlaquetteZ4, p ∉ plaqCube (K + 1) → d1Z4 a_K p = 0 := by
      intro p hp
      rw [mem_plaqCube_iff, mem_siteCube_iff, not_le] at hp
      have hnot0 : p.1.1 ∉ siteCube K := by rw [mem_siteCube_iff]; omega
      have hnot_sh : ∀ α : Fin 4, shiftSiteZ4 p.1.1 α ∉ siteCube K := fun α hmem => by
        rw [mem_siteCube_iff] at hmem
        have h1 := (abs_le.mp (abs_supNormSiteZ4_shift_le p.1.1 α)).1
        have hsr : ((supNormSiteZ4 (shiftSiteZ4 p.1.1 α) : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmem
        have hxr : (supNormSiteZ4 p.1.1 : ℝ) ≤ (K : ℝ) + 1 := by linarith only [h1, hsr]
        have hxle : supNormSiteZ4 p.1.1 ≤ K + 1 := by exact_mod_cast hxr
        omega
      rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
      unfold d1Z4
      dsimp only [a_K] at *
      simp [hnot0, hnot_sh μ, hnot_sh ν]
    have htsum_eq_fin : (∑' p : PlaquetteZ4, d1Z4 a_K p * σ p) =
        ∑ p ∈ plaqCube (K + 1), d1Z4 a_K p * σ p :=
      tsum_eq_sum fun p hp => by rw [haK_zero_out p hp, zero_mul]
    have herr_pt : ∀ p : PlaquetteZ4,
        |plaqPairTerm U Z_K p - d1Z4 a_K p * σ p| ≤
          crossTerm p * ((1 / 50 : ℝ) * qNorm ((plaquetteHolonomyZ4 U p).1 - 1) +
            2 * qNorm (perpMat (plaquetteHolonomyZ4 U p).1)) := by
      intro p
      let Pp := plaquetteHolonomyZ4 U p
      let e₁ : LinkZ4 := (p.1.1, p.1.2.1)
      let e₂ : LinkZ4 := (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)
      let e₃ : LinkZ4 := (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)
      let e₄ : LinkZ4 := (p.1.1, p.1.2.2)
      have hpair_eval : plaqPairTerm U Z_K p - d1Z4 a_K p * σ p =
          a_K e₂ * quatMatInner (conjSu2Gen0Err (U e₁)) (Pp.1 - 1) -
            a_K e₃ * quatMatInner (conjSu2Gen0Err (U e₄)) (Pp.1 - 1) := by
        rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
        unfold plaqPairTerm d1Z4
        dsimp only [Z_K, σ, Pp, e₁, e₂, e₃, e₄]
        simp only [Matrix.smul_mul, Matrix.mul_smul, quatMatInner_smul_left]
        rw [hconj_eq (U (x, μ)), hconj_eq (U (x, ν)),
            quatMatInner_add_left, quatMatInner_add_left,
            hsu2_sub_one (plaquetteHolonomyZ4 U ⟨(x, μ, ν), hlt⟩)]
        ring
      rw [hpair_eval]
      have hsingle_err : ∀ e : LinkZ4,
          |quatMatInner (conjSu2Gen0Err (U e)) (Pp.1 - 1)| ≤
            torusLinkDist U T e *
              ((1 / 50 : ℝ) * qNorm (Pp.1 - 1) + 2 * qNorm (perpMat Pp.1)) := by
        intro e
        have he_perp := (torusLink_factor_bounds e (hT e) (hIm0 e)).2.2.1
        have hcb := conjSu2Gen0Err_bounds (U e)
        have hsplit : quatMatInner (conjSu2Gen0Err (U e)) (Pp.1 - 1) =
            quatMatInner (parMat (conjSu2Gen0Err (U e))) (parMat (Pp.1 - 1)) +
              quatMatInner (perpMat (conjSu2Gen0Err (U e))) (perpMat Pp.1) := by
          conv_lhs => rw [← parMat_add_perpMat (conjSu2Gen0Err (U e))]
          rw [quatMatInner_add_left, quatMatInner_parMat_left, quatMatInner_perpMat_left,
              perpMat_sub, perpMat_one, sub_zero]
        rw [hsplit]
        have b1 := quatMatInner_le_sqrt_mul (parMat (conjSu2Gen0Err (U e))) (parMat (Pp.1 - 1))
        have b2 := quatMatInner_le_sqrt_mul (perpMat (conjSu2Gen0Err (U e))) (perpMat Pp.1)
        have hpar_le : qNorm (parMat (conjSu2Gen0Err (U e))) ≤ (1 / 50 : ℝ) * torusLinkDist U T e := by
          rw [hcb.1]
          have hsq_le : qNorm (perpMat (U e).1) ^ 2 ≤ torusLinkDist U T e ^ 2 :=
            pow_le_pow_left₀ (qNorm_nonneg _) he_perp 2
          have hd100 := hd_pt_le e
          have hd0 := torusLinkDist_nonneg U T e
          have hm_d : torusLinkDist U T e ^ 2 ≤ (1 / 100 : ℝ) * torusLinkDist U T e :=
            by nlinarith only [hd100, hd0]
          linarith only [hsq_le, hm_d]
        have hperp_le : qNorm (perpMat (conjSu2Gen0Err (U e))) ≤ 2 * torusLinkDist U T e :=
          le_trans hcb.2 (mul_le_mul_of_nonneg_left he_perp (by norm_num))
        have m1 : |quatMatInner (parMat (conjSu2Gen0Err (U e))) (parMat (Pp.1 - 1))| ≤
            ((1 / 50 : ℝ) * torusLinkDist U T e) * qNorm (Pp.1 - 1) :=
          le_trans b1 (mul_le_mul hpar_le (qNorm_parMat_le _) (qNorm_nonneg _)
            (mul_nonneg (by norm_num) (torusLinkDist_nonneg U T e)))
        have m2 : |quatMatInner (perpMat (conjSu2Gen0Err (U e))) (perpMat Pp.1)| ≤
            (2 * torusLinkDist U T e) * qNorm (perpMat Pp.1) :=
          le_trans b2 (mul_le_mul_of_nonneg_right hperp_le (qNorm_nonneg _))
        have htri_in := abs_add_le
          (quatMatInner (parMat (conjSu2Gen0Err (U e))) (parMat (Pp.1 - 1)))
          (quatMatInner (perpMat (conjSu2Gen0Err (U e))) (perpMat Pp.1))
        have hr_in : ((1 / 50 : ℝ) * torusLinkDist U T e) * qNorm (Pp.1 - 1) +
            (2 * torusLinkDist U T e) * qNorm (perpMat Pp.1) =
            torusLinkDist U T e *
              ((1 / 50 : ℝ) * qNorm (Pp.1 - 1) + 2 * qNorm (perpMat Pp.1)) := by ring
        linarith only [htri_in, m1, m2, hr_in]
      have haK_le : ∀ e : LinkZ4, |a_K e| ≤ |a e| := fun e => by
        dsimp [a_K]; split_ifs <;> [exact le_rfl; simp]
      have t1 : |a_K e₂ * quatMatInner (conjSu2Gen0Err (U e₁)) (Pp.1 - 1)| ≤
          |a e₂| * (torusLinkDist U T e₁ *
            ((1 / 50 : ℝ) * qNorm (Pp.1 - 1) + 2 * qNorm (perpMat Pp.1))) := by
        rw [abs_mul]
        exact mul_le_mul (haK_le e₂) (hsingle_err e₁) (abs_nonneg _) (abs_nonneg _)
      have t2 : |a_K e₃ * quatMatInner (conjSu2Gen0Err (U e₄)) (Pp.1 - 1)| ≤
          |a e₃| * (torusLinkDist U T e₄ *
            ((1 / 50 : ℝ) * qNorm (Pp.1 - 1) + 2 * qNorm (perpMat Pp.1))) := by
        rw [abs_mul]
        exact mul_le_mul (haK_le e₃) (hsingle_err e₄) (abs_nonneg _) (abs_nonneg _)
      have htri := abs_sub
        (a_K e₂ * quatMatInner (conjSu2Gen0Err (U e₁)) (Pp.1 - 1))
        (a_K e₃ * quatMatInner (conjSu2Gen0Err (U e₄)) (Pp.1 - 1))
      have hsum_eq : |a e₂| * (torusLinkDist U T e₁ *
            ((1 / 50 : ℝ) * qNorm (Pp.1 - 1) + 2 * qNorm (perpMat Pp.1))) +
          |a e₃| * (torusLinkDist U T e₄ *
            ((1 / 50 : ℝ) * qNorm (Pp.1 - 1) + 2 * qNorm (perpMat Pp.1))) =
        crossTerm p *
          ((1 / 50 : ℝ) * qNorm (Pp.1 - 1) + 2 * qNorm (perpMat Pp.1)) := by
        dsimp [crossTerm, e₁, e₂, e₃, e₄]; ring
      linarith only [htri, t1, t2, hsum_eq]
    rw [htsum_eq_fin]
    have hfin_abs : |∑ p ∈ plaqCube (K + 1), d1Z4 a_K p * σ p| ≤
        ∑ p ∈ plaqCube (K + 1), |plaqPairTerm U Z_K p - d1Z4 a_K p * σ p| := by
      have h0 : ∑ p ∈ plaqCube (K + 1), d1Z4 a_K p * σ p =
          -(∑ p ∈ plaqCube (K + 1), (plaqPairTerm U Z_K p - d1Z4 a_K p * σ p)) := by
        rw [Finset.sum_sub_distrib, hpair0]; ring
      rw [h0, abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    have cs_d := (tsum_mul_abs_le_sqrt_tsum_sq hcross_l2.1 s_du2).2
    have s_B_qnorm : Summable (fun p : PlaquetteZ4 => qNorm (perpMat (plaquetteHolonomyZ4 U p).1) ^ 2) := by
      simp_rw [qNorm_sq]; exact hB.1
    have cs_b := (tsum_mul_abs_le_sqrt_tsum_sq hcross_l2.1 s_B_qnorm).2
    have s_rhs := (cs_d.1.mul_left (1 / 50 : ℝ)).add (cs_b.1.mul_left 2)
    have hs_le : (∑ p ∈ plaqCube (K + 1), |plaqPairTerm U Z_K p - d1Z4 a_K p * σ p|) ≤
        (1 / 50 : ℝ) * (∑' p, crossTerm p * qNorm ((plaquetteHolonomyZ4 U p).1 - 1)) +
          2 * (∑' p, crossTerm p * qNorm (perpMat (plaquetteHolonomyZ4 U p).1)) := by
      have h1 : (∑ p ∈ plaqCube (K + 1), |plaqPairTerm U Z_K p - d1Z4 a_K p * σ p|) ≤
          ∑ p ∈ plaqCube (K + 1),
            ((1 / 50 : ℝ) * (crossTerm p * qNorm ((plaquetteHolonomyZ4 U p).1 - 1)) +
              2 * (crossTerm p * qNorm (perpMat (plaquetteHolonomyZ4 U p).1))) :=
        Finset.sum_le_sum fun p _ => by
          have hp := herr_pt p
          have hr : crossTerm p *
            ((1 / 50 : ℝ) * qNorm ((plaquetteHolonomyZ4 U p).1 - 1) +
              2 * qNorm (perpMat (plaquetteHolonomyZ4 U p).1)) =
            (1 / 50 : ℝ) * (crossTerm p * qNorm ((plaquetteHolonomyZ4 U p).1 - 1)) +
              2 * (crossTerm p * qNorm (perpMat (plaquetteHolonomyZ4 U p).1)) := by ring
          rwa [hr] at hp
      have h2 := s_rhs.sum_le_tsum (plaqCube (K + 1)) fun p _ => by
        have hc0 : 0 ≤ crossTerm p := add_nonneg
          (mul_nonneg (abs_nonneg _) (torusLinkDist_nonneg U T _))
          (mul_nonneg (abs_nonneg _) (torusLinkDist_nonneg U T _))
        exact add_nonneg
          (mul_nonneg (by norm_num) (mul_nonneg hc0 (qNorm_nonneg _)))
          (mul_nonneg (by norm_num) (mul_nonneg hc0 (qNorm_nonneg _)))
      rw [(cs_d.1.mul_left (1 / 50 : ℝ)).tsum_add (cs_b.1.mul_left 2),
          tsum_mul_left, tsum_mul_left] at h2
      exact le_trans h1 h2
    have bd1 : (∑' p, crossTerm p * qNorm ((plaquetteHolonomyZ4 U p).1 - 1)) ≤
        ((19 / 1000 : ℝ) * G) * (4641 / 1000) := by
      calc _ ≤ Real.sqrt (∑' p, crossTerm p ^ 2) *
              Real.sqrt (∑' p, qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2) :=
            le_trans (le_abs_self _) cs_d.2
        _ ≤ ((19 / 1000 : ℝ) * G) * (4641 / 1000) := by
            rw [hdu2_eq]
            exact mul_le_mul hcross_l2.2 hC_act.2.2.1 (Real.sqrt_nonneg _) (by positivity)
    have bd2 : (∑' p, crossTerm p * qNorm (perpMat (plaquetteHolonomyZ4 U p).1)) ≤
        ((19 / 1000 : ℝ) * G) * (3 / 25) := by
      calc _ ≤ Real.sqrt (∑' p, crossTerm p ^ 2) *
              Real.sqrt (∑' p, qNorm (perpMat (plaquetteHolonomyZ4 U p).1) ^ 2) :=
            le_trans (le_abs_self _) cs_b.2
        _ ≤ ((19 / 1000 : ℝ) * G) * (3 / 25) := by
            simp_rw [qNorm_sq]
            exact mul_le_mul hcross_l2.2 hB.2 (Real.sqrt_nonneg _) (by positivity)
    have hnum : (1 / 50 : ℝ) * (((19 / 1000 : ℝ) * G) * (4641 / 1000)) +
        2 * (((19 / 1000 : ℝ) * G) * (3 / 25)) ≤ (7 / 1000 : ℝ) * G := by
      linarith only [hG_pos]
    linarith only [hfin_abs, hs_le, bd1, bd2, hnum]
  have hsigma_pair : |∑' p : PlaquetteZ4, d1Z4 a p * σ p| ≤ (8 / 1000 : ℝ) * G := by
    let Dnorm : ℝ := Real.sqrt (∑' e : LinkZ4, d1StarZ4 σ e ^ 2) + 1
    have hDnorm_pos : 0 < Dnorm := by dsimp [Dnorm]; positivity
    have hhas : Filter.Tendsto (fun S : Finset LinkZ4 => ∑ e ∈ S, a e ^ 2) Filter.atTop
        (nhds (∑' e : LinkZ4, a e ^ 2)) := ha_l2.hasSum
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨S_a, hS_a⟩ := hhas (((1 / 1000 : ℝ) * G / Dnorm) ^ 2) (by positivity)
    let K : ℕ := S_a.sup (fun e => supNormSiteZ4 e.1)
    let SL : Finset LinkZ4 := siteCube K ×ˢ (Finset.univ : Finset (Fin 4))
    have hSa_sub : S_a ⊆ SL := fun e he =>
      Finset.mem_product.mpr ⟨(mem_siteCube_iff K e.1).mpr
        (Finset.le_sup (f := fun l : LinkZ4 => supNormSiteZ4 l.1) he), Finset.mem_univ _⟩
    let a_K (e : LinkZ4) : ℝ := if e.1 ∈ siteCube K then a e else 0
    have haK_l2 : Summable (fun e : LinkZ4 => a_K e ^ 2) :=
      summable_of_ne_finset_zero (s := SL) fun e he => by
        have hnot : e.1 ∉ siteCube K := fun hk =>
          he (Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩)
        dsimp [a_K]; simp [hnot]
    have hadj1 := tsum_d1Z4_mul_eq_l2 ha_l2 hσ_l2
    have hadj2 := tsum_d1Z4_mul_eq_l2 haK_l2 hσ_l2
    have hdiff_l2 : Summable (fun e : LinkZ4 => (a e - a_K e) ^ 2) :=
      summable_sq_sub ha_l2 haK_l2
    have hdiff_sum : (∑' e : LinkZ4, (a e - a_K e) ^ 2) ≤ ((1 / 1000 : ℝ) * G / Dnorm) ^ 2 := by
      have hpt : ∀ e : LinkZ4, (a e - a_K e) ^ 2 = a e ^ 2 - a_K e ^ 2 := fun e => by
        dsimp [a_K]; split_ifs <;> ring
      simp_rw [hpt]
      rw [ha_l2.tsum_sub haK_l2]
      have haK_eval : (∑' e : LinkZ4, a_K e ^ 2) = ∑ e ∈ SL, a e ^ 2 := by
        rw [tsum_eq_sum (s := SL) fun e he => by
          have hnot : e.1 ∉ siteCube K := fun hk =>
            he (Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩)
          dsimp [a_K]; simp [hnot]]
        exact Finset.sum_congr rfl fun e he => by
          have hk : e.1 ∈ siteCube K := (Finset.mem_product.mp he).1
          dsimp [a_K]; simp [hk]
      rw [haK_eval]
      have hd := hS_a SL hSa_sub
      rw [Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (ha_l2.sum_le_tsum _ fun _ _ => sq_nonneg _))] at hd
      exact le_of_lt hd
    have hpair_diff : |(∑' p, d1Z4 a p * σ p) - (∑' p, d1Z4 a_K p * σ p)| ≤ (1 / 1000 : ℝ) * G := by
      rw [hadj1.2, hadj2.2]
      have s1 := (tsum_mul_abs_le_sqrt_tsum_sq ha_l2 hds_l2).2.1
      have s2 := (tsum_mul_abs_le_sqrt_tsum_sq haK_l2 hds_l2).2.1
      rw [← s1.tsum_sub s2]
      have hrw : (fun e : LinkZ4 => a e * d1StarZ4 σ e - a_K e * d1StarZ4 σ e) =
          fun e => (a e - a_K e) * d1StarZ4 σ e := funext fun _ => by ring
      rw [hrw]
      have hcs := (tsum_mul_abs_le_sqrt_tsum_sq hdiff_l2 hds_l2).2.2
      have hroot1 : Real.sqrt (∑' e, (a e - a_K e) ^ 2) ≤ (1 / 1000 : ℝ) * G / Dnorm :=
        le_trans (Real.sqrt_le_sqrt hdiff_sum) (le_of_eq (Real.sqrt_sq (by positivity)))
      have hroot2 : Real.sqrt (∑' e, d1StarZ4 σ e ^ 2) ≤ Dnorm := by
        dsimp [Dnorm]; linarith [Real.sqrt_nonneg (∑' e, d1StarZ4 σ e ^ 2)]
      calc |∑' e, (a e - a_K e) * d1StarZ4 σ e|
          ≤ ((1 / 1000 : ℝ) * G / Dnorm) * Dnorm :=
            le_trans hcs (mul_le_mul hroot1 hroot2 (Real.sqrt_nonneg _) (by positivity))
        _ = (1 / 1000 : ℝ) * G := div_mul_cancel₀ _ (ne_of_gt hDnorm_pos)
    have hK7 := hK_uniform K
    dsimp [a_K] at hpair_diff
    have habs_tri := abs_sub_abs_le_abs_sub
      (∑' p, d1Z4 a p * σ p)
      (∑' p, d1Z4 (fun e => if e.1 ∈ siteCube K then a e else 0) p * σ p)
    linarith only [hK7, hpair_diff, habs_tri]
  have hsin_sub_mat : ∀ M N : Matrix (Fin 2) (Fin 2) ℂ,
      parMat N = N →
      |quatMatInner (su2Gen 0) (N - 1) - quatMatInner (su2Gen 0) (M - 1)| ≤
        qNorm (parMat M - N) := fun M N hN => by
    have hsu2_par : parMat (su2Gen 0) = su2Gen 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [parMat, su2Gen]
    have hlin : quatMatInner (su2Gen 0) (N - 1) - quatMatInner (su2Gen 0) (M - 1) =
        -quatMatInner (su2Gen 0) (parMat M - N) := by
      have h1 : quatMatInner (su2Gen 0) (M - 1) = quatMatInner (su2Gen 0) (parMat M - 1) := by
        conv_lhs => rw [← hsu2_par, quatMatInner_parMat_left, hsu2_par, parMat_sub, parMat_one]
      have hsub_eq : (N - 1) - (parMat M - 1) = -(parMat M - N) := by abel
      rw [h1, quatMatInner_comm (su2Gen 0) (N - 1), quatMatInner_comm (su2Gen 0) (parMat M - 1),
          ← quatMatInner_sub_left, hsub_eq, quatMatInner_neg_left,
          quatMatInner_comm (parMat M - N) (su2Gen 0)]
    rw [hlin, abs_neg]
    have hcs : |quatMatInner (su2Gen 0) (parMat M - N)| ≤
        qNorm (su2Gen 0) * qNorm (parMat M - N) :=
      quatMatInner_le_sqrt_mul (su2Gen 0) (parMat M - N)
    rw [su2Gen0_props.2.2.2.2, one_mul] at hcs
    exact hcs
  have hsin_sub_σ : ∀ p : PlaquetteZ4,
      |Real.sin (θ p) - σ p| ≤
        qNorm (parMat (plaquetteHolonomyZ4 U p).1 - (plaquetteHolonomyZ4 T p).1) := fun p => by
    dsimp [θ, σ]
    rw [← (plaquetteDefectZ4_eq_one_sub_cos hT p).2,
        ← quatMatInner_su2Gen0_eq_su2Im0 (plaquetteHolonomyZ4 T p),
        ← quatMatInner_su2Gen0_eq_su2Im0 (plaquetteHolonomyZ4 U p)]
    exact hsin_sub_mat (plaquetteHolonomyZ4 U p).1 (plaquetteHolonomyZ4 T p).1
      (diag_parMat_perpMat (isCartanDiagSU2_plaquetteHolonomyZ4 hT p)).1
  have hd1_l2 : Summable (fun p : PlaquetteZ4 => d1Z4 a p ^ 2) := (tsum_d1Z4_mul_eq_l2 ha_l2 hσ_l2).1
  have hsin_d1_le : |∑' p : PlaquetteZ4, Real.sin (θ p) * d1Z4 a p| ≤ (9 / 1000 : ℝ) * G := by
    have s_sin_d1 := (tsum_mul_abs_le_sqrt_tsum_sq hsin_l2 hd1_l2).2.1
    have s_σ_d1 : Summable (fun p : PlaquetteZ4 => d1Z4 a p * σ p) :=
      (tsum_mul_abs_le_sqrt_tsum_sq hd1_l2 hσ_l2).2.1
    have hsub_sum : Summable (fun p : PlaquetteZ4 => d1Z4 a p * (Real.sin (θ p) - σ p)) :=
      ((s_sin_d1.congr fun _ => mul_comm _ _).sub s_σ_d1).congr fun _ => by ring
    have hpt_abs : ∀ p : PlaquetteZ4,
        |d1Z4 a p * (Real.sin (θ p) - σ p)| ≤
          |d1Z4 a p| * qNorm (parMat (plaquetteHolonomyZ4 U p).1 - (plaquetteHolonomyZ4 T p).1) :=
      fun p => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsin_sub_σ p) (abs_nonneg _)
    have s_abs_d1 : Summable (fun p : PlaquetteZ4 => |d1Z4 a p| ^ 2) := by
      simp_rw [sq_abs]; exact hd1_l2
    have cs_abs := (tsum_mul_abs_le_sqrt_tsum_sq s_abs_d1 hC_act.1).2
    have habs_tsum : |∑' p : PlaquetteZ4, d1Z4 a p * (Real.sin (θ p) - σ p)| ≤
        ∑' p : PlaquetteZ4, |d1Z4 a p * (Real.sin (θ p) - σ p)| := by
      rw [abs_le]
      refine ⟨?_, hsub_sum.tsum_le_tsum (fun _ => le_abs_self _) hsub_sum.abs⟩
      have hneg := hsub_sum.neg.tsum_le_tsum (fun _ => neg_le_abs _) hsub_sum.abs
      rw [tsum_neg] at hneg
      linarith only [hneg]
    have hdiff_le : |∑' p : PlaquetteZ4, d1Z4 a p * (Real.sin (θ p) - σ p)| ≤ (1 / 1000 : ℝ) * G := by
      calc |∑' p, d1Z4 a p * (Real.sin (θ p) - σ p)|
          ≤ ∑' p, |d1Z4 a p * (Real.sin (θ p) - σ p)| := habs_tsum
        _ ≤ ∑' p, |d1Z4 a p| * qNorm (parMat (plaquetteHolonomyZ4 U p).1 - (plaquetteHolonomyZ4 T p).1) :=
            hsub_sum.abs.tsum_le_tsum hpt_abs cs_abs.1
        _ ≤ Real.sqrt (∑' p, |d1Z4 a p| ^ 2) *
              Real.sqrt (∑' p, qNorm (parMat (plaquetteHolonomyZ4 U p).1 - (plaquetteHolonomyZ4 T p).1) ^ 2) :=
            le_trans (le_abs_self _) cs_abs.2
        _ ≤ G * (1 / 1000) := by
            simp_rw [sq_abs]
            have hr1 : Real.sqrt (∑' p, d1Z4 a p ^ 2) ≤ G :=
              le_trans (Real.sqrt_le_sqrt hd1_l2_le) (le_of_eq (Real.sqrt_sq (le_of_lt hG_pos)))
            exact mul_le_mul hr1 hC_act.2.1 (Real.sqrt_nonneg _) (le_of_lt hG_pos)
        _ = (1 / 1000 : ℝ) * G := by ring
    have heq : (∑' p, Real.sin (θ p) * d1Z4 a p) =
        (∑' p, d1Z4 a p * (Real.sin (θ p) - σ p)) + (∑' p, d1Z4 a p * σ p) := by
      rw [← hsub_sum.tsum_add s_σ_d1]
      exact tsum_congr fun p => by ring
    rw [heq]
    have habs_add := abs_add_le
      (∑' p, d1Z4 a p * (Real.sin (θ p) - σ p)) (∑' p, d1Z4 a p * σ p)
    linarith only [habs_add, hdiff_le, hsigma_pair]
  have hg_d1_eq : (∑' p : PlaquetteZ4, g p * d1Z4 a p) =
      ∑' p : PlaquetteZ4, Real.sin (θ p) * d1Z4 a p := by
    have horth := tsum_mul_eq_zero_of_d2Z4_eq_zero_of_d1StarZ4_eq_zero
      hd1_l2 (summable_sq_projOperatorPlaqZ4 hsin_l2).1 (d2Z4_d1Z4 a)
      (d1StarZ4_projOperatorPlaqZ4 hsin_l2)
    have s1 := (tsum_mul_abs_le_sqrt_tsum_sq hsin_l2 hd1_l2).2.1
    have s2 := (tsum_mul_abs_le_sqrt_tsum_sq (summable_sq_projOperatorPlaqZ4 hsin_l2).1 hd1_l2).2.1
    have hpt : (fun p : PlaquetteZ4 => g p * d1Z4 a p) =
        fun p => Real.sin (θ p) * d1Z4 a p - projOperatorPlaqZ4 (fun q => Real.sin (θ q)) p * d1Z4 a p := by
      funext p; dsimp [g]; unfold closedProjOperatorPlaqZ4; ring
    rw [hpt, s1.tsum_sub s2]
    have horth' : (∑' p, projOperatorPlaqZ4 (fun q => Real.sin (θ q)) p * d1Z4 a p) = 0 := by
      rw [← horth]; exact tsum_congr fun _ => mul_comm _ _
    rw [horth', sub_zero]
  have heu_l2 : Summable (fun p : PlaquetteZ4 => (ε * u p) ^ 2) :=
    (summable_sq_convGreenEpsPlaqZ4 hε hg_l2).mul_left (ε ^ 2) |>.congr fun _ => by ring
  have s_gd1 := (tsum_mul_abs_le_sqrt_tsum_sq hg_l2 hd1_l2).2.1
  have s_geu := (tsum_mul_abs_le_sqrt_tsum_sq hg_l2 heu_l2).2
  have hG2_split : G ^ 2 =
      (∑' p : PlaquetteZ4, g p * d1Z4 a p) + (∑' p : PlaquetteZ4, g p * (ε * u p)) := by
    dsimp [G]
    rw [Real.sq_sqrt hg2_nn, ← s_gd1.tsum_add s_geu.1]
    refine tsum_congr fun p => ?_
    have hp : g p = d1Z4 a p + ε * u p := by linarith only [hd1_eq p]
    rw [hp]; ring
  have heu_bound : (∑' p : PlaquetteZ4, g p * (ε * u p)) < G * ((1 / 1000 : ℝ) * G) := by
    have h1 := le_trans (le_abs_self _) s_geu.2
    have hr_lt : Real.sqrt (∑' p, (ε * u p) ^ 2) < (1 / 1000 : ℝ) * G := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 1000 : ℝ) * G)]
      exact Real.sqrt_lt_sqrt (tsum_nonneg fun _ => sq_nonneg _) heps_small
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hr_lt hG_pos)
  have hgd1_le : (∑' p : PlaquetteZ4, g p * d1Z4 a p) ≤ (9 / 1000 : ℝ) * G := by
    rw [hg_d1_eq]; exact le_trans (le_abs_self _) hsin_d1_le
  have hmul : (999 / 1000 : ℝ) * G * G < (9 / 1000 : ℝ) * G := by
    have h1 : G ^ 2 < (9 / 1000 : ℝ) * G + (1 / 1000 : ℝ) * G ^ 2 := by
      nlinarith only [hG2_split, heu_bound, hgd1_le]
    nlinarith only [h1]
  have hc := lt_of_mul_lt_mul_right hmul (le_of_lt hG_pos)
  linarith only [hc, hgt]

/-- **Scale-Critical `ℓ⁴` Cartan Torus Perturbation Flatness Theorem on `ℤ⁴`**:
Every exact stationary `SU(2)` link field `U` with `wilsonDefectActionZ4 U ≤ 12 * π ^ 2 / 11`
lying within `ℓ⁴` link distance `1 / 100` of a diagonal Cartan torus field `T` satisfying
`∀ e, su2Im 0 ((T e)⁻¹ * U e) = 0` collapses to pure gauge (`IsPureGaugeZ4 U`). -/
theorem torus_perturbation_isPureGaugeZ4 {U T : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U)
    (hS : wilsonDefectActionZ4 U ≤ 12 * Real.pi ^ 2 / 11)
    (hT : IsInCartanTorusZ4 T)
    (hIm0 : ∀ e : LinkZ4, su2Im 0 ((T e)⁻¹ * U e) = 0)
    (hd4_sum : Summable (fun e : LinkZ4 => torusLinkDist U T e ^ 4))
    (hd4_le : (∑' e : LinkZ4, torusLinkDist U T e ^ 4) ≤ (1 / 100 : ℝ) ^ 4) :
    IsPureGaugeZ4 U := by
  have hC_act := torus_perturbation_C_and_action_bounds hstat.1 hS hT hIm0 hd4_sum hd4_le
  have hB := torus_perturbation_B_l2_bound hstat hS hT hIm0 hd4_sum hd4_le
  have hres100 := torus_perturbation_closedProj_sin_bound hstat hS hT hIm0 hd4_sum hd4_le
  let θ : PlaquetteZ4 → ℝ := cartanPlaqAngleZ4 T
  have hθ_bd : ∀ p : PlaquetteZ4, |θ p| ≤ Real.pi :=
    fun p => (cartanAngleSU2_bounds _).2.2
  have hdef_eq : (fun p : PlaquetteZ4 => 1 - Real.cos (θ p)) = plaquetteDefectZ4 T :=
    funext fun p => (plaquetteDefectZ4_eq_one_sub_cos hT p).1.symm
  have hS_sum : Summable (fun p : PlaquetteZ4 => 1 - Real.cos (θ p)) := by
    rw [hdef_eq]; exact hC_act.2.2.2.1
  have hS_le : (∑' p : PlaquetteZ4, (1 - Real.cos (θ p))) ≤ 54 / 5 := by
    rw [hdef_eq]; exact hC_act.2.2.2.2
  obtain ⟨C_mon, hC_mon⟩ := exists_finset_support_cartanMonopoleCurrentZ4 hT hC_act.2.2.2.1
  have hstab := (torus_cochain_quantitative_stability hθ_bd hS_sum hS_le hC_mon
    (d2Z4_cartanPlaqAngle_div_two_pi hT) (le_trans hres100 (by norm_num))).2
  have hθ_l2_le : (∑' p : PlaquetteZ4, θ p ^ 2) ≤ (11 / 1000 : ℝ) ^ 2 := by
    have h1 : Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2) ≤ 11 / 1000 := by
      have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
      have hm : (Real.pi / 3) *
          Real.sqrt (∑' p, closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2) ≤
          (3.1416 / 3) * (1 / 100) :=
        mul_le_mul (by linarith only [hpi]) hres100 (Real.sqrt_nonneg _) (by norm_num)
      linarith only [hstab, hm]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)] at hsq
  have h1_sub_cos_le : ∀ x : ℝ, 2 * (1 - Real.cos x) ≤ x ^ 2 := fun x => by
    have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
      have h2 : x = 2 * (x / 2) := by ring
      conv_lhs => rw [h2, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    rw [h1]
    have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs, sq_abs] at hsq
    have hr : 2 * (2 * (x / 2) ^ 2) = x ^ 2 := by ring
    linarith only [hsq, hr]
  have hθ2_sum := (summable_sq_cartanPlaqAngleZ4 hT hC_act.2.2.2.1).1
  obtain ⟨s_dt2, _⟩ := summable_qNorm_plaq_sub_one_sq hC_act.2.2.2.1
  have hdt2_le : (∑' p : PlaquetteZ4, qNorm ((plaquetteHolonomyZ4 T p).1 - 1) ^ 2) ≤
      (11 / 1000 : ℝ) ^ 2 := by
    have hpt : ∀ p : PlaquetteZ4, qNorm ((plaquetteHolonomyZ4 T p).1 - 1) ^ 2 ≤ θ p ^ 2 := fun p => by
      rw [qNorm_plaq_sub_one_sq, (plaquetteDefectZ4_eq_one_sub_cos hT p).1]
      exact h1_sub_cos_le (θ p)
    exact le_trans (s_dt2.tsum_le_tsum hpt hθ2_sum) hθ_l2_le
  obtain ⟨s_du2, hdu2_eq⟩ := summable_qNorm_plaq_sub_one_sq hstat.1
  have h3sq : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
  have hmat3 : ∀ M N : Matrix (Fin 2) (Fin 2) ℂ,
      qNorm (M - 1) ^ 2 ≤
        3 * (qNorm (N - 1) ^ 2 + qNorm (parMat M - N) ^ 2 + quatMatNormSq (perpMat M)) := by
    intro M N
    have hid : M - 1 = (N - 1) + (parMat M - N) + perpMat M := by
      conv_lhs => rw [← parMat_add_perpMat M]
      abel
    have htri : qNorm (M - 1) ≤ qNorm (N - 1) + qNorm (parMat M - N) + qNorm (perpMat M) := by
      rw [hid]
      have u1 := qNorm_add_le ((N - 1) + (parMat M - N)) (perpMat M)
      have u2 := qNorm_add_le (N - 1) (parMat M - N)
      linarith only [u1, u2]
    have hsq := pow_le_pow_left₀ (qNorm_nonneg _) htri 2
    rw [← qNorm_sq (perpMat M)]
    exact le_trans hsq (h3sq _ _ _)
  have hdu_pt : ∀ p : PlaquetteZ4,
      qNorm ((plaquetteHolonomyZ4 U p).1 - 1) ^ 2 ≤
        3 * (qNorm ((plaquetteHolonomyZ4 T p).1 - 1) ^ 2 +
          qNorm (parMat (plaquetteHolonomyZ4 U p).1 - (plaquetteHolonomyZ4 T p).1) ^ 2 +
          quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1)) :=
    fun p => hmat3 (plaquetteHolonomyZ4 U p).1 (plaquetteHolonomyZ4 T p).1
  have s_sum3 := ((s_dt2.add hC_act.1).add hB.1).mul_left 3
  have h2SU_le : 2 * wilsonDefectActionZ4 U ≤
      3 * ((11 / 1000 : ℝ) ^ 2 + (1 / 1000 : ℝ) ^ 2 + (3 / 25 : ℝ) ^ 2) := by
    have hc2_le : (∑' p, qNorm (parMat (plaquetteHolonomyZ4 U p).1 - (plaquetteHolonomyZ4 T p).1) ^ 2) ≤
        (1 / 1000 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hC_act.2.1 2
      rwa [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)] at h
    have hb2_le : (∑' p, quatMatNormSq (perpMat (plaquetteHolonomyZ4 U p).1)) ≤ (3 / 25 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hB.2 2
      rwa [Real.sq_sqrt (tsum_nonneg fun _ => quatMatNormSq_nonneg _)] at h
    have h1 := s_du2.tsum_le_tsum hdu_pt s_sum3
    rw [hdu2_eq, tsum_mul_left, (s_dt2.add hC_act.1).tsum_add hB.1, s_dt2.tsum_add hC_act.1] at h1
    linarith only [h1, hdt2_le, hc2_le, hb2_le]
  have hSU_small : wilsonDefectActionZ4 U ≤ (3 / 16 : ℝ) := by linarith only [h2SU_le]
  by_contra hnp
  exact (not_lt_of_ge hSU_small) (stationaryActionFloor_threeSixteenths U hstat hnp)

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support
