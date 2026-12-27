/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.List.Lex
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.LatticeGagliardoNirenbergZ4

/-!
# Exact 16-Sign Quaternionic Bochner Identity and Cubic Curvature Decomposition on `ℤ⁴`

Proves the all-amplitude 16-sign-averaged quaternionic Bochner identity on `ℤ⁴` (Clause 1 of
`Claim.quaternionicBochnerAndDeterminantExclusionGapSU2`) for every finite-action `SU(2)` link
configuration `HasFiniteWilsonActionZ4 U` without stationarity or small-curvature hypotheses,
together with the sign-consistent `SU(2)` cubic defect expansion
`quatMatRe ((I₂ - P₁)(I₂ - P₂)(I₂ - P₃)) = d₁ d₂ d₃ - ∑_{\text{cyc}} d₁ ⟨X₂, X₃⟩_ℍ + det(X₁, X₂, X₃)`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DStationaryGap
open scoped BigOperators Matrix

/-! ## Section 1: `quatMatRe`, `quatMatInner`, and `SUN 2` Matrix Identities -/

@[simp] theorem quatMatRe_zero : quatMatRe (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  simp [quatMatRe]

@[simp] theorem quatMatRe_one : quatMatRe (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  simp [quatMatRe]

theorem quatMatRe_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatRe (A + B) = quatMatRe A + quatMatRe B := by
  unfold quatMatRe
  rw [Matrix.trace_add, Complex.add_re]
  ring

theorem quatMatRe_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatRe (A - B) = quatMatRe A - quatMatRe B := by
  unfold quatMatRe
  rw [Matrix.trace_sub, Complex.sub_re]
  ring

@[simp] theorem quatMatRe_neg (A : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatRe (-A) = -quatMatRe A := by
  unfold quatMatRe
  rw [Matrix.trace_neg, Complex.neg_re]
  ring

theorem quatMatRe_real_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatRe ((c : ℂ) • A) = c * quatMatRe A := by
  unfold quatMatRe
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem quatMatRe_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatRe (∑ i ∈ s, f i) = ∑ i ∈ s, quatMatRe (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, quatMatRe_add, ih, Finset.sum_insert ha]

@[simp] theorem quatMatRe_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatRe Aᴴ = quatMatRe A := by
  unfold quatMatRe
  rw [Matrix.trace_conjTranspose]
  simp

theorem quatMatRe_mul_comm (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatRe (A * B) = quatMatRe (B * A) := by
  unfold quatMatRe
  rw [Matrix.trace_mul_comm]

theorem quatMatInner_eq_re (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner A B = quatMatRe (A * Bᴴ) := rfl

theorem quatMatInner_symm (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner A B = quatMatInner B A := by
  rw [quatMatInner_eq_re, quatMatInner_eq_re, ← quatMatRe_conjTranspose (B * Aᴴ)]
  simp [Matrix.conjTranspose_mul]

theorem quatMatInner_add_left (A₁ A₂ B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner (A₁ + A₂) B = quatMatInner A₁ B + quatMatInner A₂ B := by
  simp only [quatMatInner_eq_re, Matrix.add_mul, quatMatRe_add]

theorem quatMatInner_add_right (A B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner A (B₁ + B₂) = quatMatInner A B₁ + quatMatInner A B₂ := by
  rw [quatMatInner_symm, quatMatInner_add_left, quatMatInner_symm B₁, quatMatInner_symm B₂]

theorem quatMatInner_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner (∑ i ∈ s, f i) B = ∑ i ∈ s, quatMatInner (f i) B := by
  simp only [quatMatInner_eq_re, Matrix.sum_mul, quatMatRe_sum]

theorem quatMatInner_sum_right {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (g : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner A (∑ j ∈ s, g j) = ∑ j ∈ s, quatMatInner A (g j) := by
  rw [quatMatInner_symm, quatMatInner_sum_left]
  refine Finset.sum_congr rfl fun j _ => quatMatInner_symm _ _

theorem quatMatNormSq_eq_entries (A : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatNormSq A =
      ((A 0 0).re ^ 2 + (A 0 0).im ^ 2 + (A 0 1).re ^ 2 + (A 0 1).im ^ 2 +
        (A 1 0).re ^ 2 + (A 1 0).im ^ 2 + (A 1 1).re ^ 2 + (A 1 1).im ^ 2) / 2 := by
  unfold quatMatNormSq quatMatInner
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem quatMatNormSq_nonneg' (A : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ quatMatNormSq A := by
  rw [quatMatNormSq_eq_entries]; positivity

@[simp] theorem quatMatNormSq_neg (A : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatNormSq (-A) = quatMatNormSq A := by
  unfold quatMatNormSq quatMatInner; simp

@[simp] theorem quatMatNormSq_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatNormSq Aᴴ = quatMatNormSq A := by
  unfold quatMatNormSq
  rw [quatMatInner_eq_re, Matrix.conjTranspose_conjTranspose, quatMatRe_mul_comm]
  rfl

theorem quatMatNormSq_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatNormSq (A + B) = quatMatNormSq A + quatMatNormSq B + 2 * quatMatInner A B := by
  unfold quatMatNormSq
  rw [quatMatInner_add_left, quatMatInner_add_right, quatMatInner_add_right,
    quatMatInner_symm B A]
  ring

theorem quatMatNormSq_sub_le (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatNormSq (A - B) ≤ 2 * quatMatNormSq A + 2 * quatMatNormSq B := by
  have hnn : 0 ≤ quatMatNormSq (A + B) := quatMatNormSq_nonneg' (A + B)
  have hsum : quatMatNormSq (A - B) + quatMatNormSq (A + B) =
      2 * quatMatNormSq A + 2 * quatMatNormSq B := by
    have h1 : A - B = A + (-B) := sub_eq_add_neg A B
    rw [h1, quatMatNormSq_add, quatMatNormSq_add, quatMatNormSq_neg]
    have h2 : quatMatInner A (-B) = -quatMatInner A B := by
      unfold quatMatInner; simp [neg_div]
    rw [h2]; ring
  linarith

theorem abs_quatMatInner_le_add_normSq (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    |quatMatInner A B| ≤ (quatMatNormSq A + quatMatNormSq B) / 2 := by
  rw [abs_le]
  have h1 := quatMatNormSq_nonneg' (A + B)
  have h2 := quatMatNormSq_nonneg' (A + (-B))
  rw [quatMatNormSq_add] at h1
  rw [quatMatNormSq_add, quatMatNormSq_neg] at h2
  have hn : quatMatInner A (-B) = -quatMatInner A B := by
    unfold quatMatInner; simp [neg_div]
  rw [hn] at h2
  constructor <;> linarith

private theorem complex_normSq_dot2_le (z₀ z₁ w₀ w₁ : ℂ) :
    (z₀ * w₀ + z₁ * w₁).re ^ 2 + (z₀ * w₀ + z₁ * w₁).im ^ 2 ≤
      ((z₀.re ^ 2 + z₀.im ^ 2) + (z₁.re ^ 2 + z₁.im ^ 2)) *
        ((w₀.re ^ 2 + w₀.im ^ 2) + (w₁.re ^ 2 + w₁.im ^ 2)) := by
  have hnorm : ‖z₀ * w₀ + z₁ * w₁‖ ^ 2 ≤ (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by
    have htri : ‖z₀ * w₀ + z₁ * w₁‖ ≤ ‖z₀‖ * ‖w₀‖ + ‖z₁‖ * ‖w₁‖ := by
      simpa [norm_mul] using norm_add_le (z₀ * w₀) (z₁ * w₁)
    have hsq : ‖z₀ * w₀ + z₁ * w₁‖ ^ 2 ≤ (‖z₀‖ * ‖w₀‖ + ‖z₁‖ * ‖w₁‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖z₀‖ * ‖w₁‖ - ‖z₁‖ * ‖w₀‖)]
  have hcs (u : ℂ) : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simpa only [hcs] using hnorm

theorem quatMatNormSq_mul_le (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatNormSq (A * B) ≤ 2 * quatMatNormSq A * quatMatNormSq B := by
  rw [quatMatNormSq_eq_entries (A * B), quatMatNormSq_eq_entries A, quatMatNormSq_eq_entries B]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  have h00 := complex_normSq_dot2_le (A 0 0) (A 0 1) (B 0 0) (B 1 0)
  have h01 := complex_normSq_dot2_le (A 0 0) (A 0 1) (B 0 1) (B 1 1)
  have h10 := complex_normSq_dot2_le (A 1 0) (A 1 1) (B 0 0) (B 1 0)
  have h11 := complex_normSq_dot2_le (A 1 0) (A 1 1) (B 0 1) (B 1 1)
  set a0 := (A 0 0).re ^ 2 + (A 0 0).im ^ 2 + ((A 0 1).re ^ 2 + (A 0 1).im ^ 2)
  set a1 := (A 1 0).re ^ 2 + (A 1 0).im ^ 2 + ((A 1 1).re ^ 2 + (A 1 1).im ^ 2)
  set b0 := (B 0 0).re ^ 2 + (B 0 0).im ^ 2 + ((B 1 0).re ^ 2 + (B 1 0).im ^ 2)
  set b1 := (B 0 1).re ^ 2 + (B 0 1).im ^ 2 + ((B 1 1).re ^ 2 + (B 1 1).im ^ 2)
  linarith

theorem sun2_mul_conjTranspose (M : SUN 2) : M.1 * (M.1)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp M.2).1

theorem sun2_conjTranspose_mul (M : SUN 2) : (M.1)ᴴ * M.1 = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp M.2).1

theorem sun2_inv_val (M : SUN 2) : (M⁻¹).1 = (M.1)ᴴ := rfl

theorem quatMatIm_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (quatMatIm A)ᴴ = -quatMatIm A := by
  ext i j
  simp only [quatMatIm, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.neg_apply, smul_eq_mul, star_mul', star_sub, star_star]
  have hhalf : star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := Complex.conj_ofReal (1 / 2 : ℝ)
  rw [hhalf]
  ring

theorem quatMatRe_of_skew {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : Jᴴ = -J) :
    quatMatRe J = 0 := by
  have h := quatMatRe_conjTranspose J
  rw [hJ, quatMatRe_neg] at h
  linarith

theorem quatMatNormSq_scalar_sub_skew (d : ℝ) {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : Jᴴ = -J) :
    quatMatNormSq ((d : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) =
      d ^ 2 + quatMatNormSq J := by
  have horth : quatMatInner ((d : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (-J) = 0 := by
    rw [quatMatInner_eq_re, Matrix.conjTranspose_neg, hJ, neg_neg, Matrix.smul_mul,
      Matrix.one_mul, quatMatRe_real_smul, quatMatRe_of_skew hJ, mul_zero]
  have hd : quatMatNormSq ((d : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = d ^ 2 := by
    unfold quatMatNormSq
    rw [quatMatInner_eq_re, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      ← smul_assoc, smul_eq_mul, ← Complex.ofReal_mul, quatMatRe_real_smul, quatMatRe_one]
    ring
  rw [sub_eq_add_neg, quatMatNormSq_add, horth, hd, quatMatNormSq_neg]
  ring

theorem sun2_val_add_conjTranspose (P : SUN 2) :
    P.1 + (P.1)ᴴ = ((2 * quatMatRe P.1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h11 : P.1 1 1 = star (P.1 0 0) := YangMills4DStationaryGap.su2_entry_one_one P
  have h10 : P.1 1 0 = -star (P.1 0 1) := YangMills4DStationaryGap.su2_entry_one_zero P
  unfold quatMatRe
  rw [Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, h11, h10, Complex.ext_iff] <;> ring

theorem sun2_eq_re_add_im (P : SUN 2) :
    P.1 = (quatMatRe P.1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + quatMatIm P.1 := by
  unfold quatMatIm
  have h := sun2_val_add_conjTranspose P
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  push_cast at hij ⊢
  linear_combination (1 / 2 : ℂ) * hij

theorem sun2_one_sub_eq (P : SUN 2) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) - P.1 =
      ((1 - quatMatRe P.1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - quatMatIm P.1 := by
  have h := sun2_eq_re_add_im P
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  push_cast at hij ⊢
  linear_combination -hij

theorem quatMatNormSq_one_sub_sun2 (P : SUN 2) :
    quatMatNormSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P.1) = 2 * (1 - quatMatRe P.1) := by
  unfold quatMatNormSq
  have hexp : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P.1) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P.1)ᴴ =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) - (P.1)ᴴ - P.1 + 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, sun2_mul_conjTranspose P]
    abel
  rw [quatMatInner_eq_re, hexp, quatMatRe_add, quatMatRe_sub, quatMatRe_sub,
    quatMatRe_one, quatMatRe_conjTranspose]
  ring

/-- **Sign-Consistent Cubic `SU(2)` Plaquette Defect Expansion**:
With `B_r = I₂ - P_r = d_r I₂ - X_r`, `Re_ℍ(B₁ B₂ B₃)` carries `+su2TripleDet X₁ X₂ X₃`, so
`-12 Re_ℍ(B₁ B₂ B₃)` contributes `-12 det(X₁, X₂, X₃) = -𝒯(U)` to the Bochner RHS. -/
public theorem quatMatRe_triple_defect_su2 (P₁ P₂ P₃ : SUN 2) :
    quatMatRe (((1 : Matrix (Fin 2) (Fin 2) ℂ) - P₁.1) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P₂.1) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P₃.1)) =
      (1 - quatMatRe P₁.1) * (1 - quatMatRe P₂.1) * (1 - quatMatRe P₃.1) -
        (1 - quatMatRe P₁.1) * quatMatInner (quatMatIm P₂.1) (quatMatIm P₃.1) -
        (1 - quatMatRe P₂.1) * quatMatInner (quatMatIm P₃.1) (quatMatIm P₁.1) -
        (1 - quatMatRe P₃.1) * quatMatInner (quatMatIm P₁.1) (quatMatIm P₂.1) +
        su2TripleDet (quatMatIm P₁.1) (quatMatIm P₂.1) (quatMatIm P₃.1) := by
  set d₁ : ℝ := 1 - quatMatRe P₁.1
  set d₂ : ℝ := 1 - quatMatRe P₂.1
  set d₃ : ℝ := 1 - quatMatRe P₃.1
  set X₁ := quatMatIm P₁.1
  set X₂ := quatMatIm P₂.1
  set X₃ := quatMatIm P₃.1
  have hX₁ : X₁ᴴ = -X₁ := quatMatIm_conjTranspose P₁.1
  have hX₂ : X₂ᴴ = -X₂ := quatMatIm_conjTranspose P₂.1
  have hX₃ : X₃ᴴ = -X₃ := quatMatIm_conjTranspose P₃.1
  have hr₁ : quatMatRe X₁ = 0 := quatMatRe_of_skew hX₁
  have hr₂ : quatMatRe X₂ = 0 := quatMatRe_of_skew hX₂
  have hr₃ : quatMatRe X₃ = 0 := quatMatRe_of_skew hX₃
  have hi₂₃ : quatMatRe (X₂ * X₃) = -quatMatInner X₂ X₃ := by
    rw [quatMatInner_eq_re, hX₃, Matrix.mul_neg, quatMatRe_neg, neg_neg]
  have hi₁₃ : quatMatRe (X₁ * X₃) = -quatMatInner X₃ X₁ := by
    rw [quatMatInner_symm X₃ X₁, quatMatInner_eq_re, hX₃, Matrix.mul_neg, quatMatRe_neg, neg_neg]
  have hi₁₂ : quatMatRe (X₁ * X₂) = -quatMatInner X₁ X₂ := by
    rw [quatMatInner_eq_re, hX₂, Matrix.mul_neg, quatMatRe_neg, neg_neg]
  rw [sun2_one_sub_eq P₁, sun2_one_sub_eq P₂, sun2_one_sub_eq P₃]
  change quatMatRe (((d₁ : ℂ) • 1 - X₁) * ((d₂ : ℂ) • 1 - X₂) * ((d₃ : ℂ) • 1 - X₃)) = _
  have hexp : (((d₁ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - X₁) *
      ((d₂ : ℂ) • 1 - X₂) * ((d₃ : ℂ) • 1 - X₃)) =
      ((d₁ * d₂ * d₃ : ℝ) : ℂ) • 1 -
        ((d₂ * d₃ : ℝ) : ℂ) • X₁ - ((d₁ * d₃ : ℝ) : ℂ) • X₂ - ((d₁ * d₂ : ℝ) : ℂ) • X₃ +
        (d₁ : ℂ) • (X₂ * X₃) + (d₂ : ℂ) • (X₁ * X₃) + (d₃ : ℂ) • (X₁ * X₂) -
        (X₁ * X₂ * X₃) := by
    ext a b
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    push_cast
    ring
  rw [hexp, quatMatRe_sub, quatMatRe_add, quatMatRe_add, quatMatRe_add,
    quatMatRe_sub, quatMatRe_sub, quatMatRe_sub,
    quatMatRe_real_smul, quatMatRe_real_smul, quatMatRe_real_smul, quatMatRe_real_smul,
    quatMatRe_real_smul, quatMatRe_real_smul, quatMatRe_real_smul,
    quatMatRe_one, hr₁, hr₂, hr₃, hi₂₃, hi₁₃, hi₁₂]
  unfold su2TripleDet
  ring

/-! ## Section 2: Kernel-Verified Free Unitary `*-`Algebra Cyclic Trace Reducer -/

abbrev UTok (n : ℕ) := Fin n × Bool
abbrev UWord (n : ℕ) := List (UTok n)
abbrev UExpr (n : ℕ) := List (ℤ × UWord n)

def invUTok {n : ℕ} (t : UTok n) : UTok n := (t.1, !t.2)

def invUWord {n : ℕ} (w : UWord n) : UWord n :=
  w.reverse.map invUTok

def evalUTok {n : ℕ} (M : Fin n → SUN 2) (t : UTok n) : Matrix (Fin 2) (Fin 2) ℂ :=
  if t.2 then (M t.1).1 else ((M t.1)⁻¹).1

def evalUWord {n : ℕ} (M : Fin n → SUN 2) (w : UWord n) : Matrix (Fin 2) (Fin 2) ℂ :=
  (w.map (evalUTok M)).prod

def evalUExprMat {n : ℕ} (M : Fin n → SUN 2) (e : UExpr n) : Matrix (Fin 2) (Fin 2) ℂ :=
  (e.map fun p => (p.1 : ℂ) • evalUWord M p.2).sum

noncomputable def evalUTrace {n : ℕ} (M : Fin n → SUN 2) (e : UExpr n) : ℝ :=
  (e.map fun p => (p.1 : ℝ) * quatMatRe (evalUWord M p.2)).sum

def uOne (n : ℕ) : UExpr n := [(1, [])]
def uGen {n : ℕ} (i : Fin n) (b : Bool) : UExpr n := [(1, [(i, b)])]
def uAdd {n : ℕ} (e₁ e₂ : UExpr n) : UExpr n := e₁ ++ e₂
def uScale {n : ℕ} (c : ℤ) (e : UExpr n) : UExpr n := e.map fun p => (c * p.1, p.2)
def uSub {n : ℕ} (e₁ e₂ : UExpr n) : UExpr n := e₁ ++ uScale (-1) e₂
def uAdj {n : ℕ} (e : UExpr n) : UExpr n := e.map fun p => (p.1, invUWord p.2)

def uMul {n : ℕ} (e₁ e₂ : UExpr n) : UExpr n :=
  e₁.flatMap fun p₁ => e₂.map fun p₂ => (p₁.1 * p₂.1, p₁.2 ++ p₂.2)

def uInner {n : ℕ} (e₁ e₂ : UExpr n) : UExpr n :=
  uMul e₁ (uAdj e₂)

private theorem evalUTok_conjTranspose {n : ℕ} (M : Fin n → SUN 2) (t : UTok n) :
    (evalUTok M t)ᴴ = evalUTok M (invUTok t) := by
  rcases t with ⟨i, b⟩
  cases b <;> simp [evalUTok, invUTok, sun2_inv_val]

private theorem evalUTok_mul_inv {n : ℕ} (M : Fin n → SUN 2) (t : UTok n) :
    evalUTok M t * evalUTok M (invUTok t) = 1 := by
  rcases t with ⟨i, b⟩
  cases b
  · simp [evalUTok, invUTok, sun2_inv_val, sun2_conjTranspose_mul]
  · simp [evalUTok, invUTok, sun2_inv_val, sun2_mul_conjTranspose]

private theorem evalUWord_append {n : ℕ} (M : Fin n → SUN 2) (w₁ w₂ : UWord n) :
    evalUWord M (w₁ ++ w₂) = evalUWord M w₁ * evalUWord M w₂ := by
  simp [evalUWord, List.map_append, List.prod_append]

private theorem evalUWord_invUWord {n : ℕ} (M : Fin n → SUN 2) (w : UWord n) :
    evalUWord M (invUWord w) = (evalUWord M w)ᴴ := by
  induction w with
  | nil => simp [invUWord, evalUWord]
  | cons t ts ih =>
      simp only [invUWord, List.reverse_cons, List.map_append, List.map_singleton] at ih ⊢
      rw [evalUWord_append, ih]
      simp [evalUWord, Matrix.conjTranspose_mul, evalUTok_conjTranspose]

private theorem evalUExprMat_one {n : ℕ} (M : Fin n → SUN 2) :
    evalUExprMat M (uOne n) = 1 := by
  simp [uOne, evalUExprMat, evalUWord]

private theorem evalUExprMat_add {n : ℕ} (M : Fin n → SUN 2) (e₁ e₂ : UExpr n) :
    evalUExprMat M (uAdd e₁ e₂) = evalUExprMat M e₁ + evalUExprMat M e₂ := by
  simp [uAdd, evalUExprMat, List.map_append, List.sum_append]

private theorem evalUTrace_add {n : ℕ} (M : Fin n → SUN 2) (e₁ e₂ : UExpr n) :
    evalUTrace M (uAdd e₁ e₂) = evalUTrace M e₁ + evalUTrace M e₂ := by
  simp [uAdd, evalUTrace, List.map_append, List.sum_append]

private theorem evalUTrace_scale {n : ℕ} (M : Fin n → SUN 2) (c : ℤ) (e : UExpr n) :
    evalUTrace M (uScale c e) = (c : ℝ) * evalUTrace M e := by
  induction e with
  | nil => simp [uScale, evalUTrace]
  | cons p ps ih =>
      simp only [uScale, evalUTrace, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; push_cast; ring

private theorem evalUTrace_sub {n : ℕ} (M : Fin n → SUN 2) (e₁ e₂ : UExpr n) :
    evalUTrace M (uSub e₁ e₂) = evalUTrace M e₁ - evalUTrace M e₂ := by
  change evalUTrace M (uAdd e₁ (uScale (-1) e₂)) = _
  rw [evalUTrace_add, evalUTrace_scale]; ring

private theorem evalUExprMat_scale {n : ℕ} (M : Fin n → SUN 2) (c : ℤ) (e : UExpr n) :
    evalUExprMat M (uScale c e) = (c : ℂ) • evalUExprMat M e := by
  induction e with
  | nil => simp [uScale, evalUExprMat]
  | cons p ps ih =>
      simp only [uScale, evalUExprMat, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, smul_add, ← smul_assoc, smul_eq_mul]
      push_cast; rfl

private theorem evalUExprMat_sub {n : ℕ} (M : Fin n → SUN 2) (e₁ e₂ : UExpr n) :
    evalUExprMat M (uSub e₁ e₂) = evalUExprMat M e₁ - evalUExprMat M e₂ := by
  change evalUExprMat M (uAdd e₁ (uScale (-1) e₂)) = _
  rw [evalUExprMat_add, evalUExprMat_scale]
  simp [sub_eq_add_neg]

private theorem evalUExprMat_adj {n : ℕ} (M : Fin n → SUN 2) (e : UExpr n) :
    evalUExprMat M (uAdj e) = (evalUExprMat M e)ᴴ := by
  induction e with
  | nil => simp [uAdj, evalUExprMat]
  | cons p ps ih =>
      simp only [uAdj, evalUExprMat, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, evalUWord_invUWord, Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
      simp

private theorem evalUExprMat_map_mulLeft {n : ℕ} (M : Fin n → SUN 2)
    (p : ℤ × UWord n) (e₂ : UExpr n) :
    evalUExprMat M (e₂.map fun p₂ => (p.1 * p₂.1, p.2 ++ p₂.2)) =
      ((p.1 : ℂ) • evalUWord M p.2) * evalUExprMat M e₂ := by
  induction e₂ with
  | nil => simp [evalUExprMat]
  | cons q qs ih =>
      simp only [evalUExprMat, List.map_cons, List.sum_cons, Matrix.mul_add] at ih ⊢
      rw [ih, evalUWord_append]
      congr 1
      ext i j
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
      push_cast
      ring

private theorem evalUExprMat_mul {n : ℕ} (M : Fin n → SUN 2) (e₁ e₂ : UExpr n) :
    evalUExprMat M (uMul e₁ e₂) = evalUExprMat M e₁ * evalUExprMat M e₂ := by
  induction e₁ with
  | nil => simp [uMul, evalUExprMat]
  | cons p ps ih =>
      simp only [uMul, List.flatMap_cons]
      change evalUExprMat M (uAdd (e₂.map fun p₂ => (p.1 * p₂.1, p.2 ++ p₂.2)) (uMul ps e₂)) = _
      rw [evalUExprMat_add, evalUExprMat_map_mulLeft, ih]
      simp [evalUExprMat, Matrix.add_mul]

private theorem quatMatRe_evalUExprMat {n : ℕ} (M : Fin n → SUN 2) (e : UExpr n) :
    quatMatRe (evalUExprMat M e) = evalUTrace M e := by
  induction e with
  | nil => simp [evalUExprMat, evalUTrace]
  | cons p ps ih =>
      simp only [evalUExprMat, evalUTrace, List.map_cons, List.sum_cons] at ih ⊢
      rw [quatMatRe_add, ih]
      have hc : (p.1 : ℂ) = ((p.1 : ℝ) : ℂ) := by norm_cast
      rw [hc, quatMatRe_real_smul]

private theorem quatMatInner_evalUExprMat {n : ℕ} (M : Fin n → SUN 2) (e₁ e₂ : UExpr n) :
    quatMatInner (evalUExprMat M e₁) (evalUExprMat M e₂) = evalUTrace M (uInner e₁ e₂) := by
  rw [quatMatInner_eq_re, ← evalUExprMat_adj, ← evalUExprMat_mul, quatMatRe_evalUExprMat]
  rfl

private theorem quatMatNormSq_evalUExprMat {n : ℕ} (M : Fin n → SUN 2) (e : UExpr n) :
    quatMatNormSq (evalUExprMat M e) = evalUTrace M (uInner e e) :=
  quatMatInner_evalUExprMat M e e

def reduceUStep {n : ℕ} (t : UTok n) : UWord n → UWord n
  | [] => [t]
  | s :: rest => if s == invUTok t then rest else t :: s :: rest

def reduceUWord {n : ℕ} (w : UWord n) : UWord n :=
  w.foldr reduceUStep []

private theorem evalUWord_reduceUWord {n : ℕ} (M : Fin n → SUN 2) (w : UWord n) :
    evalUWord M (reduceUWord w) = evalUWord M w := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
      simp only [reduceUWord, List.foldr_cons] at ih ⊢
      generalize ts.foldr reduceUStep [] = r at ih ⊢
      cases r with
      | nil =>
          simp only [reduceUStep, evalUWord, List.map_cons, List.prod_cons, List.map_nil,
            List.prod_nil, Matrix.mul_one] at ih ⊢
          rw [← ih, Matrix.mul_one]
      | cons s rest =>
          simp only [reduceUStep]
          by_cases hts : (s == invUTok t) = true
          · simp only [hts, ↓reduceIte]
            have hs : s = invUTok t := beq_iff_eq.mp hts
            subst hs
            simp only [evalUWord, List.map_cons, List.prod_cons] at ih ⊢
            rw [← ih, ← Matrix.mul_assoc, evalUTok_mul_inv, Matrix.one_mul]
          · simp only [hts, Bool.false_eq_true, ↓reduceIte]
            simp only [evalUWord, List.map_cons, List.prod_cons] at ih ⊢
            rw [ih]

def cycStripOnce {n : ℕ} : UWord n → UWord n
  | [] => []
  | h :: rest =>
      match rest.reverse with
      | [] => [h]
      | last :: revMid =>
          if last == invUTok h then revMid.reverse else h :: rest

def cycStrip {n : ℕ} : ℕ → UWord n → UWord n
  | 0, w => w
  | fuel + 1, w => cycStrip fuel (cycStripOnce w)

private theorem quatMatRe_cycStripOnce {n : ℕ} (M : Fin n → SUN 2) (w : UWord n) :
    quatMatRe (evalUWord M (cycStripOnce w)) = quatMatRe (evalUWord M w) := by
  cases w with
  | nil => rfl
  | cons h rest =>
      dsimp only [cycStripOnce]
      generalize hr : rest.reverse = rr
      cases rr with
      | nil =>
          have hrest : rest = [] := List.reverse_eq_nil_iff.mp hr
          subst hrest; rfl
      | cons last revMid =>
          dsimp only
          have hrest : rest = revMid.reverse ++ [last] := by
            have h1 := congrArg List.reverse hr
            simpa using h1
          by_cases hmatch : (last == invUTok h) = true
          · simp only [hmatch, ↓reduceIte]
            have hlast : last = invUTok h := beq_iff_eq.mp hmatch
            rw [hrest, hlast]
            have hw : h :: (revMid.reverse ++ [invUTok h]) =
                ([h] ++ revMid.reverse) ++ [invUTok h] := rfl
            rw [hw, evalUWord_append, quatMatRe_mul_comm, ← evalUWord_append]
            have hw2 : [invUTok h] ++ ([h] ++ revMid.reverse) =
                [invUTok h, h] ++ revMid.reverse := rfl
            rw [hw2, evalUWord_append]
            have h1 : evalUWord M [invUTok h, h] = 1 := by
              have hinv : invUTok (invUTok h) = h := by
                rcases h with ⟨i, b⟩; cases b <;> rfl
              simpa [evalUWord, hinv] using evalUTok_mul_inv M (invUTok h)
            rw [h1, Matrix.one_mul]
          · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]

private theorem quatMatRe_cycStrip {n : ℕ} (M : Fin n → SUN 2) (fuel : ℕ) (w : UWord n) :
    quatMatRe (evalUWord M (cycStrip fuel w)) = quatMatRe (evalUWord M w) := by
  induction fuel generalizing w with
  | zero => rfl
  | succ f ih =>
      simp only [cycStrip]
      rw [ih, quatMatRe_cycStripOnce]

def tokCode {n : ℕ} (t : UTok n) : ℕ :=
  2 * t.1.1 + if t.2 then 1 else 0

def lexNatList : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexNatList as bs

def wordLT {n : ℕ} (w₁ w₂ : UWord n) : Bool :=
  lexNatList (w₁.map tokCode) (w₂.map tokCode)

def pickMinWord {n : ℕ} : UWord n → List (UWord n) → UWord n
  | best, [] => best
  | best, w :: ws => pickMinWord (if wordLT w best then w else best) ws

private theorem pickMinWord_mem {n : ℕ} (best : UWord n) (ws : List (UWord n)) :
    pickMinWord best ws = best ∨ pickMinWord best ws ∈ ws := by
  induction ws generalizing best with
  | nil => exact Or.inl rfl
  | cons w ws ih =>
      simp only [pickMinWord]
      by_cases h : wordLT w best = true
      · simp only [h, ↓reduceIte]
        rcases ih w with h1 | h2
        · exact Or.inr (List.mem_cons.mpr (Or.inl h1))
        · exact Or.inr (List.mem_cons.mpr (Or.inr h2))
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rcases ih best with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons.mpr (Or.inr h2))

def wordRotations {n : ℕ} (w : UWord n) : List (UWord n) :=
  (List.range w.length).map fun k => w.drop k ++ w.take k

def canonUWord {n : ℕ} (w : UWord n) : UWord n :=
  let w₁ := cycStrip w.length (reduceUWord w)
  let w₂ := cycStrip w.length (reduceUWord (invUWord w))
  pickMinWord w₁ (wordRotations w₁ ++ wordRotations w₂)

private theorem quatMatRe_canonUWord {n : ℕ} (M : Fin n → SUN 2) (w : UWord n) :
    quatMatRe (evalUWord M (canonUWord w)) = quatMatRe (evalUWord M w) := by
  have hw₁ : quatMatRe (evalUWord M (cycStrip w.length (reduceUWord w))) =
      quatMatRe (evalUWord M w) := by
    rw [quatMatRe_cycStrip, evalUWord_reduceUWord]
  have hw₂ : quatMatRe (evalUWord M (cycStrip w.length (reduceUWord (invUWord w)))) =
      quatMatRe (evalUWord M w) := by
    rw [quatMatRe_cycStrip, evalUWord_reduceUWord, evalUWord_invUWord, quatMatRe_conjTranspose]
  have hrot : ∀ (u : UWord n) {r : UWord n}, r ∈ wordRotations u →
      quatMatRe (evalUWord M r) = quatMatRe (evalUWord M u) := by
    intro u r hr
    simp only [wordRotations, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨k, _, rfl⟩
    rw [evalUWord_append, quatMatRe_mul_comm, ← evalUWord_append, List.take_append_drop]
  dsimp only [canonUWord]
  rcases pickMinWord_mem (cycStrip w.length (reduceUWord w))
      (wordRotations (cycStrip w.length (reduceUWord w)) ++
        wordRotations (cycStrip w.length (reduceUWord (invUWord w)))) with hEq | hMem
  · rw [hEq, hw₁]
  · rw [List.mem_append] at hMem
    rcases hMem with hm1 | hm2
    · rw [hrot _ hm1, hw₁]
    · rw [hrot _ hm2, hw₂]

def addBucket {n : ℕ} (w : UWord n) (c : ℤ) : List (UWord n × ℤ) → List (UWord n × ℤ)
  | [] => if c == 0 then [] else [(w, c)]
  | (w₀, c₀) :: rest =>
      if w == w₀ then
        if c₀ + c == 0 then rest else (w₀, c₀ + c) :: rest
      else (w₀, c₀) :: addBucket w c rest

def bucketUExprAcc {n : ℕ} : List (UWord n × ℤ) → UExpr n → List (UWord n × ℤ)
  | acc, [] => acc
  | acc, (c, w) :: rest => bucketUExprAcc (addBucket (canonUWord w) c acc) rest

def bucketUExpr {n : ℕ} (e : UExpr n) : List (UWord n × ℤ) :=
  bucketUExprAcc [] e

def isZeroUExpr {n : ℕ} (e : UExpr n) : Bool :=
  (bucketUExpr e).isEmpty

def mergeBuckets {n : ℕ} : List (UWord n × ℤ) → List (UWord n × ℤ) → List (UWord n × ℤ)
  | [], bs => bs
  | (w, c) :: rest, bs => addBucket w c (mergeBuckets rest bs)

def bucketUExprChunked {n : ℕ} : List (UExpr n) → List (UWord n × ℤ)
  | [] => []
  | e :: es => mergeBuckets (bucketUExprAcc [] e) (bucketUExprChunked es)

def isZeroUExprChunks {n : ℕ} (es : List (UExpr n)) : Bool :=
  (bucketUExprChunked es).isEmpty

private noncomputable def evalBuckets {n : ℕ} (M : Fin n → SUN 2)
    (bs : List (UWord n × ℤ)) : ℝ :=
  (bs.map fun p => (p.2 : ℝ) * quatMatRe (evalUWord M p.1)).sum

private theorem evalBuckets_addBucket {n : ℕ} (M : Fin n → SUN 2)
    (w : UWord n) (c : ℤ) (bs : List (UWord n × ℤ)) :
    evalBuckets M (addBucket w c bs) =
      (c : ℝ) * quatMatRe (evalUWord M w) + evalBuckets M bs := by
  induction bs with
  | nil =>
      simp only [addBucket]
      by_cases hc : (c == 0) = true
      · have hcz : c = 0 := beq_iff_eq.mp hc
        subst hcz; simp [evalBuckets]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, evalBuckets, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  | cons p rest ih =>
      rcases p with ⟨w₀, c₀⟩
      simp only [addBucket]
      by_cases h : (w == w₀) = true
      · simp only [h, ↓reduceIte]
        have hw : w = w₀ := beq_iff_eq.mp h
        subst hw
        by_cases hc : (c₀ + c == 0) = true
        · simp only [hc, ↓reduceIte]
          have hcz : c₀ + c = 0 := beq_iff_eq.mp hc
          have hcr : (c₀ : ℝ) + (c : ℝ) = 0 := by exact_mod_cast hcz
          simp only [evalBuckets, List.map_cons, List.sum_cons]
          have hsum : (c : ℝ) * quatMatRe (evalUWord M w) +
              (c₀ : ℝ) * quatMatRe (evalUWord M w) = 0 := by
            calc (c : ℝ) * quatMatRe (evalUWord M w) + (c₀ : ℝ) * quatMatRe (evalUWord M w)
                = ((c₀ : ℝ) + (c : ℝ)) * quatMatRe (evalUWord M w) := by ring
              _ = 0 := by rw [hcr, zero_mul]
          linarith
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, evalBuckets, List.map_cons, List.sum_cons]
          push_cast; ring
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        simp only [evalBuckets, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]; ring

private theorem evalBuckets_mergeBuckets {n : ℕ} (M : Fin n → SUN 2)
    (b₁ b₂ : List (UWord n × ℤ)) :
    evalBuckets M (mergeBuckets b₁ b₂) = evalBuckets M b₁ + evalBuckets M b₂ := by
  induction b₁ with
  | nil => simp [mergeBuckets, evalBuckets]
  | cons p rest ih =>
      rcases p with ⟨w, c⟩
      simp only [mergeBuckets]
      rw [evalBuckets_addBucket, ih]
      simp only [evalBuckets, List.map_cons, List.sum_cons]
      ring

private theorem evalBuckets_bucketUExprAcc {n : ℕ} (M : Fin n → SUN 2)
    (acc : List (UWord n × ℤ)) (e : UExpr n) :
    evalBuckets M (bucketUExprAcc acc e) = evalBuckets M acc + evalUTrace M e := by
  induction e generalizing acc with
  | nil => simp [bucketUExprAcc, evalUTrace]
  | cons p rest ih =>
      rcases p with ⟨c, w⟩
      simp only [bucketUExprAcc]
      rw [ih, evalBuckets_addBucket, quatMatRe_canonUWord]
      change _ = evalBuckets M acc + ((c : ℝ) * quatMatRe (evalUWord M w) + evalUTrace M rest)
      ring

theorem evalUTrace_eq_zero_of_isZero {n : ℕ} (M : Fin n → SUN 2) {e : UExpr n}
    (hz : isZeroUExpr e = true) : evalUTrace M e = 0 := by
  have h := evalBuckets_bucketUExprAcc M [] e
  have hempty : bucketUExprAcc [] e = [] := List.isEmpty_iff.mp hz
  rw [hempty] at h
  simpa [evalBuckets] using h.symm

theorem evalUTrace_sum_chunks_eq_zero {n : ℕ} (M : Fin n → SUN 2) {es : List (UExpr n)}
    (hz : isZeroUExprChunks es = true) :
    (es.map (evalUTrace M)).sum = 0 := by
  have hrec : ∀ l : List (UExpr n),
      evalBuckets M (bucketUExprChunked l) = (l.map (evalUTrace M)).sum := by
    intro l
    induction l with
    | nil => simp [bucketUExprChunked, evalBuckets]
    | cons e rest ih =>
        simp only [bucketUExprChunked, List.map_cons, List.sum_cons]
        rw [evalBuckets_mergeBuckets, evalBuckets_bucketUExprAcc, ih]
        simp [evalBuckets]
  have h := hrec es
  have hempty : bucketUExprChunked es = [] := List.isEmpty_iff.mp hz
  rw [hempty] at h
  simpa [evalBuckets] using h.symm

/-! ## Section 3: Local 7-Edge Domino and 12-Edge 3-Cube Free-Unitary Identities -/

@[simp] theorem shiftSiteZ4_unShiftSiteZ4 (x : SiteZ4) (μ : Fin 4) :
    shiftSiteZ4 (unShiftSiteZ4 x μ) μ = x := by
  ext ν
  by_cases h : ν = μ
  · subst h; simp [shiftSiteZ4, unShiftSiteZ4]
  · simp [shiftSiteZ4, unShiftSiteZ4, h]

@[simp] theorem unShiftSiteZ4_shiftSiteZ4 (x : SiteZ4) (μ : Fin 4) :
    unShiftSiteZ4 (shiftSiteZ4 x μ) μ = x := by
  ext ν
  by_cases h : ν = μ
  · subst h; simp [shiftSiteZ4, unShiftSiteZ4]
  · simp [shiftSiteZ4, unShiftSiteZ4, h]

theorem shiftSiteZ4_comm' (x : SiteZ4) {μ ν : Fin 4} (h : μ ≠ ν) :
    shiftSiteZ4 (shiftSiteZ4 x μ) ν = shiftSiteZ4 (shiftSiteZ4 x ν) μ := by
  unfold shiftSiteZ4
  rw [Function.update_of_ne h.symm, Function.update_of_ne h]
  exact Function.update_comm h _ _ x

theorem unShiftSiteZ4_comm' (x : SiteZ4) {μ ν : Fin 4} (h : μ ≠ ν) :
    unShiftSiteZ4 (unShiftSiteZ4 x μ) ν = unShiftSiteZ4 (unShiftSiteZ4 x ν) μ := by
  unfold unShiftSiteZ4
  rw [Function.update_of_ne h.symm, Function.update_of_ne h]
  exact Function.update_comm h _ _ x

theorem shiftSiteZ4_unShiftSiteZ4_comm (x : SiteZ4) {μ ν : Fin 4} (h : μ ≠ ν) :
    shiftSiteZ4 (unShiftSiteZ4 x μ) ν = unShiftSiteZ4 (shiftSiteZ4 x ν) μ := by
  unfold shiftSiteZ4 unShiftSiteZ4
  rw [Function.update_of_ne h.symm, Function.update_of_ne h]
  exact Function.update_comm h _ _ x

theorem signedShiftZ4_comm (x : SiteZ4) {μ ν : Fin 4} (h : μ ≠ ν) (b₁ b₂ : Bool) :
    signedShiftZ4 (signedShiftZ4 x μ b₁) ν b₂ =
      signedShiftZ4 (signedShiftZ4 x ν b₂) μ b₁ := by
  cases b₁ <;> cases b₂ <;> simp only [signedShiftZ4, Bool.false_eq_true, ↓reduceIte]
  · exact unShiftSiteZ4_comm' x h
  · exact shiftSiteZ4_unShiftSiteZ4_comm x h
  · exact (shiftSiteZ4_unShiftSiteZ4_comm x h.symm).symm
  · exact shiftSiteZ4_comm' x h

/-- Oriented plaquette defect matrix `I₂ - P_{e, ν, ε}` at link `e` turning along `ε e_ν`. -/
def linkDefectMatZ4 (U : LinkField (SUN 2)) (e : LinkZ4) (ν : Fin 4) (ε : Bool) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  1 - (linkOrientedPlaquetteZ4 U e ν ε).1

private def dominoRhsExpr : UExpr 7 :=
  let Pplus := uMul (uMul (uGen 0 true) (uGen 2 true)) (uMul (uGen 3 false) (uGen 1 false))
  let Pminus := uMul (uMul (uGen 0 true) (uGen 5 false)) (uMul (uGen 6 false) (uGen 4 true))
  uAdd (uSub (uOne 7) Pplus) (uSub (uOne 7) Pminus)

private def dominoLhsExpr : Bool → Bool → UExpr 7
  | true, true =>
      let C1 := uSub (uMul (uGen 1 true) (uGen 3 true)) (uMul (uGen 0 true) (uGen 2 true))
      let C0 := uSub (uMul (uGen 4 true) (uGen 0 true)) (uMul (uGen 6 true) (uGen 5 true))
      uSub (uMul (uGen 4 true) C1) (uMul C0 (uGen 2 true))
  | true, false =>
      let C1 := uSub (uMul (uGen 2 true) (uGen 3 false)) (uMul (uGen 0 false) (uGen 1 true))
      let C0 := uSub (uMul (uGen 5 true) (uGen 0 false)) (uMul (uGen 6 false) (uGen 4 true))
      uSub (uMul (uGen 5 true) C1) (uMul C0 (uGen 1 true))
  | false, true =>
      let C1 := uSub (uMul (uGen 4 false) (uGen 6 true)) (uMul (uGen 0 true) (uGen 5 false))
      let C0 := uSub (uMul (uGen 1 false) (uGen 0 true)) (uMul (uGen 3 true) (uGen 2 false))
      uSub (uMul (uGen 1 false) C1) (uMul C0 (uGen 5 false))
  | false, false =>
      let C1 := uSub (uMul (uGen 5 false) (uGen 6 false)) (uMul (uGen 0 false) (uGen 4 false))
      let C0 := uSub (uMul (uGen 2 false) (uGen 0 false)) (uMul (uGen 3 false) (uGen 1 false))
      uSub (uMul (uGen 2 false) C1) (uMul C0 (uGen 4 false))

private theorem domino_expr_isZero (b₁ b₂ : Bool) :
    isZeroUExpr (uSub (uInner (dominoLhsExpr b₁ b₂) (dominoLhsExpr b₁ b₂))
      (uInner dominoRhsExpr dominoRhsExpr)) = true := by
  cases b₁ <;> cases b₂ <;> decide

private def dominoVars (U : LinkField (SUN 2)) (base : SiteZ4) (i j : Fin 4) : Fin 7 → SUN 2
  | 0 => U (base, j)
  | 1 => U (base, i)
  | 2 => U (shiftSiteZ4 base j, i)
  | 3 => U (shiftSiteZ4 base i, j)
  | 4 => U (unShiftSiteZ4 base i, i)
  | 5 => U (shiftSiteZ4 (unShiftSiteZ4 base i) j, i)
  | 6 => U (unShiftSiteZ4 base i, j)

/-- **Pointwise 7-Edge Tangential Domino Identity (`k = i`)**:
For every sign vector `s`, site `x`, and distinct axes `i ≠ j`, `|Δ_i^s C_{i j}^s(x)|_ℍ²` equals
`|B_{e_mid, i, +} + B_{e_mid, i, -}|_ℍ²` at the shared middle `j`-link `e_mid`. -/
theorem quatMatNormSq_covariantDeriv_tangential_first
    (U : LinkField (SUN 2)) (s : AxisSign4D) (x : SiteZ4) {i j : Fin 4} (hij : i ≠ j) :
    let y := signedShiftZ4 x i (s i)
    let base := if s j then y else unShiftSiteZ4 y j
    quatMatNormSq (covariantDerivCommutatorMatZ4 U s x i j i) =
      quatMatNormSq (linkDefectMatZ4 U (base, j) i true +
        linkDefectMatZ4 U (base, j) i false) := by
  intro y base
  let M := dominoVars U base i j
  have hRhs : linkDefectMatZ4 U (base, j) i true + linkDefectMatZ4 U (base, j) i false =
      evalUExprMat M dominoRhsExpr := by
    dsimp only [dominoRhsExpr]
    rw [evalUExprMat_add, evalUExprMat_sub, evalUExprMat_sub, evalUExprMat_one]
    simp only [evalUExprMat_mul]
    have hcomm : unShiftSiteZ4 (shiftSiteZ4 base j) i = shiftSiteZ4 (unShiftSiteZ4 base i) j :=
      (shiftSiteZ4_unShiftSiteZ4_comm base hij).symm
    simp only [linkDefectMatZ4, linkOrientedPlaquetteZ4, signedLinkZ4, signedShiftZ4,
      ↓reduceIte, Bool.false_eq_true, inv_inv, hcomm]
    simp [M, dominoVars, uGen, evalUExprMat, evalUWord, evalUTok, Matrix.mul_assoc]
  have hLhs : covariantDerivCommutatorMatZ4 U s x i j i =
      evalUExprMat M (dominoLhsExpr (s i) (s j)) := by
    unfold covariantDerivCommutatorMatZ4 covariantCommutatorMatZ4 twoStepTransportZ4
    cases hsi : s i <;> cases hsj : s j
    · -- s i = false, s j = false: base = (x - e_i) - e_j
      have hbase : base = unShiftSiteZ4 (unShiftSiteZ4 x i) j := by
        simp [base, y, signedShiftZ4, hsi, hsj]
      have hx_ij : unShiftSiteZ4 (unShiftSiteZ4 x i) j = base := hbase.symm
      have hx_i : unShiftSiteZ4 x i = shiftSiteZ4 base j := by
        rw [hbase, shiftSiteZ4_unShiftSiteZ4]
      have hx_j : unShiftSiteZ4 x j = shiftSiteZ4 base i := by
        rw [hbase, unShiftSiteZ4_comm' x hij, shiftSiteZ4_unShiftSiteZ4]
      have hx : x = shiftSiteZ4 (shiftSiteZ4 base i) j := by
        rw [← hx_j, shiftSiteZ4_unShiftSiteZ4]
      have hx_2i : unShiftSiteZ4 (shiftSiteZ4 base j) i =
          shiftSiteZ4 (unShiftSiteZ4 base i) j :=
        (shiftSiteZ4_unShiftSiteZ4_comm base hij).symm
      have hx_2i_j : unShiftSiteZ4 (shiftSiteZ4 (unShiftSiteZ4 base i) j) j =
          unShiftSiteZ4 base i := unShiftSiteZ4_shiftSiteZ4 _ j
      have hx_i_j : unShiftSiteZ4 (shiftSiteZ4 base j) j = base :=
        unShiftSiteZ4_shiftSiteZ4 base j
      have hx_j_i : unShiftSiteZ4 (shiftSiteZ4 base i) i = base :=
        unShiftSiteZ4_shiftSiteZ4 base i
      have hx_sub_i : unShiftSiteZ4 (shiftSiteZ4 (shiftSiteZ4 base i) j) i =
          shiftSiteZ4 base j := by
        rw [← shiftSiteZ4_unShiftSiteZ4_comm _ hij, unShiftSiteZ4_shiftSiteZ4]
      have hx_sub_j : unShiftSiteZ4 (shiftSiteZ4 (shiftSiteZ4 base i) j) j =
          shiftSiteZ4 base i := unShiftSiteZ4_shiftSiteZ4 _ j
      dsimp only [dominoLhsExpr]
      simp only [evalUExprMat_sub, evalUExprMat_mul]
      simp only [signedShiftZ4, signedLinkZ4, Bool.false_eq_true, ↓reduceIte]
      rw [hx_i, hx_2i, hx_i_j]
      conv_lhs =>
        rw [hx]
        simp only [hx_sub_i, hx_sub_j, hx_2i, hx_i_j, hx_j_i, hx_2i_j]
      simp [M, dominoVars, uGen, evalUExprMat, evalUWord, evalUTok]
    · -- s i = false, s j = true: base = x - e_i
      have hbase : base = unShiftSiteZ4 x i := by simp [base, y, signedShiftZ4, hsi, hsj]
      have hx : x = shiftSiteZ4 base i := by rw [hbase, shiftSiteZ4_unShiftSiteZ4]
      have h1 : unShiftSiteZ4 (shiftSiteZ4 base i) i = base := unShiftSiteZ4_shiftSiteZ4 base i
      have h2 : unShiftSiteZ4 (shiftSiteZ4 (shiftSiteZ4 base i) j) i = shiftSiteZ4 base j := by
        rw [← shiftSiteZ4_unShiftSiteZ4_comm _ hij, unShiftSiteZ4_shiftSiteZ4]
      have h3 : unShiftSiteZ4 (shiftSiteZ4 base j) i = shiftSiteZ4 (unShiftSiteZ4 base i) j :=
        (shiftSiteZ4_unShiftSiteZ4_comm base hij).symm
      dsimp only [dominoLhsExpr]
      simp only [evalUExprMat_sub, evalUExprMat_mul]
      simp only [signedShiftZ4, signedLinkZ4, Bool.false_eq_true, ↓reduceIte]
      conv_lhs =>
        rw [hx]
        simp only [h1, h2, h3]
      simp [M, dominoVars, uGen, evalUExprMat, evalUWord, evalUTok]
    · -- s i = true, s j = false: base = (x + e_i) - e_j
      have hbase : base = unShiftSiteZ4 (shiftSiteZ4 x i) j := by
        simp [base, y, signedShiftZ4, hsi, hsj]
      have hx_i : shiftSiteZ4 x i = shiftSiteZ4 base j := by
        rw [hbase, shiftSiteZ4_unShiftSiteZ4]
      have hx : x = shiftSiteZ4 (unShiftSiteZ4 base i) j := by
        calc x = unShiftSiteZ4 (shiftSiteZ4 x i) i := (unShiftSiteZ4_shiftSiteZ4 x i).symm
          _ = unShiftSiteZ4 (shiftSiteZ4 base j) i := by rw [hx_i]
          _ = shiftSiteZ4 (unShiftSiteZ4 base i) j :=
                (shiftSiteZ4_unShiftSiteZ4_comm base hij).symm
      have h1 : shiftSiteZ4 (shiftSiteZ4 (unShiftSiteZ4 base i) j) i = shiftSiteZ4 base j := by
        rw [shiftSiteZ4_comm' _ hij.symm, shiftSiteZ4_unShiftSiteZ4]
      have h2 : unShiftSiteZ4 (shiftSiteZ4 base j) j = base := unShiftSiteZ4_shiftSiteZ4 base j
      have h3 : unShiftSiteZ4 (shiftSiteZ4 (shiftSiteZ4 base j) i) j = shiftSiteZ4 base i := by
        rw [shiftSiteZ4_comm' base hij.symm, unShiftSiteZ4_shiftSiteZ4]
      have h4 : unShiftSiteZ4 (shiftSiteZ4 (unShiftSiteZ4 base i) j) j = unShiftSiteZ4 base i :=
        unShiftSiteZ4_shiftSiteZ4 _ j
      have h5 : shiftSiteZ4 (unShiftSiteZ4 base i) i = base := shiftSiteZ4_unShiftSiteZ4 base i
      dsimp only [dominoLhsExpr]
      simp only [evalUExprMat_sub, evalUExprMat_mul]
      simp only [signedShiftZ4, signedLinkZ4, Bool.false_eq_true, ↓reduceIte]
      conv_lhs =>
        rw [hx]
        simp only [h1, h2, h3, h4, h5]
      simp [M, dominoVars, uGen, evalUExprMat, evalUWord, evalUTok]
    · -- s i = true, s j = true: base = x + e_i
      have hbase : base = shiftSiteZ4 x i := by simp [base, y, signedShiftZ4, hsi, hsj]
      have hx : x = unShiftSiteZ4 base i := by rw [hbase, unShiftSiteZ4_shiftSiteZ4]
      have h1 : shiftSiteZ4 (unShiftSiteZ4 base i) i = base := shiftSiteZ4_unShiftSiteZ4 base i
      have h2 : shiftSiteZ4 (shiftSiteZ4 (unShiftSiteZ4 base i) j) i = shiftSiteZ4 base j := by
        rw [shiftSiteZ4_comm' _ hij.symm, shiftSiteZ4_unShiftSiteZ4]
      dsimp only [dominoLhsExpr]
      simp only [evalUExprMat_sub, evalUExprMat_mul]
      simp only [signedShiftZ4, signedLinkZ4, ↓reduceIte]
      conv_lhs =>
        rw [hx]
        simp only [h1, h2]
      simp [M, dominoVars, uGen, evalUExprMat, evalUWord, evalUTok]
  rw [hLhs, hRhs, quatMatNormSq_evalUExprMat, quatMatNormSq_evalUExprMat]
  have hz := evalUTrace_eq_zero_of_isZero M (domino_expr_isZero (s i) (s j))
  rw [evalUTrace_sub] at hz
  linarith

theorem covariantDerivCommutator_swap_axes (U : LinkField (SUN 2)) (s : AxisSign4D)
    (x : SiteZ4) {i j : Fin 4} (hij : i ≠ j) (k : Fin 4) :
    covariantDerivCommutatorMatZ4 U s x j i k =
      -covariantDerivCommutatorMatZ4 U s x i j k := by
  unfold covariantDerivCommutatorMatZ4 covariantCommutatorMatZ4
  dsimp only
  rw [signedShiftZ4_comm x hij.symm (s j) (s i)]
  ext a b
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem quatMatNormSq_covariantDeriv_tangential_second
    (U : LinkField (SUN 2)) (s : AxisSign4D) (x : SiteZ4) {i j : Fin 4} (hij : i ≠ j) :
    let y := signedShiftZ4 x j (s j)
    let base := if s i then y else unShiftSiteZ4 y i
    quatMatNormSq (covariantDerivCommutatorMatZ4 U s x i j j) =
      quatMatNormSq (linkDefectMatZ4 U (base, i) j true +
        linkDefectMatZ4 U (base, i) j false) := by
  rw [← quatMatNormSq_neg, ← covariantDerivCommutator_swap_axes U s x hij j]
  exact quatMatNormSq_covariantDeriv_tangential_first U s x hij.symm

/-! ### 12-Edge 3-Cube Free-Unitary Transverse Identity -/

abbrev V3 := Bool × Bool × Bool

def getV3 : V3 → Fin 3 → Bool
  | (b₀, _, _), 0 => b₀
  | (_, b₁, _), 1 => b₁
  | (_, _, b₂), 2 => b₂

def setV3 : V3 → Fin 3 → Bool → V3
  | (_, b₁, b₂), 0, c => (c, b₁, b₂)
  | (b₀, _, b₂), 1, c => (b₀, c, b₂)
  | (b₀, b₁, _), 2, c => (b₀, b₁, c)

private def edgeIdx12 : V3 → Fin 3 → Fin 12
  | (_, b₁, b₂), 0 => ⟨4 * 0 + 2 * b₁.toNat + b₂.toNat, by cases b₁ <;> cases b₂ <;> decide⟩
  | (b₀, _, b₂), 1 => ⟨4 * 1 + 2 * b₀.toNat + b₂.toNat, by cases b₀ <;> cases b₂ <;> decide⟩
  | (b₀, b₁, _), 2 => ⟨4 * 2 + 2 * b₀.toNat + b₁.toNat, by cases b₀ <;> cases b₁ <;> decide⟩

private def cubeLinkExpr (v : V3) (a : Fin 3) (dir : Bool) : UExpr 12 :=
  if dir then uGen (edgeIdx12 v a) true
  else uGen (edgeIdx12 (setV3 v a false) a) false

private def cubeTwoStepExpr (s : V3) (v : V3) (a b : Fin 3) : UExpr 12 :=
  let sa := getV3 s a
  let sb := getV3 s b
  uMul (cubeLinkExpr v a sa) (cubeLinkExpr (setV3 v a sa) b sb)

private def cubeDefectExpr (s : V3) (v : V3) (a b : Fin 3) : UExpr 12 :=
  uSub (uOne 12) (uMul (cubeTwoStepExpr s v a b) (uAdj (cubeTwoStepExpr s v b a)))

private def cubeCommExpr (s : V3) (v : V3) (a b : Fin 3) : UExpr 12 :=
  uSub (cubeTwoStepExpr s v a b) (cubeTwoStepExpr s v b a)

private def cubeDerivCommExpr (s : V3) (v : V3) (a b c : Fin 3) : UExpr 12 :=
  let sa := getV3 s a
  let sb := getV3 s b
  let sc := getV3 s c
  let vc := setV3 v c sc
  let vab := setV3 (setV3 v a sa) b sb
  uSub (uMul (cubeLinkExpr v c sc) (cubeCommExpr s vc a b))
    (uMul (cubeCommExpr s v a b) (cubeLinkExpr vab c sc))

private def allV3 : List V3 :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

def cornerOfSign (s : V3) : V3 :=
  (!s.1, !s.2.1, !s.2.2)

private def cubeCornerLhsChunk (s : V3) : UExpr 12 :=
  let v := cornerOfSign s
  let dc012 := cubeDerivCommExpr s v 0 1 2
  let dc021 := cubeDerivCommExpr s v 0 2 1
  let dc120 := cubeDerivCommExpr s v 1 2 0
  uInner dc012 dc012 ++ uInner dc021 dc021 ++ uInner dc120 dc120

private def cubeCornerCubicChunk (s : V3) : UExpr 12 :=
  let v := cornerOfSign s
  uScale 12 (uMul (uMul (cubeDefectExpr s v 0 1) (cubeDefectExpr s v 1 2))
    (cubeDefectExpr s v 2 0))

private def cubeEdgePlaqExpr (v : V3) (a b : Fin 3) : UExpr 12 :=
  let eb := !getV3 v b
  let va := setV3 v a true
  let vb := setV3 v b eb
  uMul (uMul (cubeLinkExpr v a true) (cubeLinkExpr va b eb))
    (uMul (uAdj (cubeLinkExpr vb a true)) (uAdj (cubeLinkExpr v b eb)))

private def cubeAxisEdgeChunks (a b₁ b₂ : Fin 3) : List (UExpr 12) :=
  allV3.filterMap fun v =>
    if getV3 v a == false then
      let B₁ := uSub (uOne 12) (cubeEdgePlaqExpr v a b₁)
      let B₂ := uSub (uOne 12) (cubeEdgePlaqExpr v a b₂)
      some (uScale (-16) (uInner B₁ B₂))
    else none

private def cubeAllChunks : List (UExpr 12) :=
  allV3.map cubeCornerLhsChunk ++
    cubeAxisEdgeChunks 0 1 2 ++
    cubeAxisEdgeChunks 1 0 2 ++
    cubeAxisEdgeChunks 2 0 1 ++
    allV3.map cubeCornerCubicChunk

set_option maxRecDepth 4096 in
private theorem cube_transverse_chunks_isZero :
    isZeroUExprChunks cubeAllChunks = true := by
  decide

/-! ## Section 4: Lattice Realization of the 3-Cube Identity, `ℓ¹` Summability, and Main Theorem -/

private def vertOfEdge12 : Fin 12 → V3 × Fin 3
  | 0  => ((false, false, false), 0)
  | 1  => ((false, false, true),  0)
  | 2  => ((false, true,  false), 0)
  | 3  => ((false, true,  true),  0)
  | 4  => ((false, false, false), 1)
  | 5  => ((false, false, true),  1)
  | 6  => ((true,  false, false), 1)
  | 7  => ((true,  false, true),  1)
  | 8  => ((false, false, false), 2)
  | 9  => ((false, true,  false), 2)
  | 10 => ((true,  false, false), 2)
  | 11 => ((true,  true,  false), 2)

private theorem vertOfEdge12_edgeIdx12 (v : V3) (a : Fin 3) :
    vertOfEdge12 (edgeIdx12 v a) = (setV3 v a false, a) := by
  rcases v with ⟨b₀, b₁, b₂⟩
  cases b₀ <;> cases b₁ <;> cases b₂ <;> fin_cases a <;> rfl

def axisOf3 (t : AxisTriple4D) : Fin 3 → Fin 4
  | 0 => t.1.1
  | 1 => t.1.2.1
  | 2 => t.1.2.2

private theorem axisOf3_ne (t : AxisTriple4D) {a b : Fin 3} (h : a ≠ b) :
    axisOf3 t a ≠ axisOf3 t b := by
  have h01 : t.1.1 ≠ t.1.2.1 := ne_of_lt t.2.1
  have h12 : t.1.2.1 ≠ t.1.2.2 := ne_of_lt t.2.2
  have h02 : t.1.1 ≠ t.1.2.2 := ne_of_lt (lt_trans t.2.1 t.2.2)
  fin_cases a <;> fin_cases b
  · exact absurd rfl h
  · exact h01
  · exact h02
  · exact h01.symm
  · exact absurd rfl h
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact absurd rfl h

def cubeSite (z : SiteZ4) (t : AxisTriple4D) (v : V3) : SiteZ4 :=
  let z₀ := if v.1 then shiftSiteZ4 z t.1.1 else z
  let z₁ := if v.2.1 then shiftSiteZ4 z₀ t.1.2.1 else z₀
  if v.2.2 then shiftSiteZ4 z₁ t.1.2.2 else z₁

private theorem cubeSite_apply (z : SiteZ4) (t : AxisTriple4D) (v : V3) (μ : Fin 4) :
    cubeSite z t v μ =
      z μ + (if μ = t.1.1 ∧ v.1 = true then 1 else 0) +
        (if μ = t.1.2.1 ∧ v.2.1 = true then 1 else 0) +
        (if μ = t.1.2.2 ∧ v.2.2 = true then 1 else 0) := by
  rcases t with ⟨⟨i, j, k⟩, hij, hjk⟩
  dsimp only at hij hjk ⊢
  rcases v with ⟨b₀, b₁, b₂⟩
  fin_cases i <;> fin_cases j <;> try { exact absurd hij (by decide) }
  all_goals
    fin_cases k <;> try { exact absurd hjk (by decide) }
    all_goals
      fin_cases μ <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
        simp [cubeSite, shiftSiteZ4]

private def cubeVars (U : LinkField (SUN 2)) (z : SiteZ4) (t : AxisTriple4D) : Fin 12 → SUN 2 :=
  fun m => U (cubeSite z t (vertOfEdge12 m).1, axisOf3 t (vertOfEdge12 m).2)

private theorem cubeSite_setV3_true (z : SiteZ4) (t : AxisTriple4D) (v : V3) (a : Fin 3)
    (hv : getV3 v a = false) :
    cubeSite z t (setV3 v a true) = shiftSiteZ4 (cubeSite z t v) (axisOf3 t a) := by
  ext μ
  rw [cubeSite_apply]
  rcases t with ⟨⟨i, j, k⟩, hij, hjk⟩
  dsimp only at hij hjk ⊢
  rcases v with ⟨b₀, b₁, b₂⟩
  fin_cases i <;> fin_cases j <;> try { exact absurd hij (by decide) }
  all_goals
    fin_cases k <;> try { exact absurd hjk (by decide) }
    all_goals
      fin_cases a <;> dsimp [getV3] at hv <;> subst hv <;>
        fin_cases μ <;>
        simp [setV3, axisOf3, shiftSiteZ4, cubeSite_apply]

private theorem cubeSite_setV3_valid (z : SiteZ4) (t : AxisTriple4D)
    (v : V3) (a : Fin 3) (dir : Bool) (hv : getV3 v a = !dir) :
    cubeSite z t (setV3 v a dir) = signedShiftZ4 (cubeSite z t v) (axisOf3 t a) dir := by
  cases dir
  · have hv' : getV3 v a = true := hv
    have hset : setV3 (setV3 v a false) a true = v := by
      rcases v with ⟨b₀, b₁, b₂⟩
      fin_cases a <;> dsimp [getV3] at hv' <;> subst hv' <;> rfl
    have hfalse : getV3 (setV3 v a false) a = false := by
      rcases v with ⟨b₀, b₁, b₂⟩; fin_cases a <;> rfl
    have hsh := cubeSite_setV3_true z t (setV3 v a false) a hfalse
    rw [hset] at hsh
    simp only [signedShiftZ4, Bool.false_eq_true, ↓reduceIte]
    rw [hsh, unShiftSiteZ4_shiftSiteZ4]
  · simp only [signedShiftZ4, ↓reduceIte]
    exact cubeSite_setV3_true z t v a hv

private theorem eval_cubeLinkExpr_valid (U : LinkField (SUN 2)) (z : SiteZ4) (t : AxisTriple4D)
    (v : V3) (a : Fin 3) (dir : Bool) (hv : getV3 v a = !dir) :
    evalUExprMat (cubeVars U z t) (cubeLinkExpr v a dir) =
      (signedLinkZ4 U (cubeSite z t v) (axisOf3 t a) dir).1 := by
  cases dir
  · have hsh := cubeSite_setV3_valid z t v a false hv
    simp only [signedShiftZ4, Bool.false_eq_true, ↓reduceIte] at hsh
    have hset2 : setV3 (setV3 v a false) a false = setV3 v a false := by
      rcases v with ⟨b₀, b₁, b₂⟩; fin_cases a <;> rfl
    simp only [cubeLinkExpr, Bool.false_eq_true, ↓reduceIte, uGen, evalUExprMat, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, one_smul, evalUWord,
      List.prod_cons, List.prod_nil, Matrix.mul_one, evalUTok, cubeVars, vertOfEdge12_edgeIdx12,
      hset2, signedLinkZ4]
    rw [hsh]
  · have hv' : getV3 v a = false := hv
    have hself : setV3 v a false = v := by
      rcases v with ⟨b₀, b₁, b₂⟩
      fin_cases a <;> dsimp [getV3] at hv' <;> subst hv' <;> rfl
    simp only [cubeLinkExpr, ↓reduceIte, uGen, evalUExprMat, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Int.cast_one, one_smul, evalUWord, List.prod_cons,
      List.prod_nil, Matrix.mul_one, evalUTok, cubeVars, vertOfEdge12_edgeIdx12, hself,
      signedLinkZ4]

private theorem getV3_setV3_self (v : V3) (a : Fin 3) (c : Bool) :
    getV3 (setV3 v a c) a = c := by
  rcases v with ⟨b₀, b₁, b₂⟩; fin_cases a <;> rfl

private theorem getV3_setV3_ne (v : V3) {a b : Fin 3} (h : a ≠ b) (c : Bool) :
    getV3 (setV3 v a c) b = getV3 v b := by
  rcases v with ⟨b₀, b₁, b₂⟩; fin_cases a <;> fin_cases b <;> simp_all [getV3, setV3]

private theorem getV3_cornerOfSign (s : V3) (a : Fin 3) :
    getV3 (cornerOfSign s) a = !getV3 s a := by
  rcases s with ⟨b₀, b₁, b₂⟩; fin_cases a <;> rfl

private theorem eval_cubeTwoStep_valid (U : LinkField (SUN 2)) (z : SiteZ4) (t : AxisTriple4D)
    (s v : V3) {a b : Fin 3} (hab : a ≠ b)
    (hva : getV3 v a = !getV3 s a) (hvb : getV3 v b = !getV3 s b)
    (hs4 : AxisSign4D) (hsa : hs4 (axisOf3 t a) = getV3 s a)
    (hsb : hs4 (axisOf3 t b) = getV3 s b) :
    evalUExprMat (cubeVars U z t) (cubeTwoStepExpr s v a b) =
      (twoStepTransportZ4 U hs4 (cubeSite z t v) (axisOf3 t a) (axisOf3 t b)).1 := by
  unfold cubeTwoStepExpr twoStepTransportZ4
  rw [evalUExprMat_mul, eval_cubeLinkExpr_valid U z t v a (getV3 s a) hva]
  have hvb' : getV3 (setV3 v a (getV3 s a)) b = !getV3 s b := by
    rw [getV3_setV3_ne v hab, hvb]
  rw [eval_cubeLinkExpr_valid U z t (setV3 v a (getV3 s a)) b (getV3 s b) hvb',
    cubeSite_setV3_valid z t v a (getV3 s a) hva, hsa, hsb]
  rfl

private theorem eval_cubeDefect_corner (U : LinkField (SUN 2)) (z : SiteZ4) (t : AxisTriple4D)
    (s : V3) {a b : Fin 3} (hab : a ≠ b)
    (hs4 : AxisSign4D) (hsa : hs4 (axisOf3 t a) = getV3 s a)
    (hsb : hs4 (axisOf3 t b) = getV3 s b) :
    evalUExprMat (cubeVars U z t) (cubeDefectExpr s (cornerOfSign s) a b) =
      signedPlaquetteDefectMatZ4 U hs4 (cubeSite z t (cornerOfSign s))
        (axisOf3 t a) (axisOf3 t b) := by
  unfold cubeDefectExpr signedPlaquetteDefectMatZ4 signedPlaquetteHolonomyZ4
  rw [evalUExprMat_sub, evalUExprMat_one, evalUExprMat_mul, evalUExprMat_adj,
    eval_cubeTwoStep_valid U z t s (cornerOfSign s) hab (getV3_cornerOfSign s a)
      (getV3_cornerOfSign s b) hs4 hsa hsb,
    eval_cubeTwoStep_valid U z t s (cornerOfSign s) hab.symm (getV3_cornerOfSign s b)
      (getV3_cornerOfSign s a) hs4 hsb hsa]
  rfl

private theorem eval_cubeDerivComm_corner (U : LinkField (SUN 2)) (z : SiteZ4) (t : AxisTriple4D)
    (s : V3) {a b c : Fin 3} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hs4 : AxisSign4D) (hsa : hs4 (axisOf3 t a) = getV3 s a)
    (hsb : hs4 (axisOf3 t b) = getV3 s b) (hsc : hs4 (axisOf3 t c) = getV3 s c) :
    evalUExprMat (cubeVars U z t) (cubeDerivCommExpr s (cornerOfSign s) a b c) =
      covariantDerivCommutatorMatZ4 U hs4 (cubeSite z t (cornerOfSign s))
        (axisOf3 t a) (axisOf3 t b) (axisOf3 t c) := by
  set v := cornerOfSign s
  set sa := getV3 s a
  set sb := getV3 s b
  set sc := getV3 s c
  set vc := setV3 v c sc
  set vab := setV3 (setV3 v a sa) b sb
  have hva : getV3 v a = !sa := getV3_cornerOfSign s a
  have hvb : getV3 v b = !sb := getV3_cornerOfSign s b
  have hvc : getV3 v c = !sc := getV3_cornerOfSign s c
  have hvca : getV3 vc a = !sa := by rw [getV3_setV3_ne v hca sc, hva]
  have hvcb : getV3 vc b = !sb := by rw [getV3_setV3_ne v hcb sc, hvb]
  have hvabc : getV3 vab c = !sc := by
    rw [getV3_setV3_ne _ hcb.symm sb, getV3_setV3_ne v hca.symm sa, hvc]
  unfold cubeDerivCommExpr cubeCommExpr covariantDerivCommutatorMatZ4 covariantCommutatorMatZ4
  simp only [evalUExprMat_sub, evalUExprMat_mul]
  rw [eval_cubeLinkExpr_valid U z t v c sc hvc,
    eval_cubeTwoStep_valid U z t s vc hab hvca hvcb hs4 hsa hsb,
    eval_cubeTwoStep_valid U z t s vc hab.symm hvcb hvca hs4 hsb hsa,
    eval_cubeTwoStep_valid U z t s v hab hva hvb hs4 hsa hsb,
    eval_cubeTwoStep_valid U z t s v hab.symm hvb hva hs4 hsb hsa,
    eval_cubeLinkExpr_valid U z t vab c sc hvabc]
  have hsh_vc : cubeSite z t vc = signedShiftZ4 (cubeSite z t v) (axisOf3 t c) sc :=
    cubeSite_setV3_valid z t v c sc hvc
  have hsh_va : cubeSite z t (setV3 v a sa) = signedShiftZ4 (cubeSite z t v) (axisOf3 t a) sa :=
    cubeSite_setV3_valid z t v a sa hva
  have hva_b : getV3 (setV3 v a sa) b = !sb := by rw [getV3_setV3_ne v hab sa, hvb]
  have hsh_vab : cubeSite z t vab =
      signedShiftZ4 (signedShiftZ4 (cubeSite z t v) (axisOf3 t a) sa) (axisOf3 t b) sb := by
    dsimp [vab]
    rw [cubeSite_setV3_valid z t (setV3 v a sa) b sb hva_b, hsh_va]
  rw [hsh_vc, hsh_vab, hsa, hsb, hsc]

private theorem eval_cubeEdgePlaq_valid (U : LinkField (SUN 2)) (z : SiteZ4) (t : AxisTriple4D)
    (v : V3) {a b : Fin 3} (hab : a ≠ b) (hva : getV3 v a = false) :
    evalUExprMat (cubeVars U z t) (uSub (uOne 12) (cubeEdgePlaqExpr v a b)) =
      linkDefectMatZ4 U (cubeSite z t v, axisOf3 t a) (axisOf3 t b) (!getV3 v b) := by
  set eb := !getV3 v b
  have hvb : getV3 v b = !eb := by simp [eb]
  have hva' : getV3 v a = !true := hva
  have hvab : getV3 (setV3 v a true) b = !eb := by rw [getV3_setV3_ne v hab true, hvb]
  have hvba : getV3 (setV3 v b eb) a = !true := by rw [getV3_setV3_ne v hab.symm eb, hva']
  unfold cubeEdgePlaqExpr linkDefectMatZ4 linkOrientedPlaquetteZ4
  rw [evalUExprMat_sub, evalUExprMat_one]
  simp only [evalUExprMat_mul, evalUExprMat_adj]
  rw [eval_cubeLinkExpr_valid U z t v a true hva',
    eval_cubeLinkExpr_valid U z t (setV3 v a true) b eb hvab,
    eval_cubeLinkExpr_valid U z t (setV3 v b eb) a true hvba,
    eval_cubeLinkExpr_valid U z t v b eb hvb]
  have hsh_a : cubeSite z t (setV3 v a true) =
      shiftSiteZ4 (cubeSite z t v) (axisOf3 t a) := by
    simpa [signedShiftZ4] using cubeSite_setV3_valid z t v a true hva'
  have hsh_b : cubeSite z t (setV3 v b eb) =
      signedShiftZ4 (cubeSite z t v) (axisOf3 t b) eb :=
    cubeSite_setV3_valid z t v b eb hvb
  rw [hsh_a, hsh_b]
  congr 1
  have h1 : (signedLinkZ4 U (cubeSite z t v) (axisOf3 t a) true).1 =
      (U (cubeSite z t v, axisOf3 t a)).1 := rfl
  have h2 : ((signedLinkZ4 U (signedShiftZ4 (cubeSite z t v) (axisOf3 t b) eb)
      (axisOf3 t a) true).1)ᴴ =
      ((U (signedShiftZ4 (cubeSite z t v) (axisOf3 t b) eb, axisOf3 t a))⁻¹).1 := rfl
  have h3 : ((signedLinkZ4 U (cubeSite z t v) (axisOf3 t b) eb).1)ᴴ =
      ((signedLinkZ4 U (cubeSite z t v) (axisOf3 t b) eb)⁻¹).1 := rfl
  rw [h1, h2, h3]
  simp only [Submonoid.coe_mul, Matrix.mul_assoc]

/-! ### Pointwise 3-Cube Lattice Evaluation and Link Defect-Force Identity -/

private def fourthAxis (t : AxisTriple4D) : Fin 4 :=
  ⟨6 - t.1.1.1 - t.1.2.1.1 - t.1.2.2.1, by
    rcases t with ⟨⟨i, j, k⟩, hij, hjk⟩
    dsimp only at hij hjk ⊢
    fin_cases i <;> fin_cases j <;> try { exact absurd hij (by decide) }
    all_goals
      fin_cases k <;> try { exact absurd hjk (by decide) }
      all_goals decide⟩

private def signFromV3 (t : AxisTriple4D) (s : V3) (b₄ : Bool) : AxisSign4D :=
  fun μ =>
    if μ = t.1.1 then s.1
    else if μ = t.1.2.1 then s.2.1
    else if μ = t.1.2.2 then s.2.2
    else b₄

private def signEquivV3 (t : AxisTriple4D) : (V3 × Bool) ≃ AxisSign4D where
  toFun p := signFromV3 t p.1 p.2
  invFun s := ((s t.1.1, s t.1.2.1, s t.1.2.2), s (fourthAxis t))
  left_inv p := by
    rcases p with ⟨⟨b₀, b₁, b₂⟩, b₄⟩
    rcases t with ⟨⟨i, j, k⟩, hij, hjk⟩
    dsimp only at hij hjk ⊢
    fin_cases i <;> fin_cases j <;> try { exact absurd hij (by decide) }
    all_goals
      fin_cases k <;> try { exact absurd hjk (by decide) }
      all_goals simp [signFromV3, fourthAxis]
  right_inv s := by
    ext μ
    rcases t with ⟨⟨i, j, k⟩, hij, hjk⟩
    dsimp only at hij hjk ⊢
    fin_cases i <;> fin_cases j <;> try { exact absurd hij (by decide) }
    all_goals
      fin_cases k <;> try { exact absurd hjk (by decide) }
      all_goals fin_cases μ <;> simp [signFromV3, fourthAxis]

private theorem signFromV3_axisOf3 (t : AxisTriple4D) (s : V3) (b₄ : Bool) (a : Fin 3) :
    signFromV3 t s b₄ (axisOf3 t a) = getV3 s a := by
  rcases t with ⟨⟨i, j, k⟩, hij, hjk⟩
  dsimp only at hij hjk ⊢
  rcases s with ⟨b₀, b₁, b₂⟩
  fin_cases i <;> fin_cases j <;> try { exact absurd hij (by decide) }
  all_goals
    fin_cases k <;> try { exact absurd hjk (by decide) }
    all_goals fin_cases a <;> simp [signFromV3, axisOf3, getV3]

private theorem eval_cubeCornerLhsChunk (U : LinkField (SUN 2)) (z : SiteZ4)
    (t : AxisTriple4D) (s : V3) (b₄ : Bool) :
    evalUTrace (cubeVars U z t) (cubeCornerLhsChunk s) =
      let hs4 := signFromV3 t s b₄
      let xc := cubeSite z t (cornerOfSign s)
      quatMatNormSq (covariantDerivCommutatorMatZ4 U hs4 xc t.1.1 t.1.2.1 t.1.2.2) +
        quatMatNormSq (covariantDerivCommutatorMatZ4 U hs4 xc t.1.1 t.1.2.2 t.1.2.1) +
        quatMatNormSq (covariantDerivCommutatorMatZ4 U hs4 xc t.1.2.1 t.1.2.2 t.1.1) := by
  dsimp only [cubeCornerLhsChunk]
  change evalUTrace (cubeVars U z t)
    (uAdd (uAdd (uInner (cubeDerivCommExpr s (cornerOfSign s) 0 1 2)
        (cubeDerivCommExpr s (cornerOfSign s) 0 1 2))
      (uInner (cubeDerivCommExpr s (cornerOfSign s) 0 2 1)
        (cubeDerivCommExpr s (cornerOfSign s) 0 2 1)))
      (uInner (cubeDerivCommExpr s (cornerOfSign s) 1 2 0)
        (cubeDerivCommExpr s (cornerOfSign s) 1 2 0))) = _
  rw [evalUTrace_add, evalUTrace_add, ← quatMatNormSq_evalUExprMat,
    ← quatMatNormSq_evalUExprMat, ← quatMatNormSq_evalUExprMat]
  have h0 := signFromV3_axisOf3 t s b₄ 0
  have h1 := signFromV3_axisOf3 t s b₄ 1
  have h2 := signFromV3_axisOf3 t s b₄ 2
  rw [eval_cubeDerivComm_corner U z t s (by decide) (by decide) (by decide) _ h0 h1 h2,
    eval_cubeDerivComm_corner U z t s (by decide) (by decide) (by decide) _ h0 h2 h1,
    eval_cubeDerivComm_corner U z t s (by decide) (by decide) (by decide) _ h1 h2 h0]
  rfl

private theorem eval_cubeCornerCubicChunk (U : LinkField (SUN 2)) (z : SiteZ4)
    (t : AxisTriple4D) (s : V3) (b₄ : Bool) :
    evalUTrace (cubeVars U z t) (cubeCornerCubicChunk s) =
      let hs4 := signFromV3 t s b₄
      let xc := cubeSite z t (cornerOfSign s)
      12 * quatMatRe (signedPlaquetteDefectMatZ4 U hs4 xc t.1.1 t.1.2.1 *
        signedPlaquetteDefectMatZ4 U hs4 xc t.1.2.1 t.1.2.2 *
        signedPlaquetteDefectMatZ4 U hs4 xc t.1.2.2 t.1.1) := by
  dsimp only [cubeCornerCubicChunk]
  rw [evalUTrace_scale, ← quatMatRe_evalUExprMat, evalUExprMat_mul, evalUExprMat_mul]
  have h0 := signFromV3_axisOf3 t s b₄ 0
  have h1 := signFromV3_axisOf3 t s b₄ 1
  have h2 := signFromV3_axisOf3 t s b₄ 2
  rw [eval_cubeDefect_corner U z t s (by decide) _ h0 h1,
    eval_cubeDefect_corner U z t s (by decide) _ h1 h2,
    eval_cubeDefect_corner U z t s (by decide) _ h2 h0]
  norm_num; rfl

def edgeVertOfSigns (a b₁ b₂ : Fin 3) (ε₁ ε₂ : Bool) : V3 :=
  setV3 (setV3 (setV3 (false, false, false) b₁ (!ε₁)) b₂ (!ε₂)) a false

private theorem eval_cubeAxisEdgeChunks (U : LinkField (SUN 2)) (z : SiteZ4)
    (t : AxisTriple4D) {a b₁ b₂ : Fin 3}
    (ha₁ : a ≠ b₁) (ha₂ : a ≠ b₂) (hb₁₂ : b₁ ≠ b₂) :
    ((cubeAxisEdgeChunks a b₁ b₂).map (evalUTrace (cubeVars U z t))).sum =
      -16 * ∑ p : Bool × Bool,
        quatMatInner
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns a b₁ b₂ p.1 p.2), axisOf3 t a)
            (axisOf3 t b₁) p.1)
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns a b₁ b₂ p.1 p.2), axisOf3 t a)
            (axisOf3 t b₂) p.2) := by
  have heval_v : ∀ v : V3, getV3 v a = false →
      evalUTrace (cubeVars U z t)
        (uScale (-16) (uInner (uSub (uOne 12) (cubeEdgePlaqExpr v a b₁))
          (uSub (uOne 12) (cubeEdgePlaqExpr v a b₂)))) =
      -16 * quatMatInner
        (linkDefectMatZ4 U (cubeSite z t v, axisOf3 t a) (axisOf3 t b₁) (!getV3 v b₁))
        (linkDefectMatZ4 U (cubeSite z t v, axisOf3 t a) (axisOf3 t b₂) (!getV3 v b₂)) := by
    intro v hva
    rw [evalUTrace_scale, ← quatMatInner_evalUExprMat,
      eval_cubeEdgePlaq_valid U z t v ha₁ hva,
      eval_cubeEdgePlaq_valid U z t v ha₂ hva]
    norm_num
  fin_cases a <;> fin_cases b₁ <;> fin_cases b₂ <;> try { exact absurd rfl ha₁ } <;>
    try { exact absurd rfl ha₂ } <;> try { exact absurd rfl hb₁₂ }
  all_goals
    change (([_ , _, _, _].map fun v =>
      evalUTrace (cubeVars U z t)
        (uScale (-16) (uInner (uSub (uOne 12) (cubeEdgePlaqExpr v _ _))
          (uSub (uOne 12) (cubeEdgePlaqExpr v _ _))))).sum) = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [heval_v _ rfl, heval_v _ rfl, heval_v _ rfl, heval_v _ rfl]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, getV3, edgeVertOfSigns, setV3, Bool.not_false, Bool.not_true]
    ring

/-- **Pointwise 3-Cube Transverse Identity on `SiteZ4`**:
On the unit 3-cube at `z : SiteZ4` in 3-space `t : AxisTriple4D`, the 16-sign-averaged transverse
derivative-commutator norm squared plus `(12 / 16)` times the 16-sign-averaged cubic defect trace
equals the sum over the 3 cube axes and 4 transverse sign pairs of `2 * ⟨B_{e, b₁, ε₁}, B_{e, b₂, ε₂}⟩`. -/
theorem cube_transverse_site_identity (U : LinkField (SUN 2)) (z : SiteZ4) (t : AxisTriple4D) :
    ((1 / 16 : ℝ) * ∑ s : AxisSign4D,
      let xc := cubeSite z t (cornerOfSign (s t.1.1, s t.1.2.1, s t.1.2.2))
      (quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.1 t.1.2.1 t.1.2.2) +
        quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.1 t.1.2.2 t.1.2.1) +
        quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.2.1 t.1.2.2 t.1.1))) +
    ((12 / 16 : ℝ) * ∑ s : AxisSign4D,
      let xc := cubeSite z t (cornerOfSign (s t.1.1, s t.1.2.1, s t.1.2.2))
      quatMatRe (signedPlaquetteDefectMatZ4 U s xc t.1.1 t.1.2.1 *
        signedPlaquetteDefectMatZ4 U s xc t.1.2.1 t.1.2.2 *
        signedPlaquetteDefectMatZ4 U s xc t.1.2.2 t.1.1)) =
    2 * ∑ p : Bool × Bool,
      (quatMatInner
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 0 1 2 p.1 p.2), axisOf3 t 0)
            (axisOf3 t 1) p.1)
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 0 1 2 p.1 p.2), axisOf3 t 0)
            (axisOf3 t 2) p.2) +
        quatMatInner
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 1 0 2 p.1 p.2), axisOf3 t 1)
            (axisOf3 t 0) p.1)
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 1 0 2 p.1 p.2), axisOf3 t 1)
            (axisOf3 t 2) p.2) +
        quatMatInner
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 2 0 1 p.1 p.2), axisOf3 t 2)
            (axisOf3 t 0) p.1)
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 2 0 1 p.1 p.2), axisOf3 t 2)
            (axisOf3 t 1) p.2)) := by
  have hz := evalUTrace_sum_chunks_eq_zero (cubeVars U z t) cube_transverse_chunks_isZero
  unfold cubeAllChunks at hz
  simp only [List.map_append, List.sum_append] at hz
  rw [eval_cubeAxisEdgeChunks U z t (by decide) (by decide) (by decide),
    eval_cubeAxisEdgeChunks U z t (by decide) (by decide) (by decide),
    eval_cubeAxisEdgeChunks U z t (by decide) (by decide) (by decide)] at hz
  rw [← (signEquivV3 t).sum_comp, ← (signEquivV3 t).sum_comp]
  rw [Fintype.sum_prod_type (α₁ := V3) (α₂ := Bool),
    Fintype.sum_prod_type (α₁ := V3) (α₂ := Bool)]
  have hsum_v3 : ∀ f : V3 → ℝ, (∑ s₃ : V3, f s₃) = (allV3.map f).sum := by
    intro f
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, allV3,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have hlhs : (∑ s₃ : V3, ∑ b₄ : Bool,
      let s := signEquivV3 t (s₃, b₄)
      let xc := cubeSite z t (cornerOfSign (s t.1.1, s t.1.2.1, s t.1.2.2))
      (quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.1 t.1.2.1 t.1.2.2) +
        quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.1 t.1.2.2 t.1.2.1) +
        quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.2.1 t.1.2.2 t.1.1))) =
      2 * ((allV3.map (cubeCornerLhsChunk)).map (evalUTrace (cubeVars U z t))).sum := by
    rw [List.map_map, ← hsum_v3]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₃ _ => ?_
    simp only [Fintype.sum_bool, Function.comp_apply]
    have hproj : ∀ b₄ : Bool,
        ((signEquivV3 t (s₃, b₄)) t.1.1, (signEquivV3 t (s₃, b₄)) t.1.2.1,
          (signEquivV3 t (s₃, b₄)) t.1.2.2) = s₃ := by
      intro b₄
      have h := (signEquivV3 t).left_inv (s₃, b₄)
      exact congrArg Prod.fst h
    rw [hproj true, hproj false]
    change _ = 2 * evalUTrace (cubeVars U z t) (cubeCornerLhsChunk s₃)
    have ht := eval_cubeCornerLhsChunk U z t s₃ true
    have hf := eval_cubeCornerLhsChunk U z t s₃ false
    dsimp [signEquivV3] at ht hf ⊢
    linarith
  have hcub : 12 * (∑ s₃ : V3, ∑ b₄ : Bool,
      let s := signEquivV3 t (s₃, b₄)
      let xc := cubeSite z t (cornerOfSign (s t.1.1, s t.1.2.1, s t.1.2.2))
      quatMatRe (signedPlaquetteDefectMatZ4 U s xc t.1.1 t.1.2.1 *
        signedPlaquetteDefectMatZ4 U s xc t.1.2.1 t.1.2.2 *
        signedPlaquetteDefectMatZ4 U s xc t.1.2.2 t.1.1)) =
      2 * ((allV3.map (cubeCornerCubicChunk)).map (evalUTrace (cubeVars U z t))).sum := by
    rw [List.map_map, ← hsum_v3, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₃ _ => ?_
    simp only [Fintype.sum_bool, Function.comp_apply]
    have hproj : ∀ b₄ : Bool,
        ((signEquivV3 t (s₃, b₄)) t.1.1, (signEquivV3 t (s₃, b₄)) t.1.2.1,
          (signEquivV3 t (s₃, b₄)) t.1.2.2) = s₃ := by
      intro b₄
      exact congrArg Prod.fst ((signEquivV3 t).left_inv (s₃, b₄))
    rw [hproj true, hproj false]
    change _ = 2 * evalUTrace (cubeVars U z t) (cubeCornerCubicChunk s₃)
    have ht := eval_cubeCornerCubicChunk U z t s₃ true
    have hf := eval_cubeCornerCubicChunk U z t s₃ false
    dsimp [signEquivV3] at ht hf ⊢
    linarith
  dsimp only at hlhs hcub ⊢
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

/-! ### Link Defect-Force Identity (`D_e² + |J_e|_ℍ²`) -/

private theorem quatMatRe_conj_sun2 (g P : SUN 2) :
    quatMatRe (g * P * g⁻¹).1 = quatMatRe P.1 := by
  change quatMatRe (g.1 * P.1 * (g⁻¹).1) = quatMatRe P.1
  rw [quatMatRe_mul_comm, ← Matrix.mul_assoc]
  have hinv : (g⁻¹).1 * g.1 = 1 := sun2_conjTranspose_mul g
  rw [hinv, Matrix.one_mul]

private theorem plaquetteDefectZ4_eq_one_sub_re (U : LinkField (SUN 2)) (p : PlaquetteZ4) :
    plaquetteDefectZ4 U p = 1 - quatMatRe (plaquetteHolonomyZ4 U p).1 := by
  unfold plaquetteDefectZ4 quatMatRe
  norm_num

private theorem one_sub_re_linkOrientedPlaquette_true (U : LinkField (SUN 2)) (e : LinkZ4)
    {ν : Fin 4} (h : e.2 ≠ ν) :
    1 - quatMatRe (linkOrientedPlaquetteZ4 U e ν true).1 =
      plaquetteDefectZ4 U (unorderedPlaquetteZ4 e.1 e.2 ν h) := by
  rcases e with ⟨x, μ⟩
  rw [plaquetteDefectZ4_eq_one_sub_re]
  congr 1
  unfold unorderedPlaquetteZ4
  by_cases hlt : μ < ν
  · simp only [hlt, ↓reduceDIte]
    rfl
  · simp only [hlt, ↓reduceDIte]
    have hinv : linkOrientedPlaquetteZ4 U (x, μ) ν true =
        (plaquetteHolonomyZ4 U ⟨(x, ν, μ), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩)⁻¹ := by
      unfold linkOrientedPlaquetteZ4 plaquetteHolonomyZ4 signedLinkZ4 signedShiftZ4
      simp only [↓reduceIte]
      group
    rw [hinv, sun2_inv_val, quatMatRe_conjTranspose]

private theorem one_sub_re_linkOrientedPlaquette_false (U : LinkField (SUN 2)) (e : LinkZ4)
    {ν : Fin 4} (h : e.2 ≠ ν) :
    1 - quatMatRe (linkOrientedPlaquetteZ4 U e ν false).1 =
      plaquetteDefectZ4 U (unorderedPlaquetteZ4 (unShiftSiteZ4 e.1 ν) e.2 ν h) := by
  rcases e with ⟨x, μ⟩
  dsimp only at h ⊢
  rw [plaquetteDefectZ4_eq_one_sub_re]
  congr 1
  set y := unShiftSiteZ4 x ν
  have hy : shiftSiteZ4 y ν = x := shiftSiteZ4_unShiftSiteZ4 x ν
  have hy_m : unShiftSiteZ4 (shiftSiteZ4 x μ) ν = shiftSiteZ4 y μ :=
    (shiftSiteZ4_unShiftSiteZ4_comm x h.symm).symm
  rw [← quatMatRe_conj_sun2 (U (y, ν)) (linkOrientedPlaquetteZ4 U (x, μ) ν false)]
  unfold unorderedPlaquetteZ4
  by_cases hlt : μ < ν
  · simp only [hlt, ↓reduceDIte]
    have hinv : U (y, ν) * linkOrientedPlaquetteZ4 U (x, μ) ν false * (U (y, ν))⁻¹ =
        (plaquetteHolonomyZ4 U ⟨(y, μ, ν), hlt⟩)⁻¹ := by
      unfold linkOrientedPlaquetteZ4 plaquetteHolonomyZ4 signedLinkZ4 signedShiftZ4
      simp only [Bool.false_eq_true, ↓reduceIte, hy_m]
      conv_lhs => rw [← hy]
      simp only [unShiftSiteZ4_shiftSiteZ4]
      group
    rw [hinv, sun2_inv_val, quatMatRe_conjTranspose]
  · simp only [hlt, ↓reduceDIte]
    have heq : U (y, ν) * linkOrientedPlaquetteZ4 U (x, μ) ν false * (U (y, ν))⁻¹ =
        plaquetteHolonomyZ4 U ⟨(y, ν, μ), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩ := by
      unfold linkOrientedPlaquetteZ4 plaquetteHolonomyZ4 signedLinkZ4 signedShiftZ4
      simp only [Bool.false_eq_true, ↓reduceIte, hy_m]
      conv_lhs => rw [← hy]
      simp only [unShiftSiteZ4_shiftSiteZ4]
      group
    rw [heq]

private theorem quatMatNormSq_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatNormSq (∑ a ∈ s, f a) =
      (∑ a ∈ s, quatMatNormSq (f a)) +
        ∑ a ∈ s, ∑ b ∈ s.erase a, quatMatInner (f a) (f b) := by
  unfold quatMatNormSq
  rw [quatMatInner_sum_left]
  have hsplit : ∀ a ∈ s, quatMatInner (f a) (∑ b ∈ s, f b) =
      quatMatInner (f a) (f a) + ∑ b ∈ s.erase a, quatMatInner (f a) (f b) := by
    intro a ha
    rw [quatMatInner_sum_right, ← Finset.add_sum_erase s (fun b => quatMatInner (f a) (f b)) ha]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]

/-- **Pointwise Link Defect-Force Decomposition**:
At every link `e = (x, μ)`, `D_e(U)² + |J_e(U)|_ℍ²` splits into the tangential pair norm squared
`∑_{ν ≠ μ} |B_{e, ν, +} + B_{e, ν, -}|_ℍ²` plus the perpendicular pair inner products
`∑_{ν₁ ≠ μ} ∑_{ν₂ ≠ μ, ν₂ ≠ ν₁} ∑_{ε₁, ε₂} ⟨B_{e, ν₁, ε₁}, B_{e, ν₂, ε₂}⟩_ℍ`. -/
theorem linkDefectSum_sq_add_linkForce_normSq (U : LinkField (SUN 2)) (e : LinkZ4) :
    linkDefectSumZ4 U e ^ 2 + quatMatNormSq (linkForceMatZ4 U e) =
      (∑ ν : { ν : Fin 4 // e.2 ≠ ν },
        quatMatNormSq (linkDefectMatZ4 U e ν.1 true + linkDefectMatZ4 U e ν.1 false)) +
      (∑ ν₁ : { ν : Fin 4 // e.2 ≠ ν },
        ∑ ν₂ ∈ Finset.univ.erase ν₁,
          ∑ p : Bool × Bool,
            quatMatInner (linkDefectMatZ4 U e ν₁.1 p.1) (linkDefectMatZ4 U e ν₂.1 p.2)) := by
  have hJ_skew : (linkForceMatZ4 U e)ᴴ = -linkForceMatZ4 U e := by
    unfold linkForceMatZ4
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Matrix.conjTranspose_add, quatMatIm_conjTranspose, quatMatIm_conjTranspose, neg_add]
  rw [← quatMatNormSq_scalar_sub_skew (linkDefectSumZ4 U e) hJ_skew]
  have hmat : ((linkDefectSumZ4 U e : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      linkForceMatZ4 U e =
      ∑ ν : { ν : Fin 4 // e.2 ≠ ν },
        (linkDefectMatZ4 U e ν.1 true + linkDefectMatZ4 U e ν.1 false) := by
    unfold linkDefectSumZ4 linkForceMatZ4
    rw [Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← one_sub_re_linkOrientedPlaquette_true U e ν.2,
      ← one_sub_re_linkOrientedPlaquette_false U e ν.2]
    have h1 := sun2_one_sub_eq (linkOrientedPlaquetteZ4 U e ν.1 true)
    have h2 := sun2_one_sub_eq (linkOrientedPlaquetteZ4 U e ν.1 false)
    unfold linkDefectMatZ4
    rw [h1, h2]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hmat, quatMatNormSq_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun ν₁ _ => ?_
  refine Finset.sum_congr rfl fun ν₂ _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, quatMatInner_add_left, quatMatInner_add_right]
  ring

/-! ## Section 5: Translation Equivalences, `ℓ¹` Summability, and Global Bochner Assembly -/

/-- Translation equivalence `z ↦ z + δ` on `ℤ⁴ = SiteZ4`. -/
def addOffsetEquiv (δ : SiteZ4) : SiteZ4 ≃ SiteZ4 where
  toFun z := fun μ => z μ + δ μ
  invFun x := fun μ => x μ - δ μ
  left_inv z := by ext μ; dsimp; omega
  right_inv x := by ext μ; dsimp; omega

private theorem shiftSiteZ4_eq_addOffset (x : SiteZ4) (μ : Fin 4) :
    shiftSiteZ4 x μ = addOffsetEquiv (shiftSiteZ4 0 μ) x := by
  ext ν
  by_cases h : ν = μ <;> simp [shiftSiteZ4, addOffsetEquiv, h]

private theorem unShiftSiteZ4_eq_addOffset (x : SiteZ4) (μ : Fin 4) :
    unShiftSiteZ4 x μ = addOffsetEquiv (unShiftSiteZ4 0 μ) x := by
  ext ν
  by_cases h : ν = μ
  · subst h; simp [unShiftSiteZ4, addOffsetEquiv]; omega
  · simp [unShiftSiteZ4, addOffsetEquiv, h]

private theorem signedShiftZ4_eq_addOffset (x : SiteZ4) (μ : Fin 4) (b : Bool) :
    signedShiftZ4 x μ b = addOffsetEquiv (signedShiftZ4 0 μ b) x := by
  cases b
  · dsimp only [signedShiftZ4, Bool.false_eq_true, ↓reduceIte]
    exact unShiftSiteZ4_eq_addOffset x μ
  · dsimp only [signedShiftZ4, ↓reduceIte]
    exact shiftSiteZ4_eq_addOffset x μ

private theorem cubeSite_eq_addOffset (z : SiteZ4) (t : AxisTriple4D) (v : V3) :
    cubeSite z t v = addOffsetEquiv (cubeSite 0 t v) z := by
  ext μ
  rw [cubeSite_apply z t v μ]
  change _ = z μ + cubeSite 0 t v μ
  rw [cubeSite_apply 0 t v μ]
  simp only [Pi.zero_apply]
  ring

private theorem addOffsetEquiv_comp (δ₁ δ₂ x : SiteZ4) :
    addOffsetEquiv δ₁ (addOffsetEquiv δ₂ x) = addOffsetEquiv (addOffsetEquiv δ₁ δ₂) x := by
  ext μ; dsimp [addOffsetEquiv]; ring

/-- Base site of the shared middle link in the tangential domino identity. -/
def tangentialBaseZ4 (s : AxisSign4D) (x : SiteZ4) (a b : Fin 4) : SiteZ4 :=
  if s b then signedShiftZ4 x a (s a) else unShiftSiteZ4 (signedShiftZ4 x a (s a)) b

private theorem tangentialBaseZ4_eq_addOffset (s : AxisSign4D) (x : SiteZ4) (a b : Fin 4) :
    tangentialBaseZ4 s x a b = addOffsetEquiv (tangentialBaseZ4 s 0 a b) x := by
  unfold tangentialBaseZ4
  split_ifs with hsb
  · exact signedShiftZ4_eq_addOffset x a (s a)
  · rw [unShiftSiteZ4_eq_addOffset (signedShiftZ4 x a (s a)) b,
      signedShiftZ4_eq_addOffset x a (s a), addOffsetEquiv_comp,
      ← unShiftSiteZ4_eq_addOffset (signedShiftZ4 0 a (s a)) b]

/-- Base site of the positively oriented elementary plaquette underlying `signedPlaquetteHolonomyZ4`. -/
def signedPlaqBaseZ4 (s : AxisSign4D) (x : SiteZ4) (a b : Fin 4) : SiteZ4 :=
  let xa := if s a then x else unShiftSiteZ4 x a
  if s b then xa else unShiftSiteZ4 xa b

/-- The base of each signed plaquette is a fixed translation of the lattice. -/
theorem signedPlaqBaseZ4_eq_addOffset (s : AxisSign4D) (x : SiteZ4) (a b : Fin 4) :
    signedPlaqBaseZ4 s x a b = addOffsetEquiv (signedPlaqBaseZ4 s 0 a b) x := by
  unfold signedPlaqBaseZ4
  dsimp only
  cases hsa : s a <;> cases hsb : s b <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [unShiftSiteZ4_eq_addOffset (unShiftSiteZ4 x a) b,
      unShiftSiteZ4_eq_addOffset x a, addOffsetEquiv_comp,
      ← unShiftSiteZ4_eq_addOffset (unShiftSiteZ4 0 a) b]
  · exact unShiftSiteZ4_eq_addOffset x a
  · exact unShiftSiteZ4_eq_addOffset x b
  · ext μ; dsimp [addOffsetEquiv]; ring

public theorem quatMatNormSq_mul_sun2_right (A : Matrix (Fin 2) (Fin 2) ℂ) (M : SUN 2) :
    quatMatNormSq (A * M.1) = quatMatNormSq A := by
  unfold quatMatNormSq
  rw [quatMatInner_eq_re, quatMatInner_eq_re, Matrix.conjTranspose_mul]
  have h : A * M.1 * ((M.1)ᴴ * Aᴴ) = A * (M.1 * (M.1)ᴴ) * Aᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h, sun2_mul_conjTranspose M, Matrix.mul_one]

public theorem quatMatNormSq_mul_sun2_left (M : SUN 2) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatNormSq (M.1 * A) = quatMatNormSq A := by
  unfold quatMatNormSq
  rw [quatMatInner_eq_re, quatMatInner_eq_re, Matrix.conjTranspose_mul,
    quatMatRe_mul_comm (M.1 * A) (Aᴴ * (M.1)ᴴ)]
  have h : Aᴴ * (M.1)ᴴ * (M.1 * A) = Aᴴ * ((M.1)ᴴ * M.1) * A := by
    simp only [Matrix.mul_assoc]
  rw [h, sun2_conjTranspose_mul M, Matrix.mul_one, quatMatRe_mul_comm]

theorem covariantCommutator_eq_defect_mul (U : LinkField (SUN 2)) (s : AxisSign4D)
    (x : SiteZ4) (a b : Fin 4) :
    covariantCommutatorMatZ4 U s x a b =
      signedPlaquetteDefectMatZ4 U s x b a * (twoStepTransportZ4 U s x a b).1 := by
  unfold covariantCommutatorMatZ4 signedPlaquetteDefectMatZ4 signedPlaquetteHolonomyZ4
  rw [Matrix.sub_mul, Matrix.one_mul, Submonoid.coe_mul, Matrix.mul_assoc,
    sun2_inv_val, sun2_conjTranspose_mul, Matrix.mul_one]

public theorem quatMatNormSq_covariantCommutator (U : LinkField (SUN 2)) (s : AxisSign4D)
    (x : SiteZ4) (a b : Fin 4) :
    quatMatNormSq (covariantCommutatorMatZ4 U s x a b) =
      quatMatNormSq (signedPlaquetteDefectMatZ4 U s x b a) := by
  rw [covariantCommutator_eq_defect_mul, quatMatNormSq_mul_sun2_right]

public theorem quatMatNormSq_signedPlaquetteDefect_eq (U : LinkField (SUN 2))
    (s : AxisSign4D) (x : SiteZ4) {a b : Fin 4} (hab : a ≠ b) :
    quatMatNormSq (signedPlaquetteDefectMatZ4 U s x a b) =
      2 * plaquetteDefectZ4 U (unorderedPlaquetteZ4 (signedPlaqBaseZ4 s x a b) a b hab) := by
  set z := signedPlaqBaseZ4 s x a b
  unfold signedPlaquetteDefectMatZ4
  rw [quatMatNormSq_one_sub_sun2, ← one_sub_re_linkOrientedPlaquette_true U (z, a) hab]
  congr 2
  unfold signedPlaquetteHolonomyZ4 twoStepTransportZ4
  cases hsa : s a <;> cases hsb : s b
  · -- s a = false, s b = false: z = (x - e_a) - e_b
    have hz : z = unShiftSiteZ4 (unShiftSiteZ4 x a) b := by simp [z, signedPlaqBaseZ4, hsa, hsb]
    have hx_a : unShiftSiteZ4 x a = shiftSiteZ4 z b := by rw [hz, shiftSiteZ4_unShiftSiteZ4]
    have hx_b : unShiftSiteZ4 x b = shiftSiteZ4 z a := by
      rw [hz, unShiftSiteZ4_comm' x hab, shiftSiteZ4_unShiftSiteZ4]
    have hx_ab : unShiftSiteZ4 (shiftSiteZ4 z b) b = z := unShiftSiteZ4_shiftSiteZ4 z b
    have hx_ba : unShiftSiteZ4 (shiftSiteZ4 z a) a = z := unShiftSiteZ4_shiftSiteZ4 z a
    rw [← quatMatRe_conj_sun2 (U (z, a) * U (shiftSiteZ4 z a, b))]
    congr 1; apply congrArg Subtype.val
    simp only [signedLinkZ4, signedShiftZ4, linkOrientedPlaquetteZ4,
      Bool.false_eq_true, ↓reduceIte, hx_a, hx_b, hx_ab, hx_ba]
    group
  · -- s a = false, s b = true: z = x - e_a
    have hz : z = unShiftSiteZ4 x a := by simp [z, signedPlaqBaseZ4, hsa, hsb]
    have hx : x = shiftSiteZ4 z a := by rw [hz, shiftSiteZ4_unShiftSiteZ4]
    have h1 : unShiftSiteZ4 (shiftSiteZ4 z a) a = z := unShiftSiteZ4_shiftSiteZ4 z a
    have h2 : unShiftSiteZ4 (shiftSiteZ4 (shiftSiteZ4 z a) b) a = shiftSiteZ4 z b := by
      rw [← shiftSiteZ4_unShiftSiteZ4_comm _ hab, unShiftSiteZ4_shiftSiteZ4]
    rw [← quatMatRe_conj_sun2 (U (z, a)), ← quatMatRe_conjTranspose, ← sun2_inv_val]
    congr 1; apply congrArg Subtype.val
    simp only [signedLinkZ4, signedShiftZ4, linkOrientedPlaquetteZ4,
      Bool.false_eq_true, ↓reduceIte]
    conv_lhs => rw [hx]; simp only [h1, h2]
    group
  · -- s a = true, s b = false: z = x - e_b
    have hz : z = unShiftSiteZ4 x b := by simp [z, signedPlaqBaseZ4, hsa, hsb]
    have hx : x = shiftSiteZ4 z b := by rw [hz, shiftSiteZ4_unShiftSiteZ4]
    have h1 : unShiftSiteZ4 (shiftSiteZ4 z b) b = z := unShiftSiteZ4_shiftSiteZ4 z b
    have h2 : unShiftSiteZ4 (shiftSiteZ4 (shiftSiteZ4 z b) a) b = shiftSiteZ4 z a := by
      rw [shiftSiteZ4_comm' z hab.symm, unShiftSiteZ4_shiftSiteZ4]
    rw [← quatMatRe_conj_sun2 (U (z, b)), ← quatMatRe_conjTranspose, ← sun2_inv_val]
    congr 1; apply congrArg Subtype.val
    simp only [signedLinkZ4, signedShiftZ4, linkOrientedPlaquetteZ4,
      Bool.false_eq_true, ↓reduceIte]
    conv_lhs => rw [hx]; simp only [h1, h2]
    group
  · -- s a = true, s b = true: z = x
    have hz : z = x := by simp [z, signedPlaqBaseZ4, hsa, hsb]
    congr 1; apply congrArg Subtype.val
    rw [hz]
    simp only [signedLinkZ4, signedShiftZ4, linkOrientedPlaquetteZ4, ↓reduceIte]
    group

theorem plaquetteDefectZ4_nonneg_su2 (U : LinkField (SUN 2)) (p : PlaquetteZ4) :
    0 ≤ plaquetteDefectZ4 U p := by
  have h := quatMatNormSq_nonneg' ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (plaquetteHolonomyZ4 U p).1)
  rw [quatMatNormSq_one_sub_sun2, ← plaquetteDefectZ4_eq_one_sub_re] at h
  linarith

theorem quatMatNormSq_one_sub_sun2_le_four (P : SUN 2) :
    quatMatNormSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P.1) ≤ 4 := by
  have h1 : quatMatNormSq (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    unfold quatMatNormSq; simp [quatMatInner_eq_re]
  have hP : quatMatNormSq P.1 = 1 := by
    simpa [h1] using quatMatNormSq_mul_sun2_right (1 : Matrix (Fin 2) (Fin 2) ℂ) P
  have hle := quatMatNormSq_sub_le (1 : Matrix (Fin 2) (Fin 2) ℂ) P.1
  linarith

private theorem summable_plaquetteDefect_unordered {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) {a b : Fin 4} (hab : a ≠ b) :
    Summable (fun x : SiteZ4 => plaquetteDefectZ4 U (unorderedPlaquetteZ4 x a b hab)) := by
  have hinj : Function.Injective (fun x : SiteZ4 => unorderedPlaquetteZ4 x a b hab) := by
    intro x₁ x₂ h
    unfold unorderedPlaquetteZ4 at h
    split_ifs at h with hlt
    · exact congrArg (fun p : PlaquetteZ4 => p.1.1) h
    · exact congrArg (fun p : PlaquetteZ4 => p.1.1) h
  exact hFin.comp_injective hinj

private theorem summable_quatMatNormSq_signedDefect {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (s : AxisSign4D) {a b : Fin 4} (hab : a ≠ b) :
    Summable (fun x : SiteZ4 => quatMatNormSq (signedPlaquetteDefectMatZ4 U s x a b)) := by
  have hbase : Summable (fun z : SiteZ4 =>
      2 * plaquetteDefectZ4 U (unorderedPlaquetteZ4 z a b hab)) :=
    (summable_plaquetteDefect_unordered hFin hab).mul_left 2
  have hsh : Summable (fun x : SiteZ4 =>
      2 * plaquetteDefectZ4 U (unorderedPlaquetteZ4 (signedPlaqBaseZ4 s x a b) a b hab)) := by
    have hcomp := (addOffsetEquiv (signedPlaqBaseZ4 s 0 a b)).summable_iff.mpr hbase
    refine hcomp.congr fun x => ?_
    dsimp only [Function.comp_apply]
    rw [← signedPlaqBaseZ4_eq_addOffset s x a b]
  exact hsh.congr fun x => (quatMatNormSq_signedPlaquetteDefect_eq U s x hab).symm

private theorem summable_quatMatNormSq_linkDefect {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (μ : Fin 4) {ν : Fin 4} (h : μ ≠ ν) (ε : Bool) :
    Summable (fun x : SiteZ4 => quatMatNormSq (linkDefectMatZ4 U (x, μ) ν ε)) := by
  cases ε
  · have hbase := (summable_plaquetteDefect_unordered hFin h).mul_left 2
    have hsh := (addOffsetEquiv (unShiftSiteZ4 0 ν)).summable_iff.mpr hbase
    refine hsh.congr fun x => ?_
    dsimp only [Function.comp_apply]
    rw [← unShiftSiteZ4_eq_addOffset x ν]
    unfold linkDefectMatZ4
    rw [quatMatNormSq_one_sub_sun2, one_sub_re_linkOrientedPlaquette_false U (x, μ) h]
  · refine ((summable_plaquetteDefect_unordered hFin h).mul_left 2).congr fun x => ?_
    unfold linkDefectMatZ4
    rw [quatMatNormSq_one_sub_sun2, one_sub_re_linkOrientedPlaquette_true U (x, μ) h]

theorem summable_covariantDerivCommutator_normSq {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (s : AxisSign4D) {a b : Fin 4} (hab : a ≠ b) (k : Fin 4) :
    Summable (fun x : SiteZ4 => quatMatNormSq (covariantDerivCommutatorMatZ4 U s x a b k)) := by
  have hs0 : Summable (fun x : SiteZ4 =>
      quatMatNormSq (signedPlaquetteDefectMatZ4 U s x b a)) :=
    summable_quatMatNormSq_signedDefect hFin s hab.symm
  have hsk : Summable (fun x : SiteZ4 =>
      quatMatNormSq (signedPlaquetteDefectMatZ4 U s (signedShiftZ4 x k (s k)) b a)) := by
    refine ((addOffsetEquiv (signedShiftZ4 0 k (s k))).summable_iff.mpr hs0).congr fun x => ?_
    dsimp only [Function.comp_apply]
    rw [← signedShiftZ4_eq_addOffset x k (s k)]
  refine Summable.of_nonneg_of_le (fun x => quatMatNormSq_nonneg' _) (fun x => ?_)
    ((hsk.mul_left 2).add (hs0.mul_left 2))
  unfold covariantDerivCommutatorMatZ4
  dsimp only
  calc quatMatNormSq ((signedLinkZ4 U x k (s k)).1 *
          covariantCommutatorMatZ4 U s (signedShiftZ4 x k (s k)) a b -
        covariantCommutatorMatZ4 U s x a b *
          (signedLinkZ4 U (signedShiftZ4 (signedShiftZ4 x a (s a)) b (s b)) k (s k)).1)
      ≤ 2 * quatMatNormSq ((signedLinkZ4 U x k (s k)).1 *
          covariantCommutatorMatZ4 U s (signedShiftZ4 x k (s k)) a b) +
        2 * quatMatNormSq (covariantCommutatorMatZ4 U s x a b *
          (signedLinkZ4 U (signedShiftZ4 (signedShiftZ4 x a (s a)) b (s b)) k (s k)).1) :=
        quatMatNormSq_sub_le _ _
    _ = 2 * quatMatNormSq (signedPlaquetteDefectMatZ4 U s (signedShiftZ4 x k (s k)) b a) +
        2 * quatMatNormSq (signedPlaquetteDefectMatZ4 U s x b a) := by
        rw [quatMatNormSq_mul_sun2_left, quatMatNormSq_mul_sun2_right,
          quatMatNormSq_covariantCommutator, quatMatNormSq_covariantCommutator]

theorem summable_tripleDefect_quatMatRe {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (s : AxisSign4D) (t : AxisTriple4D) :
    Summable (fun x : SiteZ4 =>
      quatMatRe (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1 *
        signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2 *
        signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1)) := by
  have hab : t.1.1 ≠ t.1.2.1 := ne_of_lt t.2.1
  have hca : t.1.2.2 ≠ t.1.1 := (ne_of_lt (lt_trans t.2.1 t.2.2)).symm
  have hs1 := summable_quatMatNormSq_signedDefect hFin s hab
  have hs3 := summable_quatMatNormSq_signedDefect hFin s hca
  refine Summable.of_norm_bounded ((hs1.mul_left 4).add hs3) fun x => ?_
  rw [Real.norm_eq_abs]
  set B₁ := signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1
  set B₂ := signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2
  set B₃ := signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1
  have hre : quatMatRe (B₁ * B₂ * B₃) = quatMatInner (B₁ * B₂) (B₃ᴴ) := by
    rw [quatMatInner_eq_re, Matrix.conjTranspose_conjTranspose]
  rw [hre]
  have hcs := abs_quatMatInner_le_add_normSq (B₁ * B₂) (B₃ᴴ)
  rw [quatMatNormSq_conjTranspose] at hcs
  have hmul := quatMatNormSq_mul_le B₁ B₂
  have hb2 : quatMatNormSq B₂ ≤ 4 :=
    quatMatNormSq_one_sub_sun2_le_four (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2)
  have hb1_nn : 0 ≤ quatMatNormSq B₁ := quatMatNormSq_nonneg' B₁
  have hb3_nn : 0 ≤ quatMatNormSq B₃ := quatMatNormSq_nonneg' B₃
  nlinarith

private theorem summable_linkTangentialPair {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (μ : Fin 4) {ν : Fin 4} (h : μ ≠ ν) :
    Summable (fun x : SiteZ4 =>
      quatMatNormSq (linkDefectMatZ4 U (x, μ) ν true + linkDefectMatZ4 U (x, μ) ν false)) := by
  have hsT := summable_quatMatNormSq_linkDefect hFin μ h true
  have hsF := summable_quatMatNormSq_linkDefect hFin μ h false
  refine Summable.of_nonneg_of_le (fun x => quatMatNormSq_nonneg' _) (fun x => ?_)
    ((hsT.mul_left 2).add (hsF.mul_left 2))
  have hadd : linkDefectMatZ4 U (x, μ) ν true + linkDefectMatZ4 U (x, μ) ν false =
      linkDefectMatZ4 U (x, μ) ν true - (-linkDefectMatZ4 U (x, μ) ν false) := by
    simp [sub_eq_add_neg]
  rw [hadd]
  simpa only [quatMatNormSq_neg] using
    quatMatNormSq_sub_le (linkDefectMatZ4 U (x, μ) ν true) (-linkDefectMatZ4 U (x, μ) ν false)

private theorem summable_linkPerpInner {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (μ : Fin 4)
    {ν₁ ν₂ : Fin 4} (h₁ : μ ≠ ν₁) (h₂ : μ ≠ ν₂) (ε₁ ε₂ : Bool) :
    Summable (fun x : SiteZ4 =>
      quatMatInner (linkDefectMatZ4 U (x, μ) ν₁ ε₁) (linkDefectMatZ4 U (x, μ) ν₂ ε₂)) := by
  have hs₁ := summable_quatMatNormSq_linkDefect hFin μ h₁ ε₁
  have hs₂ := summable_quatMatNormSq_linkDefect hFin μ h₂ ε₂
  refine Summable.of_norm_bounded (hs₁.add hs₂) fun x => ?_
  rw [Real.norm_eq_abs]
  have hcs := abs_quatMatInner_le_add_normSq
    (linkDefectMatZ4 U (x, μ) ν₁ ε₁) (linkDefectMatZ4 U (x, μ) ν₂ ε₂)
  have hnn₁ := quatMatNormSq_nonneg' (linkDefectMatZ4 U (x, μ) ν₁ ε₁)
  have hnn₂ := quatMatNormSq_nonneg' (linkDefectMatZ4 U (x, μ) ν₂ ε₂)
  linarith

private theorem hasSum_linkZ4_of_axes (f : LinkZ4 → ℝ)
    (hf : ∀ μ : Fin 4, Summable (fun x : SiteZ4 => f (x, μ))) :
    HasSum f (∑ μ : Fin 4, ∑' x : SiteZ4, f (x, μ)) := by
  have hpart : ∀ μ : Fin 4,
      HasSum (fun e : LinkZ4 => if e.2 = μ then f e else 0)
        (∑' x : SiteZ4, f (x, μ)) := by
    intro μ
    let g : SiteZ4 → LinkZ4 := fun x => (x, μ)
    have hgj : Function.Injective g := fun x₁ x₂ h => congrArg Prod.fst h
    have hsupp : ∀ e ∉ Set.range g, (if e.2 = μ then f e else 0) = 0 := by
      intro e he
      have hne : e.2 ≠ μ := by
        intro hμ
        exact he ⟨e.1, Prod.ext rfl hμ.symm⟩
      simp [hne]
    rw [← Function.Injective.hasSum_iff hgj hsupp]
    refine (hf μ).hasSum.congr_fun fun x => ?_
    simp [g]
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin 4))) fun μ _ => hpart μ
  refine hsum.congr_fun fun e => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem summable_linkDefectSq_add_forceNormSq {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) :
    Summable (fun e : LinkZ4 => linkDefectSumZ4 U e ^ 2 + quatMatNormSq (linkForceMatZ4 U e)) := by
  refine (hasSum_linkZ4_of_axes
    (fun e => linkDefectSumZ4 U e ^ 2 + quatMatNormSq (linkForceMatZ4 U e)) fun μ => ?_).summable
  have h1 : Summable (fun x : SiteZ4 =>
      ∑ ν : { ν : Fin 4 // μ ≠ ν },
        quatMatNormSq (linkDefectMatZ4 U (x, μ) ν.1 true +
          linkDefectMatZ4 U (x, μ) ν.1 false)) :=
    summable_sum fun ν _ => summable_linkTangentialPair hFin μ ν.2
  have h2 : Summable (fun x : SiteZ4 =>
      ∑ ν₁ : { ν : Fin 4 // μ ≠ ν },
        ∑ ν₂ ∈ Finset.univ.erase ν₁,
          ∑ p : Bool × Bool,
            quatMatInner (linkDefectMatZ4 U (x, μ) ν₁.1 p.1)
              (linkDefectMatZ4 U (x, μ) ν₂.1 p.2)) :=
    summable_sum fun ν₁ _ =>
      summable_sum fun ν₂ _ =>
        summable_sum fun p _ => summable_linkPerpInner hFin μ ν₁.2 ν₂.2 p.1 p.2
  exact (h1.add h2).congr fun x => (linkDefectSum_sq_add_linkForce_normSq U (x, μ)).symm

private theorem tsum_covariantDeriv_tangential_first (U : LinkField (SUN 2))
    (s : AxisSign4D) {i j : Fin 4} (hij : i ≠ j) :
    (∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x i j i)) =
      ∑' base : SiteZ4,
        quatMatNormSq (linkDefectMatZ4 U (base, j) i true +
          linkDefectMatZ4 U (base, j) i false) := by
  have hpoint : ∀ x : SiteZ4,
      quatMatNormSq (covariantDerivCommutatorMatZ4 U s x i j i) =
        quatMatNormSq (linkDefectMatZ4 U (addOffsetEquiv (tangentialBaseZ4 s 0 i j) x, j) i true +
          linkDefectMatZ4 U (addOffsetEquiv (tangentialBaseZ4 s 0 i j) x, j) i false) := by
    intro x
    rw [← tangentialBaseZ4_eq_addOffset s x i j]
    exact quatMatNormSq_covariantDeriv_tangential_first U s x hij
  simp_rw [hpoint]
  exact (addOffsetEquiv (tangentialBaseZ4 s 0 i j)).tsum_eq fun base =>
    quatMatNormSq (linkDefectMatZ4 U (base, j) i true + linkDefectMatZ4 U (base, j) i false)

private theorem tsum_covariantDeriv_tangential_second (U : LinkField (SUN 2))
    (s : AxisSign4D) {i j : Fin 4} (hij : i ≠ j) :
    (∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x i j j)) =
      ∑' base : SiteZ4,
        quatMatNormSq (linkDefectMatZ4 U (base, i) j true +
          linkDefectMatZ4 U (base, i) j false) := by
  have hpoint : ∀ x : SiteZ4,
      quatMatNormSq (covariantDerivCommutatorMatZ4 U s x i j j) =
        quatMatNormSq (linkDefectMatZ4 U (addOffsetEquiv (tangentialBaseZ4 s 0 j i) x, i) j true +
          linkDefectMatZ4 U (addOffsetEquiv (tangentialBaseZ4 s 0 j i) x, i) j false) := by
    intro x
    rw [← tangentialBaseZ4_eq_addOffset s x j i]
    exact quatMatNormSq_covariantDeriv_tangential_second U s x hij
  simp_rw [hpoint]
  exact (addOffsetEquiv (tangentialBaseZ4 s 0 j i)).tsum_eq fun base =>
    quatMatNormSq (linkDefectMatZ4 U (base, i) j true + linkDefectMatZ4 U (base, i) j false)

private theorem tsum_comp_cubeSite {f : SiteZ4 → ℝ} (t : AxisTriple4D) (v : V3) :
    (∑' z : SiteZ4, f (cubeSite z t v)) = ∑' x : SiteZ4, f x := by
  have h : (fun z : SiteZ4 => f (cubeSite z t v)) =
      fun z : SiteZ4 => f (addOffsetEquiv (cubeSite 0 t v) z) := by
    funext z; rw [cubeSite_eq_addOffset z t v]
  rw [h]
  exact (addOffsetEquiv (cubeSite 0 t v)).tsum_eq f

private theorem summable_comp_cubeSite {f : SiteZ4 → ℝ} (hf : Summable f)
    (t : AxisTriple4D) (v : V3) :
    Summable (fun z : SiteZ4 => f (cubeSite z t v)) := by
  refine ((addOffsetEquiv (cubeSite 0 t v)).summable_iff.mpr hf).congr fun z => ?_
  dsimp only [Function.comp_apply]
  rw [← cubeSite_eq_addOffset z t v]

private theorem cube_transverse_tsum_identity {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (t : AxisTriple4D) :
    ((1 / 16 : ℝ) * ∑ s : AxisSign4D,
      ((∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x t.1.1 t.1.2.1 t.1.2.2)) +
        (∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x t.1.1 t.1.2.2 t.1.2.1)) +
        (∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x t.1.2.1 t.1.2.2 t.1.1)))) +
    ((12 / 16 : ℝ) * ∑ s : AxisSign4D,
      ∑' x : SiteZ4, quatMatRe (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1 *
        signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2 *
        signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1)) =
    2 * ∑ p : Bool × Bool,
      ((∑' x : SiteZ4, quatMatInner
          (linkDefectMatZ4 U (x, t.1.1) t.1.2.1 p.1) (linkDefectMatZ4 U (x, t.1.1) t.1.2.2 p.2)) +
        (∑' x : SiteZ4, quatMatInner
          (linkDefectMatZ4 U (x, t.1.2.1) t.1.1 p.1) (linkDefectMatZ4 U (x, t.1.2.1) t.1.2.2 p.2)) +
        (∑' x : SiteZ4, quatMatInner
          (linkDefectMatZ4 U (x, t.1.2.2) t.1.1 p.1) (linkDefectMatZ4 U (x, t.1.2.2) t.1.2.1 p.2))) := by
  have hij : t.1.1 ≠ t.1.2.1 := ne_of_lt t.2.1
  have hjk : t.1.2.1 ≠ t.1.2.2 := ne_of_lt t.2.2
  have hik : t.1.1 ≠ t.1.2.2 := ne_of_lt (lt_trans t.2.1 t.2.2)
  have hpoint := fun z : SiteZ4 => cube_transverse_site_identity U z t
  have hL_sum : ∀ s : AxisSign4D,
      Summable (fun z : SiteZ4 =>
        let xc := cubeSite z t (cornerOfSign (s t.1.1, s t.1.2.1, s t.1.2.2))
        quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.1 t.1.2.1 t.1.2.2) +
          quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.1 t.1.2.2 t.1.2.1) +
          quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.2.1 t.1.2.2 t.1.1)) := by
    intro s
    exact ((summable_comp_cubeSite (summable_covariantDerivCommutator_normSq hFin s hij t.1.2.2)
        t _).add
      (summable_comp_cubeSite (summable_covariantDerivCommutator_normSq hFin s hik t.1.2.1)
        t _)).add
      (summable_comp_cubeSite (summable_covariantDerivCommutator_normSq hFin s hjk t.1.1) t _)
  have hC_sum : ∀ s : AxisSign4D,
      Summable (fun z : SiteZ4 =>
        let xc := cubeSite z t (cornerOfSign (s t.1.1, s t.1.2.1, s t.1.2.2))
        quatMatRe (signedPlaquetteDefectMatZ4 U s xc t.1.1 t.1.2.1 *
          signedPlaquetteDefectMatZ4 U s xc t.1.2.1 t.1.2.2 *
          signedPlaquetteDefectMatZ4 U s xc t.1.2.2 t.1.1)) := by
    intro s
    exact summable_comp_cubeSite (summable_tripleDefect_quatMatRe hFin s t) t _
  have hL_tot : Summable (fun z : SiteZ4 =>
      (1 / 16 : ℝ) * ∑ s : AxisSign4D,
        let xc := cubeSite z t (cornerOfSign (s t.1.1, s t.1.2.1, s t.1.2.2))
        (quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.1 t.1.2.1 t.1.2.2) +
          quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.1 t.1.2.2 t.1.2.1) +
          quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.2.1 t.1.2.2 t.1.1))) :=
    (summable_sum fun s _ => hL_sum s).mul_left (1 / 16 : ℝ)
  have hC_tot : Summable (fun z : SiteZ4 =>
      (12 / 16 : ℝ) * ∑ s : AxisSign4D,
        let xc := cubeSite z t (cornerOfSign (s t.1.1, s t.1.2.1, s t.1.2.2))
        quatMatRe (signedPlaquetteDefectMatZ4 U s xc t.1.1 t.1.2.1 *
          signedPlaquetteDefectMatZ4 U s xc t.1.2.1 t.1.2.2 *
          signedPlaquetteDefectMatZ4 U s xc t.1.2.2 t.1.1)) :=
    (summable_sum fun s _ => hC_sum s).mul_left (12 / 16 : ℝ)
  have htsum := congrArg (fun f : SiteZ4 → ℝ => ∑' z : SiteZ4, f z) (funext hpoint)
  dsimp only at htsum
  rw [hL_tot.tsum_add hC_tot, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    Summable.tsum_finsetSum (fun s _ => hL_sum s),
    Summable.tsum_finsetSum (fun s _ => hC_sum s)] at htsum
  have hL_eval : ∀ s : AxisSign4D,
      (∑' z : SiteZ4,
        let xc := cubeSite z t (cornerOfSign (s t.1.1, s t.1.2.1, s t.1.2.2))
        (quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.1 t.1.2.1 t.1.2.2) +
          quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.1 t.1.2.2 t.1.2.1) +
          quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.2.1 t.1.2.2 t.1.1))) =
      (∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x t.1.1 t.1.2.1 t.1.2.2)) +
        (∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x t.1.1 t.1.2.2 t.1.2.1)) +
        (∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x t.1.2.1 t.1.2.2 t.1.1)) := by
    intro s
    dsimp only
    rw [tsum_comp_cubeSite (f := fun xc =>
        quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.1 t.1.2.1 t.1.2.2) +
          quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.1 t.1.2.2 t.1.2.1) +
          quatMatNormSq (covariantDerivCommutatorMatZ4 U s xc t.1.2.1 t.1.2.2 t.1.1))
        t (cornerOfSign (s t.1.1, s t.1.2.1, s t.1.2.2)),
      ((summable_covariantDerivCommutator_normSq hFin s hij t.1.2.2).add
        (summable_covariantDerivCommutator_normSq hFin s hik t.1.2.1)).tsum_add
        (summable_covariantDerivCommutator_normSq hFin s hjk t.1.1),
      (summable_covariantDerivCommutator_normSq hFin s hij t.1.2.2).tsum_add
        (summable_covariantDerivCommutator_normSq hFin s hik t.1.2.1)]
  have hC_eval : ∀ s : AxisSign4D,
      (∑' z : SiteZ4,
        let xc := cubeSite z t (cornerOfSign (s t.1.1, s t.1.2.1, s t.1.2.2))
        quatMatRe (signedPlaquetteDefectMatZ4 U s xc t.1.1 t.1.2.1 *
          signedPlaquetteDefectMatZ4 U s xc t.1.2.1 t.1.2.2 *
          signedPlaquetteDefectMatZ4 U s xc t.1.2.2 t.1.1)) =
      ∑' x : SiteZ4, quatMatRe (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1 *
        signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2 *
        signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1) := by
    intro s; dsimp only
    exact tsum_comp_cubeSite (f := fun xc =>
      quatMatRe (signedPlaquetteDefectMatZ4 U s xc t.1.1 t.1.2.1 *
        signedPlaquetteDefectMatZ4 U s xc t.1.2.1 t.1.2.2 *
        signedPlaquetteDefectMatZ4 U s xc t.1.2.2 t.1.1))
      t (cornerOfSign (s t.1.1, s t.1.2.1, s t.1.2.2))
  have hR_p : ∀ p : Bool × Bool,
      Summable (fun z : SiteZ4 =>
        quatMatInner
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 0 1 2 p.1 p.2), axisOf3 t 0)
            (axisOf3 t 1) p.1)
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 0 1 2 p.1 p.2), axisOf3 t 0)
            (axisOf3 t 2) p.2) +
        quatMatInner
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 1 0 2 p.1 p.2), axisOf3 t 1)
            (axisOf3 t 0) p.1)
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 1 0 2 p.1 p.2), axisOf3 t 1)
            (axisOf3 t 2) p.2) +
        quatMatInner
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 2 0 1 p.1 p.2), axisOf3 t 2)
            (axisOf3 t 0) p.1)
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 2 0 1 p.1 p.2), axisOf3 t 2)
            (axisOf3 t 1) p.2)) := by
    intro p
    dsimp only [axisOf3]
    exact ((summable_comp_cubeSite (summable_linkPerpInner hFin t.1.1 hij hik p.1 p.2) t _).add
      (summable_comp_cubeSite (summable_linkPerpInner hFin t.1.2.1 hij.symm hjk p.1 p.2) t _)).add
      (summable_comp_cubeSite (summable_linkPerpInner hFin t.1.2.2 hik.symm hjk.symm p.1 p.2) t _)
  rw [Summable.tsum_finsetSum (fun p _ => hR_p p)] at htsum
  have hR_eval : ∀ p : Bool × Bool,
      (∑' z : SiteZ4,
        (quatMatInner
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 0 1 2 p.1 p.2), axisOf3 t 0)
            (axisOf3 t 1) p.1)
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 0 1 2 p.1 p.2), axisOf3 t 0)
            (axisOf3 t 2) p.2) +
        quatMatInner
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 1 0 2 p.1 p.2), axisOf3 t 1)
            (axisOf3 t 0) p.1)
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 1 0 2 p.1 p.2), axisOf3 t 1)
            (axisOf3 t 2) p.2) +
        quatMatInner
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 2 0 1 p.1 p.2), axisOf3 t 2)
            (axisOf3 t 0) p.1)
          (linkDefectMatZ4 U (cubeSite z t (edgeVertOfSigns 2 0 1 p.1 p.2), axisOf3 t 2)
            (axisOf3 t 1) p.2))) =
      (∑' x : SiteZ4, quatMatInner
          (linkDefectMatZ4 U (x, t.1.1) t.1.2.1 p.1) (linkDefectMatZ4 U (x, t.1.1) t.1.2.2 p.2)) +
        (∑' x : SiteZ4, quatMatInner
          (linkDefectMatZ4 U (x, t.1.2.1) t.1.1 p.1) (linkDefectMatZ4 U (x, t.1.2.1) t.1.2.2 p.2)) +
        (∑' x : SiteZ4, quatMatInner
          (linkDefectMatZ4 U (x, t.1.2.2) t.1.1 p.1) (linkDefectMatZ4 U (x, t.1.2.2) t.1.2.1 p.2)) := by
    intro p
    dsimp only [axisOf3]
    have hs0 := summable_comp_cubeSite (summable_linkPerpInner hFin t.1.1 hij hik p.1 p.2)
      t (edgeVertOfSigns 0 1 2 p.1 p.2)
    have hs1 := summable_comp_cubeSite (summable_linkPerpInner hFin t.1.2.1 hij.symm hjk p.1 p.2)
      t (edgeVertOfSigns 1 0 2 p.1 p.2)
    have hs2 := summable_comp_cubeSite (summable_linkPerpInner hFin t.1.2.2 hik.symm hjk.symm p.1 p.2)
      t (edgeVertOfSigns 2 0 1 p.1 p.2)
    rw [(hs0.add hs1).tsum_add hs2, hs0.tsum_add hs1,
      tsum_comp_cubeSite (f := fun x =>
        quatMatInner (linkDefectMatZ4 U (x, t.1.1) t.1.2.1 p.1)
          (linkDefectMatZ4 U (x, t.1.1) t.1.2.2 p.2)) t (edgeVertOfSigns 0 1 2 p.1 p.2),
      tsum_comp_cubeSite (f := fun x =>
        quatMatInner (linkDefectMatZ4 U (x, t.1.2.1) t.1.1 p.1)
          (linkDefectMatZ4 U (x, t.1.2.1) t.1.2.2 p.2)) t (edgeVertOfSigns 1 0 2 p.1 p.2),
      tsum_comp_cubeSite (f := fun x =>
        quatMatInner (linkDefectMatZ4 U (x, t.1.2.2) t.1.1 p.1)
          (linkDefectMatZ4 U (x, t.1.2.2) t.1.2.1 p.2)) t (edgeVertOfSigns 2 0 1 p.1 p.2)]
  simp_rw [hL_eval, hC_eval, hR_eval] at htsum
  exact htsum

private theorem sum_planePair4D_expand (f : PlanePair4D → ℝ) :
    (∑ p : PlanePair4D, f p) =
      f ⟨(0, 1), by decide⟩ + f ⟨(0, 2), by decide⟩ + f ⟨(0, 3), by decide⟩ +
        f ⟨(1, 2), by decide⟩ + f ⟨(1, 3), by decide⟩ + f ⟨(2, 3), by decide⟩ := by
  have huniv : (Finset.univ : Finset PlanePair4D) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
       ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem sum_axisTriple4D_expand (f : AxisTriple4D → ℝ) :
    (∑ t : AxisTriple4D, f t) =
      f ⟨(0, 1, 2), by decide⟩ + f ⟨(0, 1, 3), by decide⟩ +
        f ⟨(0, 2, 3), by decide⟩ + f ⟨(1, 2, 3), by decide⟩ := by
  have huniv : (Finset.univ : Finset AxisTriple4D) =
      {⟨(0, 1, 2), by decide⟩, ⟨(0, 1, 3), by decide⟩,
       ⟨(0, 2, 3), by decide⟩, ⟨(1, 2, 3), by decide⟩} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem sum_axes_ne_expand (g : Fin 4 → Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ ν : { ν : Fin 4 // μ ≠ ν }, g μ ν.1) =
      (g 0 1 + g 0 2 + g 0 3) + (g 1 0 + g 1 2 + g 1 3) +
        (g 2 0 + g 2 1 + g 2 3) + (g 3 0 + g 3 1 + g 3 2) := by
  rw [Fin.sum_univ_four]
  have h0 : (Finset.univ : Finset { ν : Fin 4 // (0 : Fin 4) ≠ ν }) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  have h1 : (Finset.univ : Finset { ν : Fin 4 // (1 : Fin 4) ≠ ν }) =
      {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  have h2 : (Finset.univ : Finset { ν : Fin 4 // (2 : Fin 4) ≠ ν }) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} := by decide
  have h3 : (Finset.univ : Finset { ν : Fin 4 // (3 : Fin 4) ≠ ν }) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [h0, h1, h2, h3]
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Fin.reduceEq,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  ring

private theorem sum_axes_perp_pairs_expand (K : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ μ a b : Fin 4, K μ b a = K μ a b) :
    (∑ μ : Fin 4, ∑ ν₁ : { ν : Fin 4 // μ ≠ ν },
      ∑ ν₂ ∈ Finset.univ.erase ν₁, K μ ν₁.1 ν₂.1) =
    2 * ((K 0 1 2 + K 1 0 2 + K 2 0 1) +
      (K 0 1 3 + K 1 0 3 + K 3 0 1) +
      (K 0 2 3 + K 2 0 3 + K 3 0 2) +
      (K 1 2 3 + K 2 1 3 + K 3 1 2)) := by
  have he : ∀ (μ : Fin 4) (ν₁ : { ν : Fin 4 // μ ≠ ν }),
      (∑ ν₂ ∈ Finset.univ.erase ν₁, K μ ν₁.1 ν₂.1) =
        (∑ ν₂ : { ν : Fin 4 // μ ≠ ν }, K μ ν₁.1 ν₂.1) - K μ ν₁.1 ν₁.1 := by
    intro μ ν₁
    have h := Finset.add_sum_erase (Finset.univ : Finset { ν : Fin 4 // μ ≠ ν })
      (fun ν₂ => K μ ν₁.1 ν₂.1) (Finset.mem_univ ν₁)
    linarith
  simp_rw [he]
  rw [Fin.sum_univ_four]
  have h0 : (Finset.univ : Finset { ν : Fin 4 // (0 : Fin 4) ≠ ν }) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  have h1 : (Finset.univ : Finset { ν : Fin 4 // (1 : Fin 4) ≠ ν }) =
      {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  have h2 : (Finset.univ : Finset { ν : Fin 4 // (2 : Fin 4) ≠ ν }) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} := by decide
  have h3 : (Finset.univ : Finset { ν : Fin 4 // (3 : Fin 4) ≠ ν }) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  simp only [h0, h1, h2, h3, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  rw [hsym 0 2 1, hsym 0 3 1, hsym 0 3 2,
    hsym 1 2 0, hsym 1 3 0, hsym 1 3 2,
    hsym 2 1 0, hsym 2 3 0, hsym 2 3 1,
    hsym 3 1 0, hsym 3 2 0, hsym 3 2 1]
  ring

private noncomputable def derivNormSqTsum (U : LinkField (SUN 2))
    (s : AxisSign4D) (i j k : Fin 4) : ℝ :=
  ∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x i j k)

private noncomputable def linkTangentialTsum (U : LinkField (SUN 2)) (μ ν : Fin 4) : ℝ :=
  ∑' x : SiteZ4,
    quatMatNormSq (linkDefectMatZ4 U (x, μ) ν true + linkDefectMatZ4 U (x, μ) ν false)

private noncomputable def linkPerpInnerTsum (U : LinkField (SUN 2)) (μ ν₁ ν₂ : Fin 4) : ℝ :=
  ∑ p : Bool × Bool,
    ∑' x : SiteZ4,
      quatMatInner (linkDefectMatZ4 U (x, μ) ν₁ p.1) (linkDefectMatZ4 U (x, μ) ν₂ p.2)

private theorem derivNormSqTsum_tangential_first (U : LinkField (SUN 2))
    (s : AxisSign4D) {i j : Fin 4} (hij : i ≠ j) :
    derivNormSqTsum U s i j i = linkTangentialTsum U j i :=
  tsum_covariantDeriv_tangential_first U s hij

private theorem derivNormSqTsum_tangential_second (U : LinkField (SUN 2))
    (s : AxisSign4D) {i j : Fin 4} (hij : i ≠ j) :
    derivNormSqTsum U s i j j = linkTangentialTsum U i j :=
  tsum_covariantDeriv_tangential_second U s hij

private theorem bochner_lhs_sign_split (U : LinkField (SUN 2)) (s : AxisSign4D) :
    (∑ p : PlanePair4D, ∑ k : Fin 4, derivNormSqTsum U s p.1.1 p.1.2 k) =
      ((linkTangentialTsum U 0 1 + linkTangentialTsum U 0 2 + linkTangentialTsum U 0 3) +
        (linkTangentialTsum U 1 0 + linkTangentialTsum U 1 2 + linkTangentialTsum U 1 3) +
        (linkTangentialTsum U 2 0 + linkTangentialTsum U 2 1 + linkTangentialTsum U 2 3) +
        (linkTangentialTsum U 3 0 + linkTangentialTsum U 3 1 + linkTangentialTsum U 3 2)) +
      ∑ t : AxisTriple4D,
        (derivNormSqTsum U s t.1.1 t.1.2.1 t.1.2.2 +
          derivNormSqTsum U s t.1.1 t.1.2.2 t.1.2.1 +
          derivNormSqTsum U s t.1.2.1 t.1.2.2 t.1.1) := by
  rw [sum_planePair4D_expand, sum_axisTriple4D_expand]
  simp only [Fin.sum_univ_four]
  change ((derivNormSqTsum U s 0 1 0 + derivNormSqTsum U s 0 1 1 +
      derivNormSqTsum U s 0 1 2 + derivNormSqTsum U s 0 1 3) +
    (derivNormSqTsum U s 0 2 0 + derivNormSqTsum U s 0 2 1 +
      derivNormSqTsum U s 0 2 2 + derivNormSqTsum U s 0 2 3) +
    (derivNormSqTsum U s 0 3 0 + derivNormSqTsum U s 0 3 1 +
      derivNormSqTsum U s 0 3 2 + derivNormSqTsum U s 0 3 3) +
    (derivNormSqTsum U s 1 2 0 + derivNormSqTsum U s 1 2 1 +
      derivNormSqTsum U s 1 2 2 + derivNormSqTsum U s 1 2 3) +
    (derivNormSqTsum U s 1 3 0 + derivNormSqTsum U s 1 3 1 +
      derivNormSqTsum U s 1 3 2 + derivNormSqTsum U s 1 3 3) +
    (derivNormSqTsum U s 2 3 0 + derivNormSqTsum U s 2 3 1 +
      derivNormSqTsum U s 2 3 2 + derivNormSqTsum U s 2 3 3)) =
    ((linkTangentialTsum U 0 1 + linkTangentialTsum U 0 2 + linkTangentialTsum U 0 3) +
      (linkTangentialTsum U 1 0 + linkTangentialTsum U 1 2 + linkTangentialTsum U 1 3) +
      (linkTangentialTsum U 2 0 + linkTangentialTsum U 2 1 + linkTangentialTsum U 2 3) +
      (linkTangentialTsum U 3 0 + linkTangentialTsum U 3 1 + linkTangentialTsum U 3 2)) +
    ((derivNormSqTsum U s 0 1 2 + derivNormSqTsum U s 0 2 1 + derivNormSqTsum U s 1 2 0) +
      (derivNormSqTsum U s 0 1 3 + derivNormSqTsum U s 0 3 1 + derivNormSqTsum U s 1 3 0) +
      (derivNormSqTsum U s 0 2 3 + derivNormSqTsum U s 0 3 2 + derivNormSqTsum U s 2 3 0) +
      (derivNormSqTsum U s 1 2 3 + derivNormSqTsum U s 1 3 2 + derivNormSqTsum U s 2 3 1))
  rw [derivNormSqTsum_tangential_first U s (by decide),
    derivNormSqTsum_tangential_second U s (by decide),
    derivNormSqTsum_tangential_first U s (by decide),
    derivNormSqTsum_tangential_second U s (by decide),
    derivNormSqTsum_tangential_first U s (by decide),
    derivNormSqTsum_tangential_second U s (by decide),
    derivNormSqTsum_tangential_first U s (by decide),
    derivNormSqTsum_tangential_second U s (by decide),
    derivNormSqTsum_tangential_first U s (by decide),
    derivNormSqTsum_tangential_second U s (by decide),
    derivNormSqTsum_tangential_first U s (by decide),
    derivNormSqTsum_tangential_second U s (by decide)]
  ring

private theorem summable_linkAxis {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (μ : Fin 4) :
    Summable (fun x : SiteZ4 =>
      linkDefectSumZ4 U (x, μ) ^ 2 + quatMatNormSq (linkForceMatZ4 U (x, μ))) := by
  have h1 : Summable (fun x : SiteZ4 =>
      ∑ ν : { ν : Fin 4 // μ ≠ ν },
        quatMatNormSq (linkDefectMatZ4 U (x, μ) ν.1 true +
          linkDefectMatZ4 U (x, μ) ν.1 false)) :=
    summable_sum fun ν _ => summable_linkTangentialPair hFin μ ν.2
  have h2 : Summable (fun x : SiteZ4 =>
      ∑ ν₁ : { ν : Fin 4 // μ ≠ ν },
        ∑ ν₂ ∈ Finset.univ.erase ν₁,
          ∑ p : Bool × Bool,
            quatMatInner (linkDefectMatZ4 U (x, μ) ν₁.1 p.1)
              (linkDefectMatZ4 U (x, μ) ν₂.1 p.2)) :=
    summable_sum fun ν₁ _ =>
      summable_sum fun ν₂ _ =>
        summable_sum fun p _ => summable_linkPerpInner hFin μ ν₁.2 ν₂.2 p.1 p.2
  exact (h1.add h2).congr fun x => (linkDefectSum_sq_add_linkForce_normSq U (x, μ)).symm

private theorem tsum_finset_sum_swap {ι : Type*} (s : Finset ι) (F : SiteZ4 → ι → ℝ)
    (hF : ∀ i ∈ s, Summable (fun x : SiteZ4 => F x i)) :
    (∑' x : SiteZ4, ∑ i ∈ s, F x i) = ∑ i ∈ s, ∑' x : SiteZ4, F x i :=
  (hasSum_sum fun i hi => (hF i hi).hasSum).tsum_eq

private theorem tsum_linkPerp_axis {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (μ : Fin 4) :
    (∑' x : SiteZ4,
      ∑ ν₁ : { ν : Fin 4 // μ ≠ ν },
        ∑ ν₂ ∈ Finset.univ.erase ν₁,
          ∑ p : Bool × Bool,
            quatMatInner (linkDefectMatZ4 U (x, μ) ν₁.1 p.1)
              (linkDefectMatZ4 U (x, μ) ν₂.1 p.2)) =
      ∑ ν₁ : { ν : Fin 4 // μ ≠ ν },
        ∑ ν₂ ∈ Finset.univ.erase ν₁, linkPerpInnerTsum U μ ν₁.1 ν₂.1 := by
  refine Eq.trans (tsum_finset_sum_swap Finset.univ
    (fun x (ν₁ : { ν : Fin 4 // μ ≠ ν }) =>
      ∑ ν₂ ∈ Finset.univ.erase ν₁,
        ∑ p : Bool × Bool,
          quatMatInner (linkDefectMatZ4 U (x, μ) ν₁.1 p.1)
            (linkDefectMatZ4 U (x, μ) ν₂.1 p.2))
    (fun ν₁ _ => summable_sum fun ν₂ _ =>
      summable_sum fun p _ => summable_linkPerpInner hFin μ ν₁.2 ν₂.2 p.1 p.2)) ?_
  refine Finset.sum_congr rfl fun ν₁ _ => ?_
  refine Eq.trans (tsum_finset_sum_swap (Finset.univ.erase ν₁)
    (fun x (ν₂ : { ν : Fin 4 // μ ≠ ν }) =>
      ∑ p : Bool × Bool,
        quatMatInner (linkDefectMatZ4 U (x, μ) ν₁.1 p.1)
          (linkDefectMatZ4 U (x, μ) ν₂.1 p.2))
    (fun ν₂ _ => summable_sum fun p _ => summable_linkPerpInner hFin μ ν₁.2 ν₂.2 p.1 p.2)) ?_
  refine Finset.sum_congr rfl fun ν₂ _ => ?_
  exact tsum_finset_sum_swap Finset.univ
    (fun x (p : Bool × Bool) =>
      quatMatInner (linkDefectMatZ4 U (x, μ) ν₁.1 p.1)
        (linkDefectMatZ4 U (x, μ) ν₂.1 p.2))
    (fun p _ => summable_linkPerpInner hFin μ ν₁.2 ν₂.2 p.1 p.2)

private theorem bochner_rhs_axis_split {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (μ : Fin 4) :
    (∑' x : SiteZ4, (linkDefectSumZ4 U (x, μ) ^ 2 + quatMatNormSq (linkForceMatZ4 U (x, μ)))) =
      (∑ ν : { ν : Fin 4 // μ ≠ ν }, linkTangentialTsum U μ ν.1) +
        (∑ ν₁ : { ν : Fin 4 // μ ≠ ν },
          ∑ ν₂ ∈ Finset.univ.erase ν₁, linkPerpInnerTsum U μ ν₁.1 ν₂.1) := by
  have hfn : (fun x : SiteZ4 =>
      linkDefectSumZ4 U (x, μ) ^ 2 + quatMatNormSq (linkForceMatZ4 U (x, μ))) =
      fun x =>
        (∑ ν : { ν : Fin 4 // μ ≠ ν },
          quatMatNormSq (linkDefectMatZ4 U (x, μ) ν.1 true +
            linkDefectMatZ4 U (x, μ) ν.1 false)) +
        (∑ ν₁ : { ν : Fin 4 // μ ≠ ν },
          ∑ ν₂ ∈ Finset.univ.erase ν₁,
            ∑ p : Bool × Bool,
              quatMatInner (linkDefectMatZ4 U (x, μ) ν₁.1 p.1)
                (linkDefectMatZ4 U (x, μ) ν₂.1 p.2)) := by
    funext x; exact linkDefectSum_sq_add_linkForce_normSq U (x, μ)
  rw [hfn]
  have h1 : Summable (fun x : SiteZ4 =>
      ∑ ν : { ν : Fin 4 // μ ≠ ν },
        quatMatNormSq (linkDefectMatZ4 U (x, μ) ν.1 true +
          linkDefectMatZ4 U (x, μ) ν.1 false)) :=
    summable_sum fun ν _ => summable_linkTangentialPair hFin μ ν.2
  have h2 : Summable (fun x : SiteZ4 =>
      ∑ ν₁ : { ν : Fin 4 // μ ≠ ν },
        ∑ ν₂ ∈ Finset.univ.erase ν₁,
          ∑ p : Bool × Bool,
            quatMatInner (linkDefectMatZ4 U (x, μ) ν₁.1 p.1)
              (linkDefectMatZ4 U (x, μ) ν₂.1 p.2)) :=
    summable_sum fun ν₁ _ =>
      summable_sum fun ν₂ _ =>
        summable_sum fun p _ => summable_linkPerpInner hFin μ ν₁.2 ν₂.2 p.1 p.2
  rw [h1.tsum_add h2]
  unfold linkTangentialTsum
  exact congrArg₂ (· + ·)
    (tsum_finset_sum_swap Finset.univ
      (fun x (ν : { ν : Fin 4 // μ ≠ ν }) =>
        quatMatNormSq (linkDefectMatZ4 U (x, μ) ν.1 true +
          linkDefectMatZ4 U (x, μ) ν.1 false))
      (fun ν _ => summable_linkTangentialPair hFin μ ν.2))
    (tsum_linkPerp_axis hFin μ)

private theorem bochner_rhs_link_split {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) :
    (∑' e : LinkZ4, (linkDefectSumZ4 U e ^ 2 + quatMatNormSq (linkForceMatZ4 U e))) =
      (∑ μ : Fin 4, ∑ ν : { ν : Fin 4 // μ ≠ ν }, linkTangentialTsum U μ ν.1) +
        (∑ μ : Fin 4, ∑ ν₁ : { ν : Fin 4 // μ ≠ ν },
          ∑ ν₂ ∈ Finset.univ.erase ν₁, linkPerpInnerTsum U μ ν₁.1 ν₂.1) := by
  rw [(hasSum_linkZ4_of_axes
    (fun e => linkDefectSumZ4 U e ^ 2 + quatMatNormSq (linkForceMatZ4 U e))
    (summable_linkAxis hFin)).tsum_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ => bochner_rhs_axis_split hFin μ

/-- **Exact All-Amplitude 16-Sign Quaternionic Bochner Identity on `ℤ⁴`**
(Clause 1 of `Claim.quaternionicBochnerAndDeterminantExclusionGapSU2`):
For every finite-action `SU(2)` link configuration `U` on `ℤ⁴` (with no stationarity or smallness
hypothesis), all three `ℓ¹` series converge and satisfy
`𝔼_s ∑_{i < j, k} ‖∂_k^s F_{i j}^s‖₂² = ∑_e (D_e² + |J_e|_ℍ²) - 12 𝔼_s ∑_x ∑_{i < j < k} Re_ℍ(B_{i j}^s B_{j k}^s B_{k i}^s)`. -/
public theorem quaternionic_bochner_identity_Z4 (U : LinkField (SUN 2))
    (hFin : HasFiniteWilsonActionZ4 U) :
    (∀ (s : AxisSign4D) (p : PlanePair4D) (k : Fin 4),
      Summable (fun x : SiteZ4 =>
        quatMatNormSq (covariantDerivCommutatorMatZ4 U s x p.1.1 p.1.2 k))) ∧
    Summable (fun e : LinkZ4 =>
      linkDefectSumZ4 U e ^ 2 + quatMatNormSq (linkForceMatZ4 U e)) ∧
    (∀ (s : AxisSign4D) (t : AxisTriple4D),
      Summable (fun x : SiteZ4 =>
        quatMatRe (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1 *
          signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2 *
          signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1))) ∧
    ((1 / 16 : ℝ) * ∑ s : AxisSign4D, ∑ p : PlanePair4D, ∑ k : Fin 4,
        ∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x p.1.1 p.1.2 k)) =
      (∑' e : LinkZ4, (linkDefectSumZ4 U e ^ 2 + quatMatNormSq (linkForceMatZ4 U e))) -
      (12 / 16 : ℝ) * ∑ s : AxisSign4D, ∑ t : AxisTriple4D, ∑' x : SiteZ4,
        quatMatRe (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1 *
          signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2 *
          signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1) := by
  refine ⟨fun s p k => summable_covariantDerivCommutator_normSq hFin s (ne_of_lt p.2) k,
    summable_linkDefectSq_add_forceNormSq hFin,
    fun s t => summable_tripleDefect_quatMatRe hFin s t, ?_⟩
  have hK_sym : ∀ μ a b : Fin 4, linkPerpInnerTsum U μ b a = linkPerpInnerTsum U μ a b := by
    intro μ a b
    unfold linkPerpInnerTsum
    rw [← (Equiv.prodComm Bool Bool).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [Equiv.prodComm]
    simp_rw [quatMatInner_symm (linkDefectMatZ4 U (_, μ) b p.2)]
  change ((1 / 16 : ℝ) * ∑ s : AxisSign4D,
      ∑ p : PlanePair4D, ∑ k : Fin 4, derivNormSqTsum U s p.1.1 p.1.2 k) = _
  simp_rw [bochner_lhs_sign_split U]
  have hcard16 : (Finset.univ : Finset AxisSign4D).card = 16 := by decide
  rw [Finset.sum_add_distrib, Finset.sum_const, hcard16, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Finset.sum_comm (s := (Finset.univ : Finset AxisSign4D))
        (t := (Finset.univ : Finset AxisTriple4D)),
      Finset.sum_comm (s := (Finset.univ : Finset AxisSign4D))
        (t := (Finset.univ : Finset AxisTriple4D))]
  have hcube_sum :
      ((1 / 16 : ℝ) * ∑ t : AxisTriple4D, ∑ s : AxisSign4D,
        (derivNormSqTsum U s t.1.1 t.1.2.1 t.1.2.2 +
          derivNormSqTsum U s t.1.1 t.1.2.2 t.1.2.1 +
          derivNormSqTsum U s t.1.2.1 t.1.2.2 t.1.1)) +
      ((12 / 16 : ℝ) * ∑ t : AxisTriple4D, ∑ s : AxisSign4D,
        ∑' x : SiteZ4, quatMatRe (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1 *
          signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2 *
          signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1)) =
      2 * ((linkPerpInnerTsum U 0 1 2 + linkPerpInnerTsum U 1 0 2 + linkPerpInnerTsum U 2 0 1) +
        (linkPerpInnerTsum U 0 1 3 + linkPerpInnerTsum U 1 0 3 + linkPerpInnerTsum U 3 0 1) +
        (linkPerpInnerTsum U 0 2 3 + linkPerpInnerTsum U 2 0 3 + linkPerpInnerTsum U 3 0 2) +
        (linkPerpInnerTsum U 1 2 3 + linkPerpInnerTsum U 2 1 3 + linkPerpInnerTsum U 3 1 2)) := by
    calc _ = ∑ t : AxisTriple4D, 2 * (linkPerpInnerTsum U t.1.1 t.1.2.1 t.1.2.2 +
          linkPerpInnerTsum U t.1.2.1 t.1.1 t.1.2.2 +
          linkPerpInnerTsum U t.1.2.2 t.1.1 t.1.2.1) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          unfold derivNormSqTsum linkPerpInnerTsum
          rw [cube_transverse_tsum_identity hFin t, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = _ := by
          rw [sum_axisTriple4D_expand]
          dsimp only
          ring
  rw [bochner_rhs_link_split hFin, sum_axes_ne_expand (linkTangentialTsum U),
    sum_axes_perp_pairs_expand (linkPerpInnerTsum U) hK_sym]
  linarith

end TruthMines.Results.YangMills4DStationaryInstantonAndGap
