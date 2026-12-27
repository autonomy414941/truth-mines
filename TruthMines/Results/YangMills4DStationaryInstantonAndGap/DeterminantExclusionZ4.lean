/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import TruthMines.Results.YangMills4DStationaryGap.QuaternionBianchi
public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.LatticeGagliardoNirenbergZ4
public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.QuaternionicBochnerZ4

/-!
# Determinant-Controlled Quaternionic Bochner Exclusion on `ℤ⁴`

Proves Clauses 2 and 3 (and packages the full theorem) of
`Claim.quaternionicBochnerAndDeterminantExclusionGapSU2`:

1. **Euler–Lagrange force vanishing**: `IsStationaryWilsonZ4 U → ∀ e, linkForceMatZ4 U e = 0`.
2. **3D Lagrange–Gram triple-product bound & `K₄` opposite-edge triangle inequality**:
   for all skew-Hermitian `SU(2)` imaginary parts `X₁, X₂, X₃`,
   `|su2TripleDet X₁ X₂ X₃| ≤ √(quatMatNormSq X₁ · quatMatNormSq X₂ · quatMatNormSq X₃)`, and
   across the 4 coordinate 3-spaces `t : AxisTriple4D`,
   `12 ∑_t r_{t.1, t.2} r_{t.2, t.3} r_{t.3, t.1} ≤ √(32 / 3) H_s(U, x) ^ 3`,
   yielding `0 ≤ bochnerDetRatioZ4 U ≤ 1`.
3. **Exact Hadamard `K₄` degree-sum polynomial bound**:
   `∑_e linkDefectSumZ4 U e ^ 2 ≤ √6 b · bochnerCubicMomentZ4 U` and
   fourth-order triple-inner remainder `≤ 2 √6 b · bochnerCubicMomentZ4 U`.
4. **Covariant Kato gradient bound + Gaussian Knothe–Rosenblatt `ℓ³` Gagliardo–Nirenberg**:
   yields `1 ≤ (√(32 / 3) η(U) + 3 √6 b) ((3903 / 50000) √(2 S_def(U)) + (√6 / 2) b)`,
   and under `0 ≤ 𝒯(U)` and `b = 21 / 100` forces `12 π ^ 2 / 11 < wilsonDefectActionZ4 U`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DStationaryGap hiding unShiftSiteZ4 quatMatInner quatMatNormSq
open scoped BigOperators Matrix

/-! ## Section 1: Cauchy–Schwarz, Norm Triangle Inequality, and Stationary Link Force Vanishing -/

private theorem quatMatInner_le_norm_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    |quatMatInner A B| ≤ quatMatNorm A * quatMatNorm B := by
  have hA : 0 ≤ quatMatNormSq A := quatMatNormSq_nonneg' A
  have hB : 0 ≤ quatMatNormSq B := quatMatNormSq_nonneg' B
  unfold quatMatNorm
  rw [← Real.sqrt_mul hA]
  by_cases hB0 : quatMatNormSq B = 0
  · have hcs := abs_quatMatInner_le_add_normSq ((0 : ℝ) • A) B
    have h0 : quatMatInner A B = 0 := by
      by_contra hne
      have habs_pos : 0 < |quatMatInner A B| := abs_pos.mpr hne
      let t : ℝ := |quatMatInner A B| / (2 * quatMatNormSq A + 1)
      have ht_pos : 0 < t := div_pos habs_pos (by positivity)
      have hsmul_in : quatMatInner ((t : ℂ) • A) B = t * quatMatInner A B := by
        unfold quatMatInner
        rw [Matrix.smul_mul, Matrix.trace_smul]
        simp [Complex.mul_re]
        ring
      have hsmul_sq : quatMatNormSq ((t : ℂ) • A) = t ^ 2 * quatMatNormSq A := by
        unfold quatMatNormSq quatMatInner
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.trace_smul]
        simp [Complex.mul_re]
        ring
      have hle := abs_quatMatInner_le_add_normSq ((t : ℂ) • A) B
      rw [hsmul_in, abs_mul, abs_of_pos ht_pos, hsmul_sq, hB0, add_zero] at hle
      have hlt : t * quatMatNormSq A < |quatMatInner A B| := by
        dsimp [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      nlinarith
    rw [h0, hB0, mul_zero, Real.sqrt_zero, abs_zero]
  · have hB_pos : 0 < quatMatNormSq B := lt_of_le_of_ne hB (Ne.symm hB0)
    let c : ℝ := quatMatInner A B / quatMatNormSq B
    have hnn : 0 ≤ quatMatNormSq (A - (c : ℂ) • B) := quatMatNormSq_nonneg' _
    have hexp : quatMatNormSq (A - (c : ℂ) • B) =
        quatMatNormSq A - 2 * c * quatMatInner A B + c ^ 2 * quatMatNormSq B := by
      have hsub : A - (c : ℂ) • B = A + ((-c : ℝ) : ℂ) • B := by
        ext i j; simp [sub_eq_add_neg]
      rw [hsub, quatMatNormSq_add]
      have h1 : quatMatNormSq (((-c : ℝ) : ℂ) • B) = c ^ 2 * quatMatNormSq B := by
        unfold quatMatNormSq quatMatInner
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.trace_smul]
        simp [Complex.mul_re]; ring
      have h2 : quatMatInner A (((-c : ℝ) : ℂ) • B) = -c * quatMatInner A B := by
        unfold quatMatInner
        rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.trace_smul]
        simp [Complex.mul_re]; ring
      rw [h1, h2]; ring
    rw [hexp] at hnn
    have hsq : (quatMatInner A B) ^ 2 ≤ quatMatNormSq A * quatMatNormSq B := by
      have hmul := mul_nonneg hnn (le_of_lt hB_pos)
      have hid : (quatMatNormSq A - 2 * c * quatMatInner A B + c ^ 2 * quatMatNormSq B) *
          quatMatNormSq B =
          quatMatNormSq A * quatMatNormSq B - (quatMatInner A B) ^ 2 := by
        dsimp [c]; field_simp [hB0]; ring
      linarith
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq

private theorem abs_quatMatNorm_sub_le (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (quatMatNorm A - quatMatNorm B) ^ 2 ≤ quatMatNormSq (A - B) := by
  have hA : 0 ≤ quatMatNormSq A := quatMatNormSq_nonneg' A
  have hB : 0 ≤ quatMatNormSq B := quatMatNormSq_nonneg' B
  have hexp : quatMatNormSq (A - B) =
      quatMatNormSq A + quatMatNormSq B - 2 * quatMatInner A B := by
    have hsub : A - B = A + (-1 : ℂ) • B := by ext i j; simp [sub_eq_add_neg]
    rw [hsub, quatMatNormSq_add]
    have h1 : quatMatNormSq ((-1 : ℂ) • B) = quatMatNormSq B := by
      unfold quatMatNormSq quatMatInner; simp
    have h2 : quatMatInner A ((-1 : ℂ) • B) = -quatMatInner A B := by
      unfold quatMatInner; simp; ring
    rw [h1, h2]; ring
  have hcs : quatMatInner A B ≤ quatMatNorm A * quatMatNorm B :=
    le_trans (le_abs_self _) (quatMatInner_le_norm_mul A B)
  have hsqA : quatMatNorm A ^ 2 = quatMatNormSq A := Real.sq_sqrt hA
  have hsqB : quatMatNorm B ^ 2 = quatMatNormSq B := Real.sq_sqrt hB
  nlinarith

private theorem quatMatIm_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatIm (A + B) = quatMatIm A + quatMatIm B := by
  unfold quatMatIm
  rw [Matrix.conjTranspose_add, add_sub_add_comm, smul_add]

private theorem quatMatIm_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatIm (∑ i ∈ s, f i) = ∑ i ∈ s, quatMatIm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold quatMatIm; simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, quatMatIm_add, ih, Finset.sum_insert ha]

private theorem quatMatIm_one_sub (A : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatIm ((1 : Matrix (Fin 2) (Fin 2) ℂ) - A) = -quatMatIm A := by
  unfold quatMatIm
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  ext i j; simp; ring

private theorem quatMatIm_real_scalar (r : ℝ) :
    quatMatIm ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  unfold quatMatIm
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  ext i j; simp

theorem linkForceMatZ4_eq_zero_of_stationary {U : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U) (e : LinkZ4) :
    linkForceMatZ4 U e = 0 := by
  rcases e with ⟨x, μ⟩
  have htrue : ∀ ν : { ν : Fin 4 // μ ≠ ν },
      linkOrientedPlaquetteZ4 U (x, μ) ν.1 true = orientedPlaquetteZ4 U x μ ν.1 := fun _ => rfl
  have hfalse : ∀ ν : { ν : Fin 4 // μ ≠ ν },
      linkOrientedPlaquetteZ4 U (x, μ) ν.1 false = backwardPlaquetteZ4 U x μ ν.1 := by
    intro ν
    unfold linkOrientedPlaquetteZ4 backwardPlaquetteZ4 signedLinkZ4 signedShiftZ4
    dsimp only
    have hcomm : unShiftSiteZ4 (shiftSiteZ4 x μ) ν.1 = shiftSiteZ4 (unShiftSiteZ4 x ν.1) μ :=
      (shiftSiteZ4_unShiftSiteZ4_comm x ν.2.symm).symm
    simp only [Bool.false_eq_true, ↓reduceIte, inv_inv]
    change U (x, μ) * (U (unShiftSiteZ4 (shiftSiteZ4 x μ) ν.1, ν.1))⁻¹ *
        (U (unShiftSiteZ4 x ν.1, μ))⁻¹ * U (unShiftSiteZ4 x ν.1, ν.1) = _
    rw [hcomm]
    rfl
  unfold linkForceMatZ4
  dsimp only
  simp_rw [htrue, hfalse]
  have hsub :
      (∑ ν : { ν : Fin 4 // μ ≠ ν },
        (quatMatIm (orientedPlaquetteZ4 U x μ ν.1).1 +
          quatMatIm (backwardPlaquetteZ4 U x μ ν.1).1)) =
      ∑ ν ∈ Finset.univ.erase μ,
        (quatMatIm (orientedPlaquetteZ4 U x μ ν).1 +
          quatMatIm (backwardPlaquetteZ4 U x μ ν).1) := by
    symm
    refine Finset.sum_subtype (Finset.univ.erase μ)
      (fun ν => by simp [Finset.mem_erase, ne_comm]) _
  rw [hsub]
  have hneg :
      (∑ ν ∈ Finset.univ.erase μ,
        (quatMatIm (orientedPlaquetteZ4 U x μ ν).1 +
          quatMatIm (backwardPlaquetteZ4 U x μ ν).1)) =
      -quatMatIm (∑ ν ∈ Finset.univ.erase μ,
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) - (orientedPlaquetteZ4 U x μ ν).1) +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (backwardPlaquetteZ4 U x μ ν).1))) := by
    rw [quatMatIm_sum]
    simp_rw [quatMatIm_add, quatMatIm_one_sub]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    abel
  let r : ℝ := ∑ ν ∈ Finset.univ.erase μ,
    ((1 - su2Re (orientedPlaquetteZ4 U x μ ν)) +
      (1 - su2Re (backwardPlaquetteZ4 U x μ ν)))
  have hsc :
      ∑ ν ∈ Finset.univ.erase μ,
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) - (orientedPlaquetteZ4 U x μ ν).1) +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (backwardPlaquetteZ4 U x μ ν).1)) =
      (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [sum_star_one_sub_plaquette_eq_scalar hstat x μ]
    ext i j; dsimp [r]; push_cast; rfl
  rw [hneg, hsc, quatMatIm_real_scalar, neg_zero]

/-! ## Section 2: 3D Lagrange–Gram Determinant Bound and `K₄` Polynomial Inequalities -/

private theorem quatMatIm_sun2_entries (P : SUN 2) :
    let a := (P.1 0 0).im
    let b := (P.1 0 1).re
    let c := (P.1 0 1).im
    quatMatIm P.1 =
      !![Complex.I * (a : ℂ), (b : ℂ) + Complex.I * (c : ℂ);
        -(b : ℂ) + Complex.I * (c : ℂ), -(Complex.I * (a : ℂ))] := by
  intro a b c
  have h11 := su2_entry_one_one P
  have h10 := su2_entry_one_zero P
  unfold quatMatIm
  ext i j
  fin_cases i <;> fin_cases j
  · dsimp [a]
    apply Complex.ext
    · simp
    · simp; ring
  · dsimp [b, c]
    simp [h10]
    apply Complex.ext <;> (simp; ring)
  · dsimp [b, c]
    simp [h10]
    apply Complex.ext <;> (simp; ring)
  · dsimp [a]
    simp [h11]
    apply Complex.ext
    · simp
    · simp; ring

private theorem su2TripleDet_sq_le_normSq_prod (P₁ P₂ P₃ : SUN 2) :
    (su2TripleDet (quatMatIm P₁.1) (quatMatIm P₂.1) (quatMatIm P₃.1)) ^ 2 ≤
      quatMatNormSq (quatMatIm P₁.1) *
        quatMatNormSq (quatMatIm P₂.1) *
        quatMatNormSq (quatMatIm P₃.1) := by
  set a₁ := (P₁.1 0 0).im; set b₁ := (P₁.1 0 1).re; set c₁ := (P₁.1 0 1).im
  set a₂ := (P₂.1 0 0).im; set b₂ := (P₂.1 0 1).re; set c₂ := (P₂.1 0 1).im
  set a₃ := (P₃.1 0 0).im; set b₃ := (P₃.1 0 1).re; set c₃ := (P₃.1 0 1).im
  have hX₁ := quatMatIm_sun2_entries P₁
  have hX₂ := quatMatIm_sun2_entries P₂
  have hX₃ := quatMatIm_sun2_entries P₃
  have hn₁ : quatMatNormSq (quatMatIm P₁.1) = a₁ ^ 2 + b₁ ^ 2 + c₁ ^ 2 := by
    rw [hX₁, quatMatNormSq_eq_entries]
    simp; ring
  have hn₂ : quatMatNormSq (quatMatIm P₂.1) = a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2 := by
    rw [hX₂, quatMatNormSq_eq_entries]
    simp; ring
  have hn₃ : quatMatNormSq (quatMatIm P₃.1) = a₃ ^ 2 + b₃ ^ 2 + c₃ ^ 2 := by
    rw [hX₃, quatMatNormSq_eq_entries]
    simp; ring
  let w₁ : ℝ := b₂ * c₃ - c₂ * b₃
  let w₂ : ℝ := c₂ * a₃ - a₂ * c₃
  let w₃ : ℝ := a₂ * b₃ - b₂ * a₃
  have hdet_sq :
      (su2TripleDet (quatMatIm P₁.1) (quatMatIm P₂.1) (quatMatIm P₃.1)) ^ 2 =
        (a₁ * w₁ + b₁ * w₂ + c₁ * w₃) ^ 2 := by
    unfold su2TripleDet quatMatRe
    rw [hX₁, hX₂, hX₃, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    dsimp [w₁, w₂, w₃]
    ring
  rw [hdet_sq, hn₁, hn₂, hn₃]
  have hid :
      (a₁ ^ 2 + b₁ ^ 2 + c₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2) * (a₃ ^ 2 + b₃ ^ 2 + c₃ ^ 2) -
        (a₁ * w₁ + b₁ * w₂ + c₁ * w₃) ^ 2 =
      (a₁ ^ 2 + b₁ ^ 2 + c₁ ^ 2) * (a₂ * a₃ + b₂ * b₃ + c₂ * c₃) ^ 2 +
        (b₁ * w₃ - c₁ * w₂) ^ 2 + (c₁ * w₁ - a₁ * w₃) ^ 2 + (a₁ * w₂ - b₁ * w₁) ^ 2 := by
    dsimp [w₁, w₂, w₃]; ring
  have hnn : 0 ≤
      (a₁ ^ 2 + b₁ ^ 2 + c₁ ^ 2) * (a₂ * a₃ + b₂ * b₃ + c₂ * c₃) ^ 2 +
        (b₁ * w₃ - c₁ * w₂) ^ 2 + (c₁ * w₁ - a₁ * w₃) ^ 2 + (a₁ * w₂ - b₁ * w₁) ^ 2 := by
    positivity
  linarith

private theorem quatMatNormSq_im_le_one_sub_sun2 (P : SUN 2) :
    quatMatNormSq (quatMatIm P.1) ≤ quatMatNormSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P.1) := by
  have hdecomp : (1 : Matrix (Fin 2) (Fin 2) ℂ) - P.1 =
      ((1 - quatMatRe P.1 : ℝ) : ℂ) • 1 - quatMatIm P.1 := sun2_one_sub_eq P
  rw [hdecomp, quatMatNormSq_scalar_sub_skew (1 - quatMatRe P.1) (quatMatIm_conjTranspose P.1)]
  nlinarith [sq_nonneg (1 - quatMatRe P.1)]

private theorem abs_su2TripleDet_le_defect_norms (P₁ P₂ P₃ : SUN 2) :
    |su2TripleDet (quatMatIm P₁.1) (quatMatIm P₂.1) (quatMatIm P₃.1)| ≤
      quatMatNorm ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P₁.1) *
        quatMatNorm ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P₂.1) *
        quatMatNorm ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P₃.1) := by
  have h1 := quatMatNormSq_im_le_one_sub_sun2 P₁
  have h2 := quatMatNormSq_im_le_one_sub_sun2 P₂
  have h3 := quatMatNormSq_im_le_one_sub_sun2 P₃
  have hsq : (su2TripleDet (quatMatIm P₁.1) (quatMatIm P₂.1) (quatMatIm P₃.1)) ^ 2 ≤
      quatMatNormSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P₁.1) *
        quatMatNormSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P₂.1) *
        quatMatNormSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P₃.1) := by
    calc (su2TripleDet (quatMatIm P₁.1) (quatMatIm P₂.1) (quatMatIm P₃.1)) ^ 2
        ≤ quatMatNormSq (quatMatIm P₁.1) *
            quatMatNormSq (quatMatIm P₂.1) *
            quatMatNormSq (quatMatIm P₃.1) := su2TripleDet_sq_le_normSq_prod P₁ P₂ P₃
      _ ≤ quatMatNormSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P₁.1) *
            quatMatNormSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P₂.1) *
            quatMatNormSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P₃.1) := by
          have hm12 : quatMatNormSq (quatMatIm P₁.1) * quatMatNormSq (quatMatIm P₂.1) ≤
              quatMatNormSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P₁.1) *
                quatMatNormSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P₂.1) :=
            mul_le_mul h1 h2 (quatMatNormSq_nonneg' _) (quatMatNormSq_nonneg' _)
          exact mul_le_mul hm12 h3 (quatMatNormSq_nonneg' _)
            (mul_nonneg (quatMatNormSq_nonneg' _) (quatMatNormSq_nonneg' _))
  unfold quatMatNorm
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (quatMatNormSq_nonneg' _),
    ← Real.sqrt_mul (mul_nonneg (quatMatNormSq_nonneg' _) (quatMatNormSq_nonneg' _))]
  exact Real.sqrt_le_sqrt hsq

/-- Sharp `K₄` opposite-edge triangle-product inequality:
for any 6 nonnegative edge weights `r_{01}, r_{02}, r_{03}, r_{12}, r_{13}, r_{23} ≥ 0`,
`12 * (r_{01} r_{12} r_{02} + r_{01} r_{13} r_{03} + r_{02} r_{23} r_{03} + r_{12} r_{23} r_{13}) ≤ √(32 / 3) * (∑ r_{ij}²) ^ (3 / 2)`. -/
private theorem k4_triangle_sum_le
    {a b c d e f : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c)
    (_hd : 0 ≤ d) (_he : 0 ≤ e) (_hf : 0 ≤ f) :
    12 * (a * d * b + a * e * c + b * f * c + d * f * e) ≤
      Real.sqrt (32 / 3 : ℝ) * (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2)) ^ 3 := by
  -- Opposite-edge pairing: `(a, f) = (r01, r23)`, `(b, e) = (r02, r13)`, `(c, d) = (r03, r12)`
  let X : ℝ := a ^ 2 + f ^ 2
  let Y : ℝ := b ^ 2 + e ^ 2
  let Z : ℝ := c ^ 2 + d ^ 2
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hZ : 0 ≤ Z := by positivity
  have hstep1 : (b * d + c * e) ^ 2 + (b * c + d * e) ^ 2 ≤ 2 * Y * Z := by
    have hid : 2 * Y * Z - ((b * d + c * e) ^ 2 + (b * c + d * e) ^ 2) =
        (b * c - d * e) ^ 2 + (b * d - c * e) ^ 2 := by
      dsimp [Y, Z]; ring
    nlinarith [sq_nonneg (b * c - d * e), sq_nonneg (b * d - c * e)]
  have hstep2 : (a * d * b + a * e * c + b * f * c + d * f * e) ^ 2 ≤ 2 * X * Y * Z := by
    have hcs : (a * (b * d + c * e) + f * (b * c + d * e)) ^ 2 ≤
        X * ((b * d + c * e) ^ 2 + (b * c + d * e) ^ 2) := by
      have hid : X * ((b * d + c * e) ^ 2 + (b * c + d * e) ^ 2) -
          (a * (b * d + c * e) + f * (b * c + d * e)) ^ 2 =
          (a * (b * c + d * e) - f * (b * d + c * e)) ^ 2 := by
        dsimp [X]; ring
      nlinarith [sq_nonneg (a * (b * c + d * e) - f * (b * d + c * e))]
    have hrew : a * d * b + a * e * c + b * f * c + d * f * e =
        a * (b * d + c * e) + f * (b * c + d * e) := by ring
    rw [hrew]
    calc (a * (b * d + c * e) + f * (b * c + d * e)) ^ 2
        ≤ X * ((b * d + c * e) ^ 2 + (b * c + d * e) ^ 2) := hcs
      _ ≤ X * (2 * Y * Z) := mul_le_mul_of_nonneg_left hstep1 hX
      _ = 2 * X * Y * Z := by ring
  have hamgm : 27 * (X * Y * Z) ≤ (X + Y + Z) ^ 3 := by
    have hid : (X + Y + Z) ^ 3 - 27 * (X * Y * Z) =
        ((X - Y) ^ 2 * (X + Y + 7 * Z) + (Y - Z) ^ 2 * (Y + Z + 7 * X) +
          (Z - X) ^ 2 * (Z + X + 7 * Y)) / 2 := by ring
    have hnn : 0 ≤ ((X - Y) ^ 2 * (X + Y + 7 * Z) + (Y - Z) ^ 2 * (Y + Z + 7 * X) +
        (Z - X) ^ 2 * (Z + X + 7 * Y)) / 2 := by positivity
    linarith
  have hsq : (12 * (a * d * b + a * e * c + b * f * c + d * f * e)) ^ 2 ≤
      (32 / 3 : ℝ) * (X + Y + Z) ^ 3 := by
    nlinarith
  let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = X + Y + Z := by
    dsimp [R, X, Y, Z]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hrhs_sq : (Real.sqrt (32 / 3 : ℝ) * R ^ 3) ^ 2 = (32 / 3 : ℝ) * (X + Y + Z) ^ 3 := by
    calc (Real.sqrt (32 / 3 : ℝ) * R ^ 3) ^ 2
        = Real.sqrt (32 / 3 : ℝ) ^ 2 * (R ^ 2) ^ 3 := by ring
      _ = (32 / 3 : ℝ) * (X + Y + Z) ^ 3 := by
          rw [Real.sq_sqrt (by norm_num), hR_sq]
  rw [← hrhs_sq] at hsq
  have hrhs_nn : 0 ≤ Real.sqrt (32 / 3 : ℝ) * R ^ 3 := by positivity
  exact le_of_sq_le_sq hsq hrhs_nn

/-- Sharp `K₄` degree-sum polynomial inequality:
for any `0 ≤ y_{ij} ≤ b ^ 2` (`b ≥ 0`) with `S = ∑ y_{ij}`, the four vertex degree sums
`A₀ = y₀₁ + y₀₂ + y₀₃`, `A₁ = y₀₁ + y₁₂ + y₁₃`, `A₂ = y₀₂ + y₁₂ + y₂₃`, `A₃ = y₀₃ + y₁₃ + y₂₃`
satisfy `A₀² + A₁² + A₂² + A₃² ≤ √6 * b * (√S) ^ 3`. -/
private theorem k4_degree_sq_sum_le
    {y01 y02 y03 y12 y13 y23 b : ℝ}
    (hb : 0 ≤ b)
    (h01 : 0 ≤ y01 ∧ y01 ≤ b ^ 2) (h02 : 0 ≤ y02 ∧ y02 ≤ b ^ 2)
    (h03 : 0 ≤ y03 ∧ y03 ≤ b ^ 2) (h12 : 0 ≤ y12 ∧ y12 ≤ b ^ 2)
    (h13 : 0 ≤ y13 ∧ y13 ≤ b ^ 2) (h23 : 0 ≤ y23 ∧ y23 ≤ b ^ 2) :
    (y01 + y02 + y03) ^ 2 + (y01 + y12 + y13) ^ 2 +
        (y02 + y12 + y23) ^ 2 + (y03 + y13 + y23) ^ 2 ≤
      Real.sqrt 6 * b * (Real.sqrt (y01 + y02 + y03 + y12 + y13 + y23)) ^ 3 := by
  let S : ℝ := y01 + y02 + y03 + y12 + y13 + y23
  let r : ℝ := Real.sqrt S
  have hS_nn : 0 ≤ S := by dsimp [S]; linarith
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg S
  have hr_sq : r ^ 2 = S := Real.sq_sqrt hS_nn
  have hS_le : S ≤ 6 * b ^ 2 := by dsimp [S]; linarith
  have hhad : (y01 + y02 + y03) ^ 2 + (y01 + y12 + y13) ^ 2 +
      (y02 + y12 + y23) ^ 2 + (y03 + y13 + y23) ^ 2 =
      S ^ 2 + (y01 - y23) ^ 2 + (y02 - y13) ^ 2 + (y03 - y12) ^ 2 := by
    dsimp [S]; ring
  rw [hhad]
  by_cases hlow : 2 * r ≤ Real.sqrt 6 * b
  · have hdiff_le : (y01 - y23) ^ 2 + (y02 - y13) ^ 2 + (y03 - y12) ^ 2 ≤ S ^ 2 := by
      have p1 : (y01 - y23) ^ 2 ≤ (y01 + y23) ^ 2 := by nlinarith
      have p2 : (y02 - y13) ^ 2 ≤ (y02 + y13) ^ 2 := by nlinarith
      have p3 : (y03 - y12) ^ 2 ≤ (y03 + y12) ^ 2 := by nlinarith
      have psum : (y01 + y23) ^ 2 + (y02 + y13) ^ 2 + (y03 + y12) ^ 2 ≤ S ^ 2 := by
        dsimp [S]
        nlinarith [mul_nonneg (add_nonneg h01.1 h23.1) (add_nonneg h02.1 h13.1),
          mul_nonneg (add_nonneg h01.1 h23.1) (add_nonneg h03.1 h12.1),
          mul_nonneg (add_nonneg h02.1 h13.1) (add_nonneg h03.1 h12.1)]
      linarith
    have h2S2 : 2 * S ^ 2 = (2 * r) * r ^ 3 := by rw [← hr_sq]; ring
    have hr3_nn : 0 ≤ r ^ 3 := pow_nonneg hr_nn 3
    calc S ^ 2 + (y01 - y23) ^ 2 + (y02 - y13) ^ 2 + (y03 - y12) ^ 2
        ≤ 2 * S ^ 2 := by linarith
      _ = (2 * r) * r ^ 3 := h2S2
      _ ≤ (Real.sqrt 6 * b) * r ^ 3 := mul_le_mul_of_nonneg_right hlow hr3_nn
  · rw [not_le] at hlow
    let u₁ : ℝ := y01 + y23
    let u₂ : ℝ := y02 + y13
    let u₃ : ℝ := y03 + y12
    have q1 : (y01 - y23) ^ 2 ≤ 2 * b ^ 2 * u₁ - u₁ ^ 2 := by
      have hid : (2 * b ^ 2 * u₁ - u₁ ^ 2) - (y01 - y23) ^ 2 =
          2 * y01 * (b ^ 2 - y01) + 2 * y23 * (b ^ 2 - y23) := by dsimp [u₁]; ring
      nlinarith [mul_nonneg h01.1 (sub_nonneg.mpr h01.2),
        mul_nonneg h23.1 (sub_nonneg.mpr h23.2)]
    have q2 : (y02 - y13) ^ 2 ≤ 2 * b ^ 2 * u₂ - u₂ ^ 2 := by
      have hid : (2 * b ^ 2 * u₂ - u₂ ^ 2) - (y02 - y13) ^ 2 =
          2 * y02 * (b ^ 2 - y02) + 2 * y13 * (b ^ 2 - y13) := by dsimp [u₂]; ring
      nlinarith [mul_nonneg h02.1 (sub_nonneg.mpr h02.2),
        mul_nonneg h13.1 (sub_nonneg.mpr h13.2)]
    have q3 : (y03 - y12) ^ 2 ≤ 2 * b ^ 2 * u₃ - u₃ ^ 2 := by
      have hid : (2 * b ^ 2 * u₃ - u₃ ^ 2) - (y03 - y12) ^ 2 =
          2 * y03 * (b ^ 2 - y03) + 2 * y12 * (b ^ 2 - y12) := by dsimp [u₃]; ring
      nlinarith [mul_nonneg h03.1 (sub_nonneg.mpr h03.2),
        mul_nonneg h12.1 (sub_nonneg.mpr h12.2)]
    have hu_sum : u₁ + u₂ + u₃ = S := by dsimp [u₁, u₂, u₃, S]; ring
    have hu_cs : S ^ 2 ≤ 3 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) := by
      rw [← hu_sum]
      nlinarith [sq_nonneg (u₁ - u₂), sq_nonneg (u₂ - u₃), sq_nonneg (u₃ - u₁)]
    have hquad_le : S ^ 2 + (y01 - y23) ^ 2 + (y02 - y13) ^ 2 + (y03 - y12) ^ 2 ≤
        (2 / 3 : ℝ) * S ^ 2 + 2 * b ^ 2 * S := by
      linarith
    have hs6 : Real.sqrt 6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
    have hr_hi : r ≤ Real.sqrt 6 * b := by
      have hr2_le : r ^ 2 ≤ (Real.sqrt 6 * b) ^ 2 := by
        rw [hr_sq, mul_pow, hs6]
        exact hS_le
      have hnn_rhs : 0 ≤ Real.sqrt 6 * b := mul_nonneg (Real.sqrt_nonneg _) hb
      by_contra hgt
      rw [not_le] at hgt
      have hsq_gt : (Real.sqrt 6 * b) ^ 2 < r ^ 2 :=
        pow_lt_pow_left₀ hgt hnn_rhs (Nat.succ_ne_zero 1)
      linarith
    have hfac : (2 / 3 : ℝ) * r ^ 2 + 2 * b ^ 2 ≤ Real.sqrt 6 * b * r := by
      have hprod : 0 ≤ (2 * r - Real.sqrt 6 * b) * (Real.sqrt 6 * b - r) :=
        mul_nonneg (by linarith) (by linarith)
      have hid : 3 * (Real.sqrt 6 * b * r - ((2 / 3 : ℝ) * r ^ 2 + 2 * b ^ 2)) =
          (2 * r - Real.sqrt 6 * b) * (Real.sqrt 6 * b - r) +
            (Real.sqrt 6 ^ 2 - 6) * b ^ 2 := by ring
      rw [hs6] at hid
      linarith
    have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
    calc S ^ 2 + (y01 - y23) ^ 2 + (y02 - y13) ^ 2 + (y03 - y12) ^ 2
        ≤ (2 / 3 : ℝ) * S ^ 2 + 2 * b ^ 2 * S := hquad_le
      _ = r ^ 2 * ((2 / 3 : ℝ) * r ^ 2 + 2 * b ^ 2) := by rw [← hr_sq]; ring
      _ ≤ r ^ 2 * (Real.sqrt 6 * b * r) := mul_le_mul_of_nonneg_left hfac hr2_nn
      _ = Real.sqrt 6 * b * r ^ 3 := by ring

/-! ## Section 3: Lattice Summability, Determinant Ratio `η(U) ∈ [0, 1]`, and Fourth-Order Bounds -/

private def plaqProdEquiv : PlanePair4D × SiteZ4 ≃ PlaquetteZ4 where
  toFun q := ⟨(q.2, q.1.1.1, q.1.1.2), q.1.2⟩
  invFun p := (⟨(p.1.2.1, p.1.2.2), p.2⟩, p.1.1)
  left_inv q := by rcases q with ⟨⟨⟨i, j⟩, h⟩, z⟩; rfl
  right_inv p := by rcases p with ⟨⟨z, i, j⟩, h⟩; rfl

private theorem sum_planePair4D_expand' (f : PlanePair4D → ℝ) :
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

private theorem sum_axisTriple4D_expand' (f : AxisTriple4D → ℝ) :
    (∑ t : AxisTriple4D, f t) =
      f ⟨(0, 1, 2), by decide⟩ + f ⟨(0, 1, 3), by decide⟩ +
        f ⟨(0, 2, 3), by decide⟩ + f ⟨(1, 2, 3), by decide⟩ := by
  have huniv : (Finset.univ : Finset AxisTriple4D) =
      {⟨(0, 1, 2), by decide⟩, ⟨(0, 1, 3), by decide⟩,
       ⟨(0, 2, 3), by decide⟩, ⟨(1, 2, 3), by decide⟩} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem signedPlaqBaseZ4_symm (s : AxisSign4D) (x : SiteZ4) {a b : Fin 4} (hab : a ≠ b) :
    signedPlaqBaseZ4 s x b a = signedPlaqBaseZ4 s x a b := by
  unfold signedPlaqBaseZ4
  cases s a <;> cases s b
  · exact unShiftSiteZ4_comm' x hab.symm
  · rfl
  · rfl
  · rfl

private theorem unorderedPlaquetteZ4_symm (z : SiteZ4) {a b : Fin 4} (hab : a ≠ b) :
    unorderedPlaquetteZ4 z b a hab.symm = unorderedPlaquetteZ4 z a b hab := by
  unfold unorderedPlaquetteZ4
  by_cases hlt : a < b
  · have hnlt : ¬ b < a := not_lt_of_gt hlt
    simp [hlt, hnlt]
  · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
    simp [hlt, hgt]

private theorem quatMatNormSq_signedPlaquetteDefect_symm (U : LinkField (SUN 2))
    (s : AxisSign4D) (x : SiteZ4) {a b : Fin 4} (hab : a ≠ b) :
    quatMatNormSq (signedPlaquetteDefectMatZ4 U s x b a) =
      quatMatNormSq (signedPlaquetteDefectMatZ4 U s x a b) := by
  rw [quatMatNormSq_signedPlaquetteDefect_eq U s x hab.symm,
    quatMatNormSq_signedPlaquetteDefect_eq U s x hab,
    signedPlaqBaseZ4_symm s x hab, unorderedPlaquetteZ4_symm]

private theorem quatMatNorm_signedPlaquetteDefect_symm (U : LinkField (SUN 2))
    (s : AxisSign4D) (x : SiteZ4) {a b : Fin 4} (hab : a ≠ b) :
    quatMatNorm (signedPlaquetteDefectMatZ4 U s x b a) =
      quatMatNorm (signedPlaquetteDefectMatZ4 U s x a b) := by
  unfold quatMatNorm
  rw [quatMatNormSq_signedPlaquetteDefect_symm U s x hab]

private theorem signedPlaqBaseZ4_eq_addOffset' (s : AxisSign4D) (x : SiteZ4) (a b : Fin 4) :
    signedPlaqBaseZ4 s x a b = addOffsetEquiv (signedPlaqBaseZ4 s 0 a b) x := by
  have hun : ∀ (y : SiteZ4) (c : Fin 4) (μ : Fin 4),
      unShiftSiteZ4 y c μ = y μ + (if μ = c then (-1 : ℤ) else 0) := by
    intro y c μ
    by_cases h : μ = c
    · subst h; simp [unShiftSiteZ4]; ring
    · simp [unShiftSiteZ4, h]
  ext μ
  unfold signedPlaqBaseZ4 addOffsetEquiv
  dsimp only [Equiv.coe_fn_mk]
  cases hsa : s a <;> cases hsb : s b <;>
    simp only [hsa, hsb, Bool.false_eq_true, ↓reduceIte, hun, Pi.zero_apply] <;> ring

private theorem signedPlaqBaseEquiv_tsum (s : AxisSign4D) (a b : Fin 4) (f : SiteZ4 → ℝ) :
    (∑' x : SiteZ4, f (signedPlaqBaseZ4 s x a b)) = ∑' z : SiteZ4, f z := by
  simp_rw [signedPlaqBaseZ4_eq_addOffset' s _ a b]
  exact (addOffsetEquiv (signedPlaqBaseZ4 s 0 a b)).tsum_eq f

private theorem vertexCurvatureNormZ4_sq (U : LinkField (SUN 2)) (s : AxisSign4D) (x : SiteZ4) :
    vertexCurvatureNormZ4 U s x ^ 2 =
      ∑ p : PlanePair4D, quatMatNormSq (signedPlaquetteDefectMatZ4 U s x p.1.1 p.1.2) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => quatMatNormSq_nonneg' _)

private theorem summable_and_tsum_vertexCurvatureNormZ4_sq {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (s : AxisSign4D) :
    Summable (fun x : SiteZ4 => vertexCurvatureNormZ4 U s x ^ 2) ∧
      (∑' x : SiteZ4, vertexCurvatureNormZ4 U s x ^ 2) = 2 * wilsonDefectActionZ4 U := by
  have hplane : ∀ p : PlanePair4D,
      Summable (fun x : SiteZ4 => quatMatNormSq (signedPlaquetteDefectMatZ4 U s x p.1.1 p.1.2)) := by
    intro p
    have hbase : Summable (fun z : SiteZ4 =>
        2 * plaquetteDefectZ4 U (unorderedPlaquetteZ4 z p.1.1 p.1.2 (ne_of_lt p.2))) := by
      have hinj : Function.Injective
          (fun z : SiteZ4 => unorderedPlaquetteZ4 z p.1.1 p.1.2 (ne_of_lt p.2)) := by
        intro z₁ z₂ h
        dsimp only [unorderedPlaquetteZ4] at h
        split_ifs at h <;> exact congrArg (fun q : PlaquetteZ4 => q.1.1) h
      exact (hFin.comp_injective hinj).mul_left 2
    have hcomp := (addOffsetEquiv (signedPlaqBaseZ4 s 0 p.1.1 p.1.2)).summable_iff.mpr hbase
    refine hcomp.congr fun x => ?_
    dsimp only [Function.comp_apply]
    rw [← signedPlaqBaseZ4_eq_addOffset' s x p.1.1 p.1.2,
      ← quatMatNormSq_signedPlaquetteDefect_eq U s x (ne_of_lt p.2)]
  have hsum_sq : Summable (fun x : SiteZ4 => vertexCurvatureNormZ4 U s x ^ 2) := by
    simp_rw [vertexCurvatureNormZ4_sq]
    exact summable_sum fun p _ => hplane p
  refine ⟨hsum_sq, ?_⟩
  simp_rw [vertexCurvatureNormZ4_sq]
  rw [Summable.tsum_finsetSum (fun p _ => hplane p)]
  have hterm : ∀ p : PlanePair4D,
      (∑' x : SiteZ4, quatMatNormSq (signedPlaquetteDefectMatZ4 U s x p.1.1 p.1.2)) =
        2 * ∑' z : SiteZ4, plaquetteDefectZ4 U ⟨(z, p.1.1, p.1.2), p.2⟩ := by
    intro p
    simp_rw [quatMatNormSq_signedPlaquetteDefect_eq U s _ (ne_of_lt p.2)]
    rw [tsum_mul_left,
      signedPlaqBaseEquiv_tsum s p.1.1 p.1.2
        (fun z => plaquetteDefectZ4 U (unorderedPlaquetteZ4 z p.1.1 p.1.2 (ne_of_lt p.2)))]
    congr 1
    refine tsum_congr fun z => ?_
    unfold unorderedPlaquetteZ4
    simp [p.2]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  unfold wilsonDefectActionZ4
  rw [← plaqProdEquiv.tsum_eq (plaquetteDefectZ4 U)]
  have hprod_sum : Summable (fun q : PlanePair4D × SiteZ4 =>
      plaquetteDefectZ4 U (plaqProdEquiv q)) := plaqProdEquiv.summable_iff.mpr hFin
  have hswap : ∀ p : PlanePair4D,
      Summable (fun z : SiteZ4 => plaquetteDefectZ4 U (plaqProdEquiv (p, z))) := fun p =>
    hFin.comp_injective fun z₁ z₂ h => congrArg (fun q : PlaquetteZ4 => q.1.1) h
  rw [hprod_sum.tsum_prod' hswap, tsum_fintype]
  rfl

private theorem plaquetteChordZ4_sq_eq (U : LinkField (SUN 2)) (p : PlaquetteZ4) :
    plaquetteChordZ4 U p ^ 2 = 2 * plaquetteDefectZ4 U p := by
  unfold plaquetteChordZ4 quatMatNorm
  rw [Real.sq_sqrt (quatMatNormSq_nonneg' _), quatMatNormSq_one_sub_sun2]
  unfold plaquetteDefectZ4 quatMatRe
  ring

private theorem quatMatNormSq_signedPlaquetteDefect_le_sq {U : LinkField (SUN 2)} {b : ℝ}
    (hb : ∀ p : PlaquetteZ4, plaquetteChordZ4 U p ≤ b)
    (s : AxisSign4D) (x : SiteZ4) {i j : Fin 4} (hij : i ≠ j) :
    quatMatNormSq (signedPlaquetteDefectMatZ4 U s x i j) ≤ b ^ 2 := by
  let q : PlaquetteZ4 := unorderedPlaquetteZ4 (signedPlaqBaseZ4 s x i j) i j hij
  rw [quatMatNormSq_signedPlaquetteDefect_eq U s x hij, ← plaquetteChordZ4_sq_eq U q]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb q) 2

private theorem nonneg_bound_of_plaquetteChordZ4_le {U : LinkField (SUN 2)} {b : ℝ}
    (hb : ∀ p : PlaquetteZ4, plaquetteChordZ4 U p ≤ b) : 0 ≤ b :=
  le_trans (Real.sqrt_nonneg _) (hb ⟨(0, 0, 1), by decide⟩)

private theorem vertexCurvatureNormZ4_le {U : LinkField (SUN 2)} {b : ℝ}
    (hb : ∀ p : PlaquetteZ4, plaquetteChordZ4 U p ≤ b)
    (s : AxisSign4D) (x : SiteZ4) :
    vertexCurvatureNormZ4 U s x ≤ Real.sqrt 6 * b := by
  have hb_nn : 0 ≤ b := nonneg_bound_of_plaquetteChordZ4_le hb
  have hsq : vertexCurvatureNormZ4 U s x ^ 2 ≤ (Real.sqrt 6 * b) ^ 2 := by
    rw [vertexCurvatureNormZ4_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    calc (∑ p : PlanePair4D, quatMatNormSq (signedPlaquetteDefectMatZ4 U s x p.1.1 p.1.2))
        ≤ ∑ _p : PlanePair4D, b ^ 2 :=
          Finset.sum_le_sum fun p _ =>
            quatMatNormSq_signedPlaquetteDefect_le_sq hb s x (ne_of_lt p.2)
      _ = 6 * b ^ 2 := by
          have hcard : (Finset.univ : Finset PlanePair4D).card = 6 := by decide
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
  exact le_of_sq_le_sq hsq (by positivity)

private theorem summable_vertexCurvatureNormZ4_cube {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (s : AxisSign4D) :
    Summable (fun x : SiteZ4 => vertexCurvatureNormZ4 U s x ^ 3) :=
  (lattice_gagliardo_nirenberg_L3_Z4 (fun _ => Real.sqrt_nonneg _)
    (summable_and_tsum_vertexCurvatureNormZ4_sq hFin s).1).1

private theorem bochnerCubicMomentZ4_pos {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (hnp : ¬ IsPureGaugeZ4 U) :
    0 < bochnerCubicMomentZ4 U := by
  have hex : ∃ p₀ : PlaquetteZ4, plaquetteDefectZ4 U p₀ ≠ 0 := by
    by_contra hall
    rw [not_exists] at hall
    exact hnp ((isPureGaugeZ4_iff_plaquetteDefectZ4_eq_zero (by decide) U).mpr fun p =>
      Classical.not_not.mp (hall p))
  rcases hex with ⟨p₀, hp₀_ne⟩
  have hp₀_pos : 0 < plaquetteDefectZ4 U p₀ :=
    lt_of_le_of_ne (plaquetteDefectZ4_nonneg (by decide) U p₀) (Ne.symm hp₀_ne)
  let s₀ : AxisSign4D := fun _ => true
  let x₀ : SiteZ4 := p₀.1.1
  let pair₀ : PlanePair4D := ⟨(p₀.1.2.1, p₀.1.2.2), p₀.2⟩
  have hbase₀ : signedPlaqBaseZ4 s₀ x₀ pair₀.1.1 pair₀.1.2 = x₀ := by
    simp [signedPlaqBaseZ4, s₀]
  have hunord₀ : unorderedPlaquetteZ4 x₀ pair₀.1.1 pair₀.1.2 (ne_of_lt pair₀.2) = p₀ := by
    rcases p₀ with ⟨⟨z, i, j⟩, hij⟩
    unfold unorderedPlaquetteZ4
    dsimp [x₀, pair₀]
    simp [hij]
  have hH_sq_pos : 0 < vertexCurvatureNormZ4 U s₀ x₀ ^ 2 := by
    rw [vertexCurvatureNormZ4_sq]
    have hle := Finset.single_le_sum
      (f := fun p : PlanePair4D => quatMatNormSq (signedPlaquetteDefectMatZ4 U s₀ x₀ p.1.1 p.1.2))
      (fun _ _ => quatMatNormSq_nonneg' _) (Finset.mem_univ pair₀)
    rw [quatMatNormSq_signedPlaquetteDefect_eq U s₀ x₀ (ne_of_lt pair₀.2),
      hbase₀, hunord₀] at hle
    linarith
  have hH_pos : 0 < vertexCurvatureNormZ4 U s₀ x₀ := by
    by_contra hle
    rw [not_lt] at hle
    have h0 : vertexCurvatureNormZ4 U s₀ x₀ = 0 :=
      le_antisymm hle (Real.sqrt_nonneg _)
    rw [h0] at hH_sq_pos
    norm_num at hH_sq_pos
  have hcube_pos : 0 < vertexCurvatureNormZ4 U s₀ x₀ ^ 3 := pow_pos hH_pos 3
  have hs₀_tsum : vertexCurvatureNormZ4 U s₀ x₀ ^ 3 ≤
      ∑' x : SiteZ4, vertexCurvatureNormZ4 U s₀ x ^ 3 :=
    (summable_vertexCurvatureNormZ4_cube hFin s₀).le_tsum x₀
      (fun _ _ => pow_nonneg (Real.sqrt_nonneg _) 3)
  have hsum_s : ∑' x : SiteZ4, vertexCurvatureNormZ4 U s₀ x ^ 3 ≤
      ∑ s : AxisSign4D, ∑' x : SiteZ4, vertexCurvatureNormZ4 U s x ^ 3 :=
    Finset.single_le_sum (f := fun s : AxisSign4D => ∑' x : SiteZ4, vertexCurvatureNormZ4 U s x ^ 3)
      (fun _ _ => tsum_nonneg fun _ => pow_nonneg (Real.sqrt_nonneg _) 3) (Finset.mem_univ s₀)
  unfold bochnerCubicMomentZ4
  linarith

private theorem site_triple_norm_sum_le (U : LinkField (SUN 2)) (s : AxisSign4D) (x : SiteZ4) :
    12 * (∑ t : AxisTriple4D,
        quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1) *
          quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2) *
          quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1)) ≤
      Real.sqrt (32 / 3 : ℝ) * vertexCurvatureNormZ4 U s x ^ 3 := by
  let r (i j : Fin 4) : ℝ := quatMatNorm (signedPlaquetteDefectMatZ4 U s x i j)
  have hr_nn : ∀ i j : Fin 4, 0 ≤ r i j := fun _ _ => Real.sqrt_nonneg _
  have hr_sq : ∀ i j : Fin 4, r i j ^ 2 = quatMatNormSq (signedPlaquetteDefectMatZ4 U s x i j) :=
    fun _ _ => Real.sq_sqrt (quatMatNormSq_nonneg' _)
  have hsym02 : r 2 0 = r 0 2 := quatMatNorm_signedPlaquetteDefect_symm U s x (by decide)
  have hsym03 : r 3 0 = r 0 3 := quatMatNorm_signedPlaquetteDefect_symm U s x (by decide)
  have hsym13 : r 3 1 = r 1 3 := quatMatNorm_signedPlaquetteDefect_symm U s x (by decide)
  change 12 * (∑ t : AxisTriple4D, r t.1.1 t.1.2.1 * r t.1.2.1 t.1.2.2 * r t.1.2.2 t.1.1) ≤ _
  rw [sum_axisTriple4D_expand']
  dsimp only
  rw [hsym02, hsym03, hsym13]
  have hH_eq : vertexCurvatureNormZ4 U s x =
      Real.sqrt (r 0 1 ^ 2 + r 0 2 ^ 2 + r 0 3 ^ 2 + r 1 2 ^ 2 + r 1 3 ^ 2 + r 2 3 ^ 2) := by
    unfold vertexCurvatureNormZ4
    rw [sum_planePair4D_expand']
    dsimp only
    simp_rw [hr_sq]
  rw [hH_eq]
  exact k4_triangle_sum_le (hr_nn 0 1) (hr_nn 0 2) (hr_nn 0 3)
    (hr_nn 1 2) (hr_nn 1 3) (hr_nn 2 3)

private theorem bochnerDetRatioZ4_bounds {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (hnp : ¬ IsPureGaugeZ4 U) :
    0 ≤ bochnerDetRatioZ4 U ∧ bochnerDetRatioZ4 U ≤ 1 := by
  have hA_pos : 0 < bochnerCubicMomentZ4 U := bochnerCubicMomentZ4_pos hFin hnp
  have hden_pos : 0 < Real.sqrt (32 / 3 : ℝ) * bochnerCubicMomentZ4 U := by positivity
  unfold bochnerDetRatioZ4
  refine ⟨div_nonneg (le_max_left 0 _) (le_of_lt hden_pos), ?_⟩
  rw [div_le_one hden_pos, max_le_iff]
  refine ⟨le_of_lt hden_pos, ?_⟩
  -- Pointwise bound on `-12 * ∑ t, su2TripleDet ...`:
  have hpt : ∀ (s : AxisSign4D) (x : SiteZ4),
      |∑ t : AxisTriple4D,
          su2TripleDet
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1).1)
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2).1)
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1).1)| ≤
        (Real.sqrt (32 / 3 : ℝ) / 12) * vertexCurvatureNormZ4 U s x ^ 3 := by
    intro s x
    have h1 : |∑ t : AxisTriple4D,
          su2TripleDet
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1).1)
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2).1)
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1).1)| ≤
        ∑ t : AxisTriple4D,
          quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1) *
            quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2) *
            quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t _ => ?_)
      exact abs_su2TripleDet_le_defect_norms _ _ _
    have h2 := site_triple_norm_sum_le U s x
    linarith
  have hsum_det : ∀ s : AxisSign4D,
      Summable (fun x : SiteZ4 => ∑ t : AxisTriple4D,
        su2TripleDet
          (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1).1)
          (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2).1)
          (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1).1)) := fun s =>
    Summable.of_norm_bounded
      ((summable_vertexCurvatureNormZ4_cube hFin s).mul_left (Real.sqrt (32 / 3 : ℝ) / 12))
      fun x => by rw [Real.norm_eq_abs]; exact hpt s x
  unfold bochnerTripleDetFunctionalZ4 bochnerCubicMomentZ4
  have hs_le : ∀ s : AxisSign4D,
      -(∑' x : SiteZ4, ∑ t : AxisTriple4D,
          su2TripleDet
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1).1)
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2).1)
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1).1)) ≤
        (Real.sqrt (32 / 3 : ℝ) / 12) * ∑' x : SiteZ4, vertexCurvatureNormZ4 U s x ^ 3 := by
    intro s
    rw [← tsum_neg, ← tsum_mul_left]
    refine (hsum_det s).neg.tsum_le_tsum (fun x => ?_)
      ((summable_vertexCurvatureNormZ4_cube hFin s).mul_left _)
    exact le_trans (neg_le_abs _) (hpt s x)
  have htot := Finset.sum_le_sum (s := (Finset.univ : Finset AxisSign4D)) fun s _ => hs_le s
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at htot
  linarith

/-! ## Section 4: Fourth-Order Bochner Remainder, Covariant Kato Gradient, and Main Proof -/

private def flipPerpSign (μ : Fin 4) (s : AxisSign4D) : AxisSign4D :=
  fun ν => if ν = μ then s ν else !(s ν)

private def flipPerpSignEquiv (μ : Fin 4) : AxisSign4D ≃ AxisSign4D where
  toFun := flipPerpSign μ
  invFun := flipPerpSign μ
  left_inv s := by
    ext ν; unfold flipPerpSign
    by_cases h : ν = μ <;> simp [h]
  right_inv s := by
    ext ν; unfold flipPerpSign
    by_cases h : ν = μ <;> simp [h]

private def linkEndpointEquiv (s : AxisSign4D) (μ : Fin 4) : SiteZ4 ≃ SiteZ4 :=
  if s μ then Equiv.refl SiteZ4 else shiftSiteZ4Equiv μ

private noncomputable def axisQuadNormSq (U : LinkField (SUN 2))
    (s : AxisSign4D) (z : SiteZ4) (μ : Fin 4) : ℝ :=
  ∑ ν : { ν : Fin 4 // μ ≠ ν }, quatMatNormSq (signedPlaquetteDefectMatZ4 U s z μ ν.1)

private theorem linkDefectSum_pair_flipPerp (U : LinkField (SUN 2))
    (s : AxisSign4D) (x : SiteZ4) (μ : Fin 4) :
    2 * linkDefectSumZ4 U (x, μ) =
      axisQuadNormSq U s (linkEndpointEquiv s μ x) μ +
        axisQuadNormSq U (flipPerpSign μ s) (linkEndpointEquiv s μ x) μ := by
  unfold linkDefectSumZ4 axisQuadNormSq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  dsimp only
  let z := linkEndpointEquiv s μ x
  have hflip_μ : flipPerpSign μ s μ = s μ := by simp [flipPerpSign]
  have hflip_ν : flipPerpSign μ s ν.1 = !(s ν.1) := by simp [flipPerpSign, ν.2.symm]
  rw [quatMatNormSq_signedPlaquetteDefect_eq U s z ν.2,
    quatMatNormSq_signedPlaquetteDefect_eq U (flipPerpSign μ s) z ν.2]
  have hbase_μ : (if s μ then z else unShiftSiteZ4 z μ) = x := by
    dsimp [z, linkEndpointEquiv]
    cases hsμ : s μ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change unShiftSiteZ4 (shiftSiteZ4 x μ) μ = x
      ext k
      by_cases hk : k = μ
      · subst hk; simp [shiftSiteZ4, unShiftSiteZ4]
      · simp [shiftSiteZ4, unShiftSiteZ4, hk]
    · simp
  have hb1 : signedPlaqBaseZ4 s z μ ν.1 = if s ν.1 then x else unShiftSiteZ4 x ν.1 := by
    unfold signedPlaqBaseZ4
    rw [hbase_μ]
  have hb2 : signedPlaqBaseZ4 (flipPerpSign μ s) z μ ν.1 =
      if !(s ν.1) then x else unShiftSiteZ4 x ν.1 := by
    unfold signedPlaqBaseZ4
    rw [hflip_μ, hflip_ν, hbase_μ]
  rw [hb1, hb2]
  cases s ν.1 <;> simp <;> ring

private theorem sum_axisQuadNormSq_sq_le {U : LinkField (SUN 2)} {b : ℝ}
    (hb : ∀ p : PlaquetteZ4, plaquetteChordZ4 U p ≤ b)
    (s : AxisSign4D) (z : SiteZ4) :
    (∑ μ : Fin 4, axisQuadNormSq U s z μ ^ 2) ≤
      Real.sqrt 6 * b * vertexCurvatureNormZ4 U s z ^ 3 := by
  have hb_nn : 0 ≤ b := nonneg_bound_of_plaquetteChordZ4_le hb
  let y (i j : Fin 4) : ℝ := quatMatNormSq (signedPlaquetteDefectMatZ4 U s z i j)
  have hy : ∀ {i j : Fin 4}, i ≠ j → 0 ≤ y i j ∧ y i j ≤ b ^ 2 := fun hij =>
    ⟨quatMatNormSq_nonneg' _, quatMatNormSq_signedPlaquetteDefect_le_sq hb s z hij⟩
  have hsym10 : y 1 0 = y 0 1 := quatMatNormSq_signedPlaquetteDefect_symm U s z (by decide)
  have hsym20 : y 2 0 = y 0 2 := quatMatNormSq_signedPlaquetteDefect_symm U s z (by decide)
  have hsym21 : y 2 1 = y 1 2 := quatMatNormSq_signedPlaquetteDefect_symm U s z (by decide)
  have hsym30 : y 3 0 = y 0 3 := quatMatNormSq_signedPlaquetteDefect_symm U s z (by decide)
  have hsym31 : y 3 1 = y 1 3 := quatMatNormSq_signedPlaquetteDefect_symm U s z (by decide)
  have hsym32 : y 3 2 = y 2 3 := quatMatNormSq_signedPlaquetteDefect_symm U s z (by decide)
  have hA0 : axisQuadNormSq U s z 0 = y 0 1 + y 0 2 + y 0 3 := by
    unfold axisQuadNormSq
    have hu : (Finset.univ : Finset { ν : Fin 4 // (0 : Fin 4) ≠ ν }) =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only; change y 0 1 + (y 0 2 + y 0 3) = _; ring
  have hA1 : axisQuadNormSq U s z 1 = y 0 1 + y 1 2 + y 1 3 := by
    unfold axisQuadNormSq
    have hu : (Finset.univ : Finset { ν : Fin 4 // (1 : Fin 4) ≠ ν }) =
        {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only; change y 1 0 + (y 1 2 + y 1 3) = _; rw [hsym10]; ring
  have hA2 : axisQuadNormSq U s z 2 = y 0 2 + y 1 2 + y 2 3 := by
    unfold axisQuadNormSq
    have hu : (Finset.univ : Finset { ν : Fin 4 // (2 : Fin 4) ≠ ν }) =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only; change y 2 0 + (y 2 1 + y 2 3) = _; rw [hsym20, hsym21]; ring
  have hA3 : axisQuadNormSq U s z 3 = y 0 3 + y 1 3 + y 2 3 := by
    unfold axisQuadNormSq
    have hu : (Finset.univ : Finset { ν : Fin 4 // (3 : Fin 4) ≠ ν }) =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only; change y 3 0 + (y 3 1 + y 3 2) = _; rw [hsym30, hsym31, hsym32]; ring
  have hH : vertexCurvatureNormZ4 U s z =
      Real.sqrt (y 0 1 + y 0 2 + y 0 3 + y 1 2 + y 1 3 + y 2 3) := by
    unfold vertexCurvatureNormZ4
    rw [sum_planePair4D_expand']
  rw [Fin.sum_univ_four, hA0, hA1, hA2, hA3, hH]
  exact k4_degree_sq_sum_le hb_nn (hy (by decide)) (hy (by decide)) (hy (by decide))
    (hy (by decide)) (hy (by decide)) (hy (by decide))

private theorem card_axisSign4D_eq : (Finset.univ : Finset AxisSign4D).card = 16 := by
  decide

private theorem sq_le_half_add_sq_of_two_mul_eq {d u v : ℝ} (h : 2 * d = u + v) :
    d ^ 2 ≤ (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) := by
  have hid : (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) - d ^ 2 = ((u - v) ^ 2 + (u + v - 2 * d) * (u + v + 2 * d)) / 4 := by
    ring
  rw [h, sub_self, zero_mul, add_zero] at hid
  nlinarith [sq_nonneg (u - v)]

private theorem sum_flipPerpSign_eq (μ : Fin 4) (g : AxisSign4D → ℝ) :
    (∑ s : AxisSign4D, g (flipPerpSign μ s)) = ∑ s : AxisSign4D, g s :=
  Equiv.sum_comp (flipPerpSignEquiv μ) g

private theorem tsum_linkDefectSum_sq_le {U : LinkField (SUN 2)} {b : ℝ}
    (hFin : HasFiniteWilsonActionZ4 U)
    (hb : ∀ p : PlaquetteZ4, plaquetteChordZ4 U p ≤ b) :
    Summable (fun e : LinkZ4 => linkDefectSumZ4 U e ^ 2) ∧
      (∑' e : LinkZ4, linkDefectSumZ4 U e ^ 2) ≤ Real.sqrt 6 * b * bochnerCubicMomentZ4 U := by
  have hb_nn : 0 ≤ b := nonneg_bound_of_plaquetteChordZ4_le hb
  have hsum_e : Summable (fun e : LinkZ4 => linkDefectSumZ4 U e ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun e => le_add_of_nonneg_right (quatMatNormSq_nonneg' _))
      (summable_linkDefectSq_add_forceNormSq hFin)
  refine ⟨hsum_e, ?_⟩
  have hdir_sum : ∀ μ : Fin 4, Summable (fun x : SiteZ4 => linkDefectSumZ4 U (x, μ) ^ 2) :=
    fun μ => hsum_e.comp_injective fun x₁ x₂ h => congrArg Prod.fst h
  have hsplit_e : (∑' e : LinkZ4, linkDefectSumZ4 U e ^ 2) =
      ∑ μ : Fin 4, ∑' x : SiteZ4, linkDefectSumZ4 U (x, μ) ^ 2 := by
    rw [hsum_e.tsum_prod' (fun _ => Summable.of_finite)]
    simp_rw [tsum_fintype]
    exact Summable.tsum_finsetSum fun μ _ => hdir_sum μ
  rw [hsplit_e]
  have hA_sum : ∀ (s : AxisSign4D) (μ : Fin 4),
      Summable (fun z : SiteZ4 => axisQuadNormSq U s z μ ^ 2) := by
    intro s μ
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun z => le_trans (Finset.single_le_sum (f := fun ν : Fin 4 => axisQuadNormSq U s z ν ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)) (sum_axisQuadNormSq_sq_le hb s z))
      ((summable_vertexCurvatureNormZ4_cube hFin s).mul_left (Real.sqrt 6 * b))
  have hpt_x : ∀ (x : SiteZ4) (μ : Fin 4),
      linkDefectSumZ4 U (x, μ) ^ 2 ≤
        (1 / 16 : ℝ) * ∑ s : AxisSign4D, axisQuadNormSq U s (linkEndpointEquiv s μ x) μ ^ 2 := by
    intro x μ
    have hconst : linkDefectSumZ4 U (x, μ) ^ 2 =
        (1 / 16 : ℝ) * ∑ _s : AxisSign4D, linkDefectSumZ4 U (x, μ) ^ 2 := by
      rw [Finset.sum_const, card_axisSign4D_eq, nsmul_eq_mul, Nat.cast_ofNat]; ring
    have h2 : ∀ s : AxisSign4D,
        linkDefectSumZ4 U (x, μ) ^ 2 ≤
          (1 / 2 : ℝ) * (axisQuadNormSq U s (linkEndpointEquiv s μ x) μ ^ 2 +
            axisQuadNormSq U (flipPerpSign μ s) (linkEndpointEquiv s μ x) μ ^ 2) :=
      fun s => sq_le_half_add_sq_of_two_mul_eq (linkDefectSum_pair_flipPerp U s x μ)
    have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset AxisSign4D)) fun s _ => h2 s
    have hflip_ep : ∀ s : AxisSign4D,
        linkEndpointEquiv s μ x = linkEndpointEquiv (flipPerpSign μ s) μ x := by
      intro s; unfold linkEndpointEquiv; simp [flipPerpSign]
    have hflip_sum :
        (∑ s : AxisSign4D, axisQuadNormSq U (flipPerpSign μ s) (linkEndpointEquiv s μ x) μ ^ 2) =
        ∑ s : AxisSign4D, axisQuadNormSq U s (linkEndpointEquiv s μ x) μ ^ 2 := by
      have hcongr :
          (∑ s : AxisSign4D, axisQuadNormSq U (flipPerpSign μ s) (linkEndpointEquiv s μ x) μ ^ 2) =
          ∑ s : AxisSign4D,
            axisQuadNormSq U (flipPerpSign μ s) (linkEndpointEquiv (flipPerpSign μ s) μ x) μ ^ 2 :=
        Finset.sum_congr rfl fun s _ => by rw [← hflip_ep s]
      rw [hcongr]
      exact sum_flipPerpSign_eq μ (fun s => axisQuadNormSq U s (linkEndpointEquiv s μ x) μ ^ 2)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hflip_sum] at hsum_le
    rw [hconst]
    linarith
  have hdir_le : ∀ μ : Fin 4,
      (∑' x : SiteZ4, linkDefectSumZ4 U (x, μ) ^ 2) ≤
        (1 / 16 : ℝ) * ∑ s : AxisSign4D, ∑' z : SiteZ4, axisQuadNormSq U s z μ ^ 2 := by
    intro μ
    have hrhs_s : ∀ s : AxisSign4D,
        Summable (fun x : SiteZ4 => axisQuadNormSq U s (linkEndpointEquiv s μ x) μ ^ 2) :=
      fun s => ((linkEndpointEquiv s μ).summable_iff.mpr (hA_sum s μ)).congr fun _ => rfl
    have h1 := (hdir_sum μ).tsum_le_tsum (fun x => hpt_x x μ)
      ((summable_sum fun s _ => hrhs_s s).mul_left (1 / 16 : ℝ))
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun s _ => hrhs_s s)] at h1
    refine le_trans h1 (le_of_eq ?_)
    apply congrArg ((1 / 16 : ℝ) * ·)
    refine Finset.sum_congr rfl fun s _ => ?_
    exact (linkEndpointEquiv s μ).tsum_eq (fun z => axisQuadNormSq U s z μ ^ 2)
  calc (∑ μ : Fin 4, ∑' x : SiteZ4, linkDefectSumZ4 U (x, μ) ^ 2)
      ≤ ∑ μ : Fin 4, (1 / 16 : ℝ) * ∑ s : AxisSign4D, ∑' z : SiteZ4, axisQuadNormSq U s z μ ^ 2 :=
        Finset.sum_le_sum fun μ _ => hdir_le μ
    _ = (1 / 16 : ℝ) * ∑ s : AxisSign4D, ∑' z : SiteZ4, ∑ μ : Fin 4, axisQuadNormSq U s z μ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        apply congrArg ((1 / 16 : ℝ) * ·)
        refine Finset.sum_congr rfl fun s _ => ?_
        exact (Summable.tsum_finsetSum fun μ _ => hA_sum s μ).symm
    _ ≤ (1 / 16 : ℝ) * ∑ s : AxisSign4D,
          ∑' z : SiteZ4, Real.sqrt 6 * b * vertexCurvatureNormZ4 U s z ^ 3 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by norm_num)
        exact (summable_sum fun μ _ => hA_sum s μ).tsum_le_tsum
          (fun z => sum_axisQuadNormSq_sq_le hb s z)
          ((summable_vertexCurvatureNormZ4_cube hFin s).mul_left (Real.sqrt 6 * b))
    _ = Real.sqrt 6 * b * bochnerCubicMomentZ4 U := by
        unfold bochnerCubicMomentZ4
        simp_rw [tsum_mul_left, ← Finset.mul_sum]
        ring

private theorem bochner_rhs_stationary_le {U : LinkField (SUN 2)} {b : ℝ}
    (hstat : IsStationaryWilsonZ4 U) (hnp : ¬ IsPureGaugeZ4 U)
    (hb : ∀ p : PlaquetteZ4, plaquetteChordZ4 U p ≤ b) :
    (∑' e : LinkZ4, (linkDefectSumZ4 U e ^ 2 + quatMatNormSq (linkForceMatZ4 U e))) -
      (12 / 16 : ℝ) * ∑ s : AxisSign4D, ∑ t : AxisTriple4D, ∑' x : SiteZ4,
        quatMatRe (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1 *
          signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2 *
          signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1) ≤
      (Real.sqrt (32 / 3 : ℝ) * bochnerDetRatioZ4 U + 3 * Real.sqrt 6 * b) *
        bochnerCubicMomentZ4 U := by
  have hFin : HasFiniteWilsonActionZ4 U := hstat.1
  have hb_nn : 0 ≤ b := nonneg_bound_of_plaquetteChordZ4_le hb
  have hboch := quaternionic_bochner_identity_Z4 U hFin
  -- 1. Link term: `linkForceMatZ4 U e = 0`, so `∑' e, (D_e^2 + |J_e|^2) ≤ √6 * b * 𝒜(U)`:
  have hforce0 : ∀ e : LinkZ4, quatMatNormSq (linkForceMatZ4 U e) = 0 := by
    intro e
    rw [linkForceMatZ4_eq_zero_of_stationary hstat e]
    unfold quatMatNormSq quatMatInner
    simp
  have hlink_eq : (∑' e : LinkZ4, (linkDefectSumZ4 U e ^ 2 + quatMatNormSq (linkForceMatZ4 U e))) =
      ∑' e : LinkZ4, linkDefectSumZ4 U e ^ 2 := by
    refine tsum_congr fun e => ?_
    rw [hforce0 e, add_zero]
  have hlink_le := (tsum_linkDefectSum_sq_le hFin hb).2
  -- 2. Triple defect term: split `-quatMatRe(B₁ B₂ B₃) = -su2TripleDet + fourthOrderRem`:
  have hpt_rem : ∀ (s : AxisSign4D) (x : SiteZ4),
      (∑ t : AxisTriple4D,
        (-quatMatRe (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1 *
          signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2 *
          signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1) +
          su2TripleDet
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1).1)
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2).1)
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1).1))) ≤
      ((2 * Real.sqrt 6) / 12) * b * vertexCurvatureNormZ4 U s x ^ 3 := by
    intro s x
    have ht_le : ∀ t : AxisTriple4D,
        (-quatMatRe (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1 *
          signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2 *
          signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1) +
          su2TripleDet
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1).1)
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2).1)
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1).1)) ≤
        ((3 * b) / 2) *
          (quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1) *
            quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2) *
            quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1)) := by
      intro t
      let P₁ := signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1
      let P₂ := signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2
      let P₃ := signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1
      let r₁ := quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1)
      let r₂ := quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2)
      let r₃ := quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1)
      have hexp := quatMatRe_triple_defect_su2 P₁ P₂ P₃
      change (-quatMatRe ((1 - P₁.1) * (1 - P₂.1) * (1 - P₃.1)) +
          su2TripleDet (quatMatIm P₁.1) (quatMatIm P₂.1) (quatMatIm P₃.1)) ≤
        ((3 * b) / 2) * (r₁ * r₂ * r₃)
      rw [hexp]
      have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
      have hr₂_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
      have hr₃_nn : 0 ≤ r₃ := Real.sqrt_nonneg _
      have hr₁_b : r₁ ≤ b := by
        have hsq : r₁ ^ 2 ≤ b ^ 2 := by
          dsimp [r₁]; unfold quatMatNorm
          rw [Real.sq_sqrt (quatMatNormSq_nonneg' _)]
          exact quatMatNormSq_signedPlaquetteDefect_le_sq hb s x (ne_of_lt t.2.1)
        exact le_of_sq_le_sq hsq hb_nn
      have hr₂_b : r₂ ≤ b := by
        have hsq : r₂ ^ 2 ≤ b ^ 2 := by
          dsimp [r₂]; unfold quatMatNorm
          rw [Real.sq_sqrt (quatMatNormSq_nonneg' _)]
          exact quatMatNormSq_signedPlaquetteDefect_le_sq hb s x (ne_of_lt t.2.2)
        exact le_of_sq_le_sq hsq hb_nn
      have hr₃_b : r₃ ≤ b := by
        have hca : t.1.2.2 ≠ t.1.1 := (ne_of_lt (lt_trans t.2.1 t.2.2)).symm
        have hsq : r₃ ^ 2 ≤ b ^ 2 := by
          dsimp [r₃]; unfold quatMatNorm
          rw [Real.sq_sqrt (quatMatNormSq_nonneg' _)]
          exact quatMatNormSq_signedPlaquetteDefect_le_sq hb s x hca
        exact le_of_sq_le_sq hsq hb_nn
      have hd₁_eq : 1 - quatMatRe P₁.1 = r₁ ^ 2 / 2 := by
        dsimp [r₁]; unfold quatMatNorm signedPlaquetteDefectMatZ4
        rw [Real.sq_sqrt (quatMatNormSq_nonneg' _), quatMatNormSq_one_sub_sun2]; ring
      have hd₂_eq : 1 - quatMatRe P₂.1 = r₂ ^ 2 / 2 := by
        dsimp [r₂]; unfold quatMatNorm signedPlaquetteDefectMatZ4
        rw [Real.sq_sqrt (quatMatNormSq_nonneg' _), quatMatNormSq_one_sub_sun2]; ring
      have hd₃_eq : 1 - quatMatRe P₃.1 = r₃ ^ 2 / 2 := by
        dsimp [r₃]; unfold quatMatNorm signedPlaquetteDefectMatZ4
        rw [Real.sq_sqrt (quatMatNormSq_nonneg' _), quatMatNormSq_one_sub_sun2]; ring
      have hd₁_nn : 0 ≤ 1 - quatMatRe P₁.1 := by rw [hd₁_eq]; positivity
      have hd₂_nn : 0 ≤ 1 - quatMatRe P₂.1 := by rw [hd₂_eq]; positivity
      have hd₃_nn : 0 ≤ 1 - quatMatRe P₃.1 := by rw [hd₃_eq]; positivity
      have hd₁_le : 1 - quatMatRe P₁.1 ≤ (b / 2) * r₁ := by rw [hd₁_eq]; nlinarith
      have hd₂_le : 1 - quatMatRe P₂.1 ≤ (b / 2) * r₂ := by rw [hd₂_eq]; nlinarith
      have hd₃_le : 1 - quatMatRe P₃.1 ≤ (b / 2) * r₃ := by rw [hd₃_eq]; nlinarith
      have hX₁ : quatMatNorm (quatMatIm P₁.1) ≤ r₁ :=
        Real.sqrt_le_sqrt (quatMatNormSq_im_le_one_sub_sun2 P₁)
      have hX₂ : quatMatNorm (quatMatIm P₂.1) ≤ r₂ :=
        Real.sqrt_le_sqrt (quatMatNormSq_im_le_one_sub_sun2 P₂)
      have hX₃ : quatMatNorm (quatMatIm P₃.1) ≤ r₃ :=
        Real.sqrt_le_sqrt (quatMatNormSq_im_le_one_sub_sun2 P₃)
      have hi₂₃ : quatMatInner (quatMatIm P₂.1) (quatMatIm P₃.1) ≤ r₂ * r₃ :=
        le_trans (le_abs_self _) (le_trans (quatMatInner_le_norm_mul _ _)
          (mul_le_mul hX₂ hX₃ (Real.sqrt_nonneg _) hr₂_nn))
      have hi₃₁ : quatMatInner (quatMatIm P₃.1) (quatMatIm P₁.1) ≤ r₃ * r₁ :=
        le_trans (le_abs_self _) (le_trans (quatMatInner_le_norm_mul _ _)
          (mul_le_mul hX₃ hX₁ (Real.sqrt_nonneg _) hr₃_nn))
      have hi₁₂ : quatMatInner (quatMatIm P₁.1) (quatMatIm P₂.1) ≤ r₁ * r₂ :=
        le_trans (le_abs_self _) (le_trans (quatMatInner_le_norm_mul _ _)
          (mul_le_mul hX₁ hX₂ (Real.sqrt_nonneg _) hr₁_nn))
      have hm1 : (1 - quatMatRe P₁.1) * quatMatInner (quatMatIm P₂.1) (quatMatIm P₃.1) ≤
          ((b / 2) * r₁) * (r₂ * r₃) := by
        have h1 := mul_le_mul_of_nonneg_left hi₂₃ hd₁_nn
        have h2 := mul_le_mul_of_nonneg_right hd₁_le (mul_nonneg hr₂_nn hr₃_nn)
        linarith
      have hm2 : (1 - quatMatRe P₂.1) * quatMatInner (quatMatIm P₃.1) (quatMatIm P₁.1) ≤
          ((b / 2) * r₂) * (r₃ * r₁) := by
        have h1 := mul_le_mul_of_nonneg_left hi₃₁ hd₂_nn
        have h2 := mul_le_mul_of_nonneg_right hd₂_le (mul_nonneg hr₃_nn hr₁_nn)
        linarith
      have hm3 : (1 - quatMatRe P₃.1) * quatMatInner (quatMatIm P₁.1) (quatMatIm P₂.1) ≤
          ((b / 2) * r₃) * (r₁ * r₂) := by
        have h1 := mul_le_mul_of_nonneg_left hi₁₂ hd₃_nn
        have h2 := mul_le_mul_of_nonneg_right hd₃_le (mul_nonneg hr₁_nn hr₂_nn)
        linarith
      have h123_eq : ((b / 2) * r₁) * (r₂ * r₃) + ((b / 2) * r₂) * (r₃ * r₁) +
          ((b / 2) * r₃) * (r₁ * r₂) = ((3 * b) / 2) * (r₁ * r₂ * r₃) := by ring
      have hd123 : 0 ≤ (1 - quatMatRe P₁.1) * (1 - quatMatRe P₂.1) * (1 - quatMatRe P₃.1) := by
        positivity
      linarith
    have hsum_t := Finset.sum_le_sum (s := (Finset.univ : Finset AxisTriple4D)) fun t _ => ht_le t
    rw [← Finset.mul_sum] at hsum_t
    have hk4 := site_triple_norm_sum_le U s x
    have hc_eq : (3 / 2 : ℝ) * (Real.sqrt (32 / 3 : ℝ) / 12) = (2 * Real.sqrt 6) / 12 := by
      have hsq : ((3 / 2 : ℝ) * Real.sqrt (32 / 3 : ℝ)) ^ 2 = (2 * Real.sqrt 6) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      have heq : (3 / 2 : ℝ) * Real.sqrt (32 / 3 : ℝ) = 2 * Real.sqrt 6 :=
        (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
      linarith
    have hmul := mul_le_mul_of_nonneg_left hk4 (div_nonneg hb_nn (by norm_num : (0 : ℝ) ≤ 8))
    have hmul_rhs : (b / 8) * (Real.sqrt (32 / 3 : ℝ) * vertexCurvatureNormZ4 U s x ^ 3) =
        ((2 * Real.sqrt 6) / 12) * b * vertexCurvatureNormZ4 U s x ^ 3 := by
      calc (b / 8) * (Real.sqrt (32 / 3 : ℝ) * vertexCurvatureNormZ4 U s x ^ 3)
          = ((3 / 2 : ℝ) * (Real.sqrt (32 / 3 : ℝ) / 12)) * b * vertexCurvatureNormZ4 U s x ^ 3 := by
              ring
        _ = ((2 * Real.sqrt 6) / 12) * b * vertexCurvatureNormZ4 U s x ^ 3 := by rw [hc_eq]
    have hmul_lhs : (b / 8) * (12 * ∑ t : AxisTriple4D,
          quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1) *
            quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2) *
            quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1)) =
        ((3 * b) / 2) * ∑ t : AxisTriple4D,
          quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1) *
            quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2) *
            quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1) := by ring
    rw [hmul_lhs, hmul_rhs] at hmul
    exact le_trans hsum_t hmul
  have hsum_det_t : ∀ (s : AxisSign4D) (t : AxisTriple4D),
      Summable (fun x : SiteZ4 =>
        su2TripleDet
          (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1).1)
          (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2).1)
          (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1).1)) := by
    intro s t
    refine Summable.of_norm_bounded
      ((summable_vertexCurvatureNormZ4_cube hFin s).mul_left (Real.sqrt (32 / 3 : ℝ) / 12))
      fun x => ?_
    rw [Real.norm_eq_abs]
    have h1 : |su2TripleDet
          (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1).1)
          (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2).1)
          (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1).1)| ≤
        quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1) *
          quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2) *
          quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1) :=
      abs_su2TripleDet_le_defect_norms
        (signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1)
        (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2)
        (signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1)
    have h2 : quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1) *
          quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2) *
          quatMatNorm (signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1) ≤
        ∑ t' : AxisTriple4D,
          quatMatNorm (signedPlaquetteDefectMatZ4 U s x t'.1.1 t'.1.2.1) *
            quatMatNorm (signedPlaquetteDefectMatZ4 U s x t'.1.2.1 t'.1.2.2) *
            quatMatNorm (signedPlaquetteDefectMatZ4 U s x t'.1.2.2 t'.1.1) :=
      Finset.single_le_sum
        (f := fun t' : AxisTriple4D =>
          quatMatNorm (signedPlaquetteDefectMatZ4 U s x t'.1.1 t'.1.2.1) *
            quatMatNorm (signedPlaquetteDefectMatZ4 U s x t'.1.2.1 t'.1.2.2) *
            quatMatNorm (signedPlaquetteDefectMatZ4 U s x t'.1.2.2 t'.1.1))
        (fun _ _ => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _))
        (Finset.mem_univ t)
    have h3 := site_triple_norm_sum_le U s x
    linarith
  have hs_triple : ∀ s : AxisSign4D,
      -(∑ t : AxisTriple4D, ∑' x : SiteZ4,
          quatMatRe (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1 *
            signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2 *
            signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1)) ≤
      -(∑' x : SiteZ4, ∑ t : AxisTriple4D,
          su2TripleDet
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1).1)
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2).1)
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1).1)) +
        ((2 * Real.sqrt 6) / 12) * b * ∑' x : SiteZ4, vertexCurvatureNormZ4 U s x ^ 3 := by
    intro s
    have hsum_re : Summable (fun x : SiteZ4 => ∑ t : AxisTriple4D,
        quatMatRe (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1 *
          signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2 *
          signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1)) :=
      summable_sum fun t _ => hboch.2.2.1 s t
    have hsum_det : Summable (fun x : SiteZ4 => ∑ t : AxisTriple4D,
        su2TripleDet
          (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1).1)
          (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2).1)
          (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1).1)) :=
      summable_sum fun t _ => hsum_det_t s t
    rw [← Summable.tsum_finsetSum (fun t _ => hboch.2.2.1 s t)]
    have hrem_sum : Summable (fun x : SiteZ4 =>
        -(∑ t : AxisTriple4D,
            quatMatRe (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1 *
              signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2 *
              signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1)) +
          ∑ t : AxisTriple4D,
            su2TripleDet
              (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1).1)
              (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2).1)
              (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1).1)) :=
      hsum_re.neg.add hsum_det
    have h1 := hrem_sum.tsum_le_tsum
      (fun x => by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact hpt_rem s x)
      ((summable_vertexCurvatureNormZ4_cube hFin s).mul_left (((2 * Real.sqrt 6) / 12) * b))
    rw [hsum_re.neg.tsum_add hsum_det, tsum_neg, tsum_mul_left] at h1
    linarith
  have hsum_s := Finset.sum_le_sum (s := (Finset.univ : Finset AxisSign4D)) fun s _ => hs_triple s
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum] at hsum_s
  have hdet_eq :
      -(12 / 16 : ℝ) * (∑ s : AxisSign4D, ∑' x : SiteZ4, ∑ t : AxisTriple4D,
          su2TripleDet
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1).1)
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2).1)
            (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1).1)) ≤
        Real.sqrt (32 / 3 : ℝ) * bochnerDetRatioZ4 U * bochnerCubicMomentZ4 U := by
    have hA_pos : 0 < bochnerCubicMomentZ4 U := bochnerCubicMomentZ4_pos hFin hnp
    have hden_ne : Real.sqrt (32 / 3 : ℝ) * bochnerCubicMomentZ4 U ≠ 0 := by positivity
    have hη_eq : Real.sqrt (32 / 3 : ℝ) * bochnerDetRatioZ4 U * bochnerCubicMomentZ4 U =
        max 0 (-bochnerTripleDetFunctionalZ4 U) := by
      unfold bochnerDetRatioZ4
      field_simp [hden_ne]
    rw [hη_eq]
    refine le_trans ?_ (le_max_right 0 (-bochnerTripleDetFunctionalZ4 U))
    unfold bochnerTripleDetFunctionalZ4
    linarith
  unfold bochnerCubicMomentZ4 at hdet_eq hlink_le ⊢
  rw [hlink_eq]
  linarith

private theorem covariant_kato_grad_le (U : LinkField (SUN 2))
    (s : AxisSign4D) (x : SiteZ4) (k : Fin 4) :
    (vertexCurvatureNormZ4 U s (signedShiftZ4 x k (s k)) - vertexCurvatureNormZ4 U s x) ^ 2 ≤
      ∑ p : PlanePair4D,
        quatMatNormSq (covariantDerivCommutatorMatZ4 U s x p.1.1 p.1.2 k) := by
  let x_k := signedShiftZ4 x k (s k)
  let u (p : PlanePair4D) : ℝ := quatMatNorm (signedPlaquetteDefectMatZ4 U s x_k p.1.1 p.1.2)
  let v (p : PlanePair4D) : ℝ := quatMatNorm (signedPlaquetteDefectMatZ4 U s x p.1.1 p.1.2)
  have hu_sq : (∑ p : PlanePair4D, u p ^ 2) = vertexCurvatureNormZ4 U s x_k ^ 2 := by
    rw [vertexCurvatureNormZ4_sq]
    refine Finset.sum_congr rfl fun p _ => Real.sq_sqrt (quatMatNormSq_nonneg' _)
  have hv_sq : (∑ p : PlanePair4D, v p ^ 2) = vertexCurvatureNormZ4 U s x ^ 2 := by
    rw [vertexCurvatureNormZ4_sq]
    refine Finset.sum_congr rfl fun p _ => Real.sq_sqrt (quatMatNormSq_nonneg' _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset PlanePair4D) u v
  rw [hu_sq, hv_sq] at hcs
  have hprod : (∑ p : PlanePair4D, u p * v p) ≤
      vertexCurvatureNormZ4 U s x_k * vertexCurvatureNormZ4 U s x := by
    have hnn : 0 ≤ vertexCurvatureNormZ4 U s x_k * vertexCurvatureNormZ4 U s x :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    by_contra hlt
    rw [not_le] at hlt
    have hgt : (vertexCurvatureNormZ4 U s x_k * vertexCurvatureNormZ4 U s x) ^ 2 <
        (∑ p : PlanePair4D, u p * v p) ^ 2 := by nlinarith
    nlinarith
  have hvec : (vertexCurvatureNormZ4 U s x_k - vertexCurvatureNormZ4 U s x) ^ 2 ≤
      ∑ p : PlanePair4D, (u p - v p) ^ 2 := by
    have hexp : (∑ p : PlanePair4D, (u p - v p) ^ 2) =
        (∑ p : PlanePair4D, u p ^ 2) + (∑ p : PlanePair4D, v p ^ 2) -
          2 * ∑ p : PlanePair4D, u p * v p := by
      have hpt : ∀ p : PlanePair4D, (u p - v p) ^ 2 = u p ^ 2 + v p ^ 2 - 2 * (u p * v p) :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hu_sq, hv_sq]
    nlinarith
  refine le_trans hvec (Finset.sum_le_sum fun p _ => ?_)
  -- Pointwise plane Kato inequality:
  unfold covariantDerivCommutatorMatZ4
  dsimp only
  let A := (signedLinkZ4 U x k (s k)).1 * covariantCommutatorMatZ4 U s x_k p.1.1 p.1.2
  let B := covariantCommutatorMatZ4 U s x p.1.1 p.1.2 *
      (signedLinkZ4 U (signedShiftZ4 (signedShiftZ4 x p.1.1 (s p.1.1)) p.1.2 (s p.1.2)) k (s k)).1
  have hA : quatMatNorm A = u p := by
    dsimp [A, u]
    unfold quatMatNorm
    rw [quatMatNormSq_mul_sun2_left, quatMatNormSq_covariantCommutator,
      quatMatNormSq_signedPlaquetteDefect_symm U s x_k (ne_of_lt p.2)]
  have hB : quatMatNorm B = v p := by
    dsimp [B, v]
    unfold quatMatNorm
    rw [quatMatNormSq_mul_sun2_right, quatMatNormSq_covariantCommutator,
      quatMatNormSq_signedPlaquetteDefect_symm U s x (ne_of_lt p.2)]
  have hsub := abs_quatMatNorm_sub_le A B
  rwa [hA, hB] at hsub

private theorem tsum_grad_vertexCurvatureNormZ4_le {U : LinkField (SUN 2)}
    (hFin : HasFiniteWilsonActionZ4 U) (s : AxisSign4D) :
    (∑' x : SiteZ4, ∑ k : Fin 4,
        (vertexCurvatureNormZ4 U s (shiftSiteZ4 x k) - vertexCurvatureNormZ4 U s x) ^ 2) ≤
      ∑ p : PlanePair4D, ∑ k : Fin 4,
        ∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x p.1.1 p.1.2 k) := by
  have hH_sq := (summable_and_tsum_vertexCurvatureNormZ4_sq hFin s).1
  have hboch := quaternionic_bochner_identity_Z4 U hFin
  have hgrad_k : ∀ k : Fin 4,
      Summable (fun x : SiteZ4 =>
        (vertexCurvatureNormZ4 U s (shiftSiteZ4 x k) - vertexCurvatureNormZ4 U s x) ^ 2) := by
    intro k
    have hsh : Summable (fun x : SiteZ4 => vertexCurvatureNormZ4 U s (shiftSiteZ4 x k) ^ 2) :=
      ((shiftSiteZ4Equiv k).summable_iff.mpr hH_sq).congr fun _ => rfl
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => ?_)
      ((hsh.mul_left 2).add (hH_sq.mul_left 2))
    nlinarith [sq_nonneg (vertexCurvatureNormZ4 U s (shiftSiteZ4 x k) + vertexCurvatureNormZ4 U s x)]
  rw [Summable.tsum_finsetSum (fun k _ => hgrad_k k), Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Summable.tsum_finsetSum (fun p _ => hboch.1 s p k)]
  have hrhs_k : Summable (fun x : SiteZ4 =>
      ∑ p : PlanePair4D, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x p.1.1 p.1.2 k)) :=
    summable_sum fun p _ => hboch.1 s p k
  cases hsk : s k
  · -- `s k = false`: re-index `x ↦ shiftSiteZ4 x k` on the RHS
    rw [← (shiftSiteZ4Equiv k).tsum_eq
      (fun x => ∑ p : PlanePair4D,
        quatMatNormSq (covariantDerivCommutatorMatZ4 U s x p.1.1 p.1.2 k))]
    refine (hgrad_k k).tsum_le_tsum (fun x => ?_)
      ((shiftSiteZ4Equiv k).summable_iff.mpr hrhs_k)
    dsimp [shiftSiteZ4Equiv]
    have hkat := covariant_kato_grad_le U s (shiftSiteZ4 x k) k
    have hun : signedShiftZ4 (shiftSiteZ4 x k) k (s k) = x := by
      rw [hsk]
      unfold signedShiftZ4
      simp only [Bool.false_eq_true, ↓reduceIte]
      ext μ
      by_cases hμ : μ = k
      · subst hμ; simp [shiftSiteZ4, unShiftSiteZ4]
      · simp [shiftSiteZ4, unShiftSiteZ4, hμ]
    rw [hun] at hkat
    have hneg_sq : (vertexCurvatureNormZ4 U s (shiftSiteZ4 x k) - vertexCurvatureNormZ4 U s x) ^ 2 =
        (vertexCurvatureNormZ4 U s x - vertexCurvatureNormZ4 U s (shiftSiteZ4 x k)) ^ 2 := by ring
    rw [hneg_sq]
    exact hkat
  · -- `s k = true`: `signedShiftZ4 x k true = shiftSiteZ4 x k`
    refine (hgrad_k k).tsum_le_tsum (fun x => ?_) hrhs_k
    have hkat := covariant_kato_grad_le U s x k
    rwa [hsk] at hkat

/-- Clause 2 of `Claim.quaternionicBochnerAndDeterminantExclusionGapSU2`:
sign-consistent determinant ratio bound on any hypothetical non-pure-gauge stationary `SU(2)` field
with `∀ p, plaquetteChordZ4 U p ≤ b`. -/
public theorem quaternionic_bochner_determinant_ratio_bound_Z4
    (U : LinkField (SUN 2)) (b : ℝ)
    (hstat : IsStationaryWilsonZ4 U)
    (hnp : ¬ IsPureGaugeZ4 U)
    (hb : ∀ p : PlaquetteZ4, plaquetteChordZ4 U p ≤ b) :
    0 < bochnerCubicMomentZ4 U ∧
      0 ≤ bochnerDetRatioZ4 U ∧
      bochnerDetRatioZ4 U ≤ 1 ∧
      (1 : ℝ) ≤
        (Real.sqrt (32 / 3 : ℝ) * bochnerDetRatioZ4 U + 3 * Real.sqrt 6 * b) *
          ((3903 / 50000 : ℝ) * Real.sqrt (2 * wilsonDefectActionZ4 U) +
            (Real.sqrt 6 / 2) * b) := by
  have hFin : HasFiniteWilsonActionZ4 U := hstat.1
  have hb_nn : 0 ≤ b := nonneg_bound_of_plaquetteChordZ4_le hb
  have hA_pos : 0 < bochnerCubicMomentZ4 U := bochnerCubicMomentZ4_pos hFin hnp
  have hη_bds := bochnerDetRatioZ4_bounds hFin hnp
  refine ⟨hA_pos, hη_bds.1, hη_bds.2, ?_⟩
  let C_gn : ℝ := (3903 / 50000 : ℝ) * Real.sqrt (2 * wilsonDefectActionZ4 U) +
      (Real.sqrt 6 / 2) * b
  have hC_gn_nn : 0 ≤ C_gn := by
    dsimp [C_gn]
    positivity
  have hgn_s : ∀ s : AxisSign4D,
      (∑' x : SiteZ4, vertexCurvatureNormZ4 U s x ^ 3) ≤
        C_gn * (∑ p : PlanePair4D, ∑ k : Fin 4,
          ∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x p.1.1 p.1.2 k)) := by
    intro s
    obtain ⟨hH2_sum, hH2_eq⟩ := summable_and_tsum_vertexCurvatureNormZ4_sq hFin s
    have hgn := (lattice_gagliardo_nirenberg_L3_Z4_of_le
      (h := vertexCurvatureNormZ4 U s)
      (fun _ => Real.sqrt_nonneg _)
      (vertexCurvatureNormZ4_le hb s) hH2_sum).2
    rw [hH2_eq] at hgn
    have hc_eq : (3903 / 50000 : ℝ) * Real.sqrt (2 * wilsonDefectActionZ4 U) +
        (1 / 2 : ℝ) * (Real.sqrt 6 * b) = C_gn := by dsimp [C_gn]; ring
    rw [hc_eq] at hgn
    exact le_trans hgn (mul_le_mul_of_nonneg_left (tsum_grad_vertexCurvatureNormZ4_le hFin s) hC_gn_nn)
  have hA_le_lhs :
      bochnerCubicMomentZ4 U ≤
        C_gn * ((1 / 16 : ℝ) * ∑ s : AxisSign4D, ∑ p : PlanePair4D, ∑ k : Fin 4,
          ∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x p.1.1 p.1.2 k)) := by
    unfold bochnerCubicMomentZ4
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset AxisSign4D)) fun s _ => hgn_s s
    rw [← Finset.mul_sum] at hsum
    linarith
  have hboch_eq := (quaternionic_bochner_identity_Z4 U hFin).2.2.2
  have hrhs_le := bochner_rhs_stationary_le hstat hnp hb
  have hcomb : bochnerCubicMomentZ4 U ≤
      ((Real.sqrt (32 / 3 : ℝ) * bochnerDetRatioZ4 U + 3 * Real.sqrt 6 * b) * C_gn) *
        bochnerCubicMomentZ4 U := by
    have h1 : ((1 / 16 : ℝ) * ∑ s : AxisSign4D, ∑ p : PlanePair4D, ∑ k : Fin 4,
          ∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x p.1.1 p.1.2 k)) ≤
        (Real.sqrt (32 / 3 : ℝ) * bochnerDetRatioZ4 U + 3 * Real.sqrt 6 * b) *
          bochnerCubicMomentZ4 U := by
      rw [hboch_eq]; exact hrhs_le
    have h2 := mul_le_mul_of_nonneg_left h1 hC_gn_nn
    have h3 : C_gn * ((Real.sqrt (32 / 3 : ℝ) * bochnerDetRatioZ4 U + 3 * Real.sqrt 6 * b) *
        bochnerCubicMomentZ4 U) =
        ((Real.sqrt (32 / 3 : ℝ) * bochnerDetRatioZ4 U + 3 * Real.sqrt 6 * b) * C_gn) *
          bochnerCubicMomentZ4 U := by ring
    linarith
  have hmul : 1 * bochnerCubicMomentZ4 U ≤
      ((Real.sqrt (32 / 3 : ℝ) * bochnerDetRatioZ4 U + 3 * Real.sqrt 6 * b) * C_gn) *
        bochnerCubicMomentZ4 U := by linarith
  exact le_of_mul_le_mul_right hmul hA_pos

/-- Clause 3 of `Claim.quaternionicBochnerAndDeterminantExclusionGapSU2`:
intermediate-curvature exclusion `12 π ^ 2 / 11 < wilsonDefectActionZ4 U` up to
`|I₂ - U_p|_ℍ ≤ 21 / 100` under `0 ≤ bochnerTripleDetFunctionalZ4 U`. -/
public theorem quaternionic_bochner_determinant_exclusion_gap_Z4
    (U : LinkField (SUN 2))
    (hstat : IsStationaryWilsonZ4 U)
    (hnp : ¬ IsPureGaugeZ4 U)
    (hdet_nn : 0 ≤ bochnerTripleDetFunctionalZ4 U)
    (hb : ∀ p : PlaquetteZ4, plaquetteChordZ4 U p ≤ 21 / 100) :
    12 * Real.pi ^ 2 / 11 < wilsonDefectActionZ4 U := by
  by_contra hS_not_gt
  rw [not_lt] at hS_not_gt
  have hrat := (quaternionic_bochner_determinant_ratio_bound_Z4 U (21 / 100) hstat hnp hb).2.2.2
  have hη_zero : bochnerDetRatioZ4 U = 0 := by
    unfold bochnerDetRatioZ4
    have hmax : max 0 (-bochnerTripleDetFunctionalZ4 U) = 0 :=
      max_eq_left (by linarith)
    rw [hmax, zero_div]
  rw [hη_zero, mul_zero, zero_add] at hrat
  have hs6 : Real.sqrt 6 < (49 / 20 : ℝ) := by
    have hsq : Real.sqrt 6 ^ 2 < (49 / 20 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hpi : Real.pi < (31416 / 10000 : ℝ) := by
    have h := Real.pi_lt_d4
    norm_num at h ⊢
    exact h
  have h2S_lt : Real.sqrt (2 * wilsonDefectActionZ4 U) < (93 / 20 : ℝ) := by
    by_cases hnn : 0 ≤ 2 * wilsonDefectActionZ4 U
    · have hpi2 : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hpi (le_of_lt Real.pi_pos) (by decide)
      have hsq : Real.sqrt (2 * wilsonDefectActionZ4 U) ^ 2 < (93 / 20 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hnn]
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    · rw [not_le] at hnn
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hnn)]
      norm_num
  have h1_lt : 3 * Real.sqrt 6 * (21 / 100 : ℝ) < 3 * (49 / 20) * (21 / 100) := by linarith
  have h2_lt : (3903 / 50000 : ℝ) * Real.sqrt (2 * wilsonDefectActionZ4 U) +
        (Real.sqrt 6 / 2) * (21 / 100) <
      (3903 / 50000 : ℝ) * (93 / 20) + ((49 / 20 : ℝ) / 2) * (21 / 100) := by linarith
  have hprod_lt :
      (3 * Real.sqrt 6 * (21 / 100 : ℝ)) *
        ((3903 / 50000 : ℝ) * Real.sqrt (2 * wilsonDefectActionZ4 U) +
          (Real.sqrt 6 / 2) * (21 / 100)) <
      (3 * (49 / 20 : ℝ) * (21 / 100)) *
        ((3903 / 50000 : ℝ) * (93 / 20) + ((49 / 20 : ℝ) / 2) * (21 / 100)) :=
    mul_lt_mul'' h1_lt h2_lt (by positivity) (by positivity)
  have hrhs_lt_one :
      (3 * (49 / 20 : ℝ) * (21 / 100)) *
        ((3903 / 50000 : ℝ) * (93 / 20) + ((49 / 20 : ℝ) / 2) * (21 / 100)) < 1 := by
    norm_num
  linarith

/-- Full proof of `Claim.quaternionicBochnerAndDeterminantExclusionGapSU2`. -/
public theorem quaternionicBochnerAndDeterminantExclusionGapSU2_proof :
    Claim.quaternionicBochnerAndDeterminantExclusionGapSU2 :=
  ⟨quaternionic_bochner_identity_Z4,
    quaternionic_bochner_determinant_ratio_bound_Z4,
    quaternionic_bochner_determinant_exclusion_gap_Z4⟩

end TruthMines.Results.YangMills4DStationaryInstantonAndGap
