module

public import TruthMines.Core.NumberTheory.SingleFold.QuadraticHeight
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The number-field Néron–Tate height and pairing

These are the canonical height, height pairing, and positive Gram matrices
on actual Weierstrass points, consolidated from the number-field BSD
regulator and periods package. The normalization is relative to the
number field, with the factor of one half in the height itself. The
existing BSD module uses these same declarations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine Matrix NumberField
open scoped Matrix Topology
open TruthMines.Core.NumberTheory.SingleFold

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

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

end TruthMines.Core.NumberTheory.EllipticArithmetic
