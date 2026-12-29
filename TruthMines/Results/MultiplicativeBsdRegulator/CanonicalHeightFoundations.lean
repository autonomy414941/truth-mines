module

public import TruthMines.Results.MultiplicativeBsdRegulator.Statement.Defs
public import TruthMines.Results.MultiplicativeBsdRegulator.VeluQuotientAndOpenImage
public import TruthMines.Core.NumberTheory.SingleFold.QuadraticHeight
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Canonical Néron–Tate Heights, Positive Definiteness, and Variable-Change Invariance

Develops the algebraic and archimedean foundations for canonical heights and height Gram matrices
on elliptic curves `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`):

* `neronTateHeight`, `neronTatePairing`, `bsdHeightMatrix`, and `bsdRegulator`: Silverman's
  canonical Néron–Tate height `ĥ_W(P) = (1/2) · lim_{n → ∞} 4⁻ⁿ h_naive(2ⁿ P)` (with convergence
  proved in `tendsto_neronTateHeight`), the bilinear Néron–Tate height pairing
  `⟨P, Q⟩_NT = ĥ_W(P + Q) - ĥ_W(P) - ĥ_W(Q)`, and the Néron–Tate height Gram determinant
  `bsdRegulator W P = det (⟨Pᵢ, Pⱼ⟩_NT)_{1 ≤ i, j ≤ r}`.
* `bsdHeightMatrix_posDef` and `bsdRegulator_pos`: unconditional positive definiteness of
  `bsdHeightMatrix W P` and strict positivity `0 < bsdRegulator W P` for every `ℤ`-linearly
  independent tuple `P : Fin r → W.toAffine.Point` (via Northcott finiteness and quadratic
  homogeneity), together with `det_add_single_zero_zero` for rank-`1` `(0, 0)`-cofactor expansion.
* `neronTateHeight_variableChange` and `bsdRegulator_variableChange`: exact invariance of canonical
  heights, pairings, and subgroup regulators under arbitrary rational Weierstrass `VariableChange`s.

The independent rational denominator arithmetic is shared in Core's
`EllipticArithmetic.ShortRationalDenominators`.

The main transcendence theorems (`transcendental_bsdRegulator_of_multiplicativeReduction`,
`transcendental_neronTateHeight_of_multiplicativeReduction`) and the Cremona `37a1` non-split
multiplicative reduction witness (`curve37a1_neronTateHeight_and_bsdRegulator_transcendental`) are
established in `NeronTateRegulatorTranscendence.lean`.
-/

@[expose] public section

noncomputable section

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine Matrix
open scoped Matrix
open TruthMines.Core.NumberTheory.SingleFold

namespace TruthMines.Results.MultiplicativeBsdRegulator

/-! ## Section 1: Canonical Néron–Tate Height, Bilinear Pairing, and BSD Regulator -/

section NeronTateHeightAndRegulator


@[simp]
theorem naiveHeight_zero_point (W : WeierstrassCurve ℚ) :
    Point.naiveHeight (0 : W.toAffine.Point) = 0 := by
  rw [Point.naiveHeight_eq_logHeight, Point.xRep_zero,
    Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight]
  simp

theorem naiveHeight_nonneg_point (W : WeierstrassCurve ℚ) (P : W.toAffine.Point) :
    0 ≤ Point.naiveHeight P := by
  rw [Point.naiveHeight_eq_logHeight]
  exact Height.logHeight_nonneg _

theorem naiveHeight_some_point (W : WeierstrassCurve ℚ) {x y : ℚ}
    (h : W.toAffine.Nonsingular x y) :
    Point.naiveHeight (Point.some x y h) = Real.log (max x.num.natAbs x.den : ℕ) := by
  rw [Point.naiveHeight_eq_logHeight, Point.xRep_some,
    ← Height.logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]

theorem tendsto_neronTateHeight (W : WeierstrassCurve ℚ) [W.IsElliptic] (P : W.toAffine.Point) :
    Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * Point.naiveHeight ((2 ^ n) • P))
      atTop (𝓝 (neronTateHeight W P)) := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  simpa [neronTateHeight, QuadraticLimit.sequence, mul_assoc] using
    (QuadraticLimit.tendsto_sequence Point.naiveHeight C (naiveHeight_zero_point W) hC P).const_mul
      (1 / 2 : ℝ)

@[simp]
theorem neronTateHeight_zero (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    neronTateHeight W 0 = 0 := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  simp [neronTateHeight, QuadraticLimit.limit_zero Point.naiveHeight C (naiveHeight_zero_point W) hC]

theorem neronTateHeight_nonneg (W : WeierstrassCurve ℚ) [W.IsElliptic] (P : W.toAffine.Point) :
    0 ≤ neronTateHeight W P := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  exact mul_nonneg (by norm_num)
    (QuadraticLimit.limit_nonneg Point.naiveHeight C (naiveHeight_zero_point W) hC
      (naiveHeight_nonneg_point W) P)

theorem neronTateHeight_parallelogram (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P Q : W.toAffine.Point) :
    neronTateHeight W (P + Q) + neronTateHeight W (P - Q) =
      2 * (neronTateHeight W P + neronTateHeight W Q) := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  have hp := QuadraticLimit.limit_parallelogram Point.naiveHeight C (naiveHeight_zero_point W) hC P Q
  unfold neronTateHeight
  linarith

theorem neronTateHeight_zsmul (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : W.toAffine.Point) (n : ℤ) :
    neronTateHeight W (n • P) = (n : ℝ) ^ 2 * neronTateHeight W P := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  unfold neronTateHeight
  rw [QuadraticLimit.limit_zsmul Point.naiveHeight C (naiveHeight_zero_point W) hC]
  ring

theorem neronTateHeight_nsmul (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : W.toAffine.Point) (n : ℕ) :
    neronTateHeight W (n • P) = (n : ℝ) ^ 2 * neronTateHeight W P := by
  simpa using neronTateHeight_zsmul W P (n : ℤ)

theorem exists_naiveHeight_sub_two_neronTateHeight_le (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ c : ℝ, 0 < c ∧ ∀ P : W.toAffine.Point,
      |Point.naiveHeight P - 2 * neronTateHeight W P| ≤ c := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  refine ⟨|C| / 3 + 1, by positivity, fun P ↦ ?_⟩
  have hh := QuadraticLimit.error_bound Point.naiveHeight C (naiveHeight_zero_point W) hC P
  have he : 2 * neronTateHeight W P = QuadraticLimit.limit Point.naiveHeight P := by
    unfold neronTateHeight; ring
  rw [he]
  exact hh.trans (by linarith [le_abs_self C])


theorem neronTatePairing_comm (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P Q : W.toAffine.Point) :
    neronTatePairing W P Q = neronTatePairing W Q P := by
  unfold neronTatePairing
  rw [add_comm P Q]
  ring

@[simp]
theorem neronTatePairing_self (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : W.toAffine.Point) :
    neronTatePairing W P P = 2 * neronTateHeight W P := by
  unfold neronTatePairing
  have h2 : P + P = (2 : ℕ) • P := (two_nsmul P).symm
  rw [h2, neronTateHeight_nsmul]
  norm_num
  ring

@[simp]
theorem neronTatePairing_zero_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (Q : W.toAffine.Point) :
    neronTatePairing W 0 Q = 0 := by
  unfold neronTatePairing
  simp

theorem neronTatePairing_add_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P₁ P₂ Q : W.toAffine.Point) :
    neronTatePairing W (P₁ + P₂) Q =
      neronTatePairing W P₁ Q + neronTatePairing W P₂ Q := by
  have h1 := neronTateHeight_parallelogram W (P₁ + Q) P₂
  have h2 := neronTateHeight_parallelogram W (P₂ + Q) P₁
  have h3 := neronTateHeight_parallelogram W Q (P₁ - P₂)
  have h4 := neronTateHeight_parallelogram W P₁ P₂
  have e1 : (P₁ + Q) + P₂ = (P₁ + P₂) + Q := by abel
  have e2 : (P₂ + Q) + P₁ = (P₁ + P₂) + Q := by abel
  have e3 : (P₁ + Q) - P₂ = Q + (P₁ - P₂) := by abel
  have e4 : (P₂ + Q) - P₁ = Q - (P₁ - P₂) := by abel
  rw [e1, e3] at h1
  rw [e2, e4] at h2
  unfold neronTatePairing
  linarith

@[simp]
theorem neronTatePairing_neg_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P Q : W.toAffine.Point) :
    neronTatePairing W (-P) Q = -neronTatePairing W P Q := by
  have h := neronTatePairing_add_left W P (-P) Q
  rw [add_neg_cancel, neronTatePairing_zero_left] at h
  linarith

theorem neronTatePairing_nsmul_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (n : ℕ) (P Q : W.toAffine.Point) :
    neronTatePairing W (n • P) Q = (n : ℝ) * neronTatePairing W P Q := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, neronTatePairing_add_left, ih]
    push_cast
    ring

theorem neronTatePairing_zsmul_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (n : ℤ) (P Q : W.toAffine.Point) :
    neronTatePairing W (n • P) Q = (n : ℝ) * neronTatePairing W P Q := by
  cases n with
  | ofNat k => simpa using neronTatePairing_nsmul_left W k P Q
  | negSucc k =>
    rw [Int.negSucc_eq, neg_smul, neronTatePairing_neg_left, ← Nat.cast_add_one,
      natCast_zsmul, neronTatePairing_nsmul_left]
    push_cast
    ring

theorem neronTatePairing_zsmul_right (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (n : ℤ) (P Q : W.toAffine.Point) :
    neronTatePairing W P (n • Q) = (n : ℝ) * neronTatePairing W P Q := by
  rw [neronTatePairing_comm, neronTatePairing_zsmul_left, neronTatePairing_comm]

theorem neronTatePairing_sum_left {ι : Type*} (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (s : Finset ι) (f : ι → W.toAffine.Point) (Q : W.toAffine.Point) :
    neronTatePairing W (∑ i ∈ s, f i) Q = ∑ i ∈ s, neronTatePairing W (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, neronTatePairing_add_left, ih, Finset.sum_insert ha]

theorem neronTatePairing_sum_right {ι : Type*} (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : W.toAffine.Point) (s : Finset ι) (g : ι → W.toAffine.Point) :
    neronTatePairing W P (∑ j ∈ s, g j) = ∑ j ∈ s, neronTatePairing W P (g j) := by
  rw [neronTatePairing_comm, neronTatePairing_sum_left]
  exact Finset.sum_congr rfl fun j _ ↦ neronTatePairing_comm W (g j) P


theorem bsdHeightMatrix_isSymm (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) :
    (bsdHeightMatrix W P).IsSymm := by
  ext i j
  simp [bsdHeightMatrix, neronTatePairing_comm]

theorem bsdHeightMatrix_isHermitian (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) :
    (bsdHeightMatrix W P).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose, bsdHeightMatrix, neronTatePairing_comm]

theorem bsdHeightMatrix_quad_zsmul (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) (c : Fin r → ℤ) :
    (fun i ↦ (c i : ℝ)) ⬝ᵥ bsdHeightMatrix W P *ᵥ (fun i ↦ (c i : ℝ)) =
      2 * neronTateHeight W (∑ i : Fin r, c i • P i) := by
  have hself := neronTatePairing_self W (∑ i : Fin r, c i • P i)
  have hsum1 :=
    neronTatePairing_sum_left W (Finset.univ : Finset (Fin r))
      (fun i : Fin r ↦ c i • P i) (∑ j : Fin r, c j • P j)
  rw [← hself, hsum1]
  simp only [dotProduct, mulVec, bsdHeightMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hz1 := neronTatePairing_zsmul_left W (c i) (P i) (∑ j : Fin r, c j • P j)
  have hsum2 :=
    neronTatePairing_sum_right W (P i) (Finset.univ : Finset (Fin r))
      (fun j : Fin r ↦ c j • P j)
  rw [Finset.mul_sum, hz1, hsum2,
    Finset.mul_sum (Finset.univ : Finset (Fin r))
      (fun j : Fin r ↦ neronTatePairing W (P i) (c j • P j)) (c i : ℝ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neronTatePairing_zsmul_right W (c j) (P i) (P j)]
  ring

theorem bsdHeightMatrix_quad_nonneg (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) (v : Fin r → ℝ) :
    0 ≤ v ⬝ᵥ bsdHeightMatrix W P *ᵥ v := by
  set H := bsdHeightMatrix W P
  let c : ℕ → Fin r → ℤ := fun k i ↦ ⌊((k + 1 : ℕ) : ℝ) * v i⌋
  let u : ℕ → Fin r → ℝ := fun k i ↦ (c k i : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hu_tendsto : ∀ i : Fin r, Tendsto (fun k ↦ u k i) atTop (𝓝 (v i)) := by
    intro i
    have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
        |>.inv_tendsto_atTop
    have hdist : ∀ k : ℕ, |u k i - v i| ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
      intro k
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h1 : ((k + 1 : ℕ) : ℝ) * v i - 1 ≤ (c k i : ℝ) :=
        (Int.sub_one_lt_floor _).le
      have h2 : (c k i : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * v i := Int.floor_le _
      have hu_eq : u k i - v i = ((c k i : ℝ) - ((k + 1 : ℕ) : ℝ) * v i) / ((k + 1 : ℕ) : ℝ) := by
        dsimp [u]; field_simp [hk_pos.ne']
      rw [hu_eq, abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos, inv_mul_cancel₀ hk_pos.ne',
        abs_le]
      constructor <;> linarith
    have hzero : Tendsto (fun k ↦ u k i - v i) atTop (𝓝 0) :=
      squeeze_zero_norm hdist hinv
    simpa using hzero.add (tendsto_const_nhds (x := v i))
  have hquad_tendsto :
      Tendsto (fun k ↦ u k ⬝ᵥ H *ᵥ u k) atTop (𝓝 (v ⬝ᵥ H *ᵥ v)) := by
    simp only [dotProduct, mulVec]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    refine (hu_tendsto i).mul ?_
    exact tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul (hu_tendsto j)
  refine ge_of_tendsto hquad_tendsto (Eventually.of_forall fun k ↦ ?_)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hu_eq : u k = (((k + 1 : ℕ) : ℝ)⁻¹) • (fun i ↦ (c k i : ℝ)) := by
    ext i; dsimp [u]; ring
  rw [hu_eq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, bsdHeightMatrix_quad_zsmul]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hk_pos.le) (inv_nonneg.mpr hk_pos.le))
    (mul_nonneg (by norm_num) (neronTateHeight_nonneg W _))

/-- **Néron–Tate Positive Definiteness**: for any `ℤ`-linearly independent tuple
`P : Fin r → W.toAffine.Point`, the Birch–Swinnerton-Dyer height matrix `bsdHeightMatrix W P`
is strictly positive definite over `ℝ`. -/
theorem bsdHeightMatrix_posDef (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    (bsdHeightMatrix W P).PosDef := by
  set H := bsdHeightMatrix W P
  have hSymm : Hᵀ = H := bsdHeightMatrix_isSymm W P
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨bsdHeightMatrix_isHermitian W P, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  have hv_nonneg : 0 ≤ v ⬝ᵥ H *ᵥ v := bsdHeightMatrix_quad_nonneg W P v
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
      simp only [smul_eq_mul]
      ring
    have hge : 0 ≤ 2 * t * a + t ^ 2 * b :=
      hpoly ▸ bsdHeightMatrix_quad_nonneg W P (v + t • w)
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
        field_simp [hb1.ne']
        ring
      rw [hcalc] at hmul
      nlinarith
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin r, v i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hv (funext hzero)
  let c : ℕ → Fin r → ℤ := fun k i ↦ ⌊(k : ℝ) * v i⌋
  let B₀ : ℝ := ∑ i : Fin r, ∑ j : Fin r, |H i j|
  have hc_bound : ∀ k : ℕ, (fun i ↦ (c k i : ℝ)) ⬝ᵥ H *ᵥ (fun i ↦ (c k i : ℝ)) ≤ B₀ := by
    intro k
    let δ : Fin r → ℝ := fun i ↦ (c k i : ℝ) - (k : ℝ) * v i
    have hδ_abs : ∀ i : Fin r, |δ i| ≤ 1 := by
      intro i
      dsimp [δ, c]
      rw [abs_le]
      have h1 := (Int.sub_one_lt_floor ((k : ℝ) * v i)).le
      have h2 := Int.floor_le ((k : ℝ) * v i)
      constructor <;> linarith
    have hc_decomp : (fun i ↦ (c k i : ℝ)) = (k : ℝ) • v + δ := by
      ext i; dsimp [δ]; simp [add_sub_cancel]
    have hδHv : δ ⬝ᵥ H *ᵥ v = 0 := by rw [hHv_zero, dotProduct_zero]
    have hvHδ : v ⬝ᵥ H *ᵥ δ = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hSymm, dotProduct_comm, hδHv]
    have hquad_eq :
        (fun i ↦ (c k i : ℝ)) ⬝ᵥ H *ᵥ (fun i ↦ (c k i : ℝ)) = δ ⬝ᵥ H *ᵥ δ := by
      rw [hc_decomp, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, hHv_zero]
      simp [hvHδ]
    rw [hquad_eq]
    simp only [dotProduct, mulVec, B₀]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc δ i * (H i j * δ j)
        ≤ |δ i * (H i j * δ j)| := le_abs_self _
      _ = |H i j| * (|δ i| * |δ j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |H i j| * (1 * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hδ_abs i) (hδ_abs j) (abs_nonneg _) zero_le_one) (abs_nonneg _)
      _ = |H i j| := by ring
  obtain ⟨c₀, _, hdiff⟩ := exists_naiveHeight_sub_two_neronTateHeight_le W
  let S : Set (Fin r → ℤ) :=
    {x | Point.naiveHeight (∑ i : Fin r, x i • P i) ≤ B₀ + c₀}
  have hlin_inj : Function.Injective (fun x : Fin r → ℤ ↦ ∑ i : Fin r, x i • P i) := by
    intro x y hxy
    have hfe := (Fintype.linearIndependent_iff.mp hP) (x - y)
    have hsum0 : ∑ i : Fin r, (x i - y i) • P i = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hxy, sub_self]
    ext i
    exact sub_eq_zero.mp (hfe hsum0 i)
  have hS_fin : S.Finite :=
    (Northcott.finite_le (B₀ + c₀)).preimage hlin_inj.injOn
  have hc_mem : ∀ k : ℕ, c k ∈ S := by
    intro k
    dsimp [S]
    have h1 := hdiff (∑ i : Fin r, c k i • P i)
    have h2 : 2 * neronTateHeight W (∑ i : Fin r, c k i • P i) ≤ B₀ := by
      rw [← bsdHeightMatrix_quad_zsmul]; exact hc_bound k
    have h3 : Point.naiveHeight (∑ i : Fin r, c k i • P i) -
        2 * neronTateHeight W (∑ i : Fin r, c k i • P i) ≤ c₀ :=
      (le_abs_self _).trans h1
    linarith
  have hrange_fin : (Set.range (fun k : ℕ ↦ c k i₀)).Finite :=
    ((hS_fin.subset (Set.range_subset_iff.mpr hc_mem)).image (fun x ↦ x i₀)).subset
      (by rintro _ ⟨k, rfl⟩; exact ⟨c k, ⟨k, rfl⟩, rfl⟩)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ z ∈ Set.range (fun k : ℕ ↦ c k i₀), z.natAbs ≤ M := by
    refine ⟨hrange_fin.toFinset.sup Int.natAbs, fun z hz ↦ ?_⟩
    exact Finset.le_sup (hrange_fin.mem_toFinset.mpr hz)
  obtain ⟨K, hK⟩ := exists_nat_gt (((M : ℝ) + 2) / |v i₀|)
  have hv_abs : 0 < |v i₀| := abs_pos.mpr hi₀
  have hKv : (M : ℝ) + 2 < (K : ℝ) * |v i₀| := (div_lt_iff₀ hv_abs).mp hK
  have hK_abs : (M : ℝ) + 1 < |(c K i₀ : ℝ)| := by
    dsimp [c]
    rcases lt_or_gt_of_ne hi₀ with hneg | hpos
    · have hfl : (⌊(K : ℝ) * v i₀⌋ : ℝ) ≤ (K : ℝ) * v i₀ := Int.floor_le _
      have habs_v : |v i₀| = -v i₀ := abs_of_neg hneg
      rw [habs_v] at hKv
      have hfl_neg : (⌊(K : ℝ) * v i₀⌋ : ℝ) < 0 := by linarith
      rw [abs_of_neg hfl_neg]
      linarith
    · have hfl : (K : ℝ) * v i₀ - 1 < (⌊(K : ℝ) * v i₀⌋ : ℝ) := Int.sub_one_lt_floor _
      have habs_v : |v i₀| = v i₀ := abs_of_pos hpos
      rw [habs_v] at hKv
      have hfl_pos : 0 < (⌊(K : ℝ) * v i₀⌋ : ℝ) := by linarith
      rw [abs_of_pos hfl_pos]
      linarith
  have hle_M : |(c K i₀ : ℝ)| ≤ (M : ℝ) := by
    have hnat : (c K i₀).natAbs ≤ M := hM (c K i₀) ⟨K, rfl⟩
    have hcast : (((c K i₀).natAbs : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hnat
    have habs_eq : |(c K i₀ : ℝ)| = (((c K i₀).natAbs : ℕ) : ℝ) := by
      rcases Int.natAbs_eq (c K i₀) with h | h
      · have h1 : (c K i₀ : ℝ) = (((c K i₀).natAbs : ℕ) : ℝ) := by
          have h' := congrArg (Int.cast (R := ℝ)) h
          simpa using h'
        rw [h1, abs_of_nonneg (Nat.cast_nonneg _)]
      · have h1 : (c K i₀ : ℝ) = -(((c K i₀).natAbs : ℕ) : ℝ) := by
          have h' := congrArg (Int.cast (R := ℝ)) h
          simpa using h'
        rw [h1, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rwa [habs_eq]
  linarith

/-- **Non-Vanishing and Strict Positivity of the BSD Regulator**: for any `ℤ`-linearly independent
tuple `P : Fin r → W.toAffine.Point`, `0 < bsdRegulator W P`. -/
theorem bsdRegulator_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    0 < bsdRegulator W P :=
  (bsdHeightMatrix_posDef W hP).det_pos

/-! ## Section 2: `VariableChange` Invariance and Single-Entry Cofactor Perturbation -/

private theorem rat_affine_logHeight_le (a b : ℚ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℚ,
      Real.log (max (a * x + b).num.natAbs (a * x + b).den : ℕ) ≤
        Real.log (max x.num.natAbs x.den : ℕ) + K := by
  set M : ℕ := a.num.natAbs * b.den + b.num.natAbs * a.den + a.den * b.den + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨Real.log (M : ℝ), Real.log_nonneg (by exact_mod_cast hM_pos), fun x ↦ ?_⟩
  set Hx : ℕ := max x.num.natAbs x.den
  have hHx_pos : 0 < Hx := lt_of_lt_of_le x.den_pos (le_max_right _ _)
  set N : ℤ := a.num * (b.den : ℤ) * x.num + b.num * (a.den : ℤ) * (x.den : ℤ)
  set D : ℕ := a.den * b.den * x.den
  have hD_pos : 0 < D := mul_pos (mul_pos a.den_pos b.den_pos) x.den_pos
  have haxb_eq : a * x + b = (N : ℚ) / (D : ℚ) := by
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := a.num_div_den.symm
    have hb : b = (b.num : ℚ) / (b.den : ℚ) := b.num_div_den.symm
    have hx : x = (x.num : ℚ) / (x.den : ℚ) := x.num_div_den.symm
    have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    conv_lhs => rw [ha, hb, hx]
    dsimp [N, D]
    push_cast
    field_simp [had, hbd, hxd]
  set y : ℚ := a * x + b
  have hy_cross : y.num * (D : ℤ) = N * (y.den : ℤ) := by
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hyd_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    have hq : (y.num : ℚ) / (y.den : ℚ) = (N : ℚ) / (D : ℚ) :=
      y.num_div_den.trans haxb_eq
    have hmul : (y.num : ℚ) * (D : ℚ) = (N : ℚ) * (y.den : ℚ) := by
      exact (div_eq_div_iff hyd_ne hD_ne).mp hq
    exact_mod_cast hmul
  have hyd_dvd : y.den ∣ D := by
    have hdvdZ : (y.den : ℤ) ∣ y.num * (D : ℤ) := ⟨N, by linarith⟩
    have hcop : IsCoprime y.num (y.den : ℤ) := Rat.isCoprime_num_den y
    have hdvdD : (y.den : ℤ) ∣ (D : ℤ) := hcop.symm.dvd_of_dvd_mul_left hdvdZ
    exact Int.ofNat_dvd.mp hdvdD
  have hyd_le : y.den ≤ D := Nat.le_of_dvd hD_pos hyd_dvd
  have hynum_le : y.num.natAbs ≤ N.natAbs := by
    have habs : y.num.natAbs * D = N.natAbs * y.den := by
      have h := congrArg Int.natAbs hy_cross
      simpa [Int.natAbs_mul] using h
    have hmul_le : y.num.natAbs * y.den ≤ y.num.natAbs * D :=
      Nat.mul_le_mul_left _ hyd_le
    rw [habs] at hmul_le
    exact Nat.le_of_mul_le_mul_right hmul_le y.den_pos
  have hN_le : N.natAbs ≤ (a.num.natAbs * b.den + b.num.natAbs * a.den) * Hx := by
    calc N.natAbs
        ≤ (a.num * (b.den : ℤ) * x.num).natAbs +
            (b.num * (a.den : ℤ) * (x.den : ℤ)).natAbs := Int.natAbs_add_le _ _
      _ = a.num.natAbs * b.den * x.num.natAbs + b.num.natAbs * a.den * x.den := by
        simp [Int.natAbs_mul]
      _ ≤ a.num.natAbs * b.den * Hx + b.num.natAbs * a.den * Hx :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
          (Nat.mul_le_mul_left _ (le_max_right _ _))
      _ = (a.num.natAbs * b.den + b.num.natAbs * a.den) * Hx := by ring
  have hD_le : D ≤ (a.den * b.den) * Hx :=
    Nat.mul_le_mul_left _ (le_max_right _ _)
  have hmax_le : max y.num.natAbs y.den ≤ M * Hx := by
    refine max_le ?_ ?_
    · refine hynum_le.trans (hN_le.trans (Nat.mul_le_mul_right Hx ?_))
      dsimp [M]; omega
    · refine hyd_le.trans (hD_le.trans (Nat.mul_le_mul_right Hx ?_))
      dsimp [M]; omega
  have hHy_pos : 0 < max y.num.natAbs y.den := lt_of_lt_of_le y.den_pos (le_max_right _ _)
  calc Real.log ((max y.num.natAbs y.den : ℕ) : ℝ)
      ≤ Real.log (((M * Hx : ℕ) : ℝ)) :=
        Real.log_le_log (by exact_mod_cast hHy_pos) (by exact_mod_cast hmax_le)
    _ = Real.log ((Hx : ℝ) * (M : ℝ)) := by push_cast; ring_nf
    _ = Real.log (Hx : ℝ) + Real.log (M : ℝ) :=
        Real.log_mul (by exact_mod_cast hHx_pos.ne') (by exact_mod_cast hM_pos.ne')

/-- The canonical Néron–Tate height is strictly invariant under every rational Weierstrass
`VariableChange ℚ`. -/
theorem neronTateHeight_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ)
    [W.IsElliptic] [hCW : (C • W).IsElliptic] (P' : (C • W).toAffine.Point) :
    neronTateHeight W (variableChangePointEquiv C W P') =
      neronTateHeight (C • W) P' := by
  obtain ⟨K₁, hK₁_nonneg, hK₁⟩ := rat_affine_logHeight_le ((C.u : ℚ) ^ 2) C.r
  obtain ⟨K₂, hK₂_nonneg, hK₂⟩ :=
    rat_affine_logHeight_le ((C.u : ℚ)⁻¹ ^ 2) (-((C.u : ℚ)⁻¹ ^ 2) * C.r)
  set K : ℝ := max K₁ K₂
  have hbound : ∀ Q' : (C • W).toAffine.Point,
      |Point.naiveHeight (variableChangePointEquiv C W Q') - Point.naiveHeight Q'| ≤ K := by
    intro Q'
    cases Q' with
    | zero =>
      change |Point.naiveHeight (variableChangePointEquiv C W 0) - Point.naiveHeight (0 : (C • W).toAffine.Point)| ≤ K
      rw [map_zero, naiveHeight_zero_point, naiveHeight_zero_point, sub_self, abs_zero]
      exact le_trans hK₁_nonneg (le_max_left _ _)
    | some x' y' hns' =>
      have hphi_eq : variableChangePointEquiv C W (Point.some x' y' hns') =
          Point.some (variableChangeX C x') (variableChangeY C x' y')
            ((variableChange_nonsingular_iff C W x' y').mp hns') := rfl
      rw [hphi_eq, naiveHeight_some_point, naiveHeight_some_point]
      have h1 : Real.log (max (variableChangeX C x').num.natAbs (variableChangeX C x').den : ℕ) ≤
          Real.log (max x'.num.natAbs x'.den : ℕ) + K₁ := hK₁ x'
      have hinv_x : (C.u : ℚ)⁻¹ ^ 2 * variableChangeX C x' + (-((C.u : ℚ)⁻¹ ^ 2) * C.r) = x' := by
        have hlinv := variableChangeX_left_inv C x'
        unfold variableChangeXInv at hlinv
        linarith
      have h2 := hK₂ (variableChangeX C x')
      rw [hinv_x] at h2
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hK₂_le : K₂ ≤ K := le_max_right _ _
        linarith
      · have hK₁_le : K₁ ≤ K := le_max_left _ _
        linarith
  have ht1 := tendsto_neronTateHeight W (variableChangePointEquiv C W P')
  have ht2 := tendsto_neronTateHeight (C • W) P'
  have hdiff_tendsto :
      Tendsto (fun n : ℕ ↦
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n *
          Point.naiveHeight ((2 ^ n) • variableChangePointEquiv C W P') -
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * Point.naiveHeight ((2 ^ n) • P'))
      atTop (𝓝 (neronTateHeight W (variableChangePointEquiv C W P') -
        neronTateHeight (C • W) P')) :=
    ht1.sub ht2
  have hdiff_zero :
      Tendsto (fun n : ℕ ↦
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n *
          Point.naiveHeight ((2 ^ n) • variableChangePointEquiv C W P') -
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * Point.naiveHeight ((2 ^ n) • P'))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul ((1 / 2 : ℝ) * K)))
    have hmap_nsmul : (2 ^ n) • variableChangePointEquiv C W P' =
        variableChangePointEquiv C W ((2 ^ n) • P') :=
      (map_nsmul (variableChangePointEquiv C W) (2 ^ n) P').symm
    rw [hmap_nsmul, ← mul_sub, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) n))]
    calc (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n *
          |Point.naiveHeight (variableChangePointEquiv C W ((2 ^ n) • P')) -
            Point.naiveHeight ((2 ^ n) • P')|
        ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * K :=
          mul_le_mul_of_nonneg_left (hbound ((2 ^ n) • P'))
            (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) n))
      _ = 2⁻¹ * K * (4 ^ n)⁻¹ := by rw [← inv_pow]; ring
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_tendsto hdiff_zero)

theorem neronTatePairing_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ)
    [W.IsElliptic] [(C • W).IsElliptic] (P' Q' : (C • W).toAffine.Point) :
    neronTatePairing W (variableChangePointEquiv C W P') (variableChangePointEquiv C W Q') =
      neronTatePairing (C • W) P' Q' := by
  unfold neronTatePairing
  rw [← map_add (variableChangePointEquiv C W) P' Q',
    neronTateHeight_variableChange, neronTateHeight_variableChange,
    neronTateHeight_variableChange]

theorem bsdHeightMatrix_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ)
    [W.IsElliptic] [(C • W).IsElliptic] {r : ℕ} (P' : Fin r → (C • W).toAffine.Point) :
    bsdHeightMatrix W (fun i ↦ variableChangePointEquiv C W (P' i)) =
      bsdHeightMatrix (C • W) P' := by
  ext i j
  simp [bsdHeightMatrix, neronTatePairing_variableChange]

theorem bsdRegulator_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ)
    [W.IsElliptic] [(C • W).IsElliptic] {r : ℕ} (P' : Fin r → (C • W).toAffine.Point) :
    bsdRegulator W (fun i ↦ variableChangePointEquiv C W (P' i)) =
      bsdRegulator (C • W) P' := by
  unfold bsdRegulator
  rw [bsdHeightMatrix_variableChange]

/-- Laplace-expansion identity for a rank-`1` perturbation affecting only entry `(0, 0)` of a
`(k + 1) × (k + 1)` matrix over any commutative ring `R`:
`det(A + c E_{0,0}) = det(A) + c · det(A_{≥1, ≥1})`. -/
theorem det_add_single_zero_zero {R : Type*} [CommRing R] {k : ℕ}
    (A B : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (c : R)
    (h00 : B 0 0 = A 0 0 + c)
    (hother : ∀ i j : Fin (k + 1), ¬ (i = 0 ∧ j = 0) → B i j = A i j) :
    B.det = A.det + c * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero B, Matrix.det_succ_row_zero A, Fin.sum_univ_succ,
    Fin.sum_univ_succ]
  have hsub0 : B.submatrix Fin.succ (0 : Fin (k + 1)).succAbove =
      A.submatrix Fin.succ Fin.succ := by
    ext i j
    simp only [submatrix_apply, Fin.succAbove_zero]
    exact hother i.succ j.succ (fun h ↦ Fin.succ_ne_zero i h.1)
  have hrest :
      (∑ x : Fin k, (-1 : R) ^ (x.succ : ℕ) * B 0 x.succ *
          (B.submatrix Fin.succ x.succ.succAbove).det) =
        (∑ x : Fin k, (-1 : R) ^ (x.succ : ℕ) * A 0 x.succ *
          (A.submatrix Fin.succ x.succ.succAbove).det) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h0x : B 0 x.succ = A 0 x.succ :=
      hother 0 x.succ (fun h ↦ Fin.succ_ne_zero x h.2)
    have hsubx : B.submatrix Fin.succ x.succ.succAbove =
        A.submatrix Fin.succ x.succ.succAbove := by
      ext i j
      simp only [submatrix_apply]
      exact hother i.succ (x.succ.succAbove j) (fun h ↦ Fin.succ_ne_zero i h.1)
    rw [h0x, hsubx]
  rw [h00, hsub0, hrest]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  ring

end NeronTateHeightAndRegulator

end TruthMines.Results.MultiplicativeBsdRegulator

end
