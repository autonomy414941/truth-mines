module

public import TruthMines.MultiplicativeBsdRegulator.VeluQuotientAndOpenImage
public import TruthMines.Core.NumberTheory.SingleFold.QuadraticHeight
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Canonical Néron–Tate Heights, Positive Definiteness, Variable-Change Invariance, and Local Denominator Arithmetic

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
* `shortDen` and `shortDen_two_nsmul_eq_of_bad_primes_dvd`: local `p`-adic denominator arithmetic
  and zero bad-prime cancellation for doubled points on integral short Weierstrass models (used
  downstream with `shortDenPrimeSubgroup` in `RealTateUniformizationAndHeight.lean`).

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

namespace TruthMines.MultiplicativeBsdRegulator

/-! ## Section 1: Canonical Néron–Tate Height, Bilinear Pairing, and BSD Regulator -/

section NeronTateHeightAndRegulator

/-- Canonical Néron–Tate height `ĥ_W(P) = (1/2) · lim_{n → ∞} 4⁻ⁿ h_naive(2ⁿ P)` on the rational
points `W.toAffine.Point` of an elliptic curve `W : WeierstrassCurve ℚ` (Silverman VIII.9
normalization). -/
def neronTateHeight (W : WeierstrassCurve ℚ) [W.IsElliptic] (P : W.toAffine.Point) : ℝ :=
  (1 / 2 : ℝ) * QuadraticLimit.limit Point.naiveHeight P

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

/-- Canonical Néron–Tate bilinear height pairing
`⟨P, Q⟩_NT = ĥ_W(P + Q) - ĥ_W(P) - ĥ_W(Q)` entering the Birch–Swinnerton-Dyer leading-term
formula (`⟨P, P⟩_NT = 2 ĥ_W(P)`). -/
def neronTatePairing (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P Q : W.toAffine.Point) : ℝ :=
  neronTateHeight W (P + Q) - neronTateHeight W P - neronTateHeight W Q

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

/-- The `r × r` Birch–Swinnerton-Dyer Néron–Tate height pairing matrix
`H_{i, j} = ⟨P_i, P_j⟩_NT`. -/
def bsdHeightMatrix (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ neronTatePairing W (P i) (P j)

/-- The Néron–Tate height Gram determinant
`Reg_BSD(W, P) = det (⟨P_i, P_j⟩_NT)_{1 ≤ i, j ≤ r}` of an `r`-tuple
`P : Fin r → W.toAffine.Point` of rational points on `W / ℚ`. When `P` is `ℤ`-linearly independent
(`LinearIndependent ℤ P`, so `0 < bsdRegulator W P` by `bsdRegulator_pos`), this is the height
regulator of the rank-`r` free subgroup generated by `P`: in particular, when `P` is a `ℤ`-basis of
`W(ℚ) / W(ℚ)_tors` it equals the classical Birch–Swinnerton-Dyer regulator `R_{W/ℚ}`, and when `P`
generates a full-rank sublattice of finite index `d` in `W(ℚ) / W(ℚ)_tors` it equals `d² R_{W/ℚ}`
(whereas when `P` is `ℤ`-linearly dependent over `ℤ`, the Gram matrix is singular and
`bsdRegulator W P = 0`). -/
def bsdRegulator (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) : ℝ :=
  (bsdHeightMatrix W P).det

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

private theorem rat_num_den_isCoprime (q : ℚ) : IsCoprime q.num (q.den : ℤ) := by
  have h1 : IsCoprime (q.num.natAbs : ℤ) (q.den : ℤ) := q.reduced.isCoprime
  rcases Int.natAbs_eq q.num with h | h
  · rwa [h]
  · rw [h]
    exact h1.neg_left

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
    have hcop : IsCoprime y.num (y.den : ℤ) := rat_num_den_isCoprime y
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

/-! ## Section 3: Short Weierstrass Denominator Factorization and Zero-Cancellation Doubling -/

section ShortWeierstrassDenominators

/-- Canonical denominator `d(Q) ≥ 1` of a rational point `Q` on `shortWeierstrassCurve A B`
(`A, B ∈ ℤ`), characterized for `Q = some x y _` by `x.den = d(Q)²` and `y.den = d(Q)³`
(`d(0) = 1`). -/
def shortDen (A B : ℤ) : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point → ℕ
  | .zero => 1
  | .some x y _ => y.den / x.den

/-- Signed `y`-numerator `b(Q) ∈ ℤ` (`y = b(Q) / d(Q)³`) of `Q` on `shortWeierstrassCurve A B`. -/
def shortYNum (A B : ℤ) : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point → ℤ
  | .zero => 1
  | .some _ y _ => y.num

theorem short_point_den_structure (A B : ℤ) {x y : ℚ}
    (hns : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x y) :
    let d : ℕ := y.den / x.den
    0 < d ∧
      x.den = d ^ 2 ∧
      y.den = d ^ 3 ∧
      IsCoprime x.num (d : ℤ) ∧
      IsCoprime y.num (d : ℤ) ∧
      y.num ^ 2 = x.num ^ 3 + A * x.num * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 6 := by
  have heq_rat : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ) := by
    have h1 := hns.1
    simp only [WeierstrassCurve.Affine.equation_iff, shortWeierstrassCurve] at h1
    linarith
  have hxd_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hyd_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have heq_cross :
      y.num ^ 2 * (x.den : ℤ) ^ 3 =
        (y.den : ℤ) ^ 2 * (x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3) := by
    have hx : x = (x.num : ℚ) / (x.den : ℚ) := x.num_div_den.symm
    have hy : y = (y.num : ℚ) / (y.den : ℚ) := y.num_div_den.symm
    have hq : ((y.num : ℚ) / (y.den : ℚ)) ^ 2 =
        ((x.num : ℚ) / (x.den : ℚ)) ^ 3 + (A : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) + (B : ℚ) := by
      simpa [← hx, ← hy] using heq_rat
    have hmul : (y.num : ℚ) ^ 2 * (x.den : ℚ) ^ 3 =
        (y.den : ℚ) ^ 2 * ((x.num : ℚ) ^ 3 + (A : ℚ) * (x.num : ℚ) * (x.den : ℚ) ^ 2 +
          (B : ℚ) * (x.den : ℚ) ^ 3) := by
      field_simp [hxd_ne, hyd_ne] at hq
      linarith
    exact_mod_cast hmul
  have hy_cop : IsCoprime (y.num ^ 2) ((y.den : ℤ) ^ 2) :=
    ((rat_num_den_isCoprime y).pow_left).pow_right
  have hyd_dvd_xd : (y.den : ℤ) ^ 2 ∣ (x.den : ℤ) ^ 3 := by
    refine hy_cop.symm.dvd_of_dvd_mul_left ?_
    exact ⟨x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3, heq_cross⟩
  have hx_poly_cop :
      IsCoprime (x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3)
        ((x.den : ℤ) ^ 3) := by
    have h1 : IsCoprime (x.num ^ 3) (x.den : ℤ) := (rat_num_den_isCoprime x).pow_left
    have h2 :
        IsCoprime (x.num ^ 3 + (A * x.num * (x.den : ℤ) + B * (x.den : ℤ) ^ 2) * (x.den : ℤ))
          (x.den : ℤ) :=
      (IsCoprime.add_mul_right_left_iff).mpr h1
    have h3 :
        x.num ^ 3 + (A * x.num * (x.den : ℤ) + B * (x.den : ℤ) ^ 2) * (x.den : ℤ) =
          x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3 := by ring
    rw [h3] at h2
    exact h2.pow_right
  have hxd_dvd_yd : (x.den : ℤ) ^ 3 ∣ (y.den : ℤ) ^ 2 := by
    refine hx_poly_cop.symm.dvd_of_dvd_mul_right ?_
    exact ⟨y.num ^ 2, by linarith⟩
  have hyd_eq_xd_nat : y.den ^ 2 = x.den ^ 3 := by
    have h1 : y.den ^ 2 ∣ x.den ^ 3 := Int.ofNat_dvd.mp (by simpa using hyd_dvd_xd)
    have h2 : x.den ^ 3 ∣ y.den ^ 2 := Int.ofNat_dvd.mp (by simpa using hxd_dvd_yd)
    exact Nat.dvd_antisymm h1 h2
  set g : ℕ := x.den.gcd y.den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ x.den_pos
  set u : ℕ := x.den / g
  set v : ℕ := y.den / g
  have hux : u * g = x.den := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hvy : v * g = y.den := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have huv_cop : Nat.Coprime u v :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hv2_eq : v ^ 2 = u ^ 3 * g := by
    have hpow := hyd_eq_xd_nat
    rw [← hux, ← hvy] at hpow
    have hcancel : (v ^ 2) * g ^ 2 = (u ^ 3 * g) * g ^ 2 := by
      calc (v ^ 2) * g ^ 2 = (v * g) ^ 2 := by ring
        _ = (u * g) ^ 3 := hpow
        _ = (u ^ 3 * g) * g ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hg_pos 2) hcancel
  have hu3_dvd : u ^ 3 ∣ v ^ 2 := ⟨g, hv2_eq⟩
  have hu3_one : u ^ 3 = 1 :=
    Nat.eq_one_of_dvd_coprimes (huv_cop.pow 3 2) (dvd_refl _) hu3_dvd
  have hu_one : u = 1 := by
    have hm : u * u ^ 2 = 1 := by simpa [pow_succ'] using hu3_one
    exact Nat.eq_one_of_mul_eq_one_right hm
  have hg_eq_xd : g = x.den := by simpa [hu_one] using hux
  have hxd_eq_v2 : x.den = v ^ 2 := by simpa [hu_one, hg_eq_xd] using hv2_eq.symm
  have hyd_eq_v3 : y.den = v ^ 3 := by
    calc y.den = v * g := hvy.symm
      _ = v * v ^ 2 := by rw [hg_eq_xd, hxd_eq_v2]
      _ = v ^ 3 := by ring
  have hd_eq_v : y.den / x.den = v := by
    rw [← hg_eq_xd]
  dsimp only
  rw [hd_eq_v]
  have hv_pos : 0 < v := by
    by_contra hv0
    have hvz : v = 0 := Nat.eq_zero_of_not_pos hv0
    rw [hvz] at hxd_eq_v2
    simp at hxd_eq_v2
  have hcop_x_v : IsCoprime x.num (v : ℤ) := by
    have hcop2 : IsCoprime x.num ((v : ℤ) * (v : ℤ)) := by
      simpa [hxd_eq_v2, sq] using rat_num_den_isCoprime x
    exact hcop2.of_mul_right_left
  have hcop_y_v : IsCoprime y.num (v : ℤ) := by
    have hcop3 : IsCoprime y.num ((v : ℤ) * ((v : ℤ) ^ 2)) := by
      simpa [hyd_eq_v3, pow_succ'] using rat_num_den_isCoprime y
    exact hcop3.of_mul_right_left
  have hcurve_int : y.num ^ 2 = x.num ^ 3 + A * x.num * (v : ℤ) ^ 4 + B * (v : ℤ) ^ 6 := by
    rw [hxd_eq_v2, hyd_eq_v3] at heq_cross
    push_cast at heq_cross
    have hv6_ne : ((v : ℤ) ^ 6) ≠ 0 := pow_ne_zero 6 (Nat.cast_ne_zero.mpr hv_pos.ne')
    apply mul_right_cancel₀ hv6_ne
    linarith
  exact ⟨hv_pos, hxd_eq_v2, hyd_eq_v3, hcop_x_v, hcop_y_v, hcurve_int⟩

theorem short_doubling_numerator_not_dvd_of_prime_dvd_den (A B a : ℤ) (d q : ℕ)
    (hq : q.Prime) (hq_dvd : q ∣ d) (hcop : IsCoprime a (d : ℤ)) :
    ¬ (q : ℤ) ∣ ((a ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * a * (d : ℤ) ^ 6) := by
  intro hΦ_dvd
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq_dvd_dZ : (q : ℤ) ∣ (d : ℤ) := Int.ofNat_dvd.mpr hq_dvd
  have hdiff :
      ((a ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * a * (d : ℤ) ^ 6) - a ^ 4 =
        (d : ℤ) * ((d : ℤ) ^ 3 * (-2 * A * a ^ 2 + A ^ 2 * (d : ℤ) ^ 4 - 8 * B * a * (d : ℤ) ^ 2)) := by
    ring
  have hq_dvd_diff :
      (q : ℤ) ∣ (((a ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * a * (d : ℤ) ^ 6) - a ^ 4) := by
    rw [hdiff]
    exact dvd_mul_of_dvd_left hq_dvd_dZ _
  have hq_dvd_a4 : (q : ℤ) ∣ a ^ 4 := by
    have h := dvd_sub hΦ_dvd hq_dvd_diff
    simpa using h
  have hq_dvd_a : (q : ℤ) ∣ a := hqZ.dvd_of_dvd_pow hq_dvd_a4
  exact hqZ.not_isUnit (hcop.isUnit_of_dvd' hq_dvd_a hq_dvd_dZ)

theorem short_doubling_coprime_of_bad_primes_dvd (A B a b : ℤ) (d : ℕ)
    (hcop : IsCoprime a (d : ℤ))
    (hcurve : b ^ 2 = a ^ 3 + A * a * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 6)
    (hbad : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) → q ∣ d) :
    IsCoprime ((a ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * a * (d : ℤ) ^ 6)
      (2 * b * (d : ℤ)) := by
  set Φ : ℤ := (a ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * a * (d : ℤ) ^ 6
  set D : ℤ := 2 * b * (d : ℤ)
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨q, hq_prime, hq_dvd_gcd⟩ := Nat.exists_prime_and_dvd hne1
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
  have hq_dvd_Φ : (q : ℤ) ∣ Φ :=
    (Int.ofNat_dvd.mpr hq_dvd_gcd).trans (Int.gcd_dvd_left Φ D)
  have hq_dvd_D : (q : ℤ) ∣ D :=
    (Int.ofNat_dvd.mpr hq_dvd_gcd).trans (Int.gcd_dvd_right Φ D)
  have hq_not_dvd_d : ¬ q ∣ d := fun hqd ↦
    short_doubling_numerator_not_dvd_of_prime_dvd_den A B a d q hq_prime hqd hcop hq_dvd_Φ
  have hq_not_dvd_dZ : ¬ (q : ℤ) ∣ (d : ℤ) := fun hqdZ ↦
    hq_not_dvd_d (Int.ofNat_dvd.mp hqdZ)
  have hq_dvd_2b : (q : ℤ) ∣ 2 * b :=
    (hqZ.dvd_mul.mp hq_dvd_D).resolve_right hq_not_dvd_dZ
  rcases hqZ.dvd_mul.mp hq_dvd_2b with hq_dvd_2 | hq_dvd_b
  · exact hq_not_dvd_d (hbad q hq_prime (dvd_mul_of_dvd_left hq_dvd_2 _))
  · set F : ℤ := a ^ 3 + A * a * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 6
    set G : ℤ := 3 * a ^ 2 + A * (d : ℤ) ^ 4
    have hq_dvd_F : (q : ℤ) ∣ F := by
      rw [← hcurve, sq]
      exact dvd_mul_of_dvd_left hq_dvd_b b
    have hsyz1 : Φ + 8 * a * F = G ^ 2 := by
      dsimp [Φ, F, G]; ring
    have hq_dvd_G2 : (q : ℤ) ∣ G ^ 2 := by
      rw [← hsyz1]
      exact dvd_add hq_dvd_Φ (dvd_mul_of_dvd_right hq_dvd_F _)
    have hq_dvd_G : (q : ℤ) ∣ G := hqZ.dvd_of_dvd_pow hq_dvd_G2
    have hsyz2 :
        4 * A ^ 2 * (d : ℤ) ^ 4 * G - 3 * (2 * A * a - 3 * B * (d : ℤ) ^ 2) * (3 * F - a * G) =
          (4 * A ^ 3 + 27 * B ^ 2) * (d : ℤ) ^ 8 := by
      dsimp [F, G]; ring
    have hq_dvd_disc_d8 : (q : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2) * (d : ℤ) ^ 8 := by
      rw [← hsyz2]
      exact dvd_sub (dvd_mul_of_dvd_right hq_dvd_G _)
        (dvd_mul_of_dvd_right
          (dvd_sub (dvd_mul_of_dvd_right hq_dvd_F 3) (dvd_mul_of_dvd_right hq_dvd_G a)) _)
    have hq_dvd_disc : (q : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2) :=
      (hqZ.dvd_mul.mp hq_dvd_disc_d8).resolve_right (fun hd8 ↦
        hq_not_dvd_dZ (hqZ.dvd_of_dvd_pow hd8))
    exact hq_not_dvd_d (hbad q hq_prime (dvd_mul_of_dvd_right hq_dvd_disc 2))

theorem short_two_nsmul_coords (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {x y : ℚ} (hns : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x y)
    (hy : y ≠ 0) :
    let E := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine
    let x₂ : ℚ := ((x ^ 2 - (A : ℚ)) ^ 2 - 8 * (B : ℚ) * x) / (4 * y ^ 2)
    let y₂ : ℚ := E.addY x x y (E.slope x x y y)
    ∃ hns₂ : E.Nonsingular x₂ y₂,
      (2 : ℕ) • (Point.some x y hns : E.Point) = Point.some x₂ y₂ hns₂ := by
  set E := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine
  have heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ) := by
    have h1 := hns.1
    simp only [WeierstrassCurve.Affine.equation_iff, E, shortWeierstrassCurve] at h1
    linarith
  have hy_neg : y ≠ E.negY x y := by
    have hneg : E.negY x y = -y := by simp [WeierstrassCurve.Affine.negY, E, shortWeierstrassCurve]
    rw [hneg]
    intro h
    exact hy (by linarith)
  have hslope : E.slope x x y y = (3 * x ^ 2 + (A : ℚ)) / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg]
    simp only [E, shortWeierstrassCurve, WeierstrassCurve.Affine.negY]
    congr 1 <;> ring
  have haddX : E.addX x x (E.slope x x y y) =
      ((x ^ 2 - (A : ℚ)) ^ 2 - 8 * (B : ℚ) * x) / (4 * y ^ 2) := by
    rw [WeierstrassCurve.Affine.addX, hslope]
    simp only [E, shortWeierstrassCurve]
    field_simp [hy]
    linear_combination -32 * x * heq
  have hns_add := E.nonsingular_add hns hns (by simpa using hy_neg)
  rw [haddX] at hns_add
  dsimp only [E] at hns_add ⊢
  refine ⟨hns_add, ?_⟩
  rw [two_nsmul, Point.add_self_of_Y_ne hy_neg]
  simp only [E, haddX]

/-- When `2^(e + 1) ∣ shortDen A B Q`, `Q` is non-zero with `y(Q) ≠ 0`, and doubling `Q` raises the
`2`-adic valuation of `shortDen A B` by at least `1` (`2^(e + 2) ∣ shortDen A B (2 • Q)`). -/
theorem shortDen_two_pow_succ_dvd_two_nsmul (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (Q : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point)
    (e : ℕ) (hdvd : 2 ^ (e + 1) ∣ shortDen A B Q) :
    2 ^ (e + 2) ∣ shortDen A B ((2 : ℕ) • Q) := by
  cases Q with
  | zero =>
    have h1 : 2 ^ (e + 1) ∣ 1 := hdvd
    have hge : 2 ≤ 2 ^ (e + 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact absurd (Nat.le_of_dvd one_pos h1) (by omega)
  | some x y hns =>
    obtain ⟨hd_pos, hxd_eq, hyd_eq, hcop_x, hcop_y, hcurve⟩ :=
      short_point_den_structure A B hns
    set d : ℕ := y.den / x.den
    have hd_def : shortDen A B (Point.some x y hns) = d := rfl
    rw [hd_def] at hdvd
    have h2_dvd_d : 2 ∣ d := (pow_dvd_pow 2 (Nat.succ_pos e)).trans hdvd
    have hy_num_ne0 : y.num ≠ 0 := by
      intro hy0
      rw [hy0] at hcurve
      have h2_dvd_x3 : (2 : ℤ) ∣ x.num ^ 3 := by
        have h2Z : (2 : ℤ) ∣ (d : ℤ) := Int.ofNat_dvd.mpr h2_dvd_d
        have hsum : x.num ^ 3 = -(A * x.num * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 6) := by linarith
        rw [hsum]
        exact dvd_neg.mpr (dvd_add
          (dvd_mul_of_dvd_right (dvd_pow h2Z (by norm_num)) _)
          (dvd_mul_of_dvd_right (dvd_pow h2Z (by norm_num)) _))
      have h2_dvd_x : (2 : ℤ) ∣ x.num :=
        (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2_dvd_x3
      exact (Nat.prime_iff_prime_int.mp Nat.prime_two).not_isUnit
        (hcop_x.isUnit_of_dvd' h2_dvd_x (Int.ofNat_dvd.mpr h2_dvd_d))
    have hy_ne0 : y ≠ 0 := by
      intro hy0
      exact hy_num_ne0 (by simp [hy0])
    obtain ⟨hns₂, h2Q⟩ := short_two_nsmul_coords A B hns hy_ne0
    rw [h2Q]
    set x₂ : ℚ := ((x ^ 2 - (A : ℚ)) ^ 2 - 8 * (B : ℚ) * x) / (4 * y ^ 2)
    set y₂ : ℚ := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.addY x x y
      ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.slope x x y y)
    obtain ⟨hd₂_pos, hx₂d_eq, _, _, _, _⟩ := short_point_den_structure A B hns₂
    set d₂ : ℕ := y₂.den / x₂.den
    change 2 ^ (e + 2) ∣ d₂
    set Φ : ℤ := (x.num ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * x.num * (d : ℤ) ^ 6
    set D : ℤ := 2 * y.num * (d : ℤ)
    have hD_ne0 : (D : ℚ) ≠ 0 := by
      dsimp [D]
      push_cast
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hy_num_ne0))
        (Nat.cast_ne_zero.mpr hd_pos.ne')
    have hx₂_frac : x₂ = (Φ : ℚ) / ((D : ℚ) ^ 2) := by
      have hx_eq : x = (x.num : ℚ) / ((d : ℚ) ^ 2) := by
        calc x = (x.num : ℚ) / (x.den : ℚ) := x.num_div_den.symm
          _ = (x.num : ℚ) / ((d : ℚ) ^ 2) := by rw [hxd_eq]; push_cast; rfl
      have hy_eq : y = (y.num : ℚ) / ((d : ℚ) ^ 3) := by
        calc y = (y.num : ℚ) / (y.den : ℚ) := y.num_div_den.symm
          _ = (y.num : ℚ) / ((d : ℚ) ^ 3) := by rw [hyd_eq]; push_cast; rfl
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hynum_ne : (y.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy_num_ne0
      dsimp only [x₂]
      rw [hx_eq, hy_eq]
      dsimp only [Φ, D]
      push_cast
      field_simp [hd_ne, hynum_ne]
      ring
    have hx₂_cross : x₂.num * D ^ 2 = Φ * (x₂.den : ℤ) := by
      have hx₂d_ne : (x₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₂.den_nz
      have hq : (x₂.num : ℚ) / (x₂.den : ℚ) = (Φ : ℚ) / ((D : ℚ) ^ 2) :=
        x₂.num_div_den.trans hx₂_frac
      have hmul : (x₂.num : ℚ) * ((D : ℚ) ^ 2) = (Φ : ℚ) * (x₂.den : ℚ) :=
        (div_eq_div_iff hx₂d_ne (pow_ne_zero 2 hD_ne0)).mp hq
      exact_mod_cast hmul
    have h2_not_dvd_Φ : ¬ (2 : ℤ) ∣ Φ :=
      short_doubling_numerator_not_dvd_of_prime_dvd_den A B x.num d 2
        Nat.prime_two h2_dvd_d hcop_x
    have hcop_2_Φ : IsCoprime ((2 : ℤ) ^ (2 * e + 4)) Φ := by
      refine (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp Nat.prime_two)).mpr
        h2_not_dvd_Φ |>.pow_left
    have h2pow_dvd_D2 : ((2 : ℤ) ^ (2 * e + 4)) ∣ D ^ 2 := by
      obtain ⟨k, hk⟩ := hdvd
      have hD_dvd : ((2 : ℤ) ^ (e + 2)) ∣ D := by
        dsimp [D]
        rw [hk]
        push_cast
        refine ⟨y.num * (k : ℤ), ?_⟩
        ring
      have hsq := pow_dvd_pow_of_dvd hD_dvd 2
      have hexp : ((2 : ℤ) ^ (e + 2)) ^ 2 = (2 : ℤ) ^ (2 * e + 4) := by
        rw [← pow_mul]; congr 1; omega
      rwa [hexp] at hsq
    have h2pow_dvd_Φ_x2d : ((2 : ℤ) ^ (2 * e + 4)) ∣ Φ * (x₂.den : ℤ) := by
      rw [← hx₂_cross]
      exact dvd_mul_of_dvd_right h2pow_dvd_D2 _
    have h2pow_dvd_x2d : ((2 : ℤ) ^ (2 * e + 4)) ∣ (x₂.den : ℤ) :=
      hcop_2_Φ.dvd_of_dvd_mul_left h2pow_dvd_Φ_x2d
    have hnat_dvd : (2 ^ (e + 2)) ^ 2 ∣ d₂ ^ 2 := by
      have h1 : 2 ^ (2 * e + 4) ∣ x₂.den := Int.ofNat_dvd.mp (by simpa using h2pow_dvd_x2d)
      rw [hx₂d_eq] at h1
      have hexp : (2 ^ (e + 2)) ^ 2 = 2 ^ (2 * e + 4) := by rw [← pow_mul]; congr 1; omega
      rwa [hexp]
    exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hnat_dvd

/-- Any rational point `Q` on `shortWeierstrassCurve A B` (`A, B ∈ ℤ`) with even denominator
`2 ∣ shortDen A B Q` has strictly growing `2`-adic denominator under `[2ⁿ]` and is therefore of
infinite order (`¬ IsOfFinAddOrder Q`). -/
theorem not_isOfFinAddOrder_of_two_dvd_shortDen (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (Q : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point)
    (h2 : 2 ∣ shortDen A B Q) :
    ¬ IsOfFinAddOrder Q := by
  have hdvd_pow : ∀ n : ℕ, 2 ^ (n + 1) ∣ shortDen A B ((2 ^ n : ℕ) • Q) := by
    intro n
    induction n with
    | zero => simpa using h2
    | succ k ih =>
      have hstep := shortDen_two_pow_succ_dvd_two_nsmul A B ((2 ^ k : ℕ) • Q) k ih
      have hk : (2 ^ (k + 1) : ℕ) • Q = (2 : ℕ) • ((2 ^ k : ℕ) • Q) := by
        rw [pow_succ, mul_nsmul]
      rw [hk]
      exact hstep
  intro hfin
  have hsub1 : Set.range (fun n : ℕ ↦ (2 ^ n : ℕ) • Q) ⊆ Set.range (fun m : ℕ ↦ m • Q) := by
    intro _ h
    obtain ⟨n, rfl⟩ := h
    exact ⟨2 ^ n, rfl⟩
  have hrange_fin : (Set.range (fun n : ℕ ↦ shortDen A B ((2 ^ n : ℕ) • Q))).Finite :=
    ((hfin.finite_multiples.subset hsub1).image (shortDen A B)).subset
      (by
        intro _ h
        obtain ⟨n, rfl⟩ := h
        exact ⟨(2 ^ n : ℕ) • Q, ⟨n, rfl⟩, rfl⟩)
  set M : ℕ := hrange_fin.toFinset.sup id
  have hle_M : ∀ n : ℕ, shortDen A B ((2 ^ n : ℕ) • Q) ≤ M := fun n ↦
    Finset.le_sup (f := id) (hrange_fin.mem_toFinset.mpr ⟨n, rfl⟩)
  have hpos_den : 0 < shortDen A B ((2 ^ M : ℕ) • Q) := by
    cases hQ : ((2 ^ M : ℕ) • Q) with
    | zero => simp [shortDen]
    | some x y hns => exact (short_point_den_structure A B hns).1
  have hpow_le : 2 ^ (M + 1) ≤ M :=
    (Nat.le_of_dvd hpos_den (hdvd_pow M)).trans (hle_M M)
  have hgt : M < 2 ^ (M + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.lt_two_pow_self.le)
  omega

/-- **Exact Zero-Cancellation Doubling Denominator Formula**: for any rational point `Q` on
`shortWeierstrassCurve A B` (`A, B ∈ ℤ`) such that every prime `q ∣ 2(4 A³ + 27 B²)` divides
`shortDen A B Q`, doubling `Q` incurs **zero prime cancellation**:
`shortDen A B (2 • Q) = 2 * (shortYNum A B Q).natAbs * shortDen A B Q`, and every prime dividing
`shortDen A B Q` continues to divide `shortDen A B (2 • Q)`. -/
theorem shortDen_two_nsmul_eq_of_bad_primes_dvd (A B : ℤ)
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (Q : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point)
    (hbad : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) →
      q ∣ shortDen A B Q) :
    shortDen A B ((2 : ℕ) • Q) =
      2 * (shortYNum A B Q).natAbs * shortDen A B Q := by
  have hdisc_ne0 : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    have hΔ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ = 0 := by
      have hcast : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) = 0 := by exact_mod_cast h0
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, shortWeierstrassCurve]
      linarith
    exact hEll.isUnit.ne_zero hΔ
  have h2_dvd_Q : 2 ∣ shortDen A B Q :=
    hbad 2 Nat.prime_two (dvd_mul_right 2 _)
  cases Q with
  | zero =>
    have hle := Nat.le_of_dvd one_pos h2_dvd_Q
    omega
  | some x y hns =>
    obtain ⟨hd_pos, hxd_eq, hyd_eq, hcop_x, _, hcurve⟩ :=
      short_point_den_structure A B hns
    set d : ℕ := y.den / x.den
    have hd_def : shortDen A B (Point.some x y hns) = d := rfl
    rw [hd_def] at hbad h2_dvd_Q ⊢
    have hy_num_ne0 : y.num ≠ 0 := by
      intro hy0
      rw [hy0] at hcurve
      have h2_dvd_x3 : (2 : ℤ) ∣ x.num ^ 3 := by
        have h2Z : (2 : ℤ) ∣ (d : ℤ) := Int.ofNat_dvd.mpr h2_dvd_Q
        have hsum : x.num ^ 3 = -(A * x.num * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 6) := by linarith
        rw [hsum]
        exact dvd_neg.mpr (dvd_add
          (dvd_mul_of_dvd_right (dvd_pow h2Z (by norm_num)) _)
          (dvd_mul_of_dvd_right (dvd_pow h2Z (by norm_num)) _))
      have h2_dvd_x : (2 : ℤ) ∣ x.num :=
        (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2_dvd_x3
      exact (Nat.prime_iff_prime_int.mp Nat.prime_two).not_isUnit
        (hcop_x.isUnit_of_dvd' h2_dvd_x (Int.ofNat_dvd.mpr h2_dvd_Q))
    have hy_ne0 : y ≠ 0 := fun hy0 ↦ hy_num_ne0 (by simp [hy0])
    obtain ⟨hns₂, h2Q⟩ := short_two_nsmul_coords A B hns hy_ne0
    rw [h2Q]
    set x₂ : ℚ := ((x ^ 2 - (A : ℚ)) ^ 2 - 8 * (B : ℚ) * x) / (4 * y ^ 2)
    set y₂ : ℚ := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.addY x x y
      ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.slope x x y y)
    obtain ⟨_, hx₂d_eq, _, _, _, _⟩ := short_point_den_structure A B hns₂
    set d₂ : ℕ := y₂.den / x₂.den
    change d₂ = 2 * y.num.natAbs * d
    set Φ : ℤ := (x.num ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * x.num * (d : ℤ) ^ 6
    set D : ℤ := 2 * y.num * (d : ℤ)
    have hcop_Φ_D : IsCoprime Φ D :=
      short_doubling_coprime_of_bad_primes_dvd A B x.num y.num d hcop_x hcurve hbad
    have hcop_Φ_D2 : IsCoprime Φ (D ^ 2) := hcop_Φ_D.pow_right
    have hD_ne0 : (D : ℚ) ≠ 0 := by
      dsimp [D]; push_cast
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hy_num_ne0))
        (Nat.cast_ne_zero.mpr hd_pos.ne')
    have hx₂_frac : x₂ = (Φ : ℚ) / ((D : ℚ) ^ 2) := by
      have hx_eq : x = (x.num : ℚ) / ((d : ℚ) ^ 2) := by
        calc x = (x.num : ℚ) / (x.den : ℚ) := x.num_div_den.symm
          _ = (x.num : ℚ) / ((d : ℚ) ^ 2) := by rw [hxd_eq]; push_cast; rfl
      have hy_eq : y = (y.num : ℚ) / ((d : ℚ) ^ 3) := by
        calc y = (y.num : ℚ) / (y.den : ℚ) := y.num_div_den.symm
          _ = (y.num : ℚ) / ((d : ℚ) ^ 3) := by rw [hyd_eq]; push_cast; rfl
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hynum_ne : (y.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy_num_ne0
      dsimp only [x₂]
      rw [hx_eq, hy_eq]
      dsimp only [Φ, D]
      push_cast
      field_simp [hd_ne, hynum_ne]
      ring
    have hx₂_cross : x₂.num * D ^ 2 = Φ * (x₂.den : ℤ) := by
      have hx₂d_ne : (x₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₂.den_nz
      have hq : (x₂.num : ℚ) / (x₂.den : ℚ) = (Φ : ℚ) / ((D : ℚ) ^ 2) :=
        x₂.num_div_den.trans hx₂_frac
      have hmul : (x₂.num : ℚ) * ((D : ℚ) ^ 2) = (Φ : ℚ) * (x₂.den : ℚ) :=
        (div_eq_div_iff hx₂d_ne (pow_ne_zero 2 hD_ne0)).mp hq
      exact_mod_cast hmul
    have hx2d_dvd_D2 : (x₂.den : ℤ) ∣ D ^ 2 :=
      (rat_num_den_isCoprime x₂).symm.dvd_of_dvd_mul_left ⟨Φ, by linarith⟩
    have hD2_dvd_x2d : D ^ 2 ∣ (x₂.den : ℤ) :=
      hcop_Φ_D2.symm.dvd_of_dvd_mul_left ⟨x₂.num, by linarith⟩
    set m : ℕ := 2 * y.num.natAbs * d
    have hD_natAbs : D.natAbs = m := by
      dsimp [D, m]
      simp [Int.natAbs_mul]
    have hD2_nat : D ^ 2 = ((m ^ 2 : ℕ) : ℤ) := by
      rw [← Int.natAbs_sq, hD_natAbs]
      push_cast
      rfl
    rw [hD2_nat] at hx2d_dvd_D2 hD2_dvd_x2d
    have hnat1 : d₂ ^ 2 ∣ m ^ 2 := by
      have h : x₂.den ∣ m ^ 2 := Int.ofNat_dvd.mp hx2d_dvd_D2
      rwa [hx₂d_eq] at h
    have hnat2 : m ^ 2 ∣ d₂ ^ 2 := by
      have h : m ^ 2 ∣ x₂.den := Int.ofNat_dvd.mp hD2_dvd_x2d
      rwa [hx₂d_eq] at h
    have hsq_eq : d₂ ^ 2 = m ^ 2 := Nat.dvd_antisymm hnat1 hnat2
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq_eq

end ShortWeierstrassDenominators

end TruthMines.MultiplicativeBsdRegulator

end
