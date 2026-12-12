import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Signed-Row Coarea Reflection, Plücker-Gram Determinant Ceiling, and the Skew-Conference SDP Gap

Pure-kernel foundations for **Gromov's Filling Area Conjecture** (Gromov 1983) along the
Kuratowski antipodal distance-coordinate and diagonal-SDP coarea paradigm of Ivanov-Katz (2004),
Chen-Li-Zhong (`arXiv:2609.08251`), Tang (`hexagon:2611.00218v2`), and Elliott
(`hexagon:2611.01488v1`).

## Main pure-kernel results

1. **Planar Plücker Syzygy & Lagrange-Cauchy Identity** (`twoDimPluckerSyzygy`,
   `planarDetSq_add_dotSq`): exact rank-two quadratic determinant syzygy satisfied by all
   two-dimensional Riemannian surface tangent planes.
2. **All-Pair Rank-Two Gram Frobenius Determinant Ceiling**
   (`twoDimGramDeterminantFrobeniusIdentity`, `twoDimGramDeterminantFrobeniusCeiling`):
   for every `n : ℕ` and every `v : Fin n → ℝ × ℝ`,
   `(∑ i, planarNormSq (v i)) ^ 2 - 2 * ∑ i, ∑ j, (planarDet (v i) (v j)) ^ 2`
   equals the explicit sum of two squares
   `(∑ i, ((v i).1 ^ 2 - (v i).2 ^ 2)) ^ 2 + 4 * (∑ i, (v i).1 * (v i).2) ^ 2 ≥ 0`.
   Consequently, on unit-disk tuples `2 * ∑ i, ∑ j, det(v_i, v_j)² ≤ n²`.
3. **Elliott's Signed-Row Coarea Reflection Bound** (`elliottSignedRowReflectionBound`):
   any upper bound `B` on `∑ i, ∑ j, u_i W_{ij} w_j` over unit-disk coordinate pairs `(u, w)`
   automatically bounds `(∑ i, |∑ j, W_{ij} det(v_i, v_j)|) / 2 ≤ B`, enabling nonorientable
   mod-two winding coarea bounds without differential-form closedness.
4. **Real Block-PSD Diagonal-SDP Comass Bound, Two/Three-Pair Exactness, & Skew-Conference SDP Value**
   (`abs_skewDetForm_le_trace_half`, `signedRowHalfSum_le_trace_half`,
   `twoPairSdpExactCoincidence`, `threePairUnitCirculantSdpExactCoincidence`,
   `skewConferenceHermitianDiagDominant`, `skewConferenceSdpTraceLowerBound`):
   exact diagonal-SDP norm `n √(n - 1) / 2` for every skew-conference matrix of order `n`.
5. **Strict Four-Pair & Higher-Order Skew-Conference SDP Relaxation Gap**
   (`fourPairConferenceDiscUpperBound`, `fourPairConferenceDiscExactAttainment`,
   `fourPairConferenceStrictSdpGap`, `embeddedFourPairStrictSdpGap`):
   for the four-pair skew-conference matrix `W` (`W² = -3 I`), the planar disk comass is
   identically `3`, strictly smaller than its minimal diagonal-SDP bound `2 √3 ≈ 3.4641`,
   and block embedding extends this strict relaxation gap to every order `n ≥ 4`.
-/

set_option autoImplicit false

namespace TruthMines.GromovFillingAreaConjecture

open scoped BigOperators

noncomputable section

/-- Planar determinant `det(u, v) = u₁ v₂ - u₂ v₁`. -/
def planarDet (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- Planar Euclidean squared norm `‖u‖² = u₁² + u₂²`. -/
def planarNormSq (u : ℝ × ℝ) : ℝ :=
  u.1 ^ 2 + u.2 ^ 2

/-- A tuple of `n` planar vectors lying in the closed unit disk. -/
def IsUnitDiskTuple {n : ℕ} (v : Fin n → ℝ × ℝ) : Prop :=
  ∀ i : Fin n, planarNormSq (v i) ≤ 1

/-- A tuple of `n` planar vectors lying on the unit circle. -/
def IsUnitCircleTuple {n : ℕ} (v : Fin n → ℝ × ℝ) : Prop :=
  ∀ i : Fin n, planarNormSq (v i) = 1

/-- Componentwise unit-disk condition for coordinate vectors `x, y : Fin n → ℝ`. -/
def IsCoordUnitDiskPair {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, x i ^ 2 + y i ^ 2 ≤ 1

/-- Bilinear pairing `∑ i, ∑ j, x_i W_{ij} y_j`. -/
def bilinearPairing {n : ℕ} (W : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * W i j * y j

/-- Antisymmetrized determinant form `(1 / 2) ∑ i, ∑ j, W_{ij} det(v_i, v_j)`. -/
def skewDetForm {n : ℕ} (W : Fin n → Fin n → ℝ) (v : Fin n → ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, W i j * planarDet (v i) (v j)

/-- Rowwise Jacobian sum `∑ j, W_{ij} det(v_i, v_j)` used in signed coarea. -/
def rowDetSum {n : ℕ} (W : Fin n → Fin n → ℝ) (v : Fin n → ℝ × ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, W i j * planarDet (v i) (v j)

/-- Skew-symmetry `W_{ji} = -W_{ij}`. -/
def IsSkewSymmetricMatrix {n : ℕ} (W : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, W j i = -W i j

/-- Real quadratic form formulation of Hermitian positivity `D + i W ⪰ 0`:
`2 ∑ i, ∑ j, x_i W_{ij} y_j ≤ ∑ i, D_i (x_i² + y_i²)` for all real vectors `x, y`. -/
def IsHermitianDiagDominant {n : ℕ} (D : Fin n → ℝ) (W : Fin n → Fin n → ℝ) : Prop :=
  ∀ x y : Fin n → ℝ,
    2 * bilinearPairing W x y ≤ ∑ i : Fin n, D i * (x i ^ 2 + y i ^ 2)

theorem planarNormSq_nonneg (u : ℝ × ℝ) : 0 ≤ planarNormSq u := by
  unfold planarNormSq
  positivity

theorem planarDet_antisymm (u v : ℝ × ℝ) : planarDet v u = -planarDet u v := by
  unfold planarDet
  ring

theorem planarDet_self (u : ℝ × ℝ) : planarDet u u = 0 := by
  unfold planarDet
  ring

theorem isSkewSymmetric_diag_zero {n : ℕ} {W : Fin n → Fin n → ℝ}
    (hW : IsSkewSymmetricMatrix W) (i : Fin n) : W i i = 0 := by
  have h := hW i i
  linarith

/-- Exact three-term Grassmann-Plücker syzygy for four planar vectors. -/
theorem twoDimPluckerSyzygy (a b c d : ℝ × ℝ) :
    planarDet a b * planarDet c d - planarDet a c * planarDet b d +
      planarDet a d * planarDet b c = 0 := by
  unfold planarDet
  ring

/-- Exact Lagrange-Cauchy two-square identity in `ℝ²`. -/
theorem planarDetSq_add_dotSq (u v : ℝ × ℝ) :
    (planarDet u v) ^ 2 + (u.1 * v.1 + u.2 * v.2) ^ 2 = planarNormSq u * planarNormSq v := by
  unfold planarDet planarNormSq
  ring

/-- Unit-disk vectors have pairwise determinant at most `1` in absolute value. -/
theorem abs_planarDet_le_one_of_unitDisk {u v : ℝ × ℝ}
    (hu : planarNormSq u ≤ 1) (hv : planarNormSq v ≤ 1) :
    |planarDet u v| ≤ 1 := by
  have hnu : 0 ≤ planarNormSq u := planarNormSq_nonneg u
  have hnv : 0 ≤ planarNormSq v := planarNormSq_nonneg v
  have hlag := planarDetSq_add_dotSq u v
  have hdot : 0 ≤ (u.1 * v.1 + u.2 * v.2) ^ 2 := sq_nonneg _
  have hsq : (planarDet u v) ^ 2 ≤ 1 ^ 2 := by
    nlinarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))

/-- Exact all-`n` sum-of-squares identity relating the squared trace of the `2 × 2` Gram matrix
to the Frobenius sum of squared pairwise determinants. -/
theorem twoDimGramDeterminantFrobeniusIdentity {n : ℕ} (v : Fin n → ℝ × ℝ) :
    (∑ i : Fin n, planarNormSq (v i)) ^ 2 -
      2 * (∑ i : Fin n, ∑ j : Fin n, (planarDet (v i) (v j)) ^ 2) =
    (∑ i : Fin n, ((v i).1 ^ 2 - (v i).2 ^ 2)) ^ 2 +
      4 * (∑ i : Fin n, (v i).1 * (v i).2) ^ 2 := by
  let Sxx : ℝ := ∑ i : Fin n, (v i).1 ^ 2
  let Syy : ℝ := ∑ i : Fin n, (v i).2 ^ 2
  let Sxy : ℝ := ∑ i : Fin n, (v i).1 * (v i).2
  have hnorm : (∑ i : Fin n, planarNormSq (v i)) = Sxx + Syy := by
    dsimp [planarNormSq, Sxx, Syy]
    rw [Finset.sum_add_distrib]
  have hdiff : (∑ i : Fin n, ((v i).1 ^ 2 - (v i).2 ^ 2)) = Sxx - Syy := by
    dsimp [Sxx, Syy]
    rw [Finset.sum_sub_distrib]
  have hdet :
      (∑ i : Fin n, ∑ j : Fin n, (planarDet (v i) (v j)) ^ 2) =
        2 * Sxx * Syy - 2 * Sxy ^ 2 := by
    have hexp :
        ∀ i : Fin n,
          (∑ j : Fin n, (planarDet (v i) (v j)) ^ 2) =
            (v i).1 ^ 2 * Syy + (v i).2 ^ 2 * Sxx - (2 * Sxy) * ((v i).1 * (v i).2) := by
      intro i
      have hpoint :
          ∀ j : Fin n,
            (planarDet (v i) (v j)) ^ 2 =
              (v i).1 ^ 2 * (v j).2 ^ 2 + (v i).2 ^ 2 * (v j).1 ^ 2 -
                (2 * ((v i).1 * (v i).2)) * ((v j).1 * (v j).2) := by
        intro j
        unfold planarDet
        ring
      simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp [Sxx, Syy, Sxy]
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    dsimp [Sxx, Syy, Sxy]
    ring
  rw [hnorm, hdiff, hdet]
  dsimp [Sxy]
  ring

/-- Universal rank-two Frobenius determinant ceiling on unit-disk tuples:
`2 ∑ i, ∑ j, det(v_i, v_j)² ≤ n²` (so `∑_{i < j} det(v_i, v_j)² ≤ n² / 4`). -/
theorem twoDimGramDeterminantFrobeniusCeiling {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsUnitDiskTuple v) :
    2 * (∑ i : Fin n, ∑ j : Fin n, (planarDet (v i) (v j)) ^ 2) ≤ (n : ℝ) ^ 2 := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, planarNormSq (v i) :=
    Finset.sum_nonneg (fun i _ => planarNormSq_nonneg (v i))
  have hsum_le : (∑ i : Fin n, planarNormSq (v i)) ≤ (n : ℝ) := by
    calc
      (∑ i : Fin n, planarNormSq (v i)) ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => hv i)
      _ = (n : ℝ) := by simp
  have hsq_le : (∑ i : Fin n, planarNormSq (v i)) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ hsum_nonneg hsum_le 2
  have hid := twoDimGramDeterminantFrobeniusIdentity v
  have hs1 : 0 ≤ (∑ i : Fin n, ((v i).1 ^ 2 - (v i).2 ^ 2)) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (∑ i : Fin n, (v i).1 * (v i).2) ^ 2 := sq_nonneg _
  linarith

/-- For skew-symmetric `W`, `skewDetForm W v` equals `bilinearPairing W x y`. -/
theorem skewDetForm_eq_bilinearPairing {n : ℕ} {W : Fin n → Fin n → ℝ}
    (hW : IsSkewSymmetricMatrix W) (v : Fin n → ℝ × ℝ) :
    skewDetForm W v = bilinearPairing W (fun i => (v i).1) (fun i => (v i).2) := by
  unfold skewDetForm bilinearPairing planarDet
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, W i j * ((v i).1 * (v j).2 - (v i).2 * (v j).1)) =
        (∑ i : Fin n, ∑ j : Fin n, (v i).1 * W i j * (v j).2) -
          (∑ i : Fin n, ∑ j : Fin n, (v i).2 * W i j * (v j).1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, (v i).2 * W i j * (v j).1) =
        -(∑ i : Fin n, ∑ j : Fin n, (v i).1 * W i j * (v j).2) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hW i j]
    ring
  rw [hsplit, hswap]
  ring

/-- Elliott's signed-row reflection lemma: a uniform bound `B` on `bilinearPairing W` over
unit-disk coordinate pairs implies `(∑ i, |rowDetSum W v i|) / 2 ≤ B` for every planar
unit-disk tuple `v`, enabling nonorientable coarea lower bounds. -/
theorem elliottSignedRowReflectionBound {n : ℕ} {W : Fin n → Fin n → ℝ}
    (hW : IsSkewSymmetricMatrix W) {B : ℝ}
    (hB : ∀ u w : Fin n → ℝ, IsCoordUnitDiskPair u w → bilinearPairing W u w ≤ B)
    (v : Fin n → ℝ × ℝ) (hv : IsUnitDiskTuple v) :
    (∑ i : Fin n, |rowDetSum W v i|) / 2 ≤ B := by
  classical
  let s : Fin n → ℝ := fun i => if 0 ≤ rowDetSum W v i then 1 else -1
  have hrow : ∀ i : Fin n, |rowDetSum W v i| = s i * rowDetSum W v i := by
    intro i
    dsimp [s]
    split_ifs with hi
    · simp [abs_of_nonneg hi]
    · simp [abs_of_neg (lt_of_not_ge hi)]
  have hsq : ∀ i : Fin n, s i ^ 2 = 1 := by
    intro i
    dsimp [s]
    split_ifs <;> norm_num
  have hd1 : IsCoordUnitDiskPair (fun i => s i * (v i).1) (fun i => (v i).2) := by
    intro i
    have hi := hv i
    unfold planarNormSq at hi
    calc
      (s i * (v i).1) ^ 2 + (v i).2 ^ 2 = s i ^ 2 * (v i).1 ^ 2 + (v i).2 ^ 2 := by ring
      _ = (v i).1 ^ 2 + (v i).2 ^ 2 := by rw [hsq i, one_mul]
      _ ≤ 1 := hi
  have hd2 : IsCoordUnitDiskPair (fun i => (v i).1) (fun i => s i * (v i).2) := by
    intro i
    have hi := hv i
    unfold planarNormSq at hi
    calc
      (v i).1 ^ 2 + (s i * (v i).2) ^ 2 = (v i).1 ^ 2 + s i ^ 2 * (v i).2 ^ 2 := by ring
      _ = (v i).1 ^ 2 + (v i).2 ^ 2 := by rw [hsq i, one_mul]
      _ ≤ 1 := hi
  have hb1 := hB _ _ hd1
  have hb2 := hB _ _ hd2
  have heq :
      (∑ i : Fin n, |rowDetSum W v i|) =
        bilinearPairing W (fun i => s i * (v i).1) (fun i => (v i).2) +
          bilinearPairing W (fun i => (v i).1) (fun i => s i * (v i).2) := by
    unfold bilinearPairing
    conv_rhs =>
      rhs
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hrow i]
    unfold rowDetSum planarDet
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hW i j]
    ring
  linarith

/-- Diagonal entries of any `IsHermitianDiagDominant` witness are nonnegative. -/
theorem diag_nonneg_of_hermitianDiagDominant {n : ℕ} {D : Fin n → ℝ} {W : Fin n → Fin n → ℝ}
    (hDW : IsHermitianDiagDominant D W) (k : Fin n) : 0 ≤ D k := by
  classical
  let e : Fin n → ℝ := fun i => if i = k then 1 else 0
  have h := hDW e (fun _ => 0)
  have hbil : bilinearPairing W e (fun _ => 0) = 0 := by
    unfold bilinearPairing
    simp
  have hrhs : (∑ i : Fin n, D i * (e i ^ 2 + (0 : ℝ) ^ 2)) = D k := by
    have hterm : ∀ i : Fin n, D i * (e i ^ 2 + (0 : ℝ) ^ 2) = if i = k then D k else 0 := by
      intro i
      dsimp [e]
      split_ifs with hik
      · subst hik; ring
      · ring
    simp_rw [hterm]
    simp
  linarith

/-- Tang-Elliott diagonal-SDP bound on `|bilinearPairing W x y|` over unit-disk coordinate pairs. -/
theorem abs_bilinearPairing_le_trace_half {n : ℕ} {D : Fin n → ℝ} {W : Fin n → Fin n → ℝ}
    (hDW : IsHermitianDiagDominant D W) {x y : Fin n → ℝ} (hxy : IsCoordUnitDiskPair x y) :
    |bilinearPairing W x y| ≤ (∑ i : Fin n, D i) / 2 := by
  have hsum_le : (∑ i : Fin n, D i * (x i ^ 2 + y i ^ 2)) ≤ ∑ i : Fin n, D i := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hDi : 0 ≤ D i := diag_nonneg_of_hermitianDiagDominant hDW i
    nlinarith [hxy i]
  have hpos : 2 * bilinearPairing W x y ≤ ∑ i : Fin n, D i :=
    le_trans (hDW x y) hsum_le
  have hneg_bil : bilinearPairing W (fun i => -x i) y = -bilinearPairing W x y := by
    unfold bilinearPairing
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hsum_neg_eq :
      (∑ i : Fin n, D i * ((-x i) ^ 2 + y i ^ 2)) = ∑ i : Fin n, D i * (x i ^ 2 + y i ^ 2) := by
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hneg : 2 * (-bilinearPairing W x y) ≤ ∑ i : Fin n, D i := by
    have h1 := hDW (fun i => -x i) y
    rw [hneg_bil, hsum_neg_eq] at h1
    exact le_trans h1 hsum_le
  rw [abs_le]
  constructor <;> linarith

/-- Diagonal-SDP bound on `|skewDetForm W v|` for all unit-disk tuples. -/
theorem abs_skewDetForm_le_trace_half {n : ℕ} {D : Fin n → ℝ} {W : Fin n → Fin n → ℝ}
    (hW : IsSkewSymmetricMatrix W) (hDW : IsHermitianDiagDominant D W)
    {v : Fin n → ℝ × ℝ} (hv : IsUnitDiskTuple v) :
    |skewDetForm W v| ≤ (∑ i : Fin n, D i) / 2 := by
  rw [skewDetForm_eq_bilinearPairing hW v]
  exact abs_bilinearPairing_le_trace_half hDW hv

/-- Diagonal-SDP bound combined with Elliott's signed-row reflection lemma. -/
theorem signedRowHalfSum_le_trace_half {n : ℕ} {D : Fin n → ℝ} {W : Fin n → Fin n → ℝ}
    (hW : IsSkewSymmetricMatrix W) (hDW : IsHermitianDiagDominant D W)
    {v : Fin n → ℝ × ℝ} (hv : IsUnitDiskTuple v) :
    (∑ i : Fin n, |rowDetSum W v i|) / 2 ≤ (∑ i : Fin n, D i) / 2 := by
  refine elliottSignedRowReflectionBound hW ?_ v hv
  intro u w huw
  exact le_trans (le_abs_self _) (abs_bilinearPairing_le_trace_half hDW huw)

/-- Exact coincidence of the planar disk comass and minimal diagonal-SDP bound at `n = 2`:
both equal `|W 0 1|`. -/
theorem twoPairSdpExactCoincidence (W : Fin 2 → Fin 2 → ℝ) (hW : IsSkewSymmetricMatrix W) :
    (∃ D : Fin 2 → ℝ, IsHermitianDiagDominant D W ∧ (∑ i : Fin 2, D i) / 2 = |W 0 1|) ∧
    (∃ v : Fin 2 → ℝ × ℝ, IsUnitCircleTuple v ∧ skewDetForm W v = |W 0 1|) := by
  have h00 : W 0 0 = 0 := isSkewSymmetric_diag_zero hW 0
  have h11 : W 1 1 = 0 := isSkewSymmetric_diag_zero hW 1
  have h10 : W 1 0 = -W 0 1 := hW 0 1
  refine ⟨⟨fun _ => |W 0 1|, ?_, ?_⟩, ?_⟩
  · intro x y
    unfold bilinearPairing
    simp only [Fin.sum_univ_two, h00, h11, h10]
    have h1 : x 0 * y 1 ≤ (x 0 ^ 2 + y 1 ^ 2) / 2 := by nlinarith [sq_nonneg (x 0 - y 1)]
    have h2 : -(x 0 * y 1) ≤ (x 0 ^ 2 + y 1 ^ 2) / 2 := by nlinarith [sq_nonneg (x 0 + y 1)]
    have h3 : x 1 * y 0 ≤ (x 1 ^ 2 + y 0 ^ 2) / 2 := by nlinarith [sq_nonneg (x 1 - y 0)]
    have h4 : -(x 1 * y 0) ≤ (x 1 ^ 2 + y 0 ^ 2) / 2 := by nlinarith [sq_nonneg (x 1 + y 0)]
    rcases le_total 0 (W 0 1) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      nlinarith
    · rw [abs_of_nonpos hneg]
      nlinarith
  · rw [Fin.sum_univ_two]
    ring
  · rcases le_total 0 (W 0 1) with hpos | hneg
    · let vPos : Fin 2 → ℝ × ℝ := fun i => if i = 0 then (1, 0) else (0, 1)
      refine ⟨vPos, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [vPos, planarNormSq]
      · unfold skewDetForm planarDet
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [vPos, h00, h11, h10, abs_of_nonneg hpos]
        ring
    · let vNeg : Fin 2 → ℝ × ℝ := fun i => if i = 0 then (1, 0) else (0, -1)
      refine ⟨vNeg, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [vNeg, planarNormSq]
      · unfold skewDetForm planarDet
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [vNeg, h00, h11, h10, abs_of_nonpos hneg]
        ring

/-- A skew-conference matrix of order `n`: skew-symmetric with `Wᵀ W = (n - 1) I`,
i.e., `∑ i, W_{ij} W_{ik} = (n - 1) δ_{jk}`. -/
def IsSkewConferenceMatrix {n : ℕ} (W : Fin n → Fin n → ℝ) : Prop :=
  IsSkewSymmetricMatrix W ∧
    ∀ j k : Fin n, (∑ i : Fin n, W i j * W i k) = if j = k then ((n : ℝ) - 1) else 0

/-- For every skew-conference matrix of order `n ≥ 2`, the uniform diagonal
`D_i = √(n - 1)` satisfies `IsHermitianDiagDominant D W` with half-trace `n √(n - 1) / 2`. -/
theorem skewConferenceHermitianDiagDominant {n : ℕ} (hn : 2 ≤ n)
    {W : Fin n → Fin n → ℝ} (hWC : IsSkewConferenceMatrix W) :
    IsHermitianDiagDominant (fun _ => Real.sqrt ((n : ℝ) - 1)) W := by
  intro x y
  let c : ℝ := Real.sqrt ((n : ℝ) - 1)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hn1
  have hc_sq : c ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (le_of_lt hn1)
  have hnormWy :
      (∑ i : Fin n, (∑ j : Fin n, W i j * y j) ^ 2) = ((n : ℝ) - 1) * ∑ j : Fin n, y j ^ 2 := by
    classical
    have hexp :
        ∀ i : Fin n,
          (∑ j : Fin n, W i j * y j) ^ 2 =
            ∑ j : Fin n, ∑ k : Fin n, y j * y k * (W i j * W i k) := by
      intro i
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc
      (∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, y j * y k * (W i j * W i k))
          = ∑ j : Fin n, ∑ k : Fin n, y j * y k * (∑ i : Fin n, W i j * W i k) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [← Finset.mul_sum]
      _ = ∑ j : Fin n, ((n : ℝ) - 1) * y j ^ 2 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            simp_rw [hWC.2 j]
            simp [mul_ite, sq]
            ring
      _ = ((n : ℝ) - 1) * ∑ j : Fin n, y j ^ 2 := by rw [← Finset.mul_sum]
  have hsos :
      0 ≤ ∑ i : Fin n, (c * x i - ∑ j : Fin n, W i j * y j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hexpand :
      (∑ i : Fin n, (c * x i - ∑ j : Fin n, W i j * y j) ^ 2) =
        c ^ 2 * (∑ i : Fin n, x i ^ 2) - 2 * c * bilinearPairing W x y +
          (∑ i : Fin n, (∑ j : Fin n, W i j * y j) ^ 2) := by
    unfold bilinearPairing
    have hpt :
        ∀ i : Fin n,
          (c * x i - ∑ j : Fin n, W i j * y j) ^ 2 =
            c ^ 2 * x i ^ 2 - 2 * c * (∑ j : Fin n, x i * W i j * y j) +
              (∑ j : Fin n, W i j * y j) ^ 2 := by
      intro i
      have hmul :
          x i * (∑ j : Fin n, W i j * y j) = ∑ j : Fin n, x i * W i j * y j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      calc
        (c * x i - ∑ j : Fin n, W i j * y j) ^ 2
            = c ^ 2 * x i ^ 2 - 2 * c * (x i * ∑ j : Fin n, W i j * y j) +
                (∑ j : Fin n, W i j * y j) ^ 2 := by ring
        _ = c ^ 2 * x i ^ 2 - 2 * c * (∑ j : Fin n, x i * W i j * y j) +
              (∑ j : Fin n, W i j * y j) ^ 2 := by rw [hmul]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand, hnormWy, ← hc_sq] at hsos
  have hdiv : 2 * bilinearPairing W x y ≤ c * ∑ i : Fin n, (x i ^ 2 + y i ^ 2) := by
    have hsum_xy :
        c ^ 2 * (∑ i : Fin n, x i ^ 2) + c ^ 2 * (∑ i : Fin n, y i ^ 2) =
          c * (c * ∑ i : Fin n, (x i ^ 2 + y i ^ 2)) := by
      rw [Finset.sum_add_distrib]
      ring
    nlinarith
  calc
    2 * bilinearPairing W x y ≤ c * ∑ i : Fin n, (x i ^ 2 + y i ^ 2) := hdiv
    _ = ∑ i : Fin n, c * (x i ^ 2 + y i ^ 2) := by rw [Finset.mul_sum]

/-- Converse universality: *every* diagonal witness `D` satisfying `IsHermitianDiagDominant D W`
for a skew-conference matrix of order `n ≥ 2` must have `(∑ i, D i) / 2 ≥ n √(n - 1) / 2`. -/
theorem skewConferenceSdpTraceLowerBound {n : ℕ} (hn : 2 ≤ n)
    {W : Fin n → Fin n → ℝ} (hWC : IsSkewConferenceMatrix W)
    {D : Fin n → ℝ} (hDW : IsHermitianDiagDominant D W) :
    (n : ℝ) * Real.sqrt ((n : ℝ) - 1) / 2 ≤ (∑ i : Fin n, D i) / 2 := by
  classical
  let c : ℝ := Real.sqrt ((n : ℝ) - 1)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hn1
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hc_sq : c ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (le_of_lt hn1)
  have hcol :
      ∀ k : Fin n,
        2 * c ≤ D k + (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, D i * W i k ^ 2 := by
    intro k
    let xk : Fin n → ℝ := fun i => W i k / c
    let yk : Fin n → ℝ := fun j => if j = k then 1 else 0
    have htest := hDW xk yk
    have hbil : bilinearPairing W xk yk = c := by
      unfold bilinearPairing
      have hinner : ∀ i : Fin n, (∑ j : Fin n, xk i * W i j * yk j) = W i k ^ 2 * c⁻¹ := by
        intro i
        have hpt :
            ∀ j : Fin n, xk i * W i j * yk j = if j = k then W i k ^ 2 * c⁻¹ else 0 := by
          intro j
          dsimp [xk, yk]
          rw [div_eq_mul_inv]
          split_ifs with hjk
          · subst hjk; ring
          · ring
        simp_rw [hpt]
        simp
      simp_rw [hinner, ← Finset.sum_mul]
      have hsumW : (∑ i : Fin n, W i k ^ 2) = (n : ℝ) - 1 := by
        have hk := hWC.2 k k
        simpa [sq] using hk
      rw [hsumW, ← hc_sq]
      field_simp [hc_ne]
    have hrhs :
        (∑ i : Fin n, D i * (xk i ^ 2 + yk i ^ 2)) =
          D k + (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, D i * W i k ^ 2 := by
      have hsplit :
          ∀ i : Fin n,
            D i * (xk i ^ 2 + yk i ^ 2) =
              D i * (W i k ^ 2 / ((n : ℝ) - 1)) + if i = k then D k else 0 := by
        intro i
        dsimp [xk, yk]
        rw [div_pow, hc_sq]
        split_ifs with hik
        · subst hik; ring
        · ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsec : (∑ i : Fin n, if i = k then D k else 0) = D k := by simp
      have hfst :
          (∑ i : Fin n, D i * (W i k ^ 2 / ((n : ℝ) - 1))) =
            (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, D i * W i k ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      linarith
    linarith
  have hsum_cols :
      (∑ k : Fin n, (2 * c)) ≤
        ∑ k : Fin n, (D k + (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, D i * W i k ^ 2) :=
    Finset.sum_le_sum (fun k _ => hcol k)
  have hlhs : (∑ _k : Fin n, (2 * c)) = 2 * (n : ℝ) * c := by
    simp
    ring
  have hrow_sq : ∀ i : Fin n, (∑ k : Fin n, W i k ^ 2) = (n : ℝ) - 1 := by
    intro i
    have hi := hWC.2 i i
    have hpt : ∀ k : Fin n, W i k ^ 2 = W k i * W k i := by
      intro k
      rw [hWC.1 i k]
      ring
    simp_rw [hpt]
    simpa using hi
  have hrhs_tot :
      (∑ k : Fin n, (D k + (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, D i * W i k ^ 2)) =
        2 * ∑ i : Fin n, D i := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have hinner :
        (∑ i : Fin n, ∑ k : Fin n, D i * W i k ^ 2) =
          ((n : ℝ) - 1) * ∑ i : Fin n, D i := by
      calc
        (∑ i : Fin n, ∑ k : Fin n, D i * W i k ^ 2)
            = ∑ i : Fin n, D i * (∑ k : Fin n, W i k ^ 2) := by
              refine Finset.sum_congr rfl (fun i _ => by rw [← Finset.mul_sum])
        _ = ∑ i : Fin n, D i * ((n : ℝ) - 1) := by
              refine Finset.sum_congr rfl (fun i _ => by rw [hrow_sq i])
        _ = ((n : ℝ) - 1) * ∑ i : Fin n, D i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hinner]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1
    field_simp [hn1_ne]
    ring
  linarith

/-- The four-pair skew-conference matrix `W` (`W² = -3 I`). -/
def fourPairConferenceMatrix (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) ∨ (i.val = 0 ∧ j.val = 3) ∨
          (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 1) then 1
  else -1

theorem fourPairConferenceIsSkewConference :
    IsSkewConferenceMatrix fourPairConferenceMatrix := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [fourPairConferenceMatrix]
  · intro j k
    fin_cases j <;> fin_cases k <;>
      simp [Fin.sum_univ_four, fourPairConferenceMatrix] <;> norm_num

/-- Every diagonal-SDP witness for `fourPairConferenceMatrix` has half-trace at least `2 √3`,
and `D_i = √3` achieves equality. -/
theorem fourPairConferenceSdpOptimalTraceHalf :
    (IsHermitianDiagDominant (fun _ => Real.sqrt 3) fourPairConferenceMatrix ∧
      (∑ _i : Fin 4, Real.sqrt 3) / 2 = 2 * Real.sqrt 3) ∧
    (∀ D : Fin 4 → ℝ, IsHermitianDiagDominant D fourPairConferenceMatrix →
      2 * Real.sqrt 3 ≤ (∑ i : Fin 4, D i) / 2) := by
  have h24 : 2 ≤ 4 := by omega
  have hcast : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h := skewConferenceHermitianDiagDominant h24 fourPairConferenceIsSkewConference
    rw [hcast] at h
    exact h
  · rw [Fin.sum_univ_four]
    ring
  · intro D hDW
    have h := skewConferenceSdpTraceLowerBound h24 fourPairConferenceIsSkewConference hDW
    rw [hcast] at h
    have hnum : ((4 : ℕ) : ℝ) * Real.sqrt 3 / 2 = 2 * Real.sqrt 3 := by
      norm_num
      ring
    linarith

/-- Explicit five-square + boundary-multiplier polynomial SOS identity on the closed unit disk
controlling the rotated four-pair conference determinant form. -/
theorem fourPairConferenceRotatedDiskSos {x y u w : ℝ}
    (hxy : x ^ 2 + y ^ 2 ≤ 1) (huw : u ^ 2 + w ^ 2 ≤ 1) :
    ((1 + x + u) ^ 2 + (y + w) ^ 2) ≤ (3 - (y - w + x * w - y * u)) ^ 2 := by
  have hid :
      (3 - (y - w + x * w - y * u)) ^ 2 - ((1 + x + u) ^ 2 + (y + w) ^ 2) =
        (7 / 4 : ℝ) * (-2 * x * u / 7 - 4 * x * w / 7 - 9 * x / 14 + 5 * u * y / 14 -
            9 * y * w / 14 - 4 * y / 7 + w + 13 / 14) ^ 2 +
        (5 / 14 : ℝ) * (x * u - 4 * x * w / 5 - 9 * x / 10 + u * y / 2 + y * w / 2 +
            3 * y / 5 - 1 / 10) ^ 2 +
        (29 / 20 : ℝ) * (x * w + 19 * x / 58 - 20 * u * y / 29 + 10 * u / 29 -
            10 * y * w / 29 + 19 * y / 58 - 39 / 58) ^ 2 +
        (347 / 464 : ℝ) * (181 * x / 347 + u * y - 362 * u / 347 - 15 * y * w / 347 -
            196 * y / 347 + 181 / 347) ^ 2 +
        (713 / 1388 : ℝ) * (-x / 2 + u + y * w + 3 * y / 2 - 1 / 2) ^ 2 +
        ((3 / 4 : ℝ) * u ^ 2 + (3 / 2 : ℝ) * (w + 11 / 12) ^ 2 + 95 / 96) *
          (1 - x ^ 2 - y ^ 2) +
        ((9 / 4 : ℝ) * (1 - x ^ 2 - y ^ 2) + 2 * x ^ 2 + (9 / 4 : ℝ) * (y - 1 / 2) ^ 2 + 7 / 16) *
          (1 - u ^ 2 - w ^ 2) := by
    ring
  have hm1 : 0 ≤ (3 / 4 : ℝ) * u ^ 2 + (3 / 2 : ℝ) * (w + 11 / 12) ^ 2 + 95 / 96 := by
    positivity
  have hm2 :
      0 ≤ (9 / 4 : ℝ) * (1 - x ^ 2 - y ^ 2) + 2 * x ^ 2 +
        (9 / 4 : ℝ) * (y - 1 / 2) ^ 2 + 7 / 16 := by
    have h1 : 0 ≤ 1 - x ^ 2 - y ^ 2 := by linarith
    positivity
  have hd1 : 0 ≤ 1 - x ^ 2 - y ^ 2 := by linarith
  have hd2 : 0 ≤ 1 - u ^ 2 - w ^ 2 := by linarith
  have hprod1 :
      0 ≤ ((3 / 4 : ℝ) * u ^ 2 + (3 / 2 : ℝ) * (w + 11 / 12) ^ 2 + 95 / 96) *
        (1 - x ^ 2 - y ^ 2) := mul_nonneg hm1 hd1
  have hprod2 :
      0 ≤ ((9 / 4 : ℝ) * (1 - x ^ 2 - y ^ 2) + 2 * x ^ 2 +
        (9 / 4 : ℝ) * (y - 1 / 2) ^ 2 + 7 / 16) * (1 - u ^ 2 - w ^ 2) := mul_nonneg hm2 hd2
  have hs1 : 0 ≤ (-2 * x * u / 7 - 4 * x * w / 7 - 9 * x / 14 + 5 * u * y / 14 -
      9 * y * w / 14 - 4 * y / 7 + w + 13 / 14) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (x * u - 4 * x * w / 5 - 9 * x / 10 + u * y / 2 + y * w / 2 +
      3 * y / 5 - 1 / 10) ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ (x * w + 19 * x / 58 - 20 * u * y / 29 + 10 * u / 29 -
      10 * y * w / 29 + 19 * y / 58 - 39 / 58) ^ 2 := sq_nonneg _
  have hs4 : 0 ≤ (181 * x / 347 + u * y - 362 * u / 347 - 15 * y * w / 347 -
      196 * y / 347 + 181 / 347) ^ 2 := sq_nonneg _
  have hs5 : 0 ≤ (-x / 2 + u + y * w + 3 * y / 2 - 1 / 2) ^ 2 := sq_nonneg _
  linarith

private lemma exists_unitCircle_ge_linear_on_unitDisk (a b : ℝ) (u : ℝ × ℝ)
    (hu : planarNormSq u ≤ 1) :
    ∃ u' : ℝ × ℝ, planarNormSq u' = 1 ∧ a * u.1 + b * u.2 ≤ a * u'.1 + b * u'.2 := by
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    refine ⟨(1, 0), ?_, ?_⟩
    · simp [planarNormSq]
    · simp [ha, hb]
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    refine ⟨(a / r, b / r), ?_, ?_⟩
    · unfold planarNormSq
      rw [div_pow, div_pow, ← add_div, ← hr_sq]
      exact div_self (pow_ne_zero 2 hr_ne)
    · have hval : a * (a / r) + b * (b / r) = r := by
        calc
          a * (a / r) + b * (b / r) = (a ^ 2 + b ^ 2) / r := by ring
          _ = r ^ 2 / r := by rw [hr_sq]
          _ = r := by field_simp [hr_ne]
      rw [hval]
      have hcs : (a * u.1 + b * u.2) ^ 2 ≤ r ^ 2 := by
        unfold planarNormSq at hu
        have hdiff : (a ^ 2 + b ^ 2) * (u.1 ^ 2 + u.2 ^ 2) - (a * u.1 + b * u.2) ^ 2 =
            (a * u.2 - b * u.1) ^ 2 := by ring
        nlinarith [sq_nonneg (a * u.2 - b * u.1)]
      exact (abs_le_of_sq_le_sq' hcs (le_of_lt hr_pos)).2

private lemma skewDetForm_fourPairConference_expand (v : Fin 4 → ℝ × ℝ) :
    skewDetForm fourPairConferenceMatrix v =
      planarDet (v 0) (v 1) + planarDet (v 0) (v 2) + planarDet (v 0) (v 3) +
        planarDet (v 1) (v 2) - planarDet (v 1) (v 3) + planarDet (v 2) (v 3) := by
  unfold skewDetForm
  simp only [Fin.sum_univ_four]
  norm_num [fourPairConferenceMatrix]
  rw [planarDet_antisymm (v 1) (v 0), planarDet_antisymm (v 2) (v 0),
      planarDet_antisymm (v 3) (v 0), planarDet_antisymm (v 2) (v 1),
      planarDet_antisymm (v 3) (v 1), planarDet_antisymm (v 3) (v 2)]
  ring

private lemma skewDetForm_fourPairConference_le_three {v : Fin 4 → ℝ × ℝ}
    (hv : IsUnitDiskTuple v) :
    skewDetForm fourPairConferenceMatrix v ≤ 3 := by
  rw [skewDetForm_fourPairConference_expand]
  let a : ℝ := -(v 0).2 + (v 2).2 - (v 3).2
  let b : ℝ := (v 0).1 - (v 2).1 + (v 3).1
  obtain ⟨u₁, hu₁_norm, hu₁_le⟩ := exists_unitCircle_ge_linear_on_unitDisk a b (v 1) (hv 1)
  have hlin :
      planarDet (v 0) (v 1) + planarDet (v 0) (v 2) + planarDet (v 0) (v 3) +
          planarDet (v 1) (v 2) - planarDet (v 1) (v 3) + planarDet (v 2) (v 3) ≤
        planarDet (v 0) u₁ + planarDet (v 0) (v 2) + planarDet (v 0) (v 3) +
          planarDet u₁ (v 2) - planarDet u₁ (v 3) + planarDet (v 2) (v 3) := by
    have hdiff :
        (planarDet (v 0) u₁ + planarDet u₁ (v 2) - planarDet u₁ (v 3)) -
          (planarDet (v 0) (v 1) + planarDet (v 1) (v 2) - planarDet (v 1) (v 3)) =
        (a * u₁.1 + b * u₁.2) - (a * (v 1).1 + b * (v 1).2) := by
      dsimp [planarDet, a, b]
      ring
    linarith
  let rot : ℝ × ℝ → ℝ × ℝ := fun w => (u₁.1 * w.1 + u₁.2 * w.2, u₁.1 * w.2 - u₁.2 * w.1)
  have hrot_det : ∀ w₁ w₂ : ℝ × ℝ, planarDet (rot w₁) (rot w₂) = planarDet w₁ w₂ := by
    intro w₁ w₂
    have hid : planarDet (rot w₁) (rot w₂) = planarNormSq u₁ * planarDet w₁ w₂ := by
      dsimp [rot, planarDet, planarNormSq]
      ring
    rw [hid, hu₁_norm, one_mul]
  have hrot_norm : ∀ w : ℝ × ℝ, planarNormSq (rot w) = planarNormSq w := by
    intro w
    have hid : planarNormSq (rot w) = planarNormSq u₁ * planarNormSq w := by
      dsimp [rot, planarNormSq]
      ring
    rw [hid, hu₁_norm, one_mul]
  have hrot_u₁ : rot u₁ = (1, 0) := by
    dsimp [rot]
    unfold planarNormSq at hu₁_norm
    ext
    · simpa [sq] using hu₁_norm
    · ring
  let w₀ := rot (v 0)
  let w₂ := rot (v 2)
  let w₃ := rot (v 3)
  have hw₀ : planarNormSq w₀ ≤ 1 := by rw [hrot_norm]; exact hv 0
  have hw₂ : planarNormSq w₂ ≤ 1 := by rw [hrot_norm]; exact hv 2
  have hw₃ : planarNormSq w₃ ≤ 1 := by rw [hrot_norm]; exact hv 3
  have hrot_eq :
      planarDet (v 0) u₁ + planarDet (v 0) (v 2) + planarDet (v 0) (v 3) +
          planarDet u₁ (v 2) - planarDet u₁ (v 3) + planarDet (v 2) (v 3) =
        planarDet w₀ ((1 + w₂.1 + w₃.1, w₂.2 + w₃.2)) +
          (w₂.2 - w₃.2 + w₂.1 * w₃.2 - w₂.2 * w₃.1) := by
    rw [← hrot_det (v 0) u₁, ← hrot_det (v 0) (v 2), ← hrot_det (v 0) (v 3),
        ← hrot_det u₁ (v 2), ← hrot_det u₁ (v 3), ← hrot_det (v 2) (v 3), hrot_u₁]
    dsimp [w₀, w₂, w₃, planarDet]
    ring
  let S : ℝ := w₂.2 - w₃.2 + w₂.1 * w₃.2 - w₂.2 * w₃.1
  let sumVec : ℝ × ℝ := (1 + w₂.1 + w₃.1, w₂.2 + w₃.2)
  have hS_le : S ≤ 3 := by
    have hy₂ : w₂.2 ≤ 1 := by
      unfold planarNormSq at hw₂
      nlinarith [sq_nonneg w₂.1, sq_nonneg (w₂.2 - 1)]
    have hy₃ : -w₃.2 ≤ 1 := by
      unfold planarNormSq at hw₃
      nlinarith [sq_nonneg w₃.1, sq_nonneg (w₃.2 + 1)]
    have hd₂₃ : planarDet w₂ w₃ ≤ 1 := (abs_le.mp (abs_planarDet_le_one_of_unitDisk hw₂ hw₃)).2
    unfold planarDet at hd₂₃
    dsimp [S]
    linarith
  have hsos := fourPairConferenceRotatedDiskSos
    (by simpa [planarNormSq] using hw₂) (by simpa [planarNormSq] using hw₃)
  have hdet_sq : (planarDet w₀ sumVec) ^ 2 ≤ (3 - S) ^ 2 := by
    have hlag := planarDetSq_add_dotSq w₀ sumVec
    have hns : planarNormSq sumVec ≤ (3 - S) ^ 2 := by
      simpa [planarNormSq, sumVec, S] using hsos
    have hns_nn : 0 ≤ planarNormSq sumVec := planarNormSq_nonneg sumVec
    nlinarith [sq_nonneg (w₀.1 * sumVec.1 + w₀.2 * sumVec.2)]
  have hdet_le : planarDet w₀ sumVec ≤ 3 - S :=
    (abs_le_of_sq_le_sq' hdet_sq (by linarith)).2
  linarith

/-- Sharp upper bound `|skewDetForm fourPairConferenceMatrix v| ≤ 3` on the planar unit disk. -/
theorem fourPairConferenceDiscUpperBound {v : Fin 4 → ℝ × ℝ}
    (hv : IsUnitDiskTuple v) :
    |skewDetForm fourPairConferenceMatrix v| ≤ 3 := by
  have hpos := skewDetForm_fourPairConference_le_three hv
  let vRefl : Fin 4 → ℝ × ℝ := fun i => ((v i).1, -(v i).2)
  have hvRefl : IsUnitDiskTuple vRefl := by
    intro i
    have hi := hv i
    unfold planarNormSq at hi ⊢
    dsimp [vRefl]
    linarith
  have hneg_eq : skewDetForm fourPairConferenceMatrix vRefl =
      -skewDetForm fourPairConferenceMatrix v := by
    unfold skewDetForm planarDet
    dsimp [vRefl]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have hneg := skewDetForm_fourPairConference_le_three hvRefl
  rw [hneg_eq] at hneg
  rw [abs_le]
  exact ⟨by linarith, hpos⟩

/-- Attainment of `3` on the unit circle for `fourPairConferenceMatrix`. -/
theorem fourPairConferenceDiscExactAttainment :
    ∃ v : Fin 4 → ℝ × ℝ,
      IsUnitCircleTuple v ∧ skewDetForm fourPairConferenceMatrix v = 3 := by
  let vAtt : Fin 4 → ℝ × ℝ := fun i => if i = 0 then (1, 0) else (0, 1)
  refine ⟨vAtt, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [vAtt, planarNormSq]
  · rw [skewDetForm_fourPairConference_expand]
    dsimp [vAtt, planarDet]
    norm_num

/-- Strict gap between the planar disk comass (`= 3`) and every diagonal-SDP upper bound
(`≥ 2 √3 ≈ 3.4641`) for the four-pair skew-conference matrix. -/
theorem fourPairConferenceStrictSdpGap :
    (∀ v : Fin 4 → ℝ × ℝ, IsUnitDiskTuple v →
      |skewDetForm fourPairConferenceMatrix v| ≤ 3) ∧
    3 < 2 * Real.sqrt 3 ∧
    (∀ D : Fin 4 → ℝ, IsHermitianDiagDominant D fourPairConferenceMatrix →
      2 * Real.sqrt 3 ≤ (∑ i : Fin 4, D i) / 2) := by
  refine ⟨fun v hv => fourPairConferenceDiscUpperBound hv, ?_,
    fourPairConferenceSdpOptimalTraceHalf.2⟩
  have hlt : (3 : ℝ) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-- Exact coincidence of the planar disk comass and minimal diagonal-SDP bound on the
three-pair unit circulant skew-symmetric matrix (`= 3 √3 / 2`). -/
def threePairUnitCirculant (i j : Fin 3) : ℝ :=
  if i = j then 0
  else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 0 ∧ j.val = 2) then 1
  else -1

theorem threePairUnitCirculantSdpExactCoincidence :
    (IsHermitianDiagDominant (fun _ => Real.sqrt 3) threePairUnitCirculant ∧
      (∑ _i : Fin 3, Real.sqrt 3) / 2 = 3 * Real.sqrt 3 / 2) ∧
    (∃ v : Fin 3 → ℝ × ℝ,
      IsUnitCircleTuple v ∧ skewDetForm threePairUnitCirculant v = 3 * Real.sqrt 3 / 2) := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y
    unfold bilinearPairing
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
        Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [threePairUnitCirculant]
    let c : ℝ := Real.sqrt 3
    have hc_pos : (0 : ℝ) < c := Real.sqrt_pos.mpr (by norm_num)
    have hsos :
        0 ≤ (c * x 0 - y 1 - y 2) ^ 2 + (c * x 1 + y 0 - y 2) ^ 2 +
            (c * x 2 + y 0 + y 1) ^ 2 + (y 0 - y 1 + y 2) ^ 2 +
            (c * y 0 + x 1 + x 2) ^ 2 + (c * y 1 - x 0 + x 2) ^ 2 +
            (c * y 2 - x 0 - x 1) ^ 2 + (x 0 - x 1 + x 2) ^ 2 := by
      positivity
    have hexp :
        (c * x 0 - y 1 - y 2) ^ 2 + (c * x 1 + y 0 - y 2) ^ 2 +
            (c * x 2 + y 0 + y 1) ^ 2 + (y 0 - y 1 + y 2) ^ 2 +
            (c * y 0 + x 1 + x 2) ^ 2 + (c * y 1 - x 0 + x 2) ^ 2 +
            (c * y 2 - x 0 - x 1) ^ 2 + (x 0 - x 1 + x 2) ^ 2 =
          (c ^ 2 + 3) * (x 0 ^ 2 + y 0 ^ 2 + x 1 ^ 2 + y 1 ^ 2 + x 2 ^ 2 + y 2 ^ 2) -
            4 * c * (x 0 * y 1 + x 0 * y 2 - x 1 * y 0 + x 1 * y 2 - x 2 * y 0 - x 2 * y 1) := by
      ring
    have hc2 : c ^ 2 = 3 := hs3_sq
    rw [hexp, hc2] at hsos
    have hdiv :
        2 * (x 0 * y 1 + x 0 * y 2 - x 1 * y 0 + x 1 * y 2 - x 2 * y 0 - x 2 * y 1) ≤
          c * (x 0 ^ 2 + y 0 ^ 2 + x 1 ^ 2 + y 1 ^ 2 + x 2 ^ 2 + y 2 ^ 2) := by
      nlinarith
    dsimp [c] at hdiv
    linarith
  · rw [Fin.sum_univ_three]
    ring
  · let vTri : Fin 3 → ℝ × ℝ := fun i =>
      if i = 0 then (1, 0)
      else if i = 1 then (1 / 2, Real.sqrt 3 / 2)
      else (-1 / 2, Real.sqrt 3 / 2)
    refine ⟨vTri, ?_, ?_⟩
    · intro i
      fin_cases i
      · simp [vTri, planarNormSq]
      · dsimp [vTri, planarNormSq]; norm_num; nlinarith [hs3_sq]
      · dsimp [vTri, planarNormSq]; norm_num; nlinarith [hs3_sq]
    · unfold skewDetForm planarDet
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp [vTri]
      norm_num [threePairUnitCirculant]
      ring

private lemma sum_fin_prefix_four_eq {n : ℕ} (hn : 4 ≤ n) (f : Fin n → ℝ)
    (hf : ∀ x : Fin n, ¬ (x.val < 4) → f x = 0) :
    (∑ x : Fin n, f x) = ∑ i : Fin 4, f ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ := by
  let emb : Fin 4 ↪ Fin n :=
    { toFun := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
      inj' := by
        intro a b h
        have hv : (⟨a.val, lt_of_lt_of_le a.isLt hn⟩ : Fin n).val =
            (⟨b.val, lt_of_lt_of_le b.isLt hn⟩ : Fin n).val :=
          congrArg Fin.val h
        exact Fin.ext hv }
  have hsub : (∑ x ∈ Finset.univ.map emb, f x) = ∑ x : Fin n, f x := by
    refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hf x ?_)
    intro hlt
    apply hx
    rw [Finset.mem_map]
    exact ⟨⟨x.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← hsub, Finset.sum_map]
  rfl

/-- Block embedding of `fourPairConferenceMatrix` into order `n ≥ 4`, proving that a strict
gap between the planar disk comass and the diagonal-SDP relaxation exists for every `n ≥ 4`. -/
theorem embeddedFourPairStrictSdpGap {n : ℕ} (hn : 4 ≤ n) :
    ∃ W : Fin n → Fin n → ℝ,
      IsSkewSymmetricMatrix W ∧
      (∀ v : Fin n → ℝ × ℝ, IsUnitDiskTuple v → |skewDetForm W v| ≤ 3) ∧
      (∀ D : Fin n → ℝ, IsHermitianDiagDominant D W →
        2 * Real.sqrt 3 ≤ (∑ i : Fin n, D i) / 2) := by
  let emb : Fin 4 → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
  let W : Fin n → Fin n → ℝ := fun i j =>
    if hi : i.val < 4 then
      if hj : j.val < 4 then
        fourPairConferenceMatrix ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else 0
    else 0
  refine ⟨W, ?_, ?_, ?_⟩
  · intro i j
    dsimp [W]
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · simp [hi, hj]
      exact fourPairConferenceIsSkewConference.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  · intro v hv
    let vSub : Fin 4 → ℝ × ℝ := fun i => v (emb i)
    have hvSub : IsUnitDiskTuple vSub := fun i => hv (emb i)
    have hform : skewDetForm W v = skewDetForm fourPairConferenceMatrix vSub := by
      unfold skewDetForm
      congr 1
      rw [sum_fin_prefix_four_eq hn]
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [sum_fin_prefix_four_eq hn]
        · refine Finset.sum_congr rfl (fun j _ => ?_)
          have hi : i.val < 4 := i.isLt
          have hj : j.val < 4 := j.isLt
          dsimp [W, vSub, emb]
          simp [hi, hj]
        · intro y hy
          have hi : i.val < 4 := i.isLt
          dsimp [W]
          simp [hi, hy]
      · intro x hx
        refine Finset.sum_eq_zero (fun y _ => ?_)
        dsimp [W]
        simp [hx]
    rw [hform]
    exact fourPairConferenceDiscUpperBound hvSub
  · intro D hDW
    let DSub : Fin 4 → ℝ := fun i => D (emb i)
    have hDWSub : IsHermitianDiagDominant DSub fourPairConferenceMatrix := by
      intro x y
      let xExt : Fin n → ℝ := fun i => if hi : i.val < 4 then x ⟨i.val, hi⟩ else 0
      let yExt : Fin n → ℝ := fun i => if hi : i.val < 4 then y ⟨i.val, hi⟩ else 0
      have htest := hDW xExt yExt
      have hbil : bilinearPairing W xExt yExt = bilinearPairing fourPairConferenceMatrix x y := by
        unfold bilinearPairing
        rw [sum_fin_prefix_four_eq hn]
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [sum_fin_prefix_four_eq hn]
          · refine Finset.sum_congr rfl (fun j _ => ?_)
            have hi : i.val < 4 := i.isLt
            have hj : j.val < 4 := j.isLt
            dsimp [W, xExt, yExt]
            simp [hi, hj]
          · intro b hb
            dsimp [W, yExt]
            simp [hb]
        · intro a ha
          refine Finset.sum_eq_zero (fun b _ => ?_)
          dsimp [W, xExt]
          simp [ha]
      have hrhs :
          (∑ i : Fin n, D i * (xExt i ^ 2 + yExt i ^ 2)) =
            ∑ i : Fin 4, DSub i * (x i ^ 2 + y i ^ 2) := by
        rw [sum_fin_prefix_four_eq hn]
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          have hi : i.val < 4 := i.isLt
          dsimp [xExt, yExt, DSub, emb]
          simp [hi]
        · intro a ha
          dsimp [xExt, yExt]
          simp [ha]
      linarith
    have hlow := fourPairConferenceSdpOptimalTraceHalf.2 DSub hDWSub
    have hsum_le : (∑ i : Fin 4, DSub i) ≤ ∑ i : Fin n, D i := by
      let f : Fin n → ℝ := fun a => if a.val < 4 then D a else 0
      have hfeq : (∑ a : Fin n, f a) = ∑ i : Fin 4, DSub i := by
        rw [sum_fin_prefix_four_eq hn f (fun a ha => by dsimp [f]; simp [ha])]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hi : i.val < 4 := i.isLt
        dsimp [f, DSub, emb]
        simp [hi]
      rw [← hfeq]
      refine Finset.sum_le_sum (fun a _ => ?_)
      dsimp [f]
      split_ifs
      · exact le_rfl
      · exact diag_nonneg_of_hermitianDiagDominant hDW a
    linarith

end

end TruthMines.GromovFillingAreaConjecture
