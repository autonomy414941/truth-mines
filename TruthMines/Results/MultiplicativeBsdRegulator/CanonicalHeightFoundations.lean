module

public import TruthMines.Results.MultiplicativeBsdRegulator.Statement.Defs
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.CanonicalHeight
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.VariableChange
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Néron–Tate Heights, Positive Definiteness, and Variable-Change Invariance

The rational specializations of the shared Core canonical-height, pairing, Gram-matrix,
and transport theorems on elliptic curves `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`):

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

The public rational theorem statements and simplification rules retain their existing
vocabulary, whose definitions are the same as the Core definitions over ℚ.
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
open TruthMines.Core.NumberTheory.EllipticArithmetic (variableChangePointEquiv)

namespace TruthMines.Results.MultiplicativeBsdRegulator

/-! ## Section 1: Canonical Néron–Tate Height, Bilinear Pairing, and BSD Regulator -/

section NeronTateHeightAndRegulator


@[simp]
theorem naiveHeight_zero_point (W : WeierstrassCurve ℚ) :
    Point.naiveHeight (0 : W.toAffine.Point) = 0 :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.nf_naiveHeight_zero_point W

theorem naiveHeight_nonneg_point (W : WeierstrassCurve ℚ) (P : W.toAffine.Point) :
    0 ≤ Point.naiveHeight P :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.nf_naiveHeight_nonneg_point W P

theorem naiveHeight_some_point (W : WeierstrassCurve ℚ) {x y : ℚ}
    (h : W.toAffine.Nonsingular x y) :
    Point.naiveHeight (Point.some x y h) = Real.log (max x.num.natAbs x.den : ℕ) := by
  rw [Point.naiveHeight_eq_logHeight, Point.xRep_some,
    ← Height.logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]

theorem tendsto_neronTateHeight (W : WeierstrassCurve ℚ) [W.IsElliptic] (P : W.toAffine.Point) :
    Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * Point.naiveHeight ((2 ^ n) • P))
      atTop (𝓝 (neronTateHeight W P)) :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.tendsto_numberFieldNeronTateHeight W P

@[simp]
theorem neronTateHeight_zero (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    neronTateHeight W 0 = 0 :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTateHeight_zero W

theorem neronTateHeight_nonneg (W : WeierstrassCurve ℚ) [W.IsElliptic] (P : W.toAffine.Point) :
    0 ≤ neronTateHeight W P :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTateHeight_nonneg W P

theorem neronTateHeight_parallelogram (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P Q : W.toAffine.Point) :
    neronTateHeight W (P + Q) + neronTateHeight W (P - Q) =
      2 * (neronTateHeight W P + neronTateHeight W Q) :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTateHeight_parallelogram W P Q

theorem neronTateHeight_zsmul (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : W.toAffine.Point) (n : ℤ) :
    neronTateHeight W (n • P) = (n : ℝ) ^ 2 * neronTateHeight W P :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTateHeight_zsmul W n P

theorem neronTateHeight_nsmul (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : W.toAffine.Point) (n : ℕ) :
    neronTateHeight W (n • P) = (n : ℝ) ^ 2 * neronTateHeight W P :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTateHeight_nsmul W n P

theorem exists_naiveHeight_sub_two_neronTateHeight_le (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ c : ℝ, 0 < c ∧ ∀ P : W.toAffine.Point,
      |Point.naiveHeight P - 2 * neronTateHeight W P| ≤ c := by
  obtain ⟨B, hB, hbound⟩ :=
    TruthMines.Core.NumberTheory.EllipticArithmetic.exists_naiveHeight_sub_two_numberFieldNeronTateHeight_le W
  exact ⟨B + 1, by linarith, fun P ↦ (hbound P).trans (by linarith)⟩

theorem neronTatePairing_comm (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P Q : W.toAffine.Point) :
    neronTatePairing W P Q = neronTatePairing W Q P :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTatePairing_comm W P Q

@[simp]
theorem neronTatePairing_self (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : W.toAffine.Point) :
    neronTatePairing W P P = 2 * neronTateHeight W P :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTatePairing_self W P

@[simp]
theorem neronTatePairing_zero_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (Q : W.toAffine.Point) :
    neronTatePairing W 0 Q = 0 :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTatePairing_zero_left W Q

theorem neronTatePairing_add_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P₁ P₂ Q : W.toAffine.Point) :
    neronTatePairing W (P₁ + P₂) Q =
      neronTatePairing W P₁ Q + neronTatePairing W P₂ Q :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTatePairing_add_left W P₁ P₂ Q

@[simp]
theorem neronTatePairing_neg_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P Q : W.toAffine.Point) :
    neronTatePairing W (-P) Q = -neronTatePairing W P Q :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTatePairing_neg_left W P Q

theorem neronTatePairing_nsmul_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (n : ℕ) (P Q : W.toAffine.Point) :
    neronTatePairing W (n • P) Q = (n : ℝ) * neronTatePairing W P Q :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTatePairing_nsmul_left W n P Q

theorem neronTatePairing_zsmul_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (n : ℤ) (P Q : W.toAffine.Point) :
    neronTatePairing W (n • P) Q = (n : ℝ) * neronTatePairing W P Q :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTatePairing_zsmul_left W n P Q

theorem neronTatePairing_zsmul_right (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (n : ℤ) (P Q : W.toAffine.Point) :
    neronTatePairing W P (n • Q) = (n : ℝ) * neronTatePairing W P Q :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTatePairing_zsmul_right W n P Q

theorem neronTatePairing_sum_left {ι : Type*} (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (s : Finset ι) (f : ι → W.toAffine.Point) (Q : W.toAffine.Point) :
    neronTatePairing W (∑ i ∈ s, f i) Q = ∑ i ∈ s, neronTatePairing W (f i) Q :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTatePairing_sum_left W s f Q

theorem neronTatePairing_sum_right {ι : Type*} (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : W.toAffine.Point) (s : Finset ι) (g : ι → W.toAffine.Point) :
    neronTatePairing W P (∑ j ∈ s, g j) = ∑ j ∈ s, neronTatePairing W P (g j) :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTatePairing_sum_right W P s g

theorem bsdHeightMatrix_isSymm (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) :
    (bsdHeightMatrix W P).IsSymm :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldBsdHeightMatrix_isSymm W P

theorem bsdHeightMatrix_isHermitian (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) :
    (bsdHeightMatrix W P).IsHermitian :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldBsdHeightMatrix_isHermitian W P

theorem bsdHeightMatrix_quad_zsmul (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) (c : Fin r → ℤ) :
    (fun i ↦ (c i : ℝ)) ⬝ᵥ bsdHeightMatrix W P *ᵥ (fun i ↦ (c i : ℝ)) =
      2 * neronTateHeight W (∑ i : Fin r, c i • P i) :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldBsdHeightMatrix_quad_zsmul W P c

theorem bsdHeightMatrix_quad_nonneg (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) (v : Fin r → ℝ) :
    0 ≤ v ⬝ᵥ bsdHeightMatrix W P *ᵥ v :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldBsdHeightMatrix_quad_nonneg W P v

/-- **Néron–Tate Positive Definiteness**: for any `ℤ`-linearly independent tuple
`P : Fin r → W.toAffine.Point`, the Birch–Swinnerton-Dyer height matrix `bsdHeightMatrix W P`
is strictly positive definite over `ℝ`. -/
theorem bsdHeightMatrix_posDef (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    (bsdHeightMatrix W P).PosDef :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldBsdHeightMatrix_posDef W hP

/-- **Non-Vanishing and Strict Positivity of the BSD Regulator**: for any `ℤ`-linearly independent
tuple `P : Fin r → W.toAffine.Point`, `0 < bsdRegulator W P`. -/
theorem bsdRegulator_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    0 < bsdRegulator W P :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldBsdRegulator_pos W hP

/-! ## Section 2: `VariableChange` Invariance and Single-Entry Cofactor Perturbation -/

/-- The canonical Néron–Tate height is strictly invariant under every rational Weierstrass
`VariableChange ℚ`. -/
theorem neronTateHeight_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ)
    [W.IsElliptic] [hCW : (C • W).IsElliptic] (P' : (C • W).toAffine.Point) :
    neronTateHeight W (variableChangePointEquiv C W P') =
      neronTateHeight (C • W) P' :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTateHeight_variableChange C W P'

theorem neronTatePairing_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ)
    [W.IsElliptic] [(C • W).IsElliptic] (P' Q' : (C • W).toAffine.Point) :
    neronTatePairing W (variableChangePointEquiv C W P') (variableChangePointEquiv C W Q') =
      neronTatePairing (C • W) P' Q' :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldNeronTatePairing_variableChange C W P' Q'

theorem bsdHeightMatrix_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ)
    [W.IsElliptic] [(C • W).IsElliptic] {r : ℕ} (P' : Fin r → (C • W).toAffine.Point) :
    bsdHeightMatrix W (fun i ↦ variableChangePointEquiv C W (P' i)) =
      bsdHeightMatrix (C • W) P' :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldBsdHeightMatrix_variableChange C W P'

theorem bsdRegulator_variableChange (C : VariableChange ℚ) (W : WeierstrassCurve ℚ)
    [W.IsElliptic] [(C • W).IsElliptic] {r : ℕ} (P' : Fin r → (C • W).toAffine.Point) :
    bsdRegulator W (fun i ↦ variableChangePointEquiv C W (P' i)) =
      bsdRegulator (C • W) P' :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.numberFieldBsdRegulator_variableChange C W P'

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
