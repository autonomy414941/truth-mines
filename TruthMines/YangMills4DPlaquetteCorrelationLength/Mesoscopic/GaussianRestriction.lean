module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-!
# Restricting a Gaussian projection to a smaller covariance

If the covariance of a Gaussian linear image acts as the identity on
the range of a positive contraction Q, one can realize Q on the same
noise. The mean squared displacement in each row is bounded by the
diagonal covariance loss.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open Matrix
open scoped MatrixOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- For a positive contraction Q, the square root dominates Q.
The identity used here is 2(R − R²) = S(1 − Q)S + (1 − R)R(1 − R)
with R² = Q and S² = R. -/
private theorem root_diag (Q : Matrix ι ι ℝ) (hQ : Q.PosSemidef) (hI : (1 - Q).PosSemidef)
    (i : ι) : Q i i ≤ CFC.sqrt Q i i := by
  let R := CFC.sqrt Q
  let S := CFC.sqrt R
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)
  have hRR : R * R = Q := CFC.sqrt_mul_sqrt_self Q (Matrix.nonneg_iff_posSemidef.mpr hQ)
  have hSS : S * S = R := CFC.sqrt_mul_sqrt_self R (Matrix.nonneg_iff_posSemidef.mpr hR)
  have h := ((hI.conjTranspose_mul_mul_same S).add
    (hR.conjTranspose_mul_mul_same (1 - R))).diag_nonneg (i := i)
  have heq : Sᴴ * (1 - Q) * S + (1 - R)ᴴ * R * (1 - R) = R + R - (Q + Q) := by
    rw [hS.isHermitian.eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hR.isHermitian.eq, ← hRR, ← hSS]
    noncomm_ring
  rw [heq, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply] at h
  change Q i i ≤ R i i
  linarith only [h]

/-- The two factors have the same noise index. The first output identity
is the exact target covariance, including all off-diagonal entries. -/
theorem restrict_gram (V : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ)
    (hQ : Q.PosSemidef) (hI : (1 - Q).PosSemidef) (hPQ : (V * Vᴴ) * Q = Q) :
    ∃ W : Matrix ι κ ℝ, (∀ i j, ∑ k, W i k * W j k = Q i j) ∧
      ∀ i, ∑ k, (V i k - W i k) ^ 2 ≤ (V * Vᴴ) i i - Q i i := by
  let R := CFC.sqrt Q
  let P := V * Vᴴ
  let W := R * V
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have hRR : R * R = Q := CFC.sqrt_mul_sqrt_self Q (Matrix.nonneg_iff_posSemidef.mpr hQ)
  have hPR : P * R = R := by
    have hz : (P - 1) * R = 0 := by
      have he := Matrix.mul_conjTranspose_mul_self_eq_zero R (P - 1)
      rw [hR.isHermitian.eq, hRR, Matrix.sub_mul, Matrix.one_mul, show P * Q = Q from hPQ, sub_self] at he
      exact he.mp rfl
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hz
  have hVW : V * Wᴴ = R := by
    unfold W
    rw [Matrix.conjTranspose_mul, hR.isHermitian.eq, ← Matrix.mul_assoc]
    exact hPR
  have hWV : W * Vᴴ = R := by
    rw [← hR.isHermitian.eq, ← hVW, Matrix.conjTranspose_mul, conjTranspose_conjTranspose]
  have hWW : W * Wᴴ = Q := by
    change R * V * Wᴴ = Q
    rw [Matrix.mul_assoc, hVW, hRR]
  refine ⟨W, fun i j => ?_, fun i => ?_⟩
  · simpa only [mul_apply, conjTranspose_apply, star_trivial] using congrArg
      (fun A : Matrix ι ι ℝ => A i j) hWW
  · have herr : (V - W) * (V - W)ᴴ = (P - R) - (R - Q) := by
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hVW, hWV, hWW]
    have he : ∑ k, (V i k - W i k) ^ 2 = P i i - R i i - (R i i - Q i i) := by
      have h := congrArg (fun A : Matrix ι ι ℝ => A i i) herr
      simpa only [mul_apply, conjTranspose_apply, star_trivial, Matrix.sub_apply, sq] using h
    rw [he]
    have hi : Q i i ≤ R i i := root_diag Q hQ hI i
    change _ ≤ P i i - Q i i
    linarith only [hi]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
