module

public import Mathlib.Analysis.Matrix.Order
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.TileMaxwellComparison
import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.GaussianRestriction

/-!
# Surface error for a joint coupling to infinite-volume Maxwell curvature

We factor the exact Fourier covariance on every plaquette in the box.
The projection onto box coboundaries fixes its range, so the original
Gaussian noise suffices. The sum of squared row errors costs only the
Euler boundary deficit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open Matrix

variable {m : Fin 4 → ℕ}

theorem maxwell_entry_diag (p : BoxPlaquette m) : infMaxwellEntry p p = 1 / 2 := by
  rw [← infMaxwellBoxOp_entry, infMaxwellBoxOp_diag]

/-- The infinite Maxwell kernel restricted to a finite box. -/
def maxwellCovariance (m : Fin 4 → ℕ) : Matrix (BoxPlaquette m) (BoxPlaquette m) ℝ :=
  Matrix.of infMaxwellEntry

theorem maxwellCovariance_psd (m : Fin 4 → ℕ) : Matrix.PosSemidef (maxwellCovariance m) := by
  let Q : Matrix (BoxPlaquette m) (BoxPlaquette m) ℝ := Matrix.of infMaxwellEntry
  change Q.PosSemidef
  have hsym : Q.IsHermitian := by
    ext p q
    simp only [Q, conjTranspose_apply, of_apply, star_trivial, infMaxwellEntry]
    exact integral_congr_ae (Eventually.of_forall fun k => infMaxwellKernel_symm k q p)
  apply PosSemidef.of_dotProduct_mulVec_nonneg hsym
  intro v
  simp only [star_trivial]
  exact infMaxwellBoxOp_quad_nonneg v

theorem maxwellCovariance_compl_psd (m : Fin 4 → ℕ) :
    (1 - maxwellCovariance m).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_one.sub (maxwellCovariance_psd m).isHermitian)
  intro v
  rw [sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg]
  simp only [star_trivial]
  change (∑ i, v i * infMaxwellBoxOp m v i) ≤ ∑ i, v i * v i
  simp_rw [← sq]
  exact infMaxwellBoxOp_quad_le v

/-- The full plaquette covariance is realized with the original tile noise.
The loss is charged once across the tile, including its boundary. -/
theorem maxwell_rows {n : ℕ} (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n) :
    ∃ W : BoxPlaquette m → Fin (Fintype.card (BoxNonTreeLink m)) → ℝ,
      (∀ p q, ∑ k, W p k * W q k = infMaxwellEntry p q) ∧
      (∑ p, ∑ k, (boxImBasisVec hm k p - W p k) ^ 2) ≤ 16 * (n : ℝ) ^ 3 + 1 := by
  classical
  let Q : Matrix (BoxPlaquette m) (BoxPlaquette m) ℝ := Matrix.of infMaxwellEntry
  let V : Matrix (BoxPlaquette m) (Fin (Fintype.card (BoxNonTreeLink m))) ℝ :=
    Matrix.of (fun p k => boxImBasisVec hm k p)
  have hQ : Q.PosSemidef := maxwellCovariance_psd m
  have hI : (1 - Q).PosSemidef := maxwellCovariance_compl_psd m
  have hP : ∀ p q, (V * Vᴴ) p q = boxMaxwellProj hm (boxPlaqDelta q) p := by
    intro p q
    rw [boxMaxwellProj_entry, mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [conjTranspose_apply, V, of_apply, star_trivial]
    exact mul_comm _ _
  have hPQ : (V * Vᴴ) * Q = Q := by
    ext p q
    have h := congrFun (boxMaxwellProj_infMaxwellBoxOp hm (boxPlaqDelta q)) p
    have e : infMaxwellBoxOp m (boxPlaqDelta q) = fun s => Q s q :=
      funext fun s => infMaxwellBoxOp_entry s q
    rw [e] at h
    rw [mul_apply]
    refine Eq.trans ?_ h
    simp only [hP, boxMaxwellProj_entry, Finset.sum_mul]
    unfold boxMaxwellProj
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  obtain ⟨W, hW, hd⟩ := restrict_gram V Q hQ hI hPQ
  refine ⟨W, hW, (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)).trans ?_⟩
  simp_rw [hP, show ∀ p, Q p p = 1 / 2 from maxwell_entry_diag]
  rw [Finset.sum_sub_distrib, boxMaxwellProj_trace hm, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_boxNonTreeLink_cast hm,
    show (Fintype.card (BoxPlaquette m) : ℝ) * (1 / 2) =
      (Fintype.card (BoxPlaquette m) : ℝ) / 2 by ring]
  exact boxEuler_boundary_deficit_le hm hm_le

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
