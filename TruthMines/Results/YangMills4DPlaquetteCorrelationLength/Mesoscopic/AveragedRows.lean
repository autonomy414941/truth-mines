module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.GaussianLaw
import Mathlib.Tactic.NoncommRing

/-!
# A summability bound independent of block geometry

The scaled Gaussian energy is quadratic in the free curvature, so
the row sum of its covariance involves the diagonal of Q². On a
finite window the Maxwell covariance satisfies 0 ≤ Q ≤ 1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open Matrix
open scoped MatrixOrder

variable {b : Fin 4 → ℕ}

/-- Squaring a positive contraction decreases its diagonal. -/
private theorem row_square (p : BoxPlaquette b) :
    (∑ q, infMaxwellEntry p q ^ 2) ≤ 1 / 2 := by
  let Q := maxwellCovariance b
  let S := CFC.sqrt Q
  have hq : Q.PosSemidef := maxwellCovariance_psd b
  have hs : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have hss : S * S = Q := CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hq)
  have hd : (1 - Q).PosSemidef := maxwellCovariance_compl_psd b
  have he : Sᴴ * (1 - Q) * S = Q - Q * Qᴴ := by
    rw [hs.isHermitian.eq, hq.isHermitian.eq, ← hss]
    noncomm_ring
  have h := (hd.conjTranspose_mul_mul_same S).diag_nonneg (i := p)
  rw [he, Matrix.sub_apply, sub_nonneg] at h
  refine le_trans ?_ ((h : (Q * Qᴴ) p p ≤ infMaxwellEntry p p).trans_eq (maxwell_entry_diag p))
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, sq, Q,
    maxwellCovariance, of_apply, le_refl]

/-- A distinct list can be estimated by the full row, regardless of
the distance between its entries. -/
theorem row_sum {m : ℕ} (p : Fin m → BoxPlaquette b) (hp : Function.Injective p)
    (q : BoxPlaquette b) : (∑ i, infMaxwellEntry q (p i) ^ 2) ≤ 1 / 2 := by
  let e : Fin m ↪ BoxPlaquette b := ⟨p, hp⟩
  let f := fun u => infMaxwellEntry q u ^ 2
  change (∑ i, f (e i)) ≤ _
  rw [← Finset.sum_map (Finset.univ : Finset (Fin m)) e f]
  exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans (row_square q)

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
