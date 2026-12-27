module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabExit
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonAdjacentTable
public import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Cubic endpoint cancellation on a non-positive transfer

A self-adjoint auxiliary operator need not have nonnegative spectrum.
The sufficient inequality here uses its three-step open chains and
the short cyclic mass. A variance estimate is unnecessary. The long
mass is required to dominate the squared norm of the cubed operator.
This holds for a Hilbert-Schmidt representation of the two tori.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SlabTriangle

open scoped InnerProductSpace
open WilsonShapeTwo WilsonSlabExit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {T : H →L[ℝ] H} {e : H} {z w δ : ℝ}

theorem norm_cube (ht : IsSelfAdjoint T) : ‖T‖^3 ≤ ‖T^3‖ := by
  rcases (norm_nonneg T).eq_or_lt with h | h
  · rw [← h, zero_pow (by decide)]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ h
  rw [← pow_succ, show (3:ℕ)+1 = 2^2 by decide, ← ht.norm_pow_two_pow,
    show (2:ℕ)^2 = 3+1 by decide, pow_succ]
  exact norm_mul_le _ _

omit [CompleteSpace H] in
theorem diagonal (T : H →L[ℝ] H) (v : H) :
    ⟪v,T v⟫_ℝ ≤ ‖T‖ * ⟪v,v⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq, sq, ← mul_assoc]
  rw [real_inner_comm]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm (T v) v).trans
    (mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg v))

/-- The raw open chains are expressed by inner products to avoid a
trace-class requirement on T itself. -/
def centered (z : ℝ) (T : H →L[ℝ] H) (e : H) : ℝ :=
  z - 3*⟪T e,T (T e)⟫_ℝ + 3*⟪e,T e⟫_ℝ * ⟪T e,T e⟫_ℝ - ⟪e,T e⟫_ℝ^3

def unsigned (z : ℝ) (T : H →L[ℝ] H) (e : H) : ℝ :=
  z + 3*⟪T e,T (T e)⟫_ℝ + 3*⟪e,T e⟫_ℝ * ⟪T e,T e⟫_ℝ + ⟪e,T e⟫_ℝ^3

/-- A sharp signed cubic comparison by completing a quadratic form.
No reflection positivity or spectral expansion is assumed. -/
theorem central_le (ht : IsSelfAdjoint T) (he : ‖e‖ = 1) (z : ℝ) :
    z - ‖T‖^3 ≤ centered z T e := by
  have hu : ⟪e,e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have ha : ⟪e,T e⟫_ℝ ≤ ‖T‖ := by simpa only [hu, mul_one] using diagonal T e
  have hs : ⟪e,T (T e)⟫_ℝ = ⟪T e,T e⟫_ℝ := (ht.isSymmetric e (T e)).symm
  have h := diagonal T (T e + ((‖T‖-⟪e,T e⟫_ℝ)/2) • e)
  simp only [map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, inner_smul_right, hs, hu, real_inner_comm e (T e)] at h
  unfold centered
  linarith only [h, pow_nonneg (sub_nonneg.mpr ha) 3]

omit [CompleteSpace H] in
theorem unsigned_le (he : ‖e‖ = 1) (ha : 0 ≤ ⟪e,T e⟫_ℝ) (z : ℝ) :
    unsigned z T e ≤ z + 7*‖T‖^3 := by
  have hu : ⟪e,e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have ha' : ⟪e,T e⟫_ℝ ≤ ‖T‖ := by simpa only [hu, mul_one] using diagonal T e
  have hb : ⟪T e,T e⟫_ℝ ≤ ‖T‖^2 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [he] using T.le_opNorm e) _
  unfold unsigned
  linarith only [pow_le_pow_left₀ ha ha' 3, diagonal T (T e),
    mul_le_mul_of_nonneg_left hb (norm_nonneg T),
    mul_le_mul_of_nonneg_left hb ha, mul_le_mul_of_nonneg_right ha' (sq_nonneg ‖T‖)]

theorem cubic (ht : IsSelfAdjoint T) (he : ‖e‖ = 1)
    (ha : 0 ≤ ⟪e,T e⟫_ℝ) (hd : 0 ≤ δ) (hd' : δ < 1)
    (hc : centered z T e ≤ δ * unsigned z T e) :
    z ≤ (1 + 8*δ/(1-δ)) * ‖T‖^3 := by
  have hl := (central_le ht he z).trans (hc.trans
    (mul_le_mul_of_nonneg_left (unsigned_le he ha z) hd))
  have hp := sub_pos.mpr hd'
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, mul_add, mul_one, mul_div_cancel₀ _ hp.ne']
  linarith only [hl]

theorem cubic_mass (ht : IsSelfAdjoint T) (he : ‖e‖ = 1)
    (ha : 0 ≤ ⟪e,T e⟫_ℝ) (hz : 0 ≤ z) (hw : ‖T^3‖^2 ≤ w)
    (hc : centered z T e ≤ unsigned z T e / 4000) :
    z^2 ≤ (1+8/3999)^2 * w := by
  have hu := cubic ht he ha (by norm_num : (0:ℝ) ≤ 1/4000) (by norm_num)
    (show centered z T e ≤ 1/4000 * unsigned z T e by linarith only [hc])
  rw [show (1:ℝ)+8*(1/4000)/(1-1/4000) = 1+8/3999 by norm_num] at hu
  have h := pow_le_pow_left₀ hz (hu.trans (mul_le_mul_of_nonneg_left
    (norm_cube ht) (by norm_num))) 2
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left hw (sq_nonneg _))

variable (N : ℕ) (β : ℝ) (s : ℕ) [NeZero s]

/-- The 3s by (4s)^3 geometry before any descent. -/
def triangle : Pair where
  small := box N β (3*s) (4*s) (4*s) (4*s)
  big := box N β (2*(3*s)) (4*s) (4*s) (4*s)
  s := box_pos _ _ _ _ _ _
  b := box_pos _ _ _ _ _ _

variable {N β s} {Q : Pair} {err : ℝ}

/-- Export a certified cubic contrast through absolute scalar errors
to the all-size Wilson test. -/
theorem exit (hβ : 0 ≤ β) (h : Match (triangle N β s) Q err) (hr : err ≤ 0.001)
    (ht : IsSelfAdjoint T) (he : ‖e‖ = 1) (ha : 0 ≤ ⟪e,T e⟫_ℝ)
    (hw : ‖T^3‖^2 ≤ Q.big) (hc : centered Q.small T e ≤ unsigned Q.small T e / 4000) :
    seam N β (3*s) ≤ 0.03 := by
  have hl := cubic_mass ht he ha Q.s.le hw hc
  have hs : Q.excess ≤ Real.log ((1+8/3999)^2) :=
    Real.log_le_log (div_pos (pow_pos Q.s _) Q.b) ((div_le_iff₀ Q.b).mpr hl)
  apply near3.close hβ
  let P := triangle N β s
  have hp : P.excess ≤ Real.log ((1+8/3999)^2) + 0.001 :=
    h.transport.trans (add_le_add hs hr)
  change P.small^2/P.big ≤ _
  apply ((Real.log_le_iff_le_exp (div_pos (pow_pos P.s _) P.b)).mp hp).trans
  rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < (1+8/3999)^2)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_bound_div_one_sub_of_interval
    (by norm_num) (by norm_num)) (sq_nonneg _)).trans (by norm_num)

end TruthMines.Core.MeasureTheory.GaugeTheory.SlabTriangle
