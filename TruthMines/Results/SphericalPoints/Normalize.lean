module

public import TruthMines.Results.SphericalPoints.NormalBound
public import TruthMines.Results.SphericalPoints.Triangular

/-!
# Real normalization at a shortest vector

First divide the horizontal vector by its homogeneous height. Shear
the vertical vector so that the dominant form has zero vertical slope,
rescaling the second vector to preserve the determinant.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {s : Signature} {e : Equation}

lemma initial_scale (F : Slot → ℝ[X]) (r t : ℝ) (i : Slot) :
    term s e (fun j => eval 0 (change s F (r⁻¹,0) (-r*t,r) j)) i =
      |r⁻¹|^s.m * term s e (coords s F (1,0)) i := by
  simpa only [change, slice_zero, mul_one, mul_zero] using!
    term_smul s e F (1,0) r⁻¹ i

namespace Chart

variable (f : Chart s e)

lemma H_first : f.H (1,0) = height s e (coords s (f.over ℝ) (1,0)) := by
  simp [H, liftVec]

lemma radius :
    ∃ r : ℝ, 0 < r ∧ 1 ≤ denom s * r ∧ r^s.m = f.H (1,0) := by
  have hp := f.H_pos Frame.base.ne
  let r := f.H (1,0) ^ (s.m : ℝ)⁻¹
  have hr : r^s.m = f.H (1,0) := Real.rpow_inv_natCast_pow hp.le s.mpos.ne'
  have hr' : 0 < r := Real.rpow_pos_of_pos hp _
  refine ⟨r, hr', ?_, hr⟩
  apply le_of_pow_le_pow_left₀ s.mpos.ne' (by positivity)
  rw [one_pow, mul_pow, hr]
  exact f.H_ge Frame.base.ne

lemma normalize {r : ℝ} (hr : 0 < r) (he : r^s.m = f.H (1,0)) :
    ∃ (N : Normal s) (t : ℝ), N.e = e ∧
      N.F = change s (f.over ℝ) (r⁻¹,0) (-r*t,r) := by
  let F := f.over ℝ
  obtain ⟨j,hj⟩ := exists_max s e (coords s F (1,0))
  rw [f.H_first] at he
  have hz : eval 0 (F j) ≠ 0 := by
    intro hz
    have hh := hj.trans he.symm
    rw [term, coords, hom_left, coeff_zero_eq_eval_zero, hz, abs_zero,
      zero_pow (s.ppos j).ne', mul_zero] at hh
    exact (pow_pos hr s.m).ne hh
  let t := eval 0 (derivative (F j)) / (s.n j * eval 0 (F j))
  have ht : eval 0 (derivative (F j)) = s.n j * t * eval 0 (F j) := by
    have hn : (s.n j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (s.npos j).ne'
    unfold t
    field_simp
  have hd : det (r⁻¹,0) (-r*t,r) = 1 := by simp [det, hr.ne']
  have hb : |r⁻¹|^s.m * height s e (coords s F (1,0)) = 1 := by
    rw [abs_of_pos (inv_pos.mpr hr), inv_pow, ← he, inv_mul_cancel₀ (pow_pos hr _).ne']
  refine ⟨⟨e, _, (f.identities ℝ).reframe hd, j, ?_, ?_, flatten (s.npos j) _ hr.ne' ht⟩,
    t, rfl, rfl⟩
  · intro i
    rw [initial_scale]
    exact (mul_le_mul_of_nonneg_left (term_le _ _ _ i) (by positivity)).trans_eq hb
  · rw [initial_scale, hj, hb]

end Chart

end SphericalPoints
