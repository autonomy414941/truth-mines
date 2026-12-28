module

public import TruthMines.Results.WilsonWeakCoupling.Chord

/-!
# Radial projection with one random quaternion
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel
open scoped Quaternion Classical

/-- Radial projection. At zero the value is immaterial. -/
def project (z : ℍ) : SUN 2 :=
  if h : z = 0 then 1 else
    unquat (‖z‖⁻¹ • z) (by
      rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])

theorem radius_project (z : ℍ) : ‖z‖ • quat (project z) = z := by
  unfold project
  split
  · subst z; simp
  · rename_i h
    rw [quat_unquat, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

theorem project_unit (U : SUN 2) : project (quat U) = U := by
  apply quat_inj
  simpa only [quat_norm, one_smul] using radius_project (quat U)

theorem radial_bound (A B : SUN 2) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * chord A B ≤ 2 * ‖u • quat A - v • quat B‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub (u • quat A) (v • quat B) (u • quat B)
  have hi := abs_norm_sub_norm_le (v • quat B) (u • quat A)
  rw [norm_smul_of_nonneg hv, norm_smul_of_nonneg hu, quat_norm, quat_norm, mul_one, mul_one,
    norm_sub_rev] at hi
  rw [← smul_sub, norm_smul_of_nonneg hu, ← sub_smul, norm_smul, quat_norm, mul_one,
    Real.norm_eq_abs] at h
  unfold chord
  linarith only [h, hi]

theorem project_bound (A : SUN 2) (z : ℍ) :
    chord A (project z) ≤ 2 * ‖quat A - z‖ := by
  simpa only [radius_project, one_smul, one_mul] using
    radial_bound A (project z) zero_le_one (norm_nonneg z)

/-- A strip joins boundary gauges A and B. The perturbation vanishes
both on the boundary and for identical gauges. -/
def mix (R A B : SUN 2) (t : ℝ) : ℍ :=
  (1-t) • quat A + t • quat B + quat R * ((t * (1-t)) • (quat B - quat A))

def join (R A B : SUN 2) (t : ℝ) : SUN 2 := project (mix R A B t)

@[simp] theorem join_zero (R A B : SUN 2) : join R A B 0 = A := by
  simp [join, mix, project_unit]

@[simp] theorem join_one (R A B : SUN 2) : join R A B 1 = B := by
  simp [join, mix, project_unit]

private theorem mix_deviation (R A B : SUN 2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖quat A - mix R A B t‖ ≤ t * chord A B + t * (1-t) * chord A B := by
  have e : quat A - mix R A B t =
      t • (quat A - quat B) - quat R * ((t*(1-t)) • (quat B - quat A)) := by
    unfold mix
    rw [sub_smul, one_smul, smul_sub t]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_smul_of_nonneg ht.1, norm_mul, quat_norm, one_mul,
    norm_smul_of_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)), norm_sub_rev (quat B), chord]

theorem join_close (R A B : SUN 2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    chord A (join R A B t) ≤ 4 * chord A B := by
  apply (project_bound A _).trans
  have h : t * (1-t) ≤ 1 :=
    (mul_le_of_le_one_right ht.1 (sub_le_self _ ht.1)).trans ht.2
  have hd := chord_nonneg A B
  linarith only [mix_deviation R A B ht, mul_le_mul_of_nonneg_right ht.2 hd,
    mul_le_mul_of_nonneg_right h hd]

/-- The bad normalization factor is bounded by an inverse chord with
one center, uniformly in the two endpoints and the interpolation parameter. -/
theorem mix_pole (A B : SUN 2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ S, ∀ R, chord R S ≤ 16 * ‖mix R A B t‖ := by
  let c := (t * (1-t)) • (quat B - quat A)
  let m := (1-t) • quat A + t • quat B
  have he : ‖c‖ = t * (1-t) * chord A B := by
    unfold c chord
    rw [norm_smul_of_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)), norm_sub_rev]
  rcases le_total (1/8) ‖c‖ with h|h
  · have hc : c ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖c‖ ≠ 0)
    refine ⟨project (-m * c⁻¹), fun R => ?_⟩
    have hi := mul_le_mul_of_nonneg_right (project_bound R (-m * c⁻¹)) (norm_nonneg c)
    rw [mul_assoc, ← norm_mul, sub_mul, mul_assoc (-m), inv_mul_cancel₀ hc, mul_one, sub_neg_eq_add, add_comm] at hi
    change chord R _ ≤ 16 * ‖m + quat R * c‖
    linarith only [hi, mul_le_mul_of_nonneg_left h (chord_nonneg R (project (-m * c⁻¹)))]
  · refine ⟨1, fun R => ?_⟩
    have hi : 1 - ‖mix R A B t‖ ≤ 3 * ‖c‖ := by
      rcases le_total t (1/2) with ht'|ht'
      · have h₁ : t ≤ 2 * (t * (1-t)) := by nlinarith [ht.1]
        have h₂ := norm_sub_norm_le (quat A) (mix R A B t)
        rw [quat_norm] at h₂
        rw [he]
        linarith only [h₂, mix_deviation R A B ht,
          mul_le_mul_of_nonneg_right h₁ (chord_nonneg A B)]
      · have h₁ : 1-t ≤ 2 * (t * (1-t)) := by nlinarith [ht.2]
        have h₂ := norm_sub_norm_le (quat B) (mix R A B t)
        rw [quat_norm] at h₂
        have e : quat B - mix R A B t = (1-t) • (quat B - quat A) - quat R * c := by
          unfold mix c
          rw [smul_sub (1-t), sub_smul 1 t (quat B), one_smul]
          abel
        rw [e] at h₂
        have h₃ := h₂.trans (norm_sub_le _ _)
        rw [norm_mul, quat_norm, one_mul, norm_smul_of_nonneg (sub_nonneg.mpr ht.2),
          norm_sub_rev (quat B), he] at h₃
        rw [he]
        unfold chord at *
        linarith only [h₃, mul_le_mul_of_nonneg_right h₁ (norm_nonneg (quat A - quat B))]
    linarith only [hi, h, chord_le_two R 1]

end TruthMines.WilsonWeakCoupling
