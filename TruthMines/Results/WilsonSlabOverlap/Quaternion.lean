module

public import TruthMines.Results.WilsonSlabOverlap.Statement
public import TruthMines.Core.MeasureTheory.GaugeTheory.BalancedTubeBlockSpin
public import Mathlib.Analysis.Quaternion

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace
open Matrix

abbrev G := ↥(SUN 2)

/-- Hamilton coordinates taken from the first row of the defining representation. -/
def quat (g : G) : ℍ :=
  ⟨(g.1 0 0).re, (g.1 0 0).im, (g.1 0 1).re, (g.1 0 1).im⟩

theorem halfTrace_eq (g : G) : g.1.trace.re / 2 = (quat g).re := by
  simp [quat, Matrix.trace, Fin.sum_univ_two, (su2_entries_conj g).1]

@[simp] theorem quat_one : quat 1 = 1 := by
  change (⟨_,_,_,_⟩ : ℍ) = _
  apply Quaternion.ext <;> simp

@[simp] theorem quat_mul (g h : G) : quat (g * h) = quat g * quat h := by
  obtain ⟨h1,h2⟩ := su2_entries_conj h
  apply Quaternion.ext <;>
    simp [quat, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      h1,h2] <;> ring

@[simp] theorem quat_normSq (g : G) : Quaternion.normSq (quat g) = 1 := by
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  rw [Matrix.det_fin_two, (su2_entries_conj g).1, (su2_entries_conj g).2] at hd
  have h := congrArg Complex.re hd
  simp at h
  simp [Quaternion.normSq_def', quat]
  linarith

@[simp] theorem quat_norm (g : G) : ‖quat g‖ = 1 := by
  have h := quat_normSq g
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (quat g)]

@[simp] theorem quat_inv (g : G) : quat g⁻¹ = star (quat g) := by
  have h := Quaternion.star_mul_self (quat g)
  rw [quat_normSq, Quaternion.coe_one] at h
  exact (mul_right_cancel₀ (show quat g ≠ 0 from fun hn => by simp [hn] at h)
    (by rw [h, ← quat_mul, inv_mul_cancel, quat_one]))

theorem continuous_quat : Continuous quat := by
  let q := Quaternion.linearIsometryEquivTuple
  have hc : Continuous (fun g : G => q (quat g)) := by
    change Continuous (fun g : G => WithLp.toLp 2 ![(g.1 0 0).re, (g.1 0 0).im,
      (g.1 0 1).re, (g.1 0 1).im])
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h (j : Fin 2) : Continuous (fun g : G => g.1 0 j) :=
      (continuous_apply j).comp ((continuous_apply 0).comp continuous_subtype_val)
    fin_cases i
    · exact Complex.continuous_re.comp (h 0)
    · exact Complex.continuous_im.comp (h 0)
    · exact Complex.continuous_re.comp (h 1)
    · exact Complex.continuous_im.comp (h 1)
  exact (q.symm.continuous.comp hc).congr fun g => q.symm_apply_apply (quat g)

theorem overlap_eq {n : ℕ} [NeZero n] (U V : Field n) (x : Site4D (box n)) :
    overlap U V x = ⟪quat (U (x,0)), quat (V (x,0))⟫ := by
  rw [overlap, halfTrace_eq, quat_mul, quat_inv, Quaternion.inner_def]

end TruthMines.Results.WilsonSlabOverlap
