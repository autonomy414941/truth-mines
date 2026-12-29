module

public import TruthMines.Results.WilsonWeakCoupling.LinkMass
public import Mathlib.Analysis.Quaternion

/-!
# Wilson defect in quaternion coordinates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel
open scoped Quaternion RealInnerProductSpace
open Matrix

/-- Unit-quaternion coordinates for the *matrix* group used by Wilson transfer. -/
def quat (U : SUN 2) : ℍ :=
  ⟨(U.1 0 0).re, (U.1 0 0).im, (U.1 0 1).re, (U.1 0 1).im⟩

def mat (z : ℍ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.mk z.re z.imI, Complex.mk z.imJ z.imK;
     Complex.mk (-z.imJ) z.imK, Complex.mk z.re (-z.imI)]

theorem mat_adjugate (z : ℍ) : (mat z).adjugate = star (mat z) := by
  rw [adjugate_fin_two, star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat]

theorem mat_det (z : ℍ) : (mat z).det = (‖z‖ ^ 2 : ℝ) := by
  rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self]
  apply Complex.ext <;> simp [mat, det_fin_two, Quaternion.normSq_def] <;> ring

private theorem mat_quat (U : SUN 2) : mat (quat U) = U.1 := by
  have h : (U.1).adjugate = star U.1 := left_inv_eq_right_inv
    (by rw [adjugate_mul, (mem_specialUnitaryGroup_iff.mp U.2).2, one_smul]) (mem_unitaryGroup_iff.mp U.2.1)
  rw [adjugate_fin_two, star_eq_conjTranspose] at h
  have h₁ := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  have h₂ := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 0) h
  simp at h₁ h₂
  have h₂' : U.1 1 0 = -star (U.1 0 1) := by simpa using congrArg Neg.neg h₂
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat, quat, h₁, h₂']

theorem quat_inj : Function.Injective quat := by
  intro U V he
  apply Subtype.ext
  rw [← mat_quat U, ← mat_quat V, he]

def unquat (z : ℍ) (hz : ‖z‖ = 1) : SUN 2 := by
  have h : (mat z).det = 1 := by rw [mat_det, hz]; norm_num
  exact ⟨mat z, mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr (by
    rw [← mat_adjugate, mul_adjugate, h, one_smul]), h⟩⟩

@[simp] theorem quat_unquat (z : ℍ) (hz : ‖z‖ = 1) : quat (unquat z hz) = z := by
  exact Quaternion.ext _ _ rfl rfl rfl rfl

@[simp] theorem quat_norm (U : SUN 2) : ‖quat U‖ = 1 := by
  have h := mat_det (quat U)
  rw [mat_quat, (mem_specialUnitaryGroup_iff.mp U.2).2] at h
  have h' := congrArg Complex.re h
  simp only [Complex.one_re, Complex.ofReal_re] at h'
  nlinarith [norm_nonneg (quat U)]

@[simp] theorem quat_one : quat 1 = 1 := by
  apply Quaternion.ext <;> simp [quat]

@[simp] theorem quat_mul (U V : SUN 2) : quat (U * V) = quat U * quat V := by
  have h : (U * V).1 = mat (quat U) * mat (quat V) := by
    rw [mat_quat, mat_quat]; rfl
  apply Quaternion.ext <;> simp only [quat, h] <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mat] <;> ring

@[simp] theorem quat_inv (U : SUN 2) : quat U⁻¹ = star (quat U) := by
  have h : (U⁻¹).val = (mat (quat U))ᴴ := by rw [mat_quat]; rfl
  apply Quaternion.ext <;> simp only [quat, h] <;> simp [mat]

theorem halfTrace_eq (U : SUN 2) : halfTrace U = (quat U).re := by
  unfold halfTrace
  rw [← mat_quat U, trace_fin_two]
  simp [mat]

/-- Chord distance in the round unit three-sphere. -/
def chord (U V : SUN 2) : ℝ := ‖quat U - quat V‖

theorem chord_nonneg (U V : SUN 2) : 0 ≤ chord U V := norm_nonneg _

theorem chord_sq (U V : SUN 2) :
    chord U V ^ 2 = 2 * (1 - halfTrace (U * V⁻¹)) := by
  rw [chord, norm_sub_sq_real, quat_norm, quat_norm, Quaternion.inner_def, halfTrace_eq,
    quat_mul, quat_inv]
  ring

theorem chord_comm (U V : SUN 2) : chord U V = chord V U := norm_sub_rev _ _

@[simp] theorem chord_self (U : SUN 2) : chord U U = 0 := by simp [chord]

theorem chord_le_two (U V : SUN 2) : chord U V ≤ 2 := by
  exact (norm_sub_le _ _).trans (by simp; norm_num)

theorem chord_tri (U V W : SUN 2) : chord U W ≤ chord U V + chord V W :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

@[simp] theorem chord_left (U V W : SUN 2) : chord (U * V) (U * W) = chord V W := by
  simp only [chord, quat_mul, ← mul_sub, norm_mul, quat_norm, one_mul]

@[simp] theorem chord_right (U V W : SUN 2) : chord (V * U) (W * U) = chord V W := by
  simp only [chord, quat_mul, ← sub_mul, norm_mul, quat_norm, mul_one]

theorem chord_mul (U V W Z : SUN 2) :
    chord (U * W) (V * Z) ≤ chord U V + chord W Z := by
  simpa only [chord_left, chord_right] using chord_tri (U * W) (V * W) (V * Z)

@[simp] theorem chord_inverse (U V : SUN 2) : chord U⁻¹ V⁻¹ = chord U V := by
  simp only [chord, quat_inv, ← star_sub, Quaternion.norm_star]

end TruthMines.WilsonWeakCoupling
