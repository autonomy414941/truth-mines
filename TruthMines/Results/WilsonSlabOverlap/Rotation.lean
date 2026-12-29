module

public import TruthMines.Results.WilsonSlabOverlap.Quaternion

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace

theorem norm2 (q : ℍ) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

theorem real_im (q : ℍ) : q.re ^ 2 + ‖q.im‖ ^ 2 = ‖q‖ ^ 2 := by
  simp [norm2]
  ring

theorem norm_im_le (q : ℍ) : ‖q.im‖ ≤ ‖q‖ :=
  le_of_sq_le_sq (by linarith [real_im q, sq_nonneg q.re]) (norm_nonneg _)

theorem abs_re_le (q : ℍ) : |q.re| ≤ ‖q‖ :=
  le_of_sq_le_sq (by rw [sq_abs]; linarith [real_im q, sq_nonneg ‖q.im‖]) (norm_nonneg _)

theorem norm_im_le_dist (q : ℍ) : ‖q.im‖ ≤ ‖q - 1‖ := by
  simpa using norm_im_le (q - 1)

@[simp] theorem quat_star_mul (g : G) : star (quat g) * quat g = 1 := by
  rw [← quat_inv, ← quat_mul, inv_mul_cancel, quat_one]

@[simp] theorem quat_mul_star (g : G) : quat g * star (quat g) = 1 := by
  rw [← quat_inv, ← quat_mul, mul_inv_cancel, quat_one]

def rot (g : G) (q : ℍ) := quat g * q * star (quat g)

@[simp] theorem rot_norm (g : G) (q : ℍ) : ‖rot g q‖ = ‖q‖ := by
  simp only [rot, norm_mul, Quaternion.norm_star, quat_norm, one_mul, mul_one]

@[simp] theorem rot_one (q : ℍ) : rot 1 q = q := by simp [rot]

@[simp] theorem rot_mul (g h : G) (q : ℍ) : rot (g*h) q = rot g (rot h q) := by
  simp [rot, mul_assoc]

theorem rot_sub (g : G) (q r : ℍ) : rot g (q-r) = rot g q - rot g r := by
  simp [rot,mul_sub,sub_mul]

theorem rot_add (g : G) (q r : ℍ) : rot g (q+r) = rot g q + rot g r := by
  simp [rot,mul_add,add_mul]

theorem re_swap (x y : ℍ) : (x * y).re = (y * x).re := by simp; ring

@[simp] theorem re_rot (g : G) (q : ℍ) : (rot g q).re = q.re := by
  rw [rot, re_swap, ← mul_assoc, quat_star_mul, one_mul]

@[simp] theorem rot_real (g : G) (x : ℝ) : rot g (x : ℍ) = (x : ℍ) := by
  rw [rot, Quaternion.mul_coe_eq_smul, smul_mul_assoc, quat_mul_star]
  rw [← Quaternion.coe_mul_eq_smul, mul_one]

@[simp] theorem rot_im (g : G) (q : ℍ) : rot g q.im = (rot g q).im := by
  have aux (x : ℍ) : x.im = x - (x.re : ℍ) := by
    rw [eq_sub_iff_add_eq, add_comm, Quaternion.re_add_im]
  rw [aux, rot_sub, rot_real, aux, re_rot]

theorem rot_close (g h : G) (q : ℍ) :
    ‖rot g q - rot h q‖ ≤ 2 * ‖quat g - quat h‖ * ‖q‖ := by
  have h1 : rot g q - rot h q = (quat g - quat h) * q * star (quat g) +
      quat h * q * star (quat g - quat h) := by
    rw [rot, rot, star_sub, mul_sub, sub_mul, sub_mul]
    abel
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Quaternion.norm_star, quat_norm]
  exact le_of_eq (by ring)

theorem continuous_rot : Continuous (fun t : G × ℍ => rot t.1 t.2) :=
  ((continuous_quat.comp continuous_fst).mul continuous_snd).mul
    (continuous_quat.comp continuous_fst).star

end TruthMines.Results.WilsonSlabOverlap
