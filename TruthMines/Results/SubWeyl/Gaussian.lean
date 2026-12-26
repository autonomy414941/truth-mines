module

public import TruthMines.Results.SubWeyl.Integration

/-!
# A real stationary integral estimate

Replace the singular multiplier 1/(x-c) by (x-c)/(1+T²(x-c)²) with
T the square root of the oscillation parameter. One integration by
parts leaves two absolutely integrable terms of size O(1/T).
There is no logarithmic loss and no endpoint convention.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set MeasureTheory Real
open scoped ContDiff

namespace QuadraticBound

def kernel (t c x : ℝ) := (1 + (t*(x-c))^2)⁻¹

def ramp (t c x : ℝ) := (x-c) / (1 + (t*(x-c))^2)

theorem kernel_pos (t c x : ℝ) : 0 < kernel t c x := by unfold kernel; positivity

theorem kernel_smooth (t c : ℝ) : ContDiff ℝ ∞ (kernel t c) := by
  unfold kernel
  exact ContDiff.inv (by fun_prop) (by intro x; positivity)

theorem ramp_smooth (t c : ℝ) : ContDiff ℝ ∞ (ramp t c) := by
  unfold ramp
  exact ContDiff.div (by fun_prop) (by fun_prop) (by intro x; positivity)

theorem ramp_val (t c x : ℝ) : |ramp t c x| = |x-c| * kernel t c x := by
  rw [ramp,abs_div,abs_of_pos (show 0 < 1+(t*(x-c))^2 by positivity),
    div_eq_mul_inv,kernel]

theorem ramp_grad (t c x : ℝ) : |deriv (ramp t c) x| ≤ kernel t c x := by
  let y := t*(x-c)
  have h : 0 < 1+y^2 := by positivity
  have hx := (hasDerivAt_id' x).sub_const c
  have hs := (((hx.const_mul t).pow 2).const_add 1)
  have he : deriv (ramp t c) x = (1-y^2) / (1+y^2)^2 := by
    refine (hx.div hs h.ne').deriv.trans ?_
    unfold y
    simp only [Pi.pow_apply]
    push_cast
    ring
  rw [he, abs_div, abs_of_pos (pow_pos h _)]
  change _ ≤ (1+y^2)⁻¹
  rw [div_le_iff₀ (pow_pos h _),pow_two (1+y^2), ← mul_assoc, inv_mul_cancel₀ h.ne',one_mul]
  exact abs_le.mpr ⟨by linarith,by nlinarith⟩

theorem kernel_integral {t : ℝ} (ht : 0 < t) (c : ℝ) :
    ∫ x, kernel t c x = t⁻¹ * π := by
  have he := Measure.integral_comp_mul_left (fun x : ℝ => (1+x^2)⁻¹) t
  rw [abs_inv,abs_of_pos ht,integral_univ_inv_one_add_sq,smul_eq_mul] at he
  rw [← he,← integral_add_right_eq_self (kernel t c) c]
  simp [kernel]

theorem kernel_est {t c C : ℝ} (ht : 0 < t) {b : ℝ → ℂ}
    (he : ∀ x, ‖b x‖ ≤ C*kernel t c x) (p : ℝ) (φ : ℝ → ℝ) :
    t * ‖oscInt p φ b‖ ≤ C*π := by
  have hi : Integrable (kernel t c) := (integrable_inv_one_add_mul_sq ht.ne').comp_sub_right c
  have h : ‖oscInt p φ b‖ ≤ ∫ x, C*kernel t c x := by
    apply norm_integral_le_of_norm_le (hi.const_mul C)
    exact Eventually.of_forall fun x => by rw [norm_mul,norm_wave, one_mul]; exact he _
  rw [integral_const_mul,kernel_integral ht] at h
  exact (mul_le_mul_of_nonneg_left h ht.le).trans_eq (by field_simp)

def tilted (t c : ℝ) (b : ℝ → ℂ) (x : ℝ) := b x * (ramp t c x : ℂ)

theorem tilt_smooth (t c : ℝ) {b : ℝ → ℂ} (hb : Smooth b) : Smooth (tilted t c b) :=
  hb.mul (Complex.ofRealCLM.contDiff.comp (ramp_smooth t c))

theorem tilt_bound {c D : ℝ} {b : ℝ → ℂ} (hb : Smooth b)
    (hd : ∀ x, ‖deriv b x‖*|x-c| + ‖b x‖ ≤ D) (t x : ℝ) :
    ‖deriv (tilted t c b) x‖ ≤ D * kernel t c x := by
  have he : deriv (tilted t c b) x =
      deriv b x * ↑(ramp t c x) + b x * ↑(deriv (ramp t c) x) :=
    ((hb.1.differentiable (by simp) x).hasDerivAt.mul
      ((ramp_smooth t c).differentiable (by simp) x).hasDerivAt.ofReal_comp).deriv
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,ramp_val]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hd x) (kernel_pos t c x).le)
  rw [add_mul,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ramp_grad t c x) (norm_nonneg _))

theorem estimate {c C D p : ℝ} {φ : ℝ → ℝ} {a b : ℝ → ℂ}
    (hp : p ≠ 0) (hφ : ContDiff ℝ ∞ φ) (ha : Smooth a) (hb : Smooth b)
    (he : ∀ x, (↑(deriv φ x) : ℂ) * b x = (↑(x-c) : ℂ) * a x)
    (hu : ∀ x, ‖a x‖ ≤ C)
    (hv : ∀ x, ‖deriv b x‖*|x-c| + ‖b x‖ ≤ D) :
    √|p| * ‖oscInt p φ a‖ ≤ C*π + D/2 := by
  let t := √|p|
  have ht : 0 < t := sqrt_pos.mpr (abs_pos.mpr hp)
  let A := fun x => a x * (kernel t c x : ℂ)
  let B := tilted t c b
  let G := fun x => (↑(deriv φ x) : ℂ) * B x
  have hB := tilt_smooth t c hb
  have hA : Smooth A := ha.mul (Complex.ofRealCLM.contDiff.comp (kernel_smooth t c))
  have hG : Smooth G := hB.deriv_phase hφ
  have hm : a = fun x => A x + (↑|p| : ℂ) * G x := by
    ext1 x
    have hx : kernel t c x + |p| * ((x-c) * ramp t c x) = 1 := by
      have ht' : t^2 = |p| := Real.sq_sqrt (abs_nonneg p)
      unfold kernel ramp
      rw [mul_pow,ht']
      field_simp
    unfold A G B tilted
    rw [← mul_assoc (↑(deriv φ x) : ℂ),he]
    have hx' := congrArg Complex.ofReal hx
    push_cast at hx' ⊢
    linear_combination -a x * hx'
  have hi : oscInt p φ a = oscInt p φ A + (↑|p| : ℂ)*oscInt p φ G := by
    conv_lhs => rw [hm]
    rw [osc_add p hφ hA (hG.left contDiff_const),osc_scale]
  have h₁ : t*‖oscInt p φ A‖ ≤ C*π := by
    apply kernel_est (c := c) ht
    intro x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (kernel_pos _ _ _)]
    exact mul_le_mul_of_nonneg_right (hu x) (kernel_pos _ _ _).le
  have h₂ : t*‖oscInt p φ (deriv B)‖ ≤ D*π :=
    kernel_est ht (tilt_bound hb hv t) p φ
  have h₃ : t * ‖(↑|p| : ℂ) * oscInt p φ G‖ ≤ D / 2 := by
    rw [osc_ibp p hφ hB,norm_neg,norm_mul,spin_norm] at h₂
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_abs]
    apply le_of_mul_le_mul_left _ (show 0 < 2*π by positivity)
    change t * (2*π*|p| * ‖oscInt p φ G‖) ≤ _ at h₂
    linarith
  rw [hi]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.le).trans
  rw [mul_add]
  exact add_le_add h₁ h₃

end QuadraticBound

end TruthMines.Results.SubWeyl
