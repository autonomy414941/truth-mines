module

public import TruthMines.Results.SpherePackingArc.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Geometry of the half-strip

The coordinate `z = I + 1/w` puts the unit-circle estimate on the top
and the absolute-value estimate on the bottom of a horizontal half-strip.
-/

@[expose] public section
noncomputable section
open Real
namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

private lemma theta_abs (X : ι → E) (z : ℂ) :
    ‖theta X z‖ ≤ ∑ i, ∑ j, gauss z.re (X i - X j) := by
  unfold theta
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Complex.norm_exp, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
  exact le_rfl

lemma theta_card (X : ι → E) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖theta X z‖ ≤ (Fintype.card ι : ℝ)^2 := by
  refine (theta_abs X z).trans ?_
  have he : (Fintype.card ι : ℝ)^2 = ∑ _i : ι, ∑ _j : ι, (1 : ℝ) := by simp [sq]
  rw [he]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => gauss_le_one hz _

lemma theta_real (X : ι → E) (m : ℕ) (z : ℂ) (hz : 0 < z.re) (hz' : z.re ≤ 1) :
    z.re ^ m * ‖theta X z‖ ≤ 2 * control X m * Fintype.card ι := by
  have hM := control_pos X m
  refine (mul_le_mul_of_nonneg_left ((theta_abs X z).trans (energy_one_le X m hz))
    (pow_pos hz m).le).trans ?_
  have h : z.re ^ m * (1 + z.re⁻¹ ^ m) ≤ 2 := by
    rw [mul_add, mul_one, inv_pow, mul_inv_cancel₀ (by positivity)]
    linarith [pow_le_one₀ hz.le hz' (n := m)]
  calc
    _ = z.re ^ m * (1 + z.re⁻¹ ^ m) * control X m * Fintype.card ι := by ring
    _ ≤ _ := by gcongr

/-- Coordinates on the original half-plane. -/
def argument (w : ℂ) : ℂ := Complex.I + w⁻¹

lemma argument_re (w : ℂ) : (argument w).re = w.re / ‖w‖ ^ 2 := by
  simp [argument, Complex.inv_re, Complex.normSq_eq_norm_sq]

lemma argument_im (w : ℂ) : (argument w).im = 1 - w.im / ‖w‖ ^ 2 := by
  simp [argument, Complex.inv_im, Complex.normSq_eq_norm_sq, sub_eq_add_neg, neg_div]

lemma norm_eq_components (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

lemma argument_pos {w : ℂ} (hx : 12 ≤ w.re) : 0 < (argument w).re := by
  have hr := w.re_le_norm
  rw [argument_re]
  exact div_pos (by linarith) (pow_pos (by linarith) _)

lemma argument_le {w : ℂ} (hx : 12 ≤ w.re) : (argument w).re ≤ 1 := by
  rw [argument_re, norm_eq_components]
  exact (div_le_iff₀ (by nlinarith)).mpr (by nlinarith)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma top (X : ι → E) {m : ℕ} (hd : Module.finrank ℝ E = 2*m)
    {w : ℂ} (hx : 12 ≤ w.re) (hy : w.im = 1/2) :
    ‖w‖⁻¹ ^ m * ‖theta X (argument w)‖ ≤ 2 * control X m * Fintype.card ι := by
  have hw : 0 < ‖w‖ := by linarith [w.re_le_norm]
  have hr : ‖w‖ ^ 2 = w.re ^ 2 + (1/2)^2 := by rw [norm_eq_components, hy]
  have hb : 10 * (argument w).re ≤ (argument w).im := by
    rw [argument_re, argument_im, hy]
    field_simp
    nlinarith
  have hc : (argument w).re ^ 2 + (argument w).im ^ 2 = 1 := by
    rw [argument_re, argument_im, hy]
    field_simp
    nlinarith
  have he : Real.sqrt (2 * (1 - (argument w).im)) = ‖w‖⁻¹ := by
    rw [argument_im, hy, sub_sub_cancel, ← Real.sqrt_sq (inv_pos.mpr hw).le]
    congr 1
    field_simp
  have h := unit_circle X hd (argument_pos hx) hb hc
  rw [Complex.re_add_im, he] at h
  exact h

/-- Real part of the analytic barrier. -/
def cost (w : ℂ) : ℝ := Real.exp (4 * (12-w.re)) * Real.sin (4*w.im)

private lemma sin_bound {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/2) : y ≤ Real.sin (4*y) := by
  refine le_trans ?_ (Real.sin_ge_sub_cube (by positivity))
  have hu : (4*y)^2 ≤ 4 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hu hy]

lemma cost_nonneg {w : ℂ} (hy : 0 ≤ w.im) (hy' : w.im ≤ 1/2) : 0 ≤ cost w :=
  mul_nonneg (Real.exp_pos _).le (hy.trans (sin_bound hy hy'))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma bottom_or_left (X : ι → E) (m : ℕ) {w : ℂ}
    (hx : 12 ≤ w.re) (hy : 0 ≤ w.im) (hy' : w.im ≤ 1/2) (hedge : w.im = 0 ∨ w.re = 12) :
    ‖w‖⁻¹ ^ m * ‖theta X (argument w)‖ ≤
    2 * control X m * Fintype.card ι * Real.exp (m * cost w) := by
  have hx0 : 0 < w.re := by linarith
  have hw := hx0.trans_le w.re_le_norm
  have hyc : w.im ≤ cost w := by
    rcases hedge with h|h
    · exact h.le.trans (cost_nonneg hy hy')
    · simpa [cost, h] using sin_bound hy hy'
  have hn : ‖w‖ ≤ w.re + w.im :=
    le_of_sq_le_sq (by nlinarith [norm_eq_components w]) (by positivity)
  have hq : ‖w‖ / w.re ≤ Real.exp (cost w) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [div_le_iff₀ hx0]
    nlinarith [mul_le_mul_of_nonneg_right hyc hx0.le]
  have he : ‖w‖⁻¹ = (argument w).re * (‖w‖ / w.re) := by rw [argument_re]; field_simp
  rw [he, mul_pow, mul_right_comm, Real.exp_nat_mul]
  exact mul_le_mul (theta_real X m _ (argument_pos hx) (argument_le hx))
    (pow_le_pow_left₀ (by positivity) hq m) (by positivity)
    (mul_nonneg (mul_nonneg (by norm_num) (control_pos X m).le) (Nat.cast_nonneg _))

end SpherePackingArc
