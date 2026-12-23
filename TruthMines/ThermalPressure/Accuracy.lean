module

public import TruthMines.ThermalPressure.Convolution
public import TruthMines.ThermalPressure.Range

/-!
# A small first moment on the group at one link
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic
open scoped ENNReal InnerProductSpace ComplexConjugate

theorem chord_continuous : Continuous (fun x : Spin => chord x 1) := by
  have h (x : Spin) : chord x 1 = Real.sqrt (2 * (1 - halfTrace x)) := by
    simpa only [chord_sq, inv_one, mul_one] using (Real.sqrt_sq (chord_nonneg x 1)).symm
  simp only [h]
  exact (continuous_const.mul (continuous_const.sub continuous_halfTrace)).sqrt

theorem chord_conjugate (g x : Spin) : chord (g*x*g⁻¹) 1 = chord x 1 := by
  rw [← chord_right g (g*x*g⁻¹) 1, inv_mul_cancel_right, one_mul, ← chord_left g x 1, mul_one]

/-- Absolute first moment of the link displacement. -/
def moment (q : LinkFn) : ℝ := ∫ x, ‖q x‖ * chord x 1 ∂linkHaar

theorem moment_nonneg (q : LinkFn) : 0 ≤ moment q :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (chord_nonneg _ _)

/-- The signed smoothing has bounded total variation, small displacement
and nearly unit integral. -/
structure Near (δ : ℝ) (q : LinkFn) : Prop where
  bound : size q ≤ 2
  localize : moment q ≤ δ
  total : ‖(∫ x, q x ∂linkHaar) - 1‖ ≤ δ

theorem Near.flip {δ : ℝ} {q : LinkFn} (h : Near δ q) : Near δ (flipLink q) := by
  constructor
  · unfold size
    conv_lhs => rw [← integral_inv_eq_self]
    simpa only [size, flipLink, ContinuousMap.coe_mk, RCLike.norm_conj, inv_inv] using h.bound
  · unfold moment
    conv_lhs => rw [← integral_inv_eq_self]
    simpa only [moment, flipLink, ContinuousMap.coe_mk, inv_inv, RCLike.norm_conj,
      show ∀ x : Spin, chord x⁻¹ 1 = chord x 1 from fun x => by
        simpa only [inv_one] using chord_inverse x 1] using h.localize
  unfold flipLink
  simp only [ContinuousMap.coe_mk, integral_conj]
  rw [integral_inv_eq_self, ← map_one (starRingEnd ℂ), ← map_sub, RCLike.norm_conj]
  exact h.total

private theorem tent {δ : ℝ} (hd : 0 < δ) :
    ∃ f : LinkFn, Central f ∧ size f = 1 ∧ moment f ≤ δ ∧ ∫ x, f x ∂linkHaar = 1 := by
  let a (x : Spin) := max (δ - chord x 1) 0
  have ha : Continuous a := (continuous_const.sub chord_continuous).max continuous_const
  have hp (x : Spin) : 0 ≤ a x := le_max_right ..
  let z := ∫ x, a x ∂linkHaar
  have hz : 0 < z := integral_pos_of_integrable_nonneg_nonzero (x := (1:Spin)) ha
    (compact_int ha) hp (by simp [a, hd.ne', hd.le])
  let f : LinkFn := ⟨fun x => (↑(a x / z) : ℂ), Complex.continuous_ofReal.comp (ha.div_const z)⟩
  have hi : ∫ x, a x / z ∂linkHaar = 1 := by rw [integral_div]; exact div_self hz.ne'
  have hn (x : Spin) : ‖f x‖ = a x / z := by
    rw [show f x = (↑(a x / z) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (hp x) hz.le)]
  refine ⟨f, ?_, by simpa only [size, hn] using hi, ?_, ?_⟩
  · intro g x
    simp only [f, ContinuousMap.coe_mk, a, chord_conjugate]
  · have hm (x : Spin) : ‖f x‖ * chord x 1 ≤ a x / z * δ := by
      rw [hn]
      rcases le_total (chord x 1) δ with h|h
      · exact mul_le_mul_of_nonneg_left h (div_nonneg (hp _) hz.le)
      rw [show a x = 0 from max_eq_right (sub_nonpos.mpr h), zero_div, zero_mul, zero_mul]
    refine (integral_mono (compact_int (f.continuous.norm.mul chord_continuous))
      (compact_int ((ha.div_const z).mul continuous_const)) hm).trans ?_
    simp only [Pi.mul_apply]
    rw [integral_mul_const, hi, one_mul]
  change ∫ x, (↑(a x / z) : ℂ) ∂linkHaar = 1
  rw [integral_complex_ofReal, hi, Complex.ofReal_one]

private theorem near_of_l1 {δ : ℝ} (hd : 0 < δ) (f g : LinkFn) (hs : size f = 1)
    (hm : moment f ≤ δ / 4) (hi : ∫ x, f x ∂linkHaar = 1)
    (ha : ∫ x, ‖f x - g x‖ ∂linkHaar < min 1 (δ / 4)) :
    Near δ g := by
  have h (x : Spin) : ‖g x‖ ≤ ‖f x‖ + ‖f x - g x‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (f x) (f x - g x)
  have hI : Integrable (fun x => ‖f x - g x‖) linkHaar :=
    compact_int (f.continuous.sub g.continuous).norm
  have hF : Integrable (fun x => ‖f x‖) linkHaar := compact_int f.continuous.norm
  have hG : Integrable (fun x => ‖g x‖) linkHaar := compact_int g.continuous.norm
  obtain ⟨ha1, ha2⟩ := lt_min_iff.mp ha
  constructor
  · have ht := integral_mono hG (hF.add hI) h
    simp only [Pi.add_apply] at ht
    rw [integral_add hF hI] at ht
    unfold size at *
    linarith
  · have hf : Integrable (fun x => ‖f x‖ * chord x 1) linkHaar :=
      compact_int (f.continuous.norm.mul chord_continuous)
    have hg : Integrable (fun x => ‖g x‖ * chord x 1) linkHaar :=
      compact_int (g.continuous.norm.mul chord_continuous)
    have hb (x : Spin) : ‖g x‖ * chord x 1 ≤ ‖f x‖ * chord x 1 + ‖f x - g x‖ * 2 := by
      linarith [mul_le_mul_of_nonneg_right (h x) (chord_nonneg x 1),
        mul_le_mul_of_nonneg_left (chord_le_two x 1) (norm_nonneg (f x - g x))]
    have ht := integral_mono hg (hf.add (hI.mul_const 2)) hb
    simp only [Pi.add_apply] at ht
    rw [integral_add hf (hI.mul_const 2), integral_mul_const] at ht
    unfold moment at *
    linarith
  rw [norm_sub_rev, ← hi, ← integral_sub (compact_int f.continuous) (compact_int g.continuous)]
  exact (norm_integral_le_integral_norm _).trans (by linarith)

/-- The inverse depends on β and accuracy, but neither on the spatial
volume nor on the length of the thermal cylinder. -/
theorem approx_step {β δ : ℝ} (hβ : 0 < β) (hd : 0 < δ) :
    ∃ q : LinkFn, Central q ∧ Near δ (smooth β q) := by
  obtain ⟨f, hf, hs, hm, hi⟩ := tent (δ := δ/4) (by positivity)
  obtain ⟨q, hq, ha⟩ := smooth_dense hβ f hf (δ := min 1 (δ/4)) (by positivity)
  exact ⟨q, hq, near_of_l1 hd f _ hs hm hi ha⟩

end TruthMines.ThermalPressure
