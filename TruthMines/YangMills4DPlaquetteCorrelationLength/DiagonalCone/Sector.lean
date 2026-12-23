module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone.Disk

/-!
# The quantitative Cayley-sector inequality
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone

/-- The spectral coordinate tanh(E/2) at transfer parameter exp(−E). -/
def halfEnergy (r : ℝ) : ℝ := (1 - r) / (1 + r)

variable {z : ℂ} {q : ℝ}

theorem halfEnergy_nonneg (hq : 0 ≤ q) (hq' : q ≤ 1) : 0 ≤ halfEnergy q :=
  div_nonneg (sub_nonneg.mpr hq') (by positivity)

theorem halfEnergy_antitone {r : ℝ} (hr : 0 ≤ r) (h : r ≤ q) :
    halfEnergy q ≤ halfEnergy r := by
  have hq := hr.trans h
  rw [halfEnergy, halfEnergy, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem halfEnergy_sq (hq : 0 ≤ q) :
    halfEnergy (q^2) = 2 * halfEnergy q / (1 + halfEnergy q ^ 2) := by
  unfold halfEnergy
  have h : 0 < 1 + q := by positivity
  have h' : 0 < 1 + q ^ 2 := by positivity
  have h'' : 0 < 1 + ((1-q)/(1+q))^2 := by positivity
  field_simp
  ring

private theorem raw_flip (hq : 0 ≤ q) (hq' : q < 1) (hz : ‖z‖ ≤ 1)
    (h : PolynomialTest z q) :
    16 * (q^2 + ‖z‖^2 - 2 * q * z.re) * (1 + q^2 * ‖z‖^2 - 2 * q * z.re) ≤
      ((1+q)^2 * (1 + ‖z‖^2 - 2 * z.re))^2 := by
  have hd := flip_den hq ((mul_le_of_le_one_right hq hz).trans_lt hq')
  have hc := (h.flip hq hq' hz).cone (flip_disk hq hq' hz)
  let w := flipDisk q z
  have ha : 4 * ‖w‖ ≤ ‖1+w‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, one_mul,
      Complex.conj_re, Complex.normSq_eq_norm_sq]
    change 2 * (‖w‖ - w.re) ≤ (1 - ‖w‖)^2 at hc
    nlinarith
  have hw : 1 + w = ((1+q) * (1-z)) / (1 - (q : ℂ) * z) := by
    dsimp [w, flipDisk]
    field_simp
    ring
  have hp : 0 < ‖1 - (q : ℂ) * z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hd) _
  rw [hw, norm_div, norm_mul, div_pow, mul_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1+q),
    Complex.ofReal_one] at ha
  have hb := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hp).mp ha) 2
  have hw2 : ‖w‖ ^ 2 * ‖1 - (q : ℂ) * z‖ ^ 2 = ‖(q : ℂ) - z‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, show w * (1 - (q : ℂ) * z) = q-z from div_mul_cancel₀ _ hd]
  rw [mul_pow, mul_pow] at hb
  have hb' : 16 * ‖(q : ℂ)-z‖^2 * ‖1 - (q : ℂ)*z‖^2 ≤ ((1+q)^2 * ‖1-z‖^2)^2 := by
    rw [← hw2]
    convert hb using 1
    ring
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub,
    Complex.normSq_sub, Complex.normSq_sub, Complex.normSq_one, map_mul, Complex.normSq_ofReal,
    one_mul, one_mul, Complex.conj_re, Complex.conj_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.conj_re, Complex.normSq_eq_norm_sq] at hb'
  convert hb' using 1
  ring

private theorem algebra_sector (q r x : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (ha : 16 * (q^2 + r^2 - 2*q*x) * (1 + q^2*r^2 - 2*q*x) ≤
      ((1+q)^2 * (1 + r^2 - 2*x))^2) :
    halfEnergy q ^ 2 * (1 + r^2 + 2*x)^2 ≤ 2 * ((1-r^2)^2 - 4*(r^2-x^2)) := by
  rw [halfEnergy, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_right _ (pow_pos (sub_pos.mpr hq') 2)
  convert sub_nonneg.mpr ha using 1
  ring

/-- The shortened interval constrains the energy left after a momentum component
is removed. The right side is quadratic in the low-energy regime. -/
theorem PolynomialTest.sector (h : PolynomialTest z q)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hz : ‖z‖ ≤ 1) :
    halfEnergy q ^ 2 * (1 + ‖z‖^2 + 2*z.re)^2 ≤
      2 * ((1-‖z‖^2)^2 - 4*(‖z‖^2-z.re^2)) := by
  rcases hq'.eq_or_lt with rfl | hl
  · have hc := h.cone hz
    have he : (1-‖z‖^2)^2 - 4*(‖z‖^2-z.re^2) =
        (1-‖z‖)^4 + 4*‖z‖*((1-‖z‖)^2 - 2*(‖z‖-z.re)) + 4*(‖z‖-z.re)^2 := by ring
    rw [he, show halfEnergy 1 = 0 by norm_num [halfEnergy], zero_pow (by norm_num : 2 ≠ 0),
      zero_mul]
    have hn := sub_nonneg.mpr hc
    positivity
  · exact algebra_sector _ _ _ hq hl (raw_flip hq hl hz h)

end TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone
