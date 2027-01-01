module

public import TruthMines.Core.Analysis.BesselEnvelopes
public import TruthMines.Core.Geometry.SphericalRotationalAverage

/-!
# Certified first positive zero of J₁ and positivity of Ω₄

Using the existing integral Bessel kernel and uniform even Taylor
remainder, certify the first positive zero in (3.8317,3.8318) and the
bound Ω₄(t) > 0.0529 for |t| ≤ 3.6. These are exact rational
inequalities, not floating-point evaluations.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.RainbowBessel

open TruthMines.Core.Analysis.BesselEnvelopes

noncomputable section

open Set
open TruthMines.Core.Analysis.BesselKernels
open TruthMines.Core.Geometry.SphericalRotationalAverage

private theorem sphericalOmega_four_eq_omega4_native (x : ℝ) :
    sphericalOmega 4 x = omega4 x := by
  have hW : wallisIntegral 2 = Real.pi/2 := by
    rw [show (2:ℕ) = 0+2 by rfl, wallisIntegral_succ_succ, wallisIntegral_zero]
    push_cast
    ring
  simp only [sphericalOmega, omega4, show (4:ℕ)-2=2 by decide, hW]
  rw [show (1:ℝ)/(Real.pi/2) = 2/Real.pi by field_simp [Real.pi_ne_zero]]

private theorem omega6_pos_of_nonneg_of_le_four {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 4) :
    0 < sphericalOmega 6 x := by
  let q := x^2/4
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq4 : q ≤ 4 := by dsimp [q]; nlinarith [mul_nonneg hx (sub_nonneg.mpr hx4)]
  have h := abs_sphericalOmega_sub_even_series_le 2 3 x
  change |sphericalOmega 6 x - _| ≤ _ at h
  have h' : (1-q/3+q^2/24-q^3/360) ≤ sphericalOmega 6 x := by
    norm_num [Finset.sum_range_succ] at h
    dsimp [q]
    linarith [(abs_le.mp h).1]
  have he : 1-q/3+q^2/24-q^3/360 - 7/45 =
      (4-q)*((4-q)/24+(q^2+4*q+16)/360) := by ring
  have hp : 0 ≤ (4-q)*((4-q)/24+(q^2+4*q+16)/360) := by
    have hq4' : 0 ≤ 4-q := sub_nonneg.mpr hq4
    positivity
  linarith

/-- The four-dimensional Bessel kernel is strictly decreasing before 4. -/
theorem omega4_strictAntiOn_Icc_four : StrictAntiOn omega4 (Icc 0 4) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 4)
    ((continuous_iff_continuousAt.mpr fun x => (hasDerivAt_omega4 x).continuousAt).continuousOn)
  intro x hx
  rw [interior_Icc] at hx
  have hx0 : 0 < x := hx.1
  have hx4 : x < 4 := hx.2
  have hd := hasDerivAt_sphericalOmega 4 x
  have he : sphericalOmega 4 = omega4 := funext sphericalOmega_four_eq_omega4_native
  rw [he] at hd
  rw [hd.deriv]
  have hm := mul_sphericalOmega_add_two (d := 4) (by norm_num) x
  norm_num at hm
  have hp := mul_pos hx0 (omega6_pos_of_nonneg_of_le_four hx0.le hx4.le)
  linarith

private theorem omega4_pos_first_left : 0 < omega4 (38317/10000) := by
  have h := abs_omega4_sub_series_le 16 (38317/10000)
  norm_num [omega4Series, Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).1]

private theorem omega4_neg_first_right : omega4 (38318/10000) < 0 := by
  have h := abs_omega4_sub_series_le 16 (38318/10000)
  norm_num [omega4Series, Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).2]

private theorem omega4_pos_at_eighteen_fifths : (529/10000 : ℝ) < omega4 (18/5) := by
  have h := abs_omega4_sub_series_le 16 (18/5)
  norm_num [omega4Series, Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).1]

private theorem omega4_neg_argument (x : ℝ) : omega4 (-x) = omega4 x := by
  simp only [omega4, neg_mul, Real.cos_neg]

/-- The actual first positive zero of J₁ lies in the specified exact
rational interval. The nonzero preceding range is certified, not assumed. -/
theorem exists_first_positive_zero_besselJ_one :
    ∃ r ∈ Ioo (38317/10000 : ℝ) (38318/10000),
      besselJ 1 r = 0 ∧ ∀ x ∈ Ioo 0 r, 0 < besselJ 1 x := by
  have hcont : Continuous omega4 :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_omega4 x).continuousAt
  obtain ⟨r,hr,hzero⟩ := intermediate_value_Icc' (by norm_num :
    (38317/10000 : ℝ) ≤ 38318/10000) hcont.continuousOn
      ⟨omega4_neg_first_right.le,omega4_pos_first_left.le⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hr4 : r ≤ 4 := hr.2.trans (by norm_num)
  refine ⟨r,⟨lt_of_le_of_ne hr.1 ?_,lt_of_le_of_ne hr.2 ?_⟩,?_,?_⟩
  · intro h
    rw [← h] at hzero
    exact omega4_pos_first_left.ne' hzero
  · intro h
    rw [h] at hzero
    exact omega4_neg_first_right.ne hzero
  · have h := mul_omega4_eq_two_besselJ_one r
    rw [hzero,mul_zero] at h
    linarith
  · intro x hx
    have hpos : 0 < omega4 x := by
      have h := omega4_strictAntiOn_Icc_four
        ⟨hx.1.le,hx.2.le.trans hr4⟩ ⟨hr0.le,hr4⟩ hx.2
      rwa [hzero] at h
    have h := mul_omega4_eq_two_besselJ_one x
    linarith [mul_pos hx.1 hpos]

/-- The required rational uniform lower bound for the normalized J₁
factor, including its removable value at zero. -/
theorem omega4_gt_rainbow_constant {x : ℝ} (hx : |x| ≤ 18/5) :
    (529/10000 : ℝ) < omega4 x := by
  have he : omega4 |x| = omega4 x := by
    rcases le_or_gt 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,omega4_neg_argument]
  rw [← he]
  exact omega4_pos_at_eighteen_fifths.trans_le
    (omega4_strictAntiOn_Icc_four.antitoneOn
      ⟨abs_nonneg _,hx.trans (by norm_num)⟩ (by norm_num) hx)

/-- The radius 3/5 strictly exceeds the stated SU(2) asymptotic-freedom
constant; the comparison is an exact real inequality. -/
theorem su2_asymptoticFreedom_lt_three_fifths :
    (11 : ℝ)/(6*Real.pi) < 3/5 := by
  have h : (3.14 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  apply (div_lt_iff₀ (by positivity : 0 < 6*Real.pi)).2
  linarith

end
end TruthMines.Results.YangMills4DMassGap.RainbowBessel
