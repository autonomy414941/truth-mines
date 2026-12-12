import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import TruthMines.UnitDistanceDensity5D.SphericalProfiles

/-!
# Exact Closed-Form Bessel Extremal Profile and Global Nonnegativity in `ℝ⁵`

Establishes the exact analytic structure of the five-dimensional unit-distance radial-derivative
extremal profile:

1. **First positive zero `y₀ = besselRoot5D` of `Ω₇` (`J_{5/2}`)**:
   Proves that `g7Num t = (3 - t²) sin t - 3 t cos t` vanishes at a unique `y₀ ∈ (3π/2, 2π)`, is
   strictly positive on `(0, y₀)`, and is strictly negative on `(y₀, 9]`, yielding the eleven-digit
   rational enclosure `57634591968 / 10^10 < y₀ < 57634591970 / 10^10` and the global lower bound
   `∀ t : ℝ, omega5 y₀ ≤ omega5 t`.
2. **Closed-form Bessel-extremal constant `B₅* = besselDualOpt`**:
   Defines `B₅* = 3 cos y₀ / (y₀² - 3 + (y₀² + 3) cos y₀)` and proves the sharp rational bracket
   `4223448501 / 10^11 < B₅* < 2111724251 / 50000000000` (`= 0.04223448502 < 0.042234949`).
3. **Factored derivative and global nonnegativity of `extremalProfile`**:
   Defines `H*(t) = B₅* + (1 + B₅*) Ω₅(t) - 3 B₅* sinc(t) + B₅* cos(t)`, proves the exact factored
   derivative `H*'(t) = (t / 15) * (B₅* t² - 3 (1 + B₅*)) * Ω₇(t)`, proves algebraic positivity
   on `[9, ∞)`, and deduces `H*(0) = 1`, `H*(y₀) = 0`, and `∀ t ≥ 0, 0 ≤ H*(t)`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity5D

noncomputable section

open Set

/-! ## Sign Table of `g7Num(t) = (3 - t²) sin t - 3 t cos t` on `(0, 9]` -/

/-- Numerator `(3 - t²) sin t - 3 t cos t` of `Ω₇(t) = 15 * g7Num t / t⁵`. -/
def g7Num (t : ℝ) : ℝ :=
  (3 - t ^ 2) * Real.sin t - 3 * t * Real.cos t

theorem continuous_g7Num : Continuous g7Num := by
  unfold g7Num; fun_prop

theorem omega7_eq_g7Num {t : ℝ} (ht : t ≠ 0) :
    omega7 t = 15 * g7Num t / t ^ 5 := by
  rw [omega7_of_ne_zero ht]; rfl

theorem hasDerivAt_sin_sub_mul_cos (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sin u - u * Real.cos u) (t * Real.sin t) t := by
  have h1 := Real.hasDerivAt_sin t
  have h2 := (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
  convert h1.sub h2 using 1
  ring

theorem hasDerivAt_g7Num (t : ℝ) :
    HasDerivAt g7Num (t * (Real.sin t - t * Real.cos t)) t := by
  unfold g7Num
  have hp : HasDerivAt (fun u : ℝ => 3 - u ^ 2) (-2 * t) t := by
    have h := (hasDerivAt_const t (3 : ℝ)).sub (hasDerivAt_pow 2 t)
    convert h using 1; push_cast; ring
  have h1 := hp.mul (Real.hasDerivAt_sin t)
  have h2 := ((hasDerivAt_id' t).const_mul 3).mul (Real.hasDerivAt_cos t)
  convert h1.sub h2 using 1
  ring

theorem sin_sub_mul_cos_pos_on_Ioc_pi {t : ℝ} (ht : t ∈ Set.Ioc 0 Real.pi) :
    0 < Real.sin t - t * Real.cos t := by
  let f : ℝ → ℝ := fun u => Real.sin u - u * Real.cos u
  have hf0 : f 0 = 0 := by simp [f]
  have hstrict : StrictMonoOn f (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) (by unfold f; fun_prop) ?_
    intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_sin_sub_mul_cos u).deriv]
    exact mul_pos hu.1 (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2)
  have hlt := hstrict ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  rwa [hf0] at hlt

theorem g7Num_pos_on_Ioc_pi {t : ℝ} (ht : t ∈ Set.Ioc 0 Real.pi) :
    0 < g7Num t := by
  have hg0 : g7Num 0 = 0 := by simp [g7Num]
  have hstrict : StrictMonoOn g7Num (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) continuous_g7Num.continuousOn ?_
    intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_g7Num u).deriv]
    exact mul_pos hu.1 (sin_sub_mul_cos_pos_on_Ioc_pi ⟨hu.1, hu.2.le⟩)
  have hlt := hstrict ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  rwa [hg0] at hlt

theorem g7Num_pos_on_Ioc_three_pi_div_two {t : ℝ}
    (ht : t ∈ Set.Ioc 0 (3 * Real.pi / 2)) :
    0 < g7Num t := by
  by_cases hpi : t ≤ Real.pi
  · exact g7Num_pos_on_Ioc_pi ⟨ht.1, hpi⟩
  · push Not at hpi
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have ht_gt3 : 3 < t := lt_trans hpi3 hpi
    have h3t2 : 3 - t ^ 2 < 0 := by nlinarith
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · unfold g7Num
      have hs : Real.sin (3 * Real.pi / 2) = -1 := by
        have : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
        rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
      have hc : Real.cos (3 * Real.pi / 2) = 0 := by
        have : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
        rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      rw [hs, hc]
      nlinarith
    · have hs_neg : Real.sin t < 0 := by
        have hsub : 0 < t - Real.pi := by linarith
        have hsub_lt : t - Real.pi < Real.pi := by linarith
        have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hsub hsub_lt
        have heq : Real.sin t = -Real.sin (t - Real.pi) := by
          have : t = (t - Real.pi) + Real.pi := by ring
          conv_lhs => rw [this, Real.sin_add_pi]
        linarith
      have hc_neg : Real.cos t < 0 := by
        have hsub : -(Real.pi / 2) < t - Real.pi := by linarith
        have hsub_lt : t - Real.pi < Real.pi / 2 := by linarith
        have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨hsub, hsub_lt⟩
        have heq : Real.cos t = -Real.cos (t - Real.pi) := by
          have : t = (t - Real.pi) + Real.pi := by ring
          conv_lhs => rw [this, Real.cos_add_pi]
        linarith
      unfold g7Num
      nlinarith

theorem strictAntiOn_g7Num_fourth_quadrant :
    StrictAntiOn g7Num (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_g7Num.continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_g7Num t).deriv]
  have ht_pos : 0 < t := by linarith [Real.pi_gt_three, ht.1]
  have hs_neg : Real.sin t < 0 := by
    have h1 : 0 < t - Real.pi := by linarith [Real.pi_gt_three, ht.1]
    have h2 : t - Real.pi < Real.pi := by linarith [ht.2]
    have hpos := Real.sin_pos_of_pos_of_lt_pi h1 h2
    have heq : Real.sin t = -Real.sin (t - Real.pi) := by
      have : t = (t - Real.pi) + Real.pi := by ring
      conv_lhs => rw [this, Real.sin_add_pi]
    linarith
  have hc_pos : 0 < Real.cos t := by
    have h1 : -(Real.pi / 2) < t - 2 * Real.pi := by linarith [ht.1]
    have h2 : t - 2 * Real.pi < Real.pi / 2 := by linarith [Real.pi_gt_three, ht.2]
    have hpos := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
    have heq : Real.cos t = Real.cos (t - 2 * Real.pi) := by
      have : t = (t - 2 * Real.pi) + 2 * Real.pi := by ring
      conv_lhs => rw [this, Real.cos_add_two_pi]
    linarith
  have htc : 0 < t * Real.cos t := mul_pos ht_pos hc_pos
  have hdiff : Real.sin t - t * Real.cos t < 0 := by linarith
  exact mul_neg_of_pos_of_neg ht_pos hdiff

theorem g7Num_two_pi_neg : g7Num (2 * Real.pi) < 0 := by
  unfold g7Num
  rw [Real.sin_two_pi, Real.cos_two_pi]
  linarith [Real.pi_gt_three]

private theorem exists_g7Num_root :
    ∃ y ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), g7Num y = 0 := by
  have hle : 3 * Real.pi / 2 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hpos : 0 < g7Num (3 * Real.pi / 2) :=
    g7Num_pos_on_Ioc_three_pi_div_two ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hneg : g7Num (2 * Real.pi) < 0 := g7Num_two_pi_neg
  have h0 : (0 : ℝ) ∈ Set.Icc (g7Num (2 * Real.pi)) (g7Num (3 * Real.pi / 2)) :=
    ⟨hneg.le, hpos.le⟩
  exact intermediate_value_Icc' hle continuous_g7Num.continuousOn h0

/-- The unique first positive root `y₀ ∈ (3π/2, 2π)` of `Ω₇(y₀) = 0` (`J_{5/2}(y₀) = 0`),
approximately `5.76345919689455`. -/
def besselRoot5D : ℝ :=
  Classical.choose exists_g7Num_root

theorem besselRoot5D_mem_Icc :
    besselRoot5D ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi) :=
  (Classical.choose_spec exists_g7Num_root).1

theorem g7Num_besselRoot5D : g7Num besselRoot5D = 0 :=
  (Classical.choose_spec exists_g7Num_root).2

theorem besselRoot5D_mem_Ioo :
    besselRoot5D ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) := by
  rcases besselRoot5D_mem_Icc with ⟨h1, h2⟩
  refine ⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_⟩
  · intro heq
    have hp : 0 < g7Num (3 * Real.pi / 2) :=
      g7Num_pos_on_Ioc_three_pi_div_two ⟨by linarith [Real.pi_pos], le_rfl⟩
    rw [heq, g7Num_besselRoot5D] at hp
    exact lt_irrefl 0 hp
  · intro heq
    have hn := g7Num_two_pi_neg
    rw [← heq, g7Num_besselRoot5D] at hn
    exact lt_irrefl 0 hn

theorem besselRoot5D_pos : 0 < besselRoot5D := by
  linarith [besselRoot5D_mem_Ioo.1, Real.pi_gt_three]

theorem omega7_besselRoot5D : omega7 besselRoot5D = 0 := by
  rw [omega7_eq_g7Num besselRoot5D_pos.ne', g7Num_besselRoot5D, mul_zero, zero_div]

theorem g7Num_pos_of_lt_besselRoot5D {t : ℝ} (ht0 : 0 < t) (ht1 : t < besselRoot5D) :
    0 < g7Num t := by
  by_cases hle : t ≤ 3 * Real.pi / 2
  · exact g7Num_pos_on_Ioc_three_pi_div_two ⟨ht0, hle⟩
  · push Not at hle
    have hanti := strictAntiOn_g7Num_fourth_quadrant
      ⟨hle.le, ht1.le.trans besselRoot5D_mem_Icc.2⟩ besselRoot5D_mem_Icc ht1
    rwa [g7Num_besselRoot5D] at hanti

theorem g7Num_neg_on_Ioc_two_pi {t : ℝ} (ht0 : besselRoot5D < t) (ht1 : t ≤ 2 * Real.pi) :
    g7Num t < 0 := by
  have hanti := strictAntiOn_g7Num_fourth_quadrant
    besselRoot5D_mem_Icc ⟨(besselRoot5D_mem_Icc.1).trans ht0.le, ht1⟩ ht0
  rwa [g7Num_besselRoot5D] at hanti

theorem g7Num_nine_neg : g7Num 9 < 0 := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d4; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by
    have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  let u : ℝ := 3 * Real.pi - 9
  have hu_lo : (4245 / 10000 : ℝ) < u := by dsimp [u]; linarith
  have hu_hi : u < (4248 / 10000 : ℝ) := by dsimp [u]; linarith
  have hsin9 : Real.sin 9 = Real.sin u := by
    have h9 : (9 : ℝ) = (Real.pi - u) + 2 * Real.pi := by dsimp [u]; ring
    rw [h9, Real.sin_add_two_pi, Real.sin_pi_sub]
  have hcos9 : Real.cos 9 = -Real.cos u := by
    have h9 : (9 : ℝ) = (Real.pi - u) + 2 * Real.pi := by dsimp [u]; ring
    rw [h9, Real.cos_add_two_pi, Real.cos_pi_sub]
  have hsin_lb : u - u ^ 3 / 6 ≤ Real.sin u := sin_ge_deg3 (by linarith)
  have hcos_ub : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := cos_le_one_sub_sq_add_pow_four u
  have hpoly_sin : (4117 / 10000 : ℝ) ≤ u - u ^ 3 / 6 := by
    have hu3 : u ^ 3 ≤ (4248 / 10000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hu_hi.le 3
    linarith
  have hpoly_cos : 1 - u ^ 2 / 2 + u ^ 4 / 24 ≤ (9120 / 10000 : ℝ) := by
    have hu2 : (4245 / 10000 : ℝ) ^ 2 ≤ u ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hu_lo.le 2
    have hu4 : u ^ 4 ≤ (4248 / 10000 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by linarith) hu_hi.le 4
    linarith
  unfold g7Num
  rw [hsin9, hcos9]
  linarith

theorem g7Num_neg_of_gt_besselRoot5D_le_nine {t : ℝ}
    (ht0 : besselRoot5D < t) (ht1 : t ≤ 9) :
    g7Num t < 0 := by
  by_cases h2pi : t ≤ 2 * Real.pi
  · exact g7Num_neg_on_Ioc_two_pi ht0 h2pi
  · push Not at h2pi
    by_cases h5pi2 : t ≤ 5 * Real.pi / 2
    · have h3t2 : 3 - t ^ 2 < 0 := by
        have : 6 < t := by linarith [Real.pi_gt_three]
        nlinarith
      rcases eq_or_lt_of_le h5pi2 with rfl | hlt
      · unfold g7Num
        have hs : Real.sin (5 * Real.pi / 2) = 1 := by
          have : (5 * Real.pi / 2 : ℝ) = Real.pi / 2 + 2 * Real.pi := by ring
          rw [this, Real.sin_add_two_pi, Real.sin_pi_div_two]
        have hc : Real.cos (5 * Real.pi / 2) = 0 := by
          have : (5 * Real.pi / 2 : ℝ) = Real.pi / 2 + 2 * Real.pi := by ring
          rw [this, Real.cos_add_two_pi, Real.cos_pi_div_two]
        rw [hs, hc]
        linarith
      · have hs_pos : 0 < Real.sin t := by
          have h1 : 0 < t - 2 * Real.pi := by linarith
          have h2 : t - 2 * Real.pi < Real.pi := by linarith [Real.pi_gt_three]
          have hpos := Real.sin_pos_of_pos_of_lt_pi h1 h2
          have heq : Real.sin t = Real.sin (t - 2 * Real.pi) := by
            have : t = (t - 2 * Real.pi) + 2 * Real.pi := by ring
            conv_lhs => rw [this, Real.sin_add_two_pi]
          linarith
        have hc_pos : 0 < Real.cos t := by
          have h1 : -(Real.pi / 2) < t - 2 * Real.pi := by linarith [Real.pi_gt_three]
          have h2 : t - 2 * Real.pi < Real.pi / 2 := by linarith
          have hpos := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
          have heq : Real.cos t = Real.cos (t - 2 * Real.pi) := by
            have : t = (t - 2 * Real.pi) + 2 * Real.pi := by ring
            conv_lhs => rw [this, Real.cos_add_two_pi]
          linarith
        have ht_pos : 0 < t := by linarith [Real.pi_gt_three]
        unfold g7Num
        nlinarith [mul_pos ht_pos hc_pos]
    · push Not at h5pi2
      have h9_lt_3pi : (9 : ℝ) < 3 * Real.pi := by
        have := Real.pi_gt_d2; norm_num at this; linarith
      have hmono : StrictMonoOn g7Num (Set.Icc (5 * Real.pi / 2) 9) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_g7Num.continuousOn ?_
        intro u hu
        rw [interior_Icc] at hu
        rw [(hasDerivAt_g7Num u).deriv]
        have hu_pos : 0 < u := by linarith [Real.pi_gt_three, hu.1]
        have hs_pos : 0 < Real.sin u := by
          have h1 : 0 < u - 2 * Real.pi := by linarith [Real.pi_gt_three, hu.1]
          have h2 : u - 2 * Real.pi < Real.pi := by linarith [hu.2]
          have hpos := Real.sin_pos_of_pos_of_lt_pi h1 h2
          have heq : Real.sin u = Real.sin (u - 2 * Real.pi) := by
            have : u = (u - 2 * Real.pi) + 2 * Real.pi := by ring
            conv_lhs => rw [this, Real.sin_add_two_pi]
          linarith
        have hc_neg : Real.cos u < 0 := by
          have h1 : -(Real.pi / 2) < u - 3 * Real.pi := by linarith [hu.1]
          have h2 : u - 3 * Real.pi < Real.pi / 2 := by linarith [Real.pi_gt_three, hu.2]
          have hpos := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
          have heq : Real.cos u = -Real.cos (u - 3 * Real.pi) := by
            have : u = ((u - 3 * Real.pi) + Real.pi) + 2 * Real.pi := by ring
            conv_lhs => rw [this, Real.cos_add_two_pi, Real.cos_add_pi]
          linarith
        have huc : u * Real.cos u < 0 := mul_neg_of_pos_of_neg hu_pos hc_neg
        exact mul_pos hu_pos (by linarith)
      rcases eq_or_lt_of_le ht1 with rfl | hlt9
      · exact g7Num_nine_neg
      · exact lt_trans (hmono ⟨h5pi2.le, ht1⟩ ⟨by linarith, le_rfl⟩ hlt9) g7Num_nine_neg

theorem omega7_pos_of_lt_besselRoot5D {t : ℝ} (ht0 : 0 < t) (ht1 : t < besselRoot5D) :
    0 < omega7 t := by
  rw [omega7_eq_g7Num ht0.ne']
  have hg := g7Num_pos_of_lt_besselRoot5D ht0 ht1
  positivity

theorem omega7_neg_of_gt_besselRoot5D_le_nine {t : ℝ}
    (ht0 : besselRoot5D < t) (ht1 : t ≤ 9) :
    omega7 t < 0 := by
  have ht_pos : 0 < t := lt_trans besselRoot5D_pos ht0
  rw [omega7_eq_g7Num ht_pos.ne']
  have hg := g7Num_neg_of_gt_besselRoot5D_le_nine ht0 ht1
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos ht_pos 5)

/-! ## Eleven-Digit Enclosure of `y₀ = besselRoot5D`, Algebraic Identities, and Global Minimum of `Ω₅` -/

theorem besselRoot5D_gt_rat : (57634591968 / 10000000000 : ℝ) < besselRoot5D := by
  let y_lo : ℝ := 57634591968 / 10000000000
  change y_lo < besselRoot5D
  have hpi_lo : (314159265358979323846 / 10 ^ 20 : ℝ) < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (314159265358979323847 / 10 ^ 20 : ℝ) := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hy_mem : y_lo ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi) := by
    dsimp [y_lo]; constructor <;> linarith
  let u : ℝ := 2 * Real.pi - y_lo
  let u_lo : ℝ := 51972611037 / 10 ^ 11
  have hu_gt : u_lo < u := by dsimp [u, u_lo, y_lo]; linarith
  have hu_le : u ≤ 1 := by dsimp [u, y_lo]; linarith
  have hsin_mono : Real.sin u_lo ≤ Real.sin u := by
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ hu_gt.le
    · dsimp [u_lo]; linarith
    · linarith
  have hcos_anti : Real.cos u ≤ Real.cos u_lo := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [u_lo]; norm_num) ?_ hu_gt.le
    linarith
  have hsin_poly := sin_ge_deg11 (z := u_lo) (by dsimp [u_lo]; norm_num)
  have hcos_poly := cos_le_deg12 u_lo
  have hsin_rat : (49664243253 / 10 ^ 11 : ℝ) < Real.sin u := by
    have hp : (49664243253 / 10 ^ 11 : ℝ) <
        u_lo - u_lo ^ 3 / 6 + u_lo ^ 5 / 120 - u_lo ^ 7 / 5040 +
          u_lo ^ 9 / 362880 - u_lo ^ 11 / 39916800 := by
      dsimp [u_lo]; norm_num
    exact lt_of_lt_of_le hp (hsin_poly.trans hsin_mono)
  have hcos_rat : Real.cos u < (86795523745 / 10 ^ 11 : ℝ) := by
    have hp :
        1 - u_lo ^ 2 / 2 + u_lo ^ 4 / 24 - u_lo ^ 6 / 720 + u_lo ^ 8 / 40320 -
          u_lo ^ 10 / 3628800 + u_lo ^ 12 / 479001600 < (86795523745 / 10 ^ 11 : ℝ) := by
      dsimp [u_lo]; norm_num
    exact lt_of_le_of_lt (hcos_anti.trans hcos_poly) hp
  have hsin_y : Real.sin y_lo = -Real.sin u := by
    have : y_lo = -u + 2 * Real.pi := by dsimp [u]; ring
    rw [this, Real.sin_add_two_pi, Real.sin_neg]
  have hcos_y : Real.cos y_lo = Real.cos u := by
    have : y_lo = -u + 2 * Real.pi := by dsimp [u]; ring
    rw [this, Real.cos_add_two_pi, Real.cos_neg]
  have hg_pos : 0 < g7Num y_lo := by
    have hg_eq : g7Num y_lo = (y_lo ^ 2 - 3) * Real.sin u - 3 * y_lo * Real.cos u := by
      unfold g7Num; rw [hsin_y, hcos_y]; ring
    rw [hg_eq]
    have hy2 : (0 : ℝ) < y_lo ^ 2 - 3 := by dsimp [y_lo]; norm_num
    have hy0 : (0 : ℝ) < 3 * y_lo := by dsimp [y_lo]; norm_num
    have h1 : (y_lo ^ 2 - 3) * (49664243253 / 10 ^ 11) < (y_lo ^ 2 - 3) * Real.sin u :=
      mul_lt_mul_of_pos_left hsin_rat hy2
    have h2 : 3 * y_lo * Real.cos u < 3 * y_lo * (86795523745 / 10 ^ 11) :=
      mul_lt_mul_of_pos_left hcos_rat hy0
    have hnum : (0 : ℝ) < (y_lo ^ 2 - 3) * (49664243253 / 10 ^ 11) -
        3 * y_lo * (86795523745 / 10 ^ 11) := by
      dsimp [y_lo]; norm_num
    exact lt_trans hnum (sub_lt_sub h1 h2)
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [← heq, g7Num_besselRoot5D] at hg_pos; exact lt_irrefl 0 hg_pos
  · exact lt_asymm hg_pos (g7Num_neg_on_Ioc_two_pi hlt hy_mem.2)

theorem besselRoot5D_lt_rat : besselRoot5D < (57634591970 / 10000000000 : ℝ) := by
  let y_hi : ℝ := 57634591970 / 10000000000
  change besselRoot5D < y_hi
  have hpi_lo : (314159265358979323846 / 10 ^ 20 : ℝ) < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (314159265358979323847 / 10 ^ 20 : ℝ) := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  let u : ℝ := 2 * Real.pi - y_hi
  let u_hi : ℝ := 51972611018 / 10 ^ 11
  have hu_pos : 0 < u := by dsimp [u, y_hi]; linarith
  have hu_lt : u < u_hi := by dsimp [u, u_hi, y_hi]; linarith
  have hsin_mono : Real.sin u ≤ Real.sin u_hi := by
    refine Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ?_ hu_lt.le
    dsimp [u_hi]; linarith
  have hcos_anti : Real.cos u_hi ≤ Real.cos u := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi hu_pos.le ?_ hu_lt.le
    dsimp [u_hi]; linarith
  have hsin_poly := sin_le_deg9 (z := u_hi) (by dsimp [u_hi]; norm_num)
  have hcos_poly := cos_ge_deg10 u_hi
  have hsin_rat : Real.sin u < (49664243239 / 10 ^ 11 : ℝ) := by
    have hp :
        u_hi - u_hi ^ 3 / 6 + u_hi ^ 5 / 120 - u_hi ^ 7 / 5040 + u_hi ^ 9 / 362880 <
          (49664243239 / 10 ^ 11 : ℝ) := by
      dsimp [u_hi]; norm_num
    exact lt_of_le_of_lt (hsin_mono.trans hsin_poly) hp
  have hcos_rat : (86795523753 / 10 ^ 11 : ℝ) < Real.cos u := by
    have hp : (86795523753 / 10 ^ 11 : ℝ) <
        1 - u_hi ^ 2 / 2 + u_hi ^ 4 / 24 - u_hi ^ 6 / 720 + u_hi ^ 8 / 40320 -
          u_hi ^ 10 / 3628800 := by
      dsimp [u_hi]; norm_num
    exact lt_of_lt_of_le hp (hcos_poly.trans hcos_anti)
  have hsin_y : Real.sin y_hi = -Real.sin u := by
    have : y_hi = -u + 2 * Real.pi := by dsimp [u]; ring
    rw [this, Real.sin_add_two_pi, Real.sin_neg]
  have hcos_y : Real.cos y_hi = Real.cos u := by
    have : y_hi = -u + 2 * Real.pi := by dsimp [u]; ring
    rw [this, Real.cos_add_two_pi, Real.cos_neg]
  have hg_neg : g7Num y_hi < 0 := by
    have hg_eq : g7Num y_hi = (y_hi ^ 2 - 3) * Real.sin u - 3 * y_hi * Real.cos u := by
      unfold g7Num; rw [hsin_y, hcos_y]; ring
    rw [hg_eq]
    have hy2 : (0 : ℝ) < y_hi ^ 2 - 3 := by dsimp [y_hi]; norm_num
    have hy0 : (0 : ℝ) < 3 * y_hi := by dsimp [y_hi]; norm_num
    have h1 : (y_hi ^ 2 - 3) * Real.sin u < (y_hi ^ 2 - 3) * (49664243239 / 10 ^ 11) :=
      mul_lt_mul_of_pos_left hsin_rat hy2
    have h2 : 3 * y_hi * (86795523753 / 10 ^ 11) < 3 * y_hi * Real.cos u :=
      mul_lt_mul_of_pos_left hcos_rat hy0
    have hnum : (y_hi ^ 2 - 3) * (49664243239 / 10 ^ 11) -
        3 * y_hi * (86795523753 / 10 ^ 11) < (0 : ℝ) := by
      dsimp [y_hi]; norm_num
    exact lt_trans (sub_lt_sub h1 h2) hnum
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · rw [heq, g7Num_besselRoot5D] at hg_neg; exact lt_irrefl 0 hg_neg
  · have hy_pos : 0 < y_hi := by dsimp [y_hi]; norm_num
    exact lt_asymm hg_neg (g7Num_pos_of_lt_besselRoot5D hy_pos hlt)

theorem cos_besselRoot5D_bounds :
    (86795523743 / 10 ^ 11 : ℝ) < Real.cos besselRoot5D ∧
      Real.cos besselRoot5D < (86795523755 / 10 ^ 11 : ℝ) := by
  have hy_lo := besselRoot5D_gt_rat
  have hy_hi := besselRoot5D_lt_rat
  have hpi_lo : (314159265358979323846 / 10 ^ 20 : ℝ) < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (314159265358979323847 / 10 ^ 20 : ℝ) := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  let u : ℝ := 2 * Real.pi - besselRoot5D
  let u_min : ℝ := 51972611017 / 10 ^ 11
  let u_max : ℝ := 51972611038 / 10 ^ 11
  have hu_min_nn : 0 ≤ u_min := by dsimp [u_min]; norm_num
  have hu_max_le_pi : u_max ≤ Real.pi := by dsimp [u_max]; linarith
  have hu_gt : u_min < u := by dsimp [u, u_min]; linarith
  have hu_lt : u < u_max := by dsimp [u, u_max]; linarith
  have hcos_eq : Real.cos besselRoot5D = Real.cos u := by
    have : besselRoot5D = -u + 2 * Real.pi := by dsimp [u]; ring
    rw [this, Real.cos_add_two_pi, Real.cos_neg]
  rw [hcos_eq]
  have hc_lo : Real.cos u_max ≤ Real.cos u :=
    Real.cos_le_cos_of_nonneg_of_le_pi (hu_min_nn.trans hu_gt.le) hu_max_le_pi hu_lt.le
  have hc_hi : Real.cos u ≤ Real.cos u_min :=
    Real.cos_le_cos_of_nonneg_of_le_pi hu_min_nn (hu_lt.le.trans hu_max_le_pi) hu_gt.le
  have hp_lo := cos_ge_deg10 u_max
  have hp_hi := cos_le_deg12 u_min
  constructor
  · have hnum : (86795523743 / 10 ^ 11 : ℝ) <
        1 - u_max ^ 2 / 2 + u_max ^ 4 / 24 - u_max ^ 6 / 720 + u_max ^ 8 / 40320 -
          u_max ^ 10 / 3628800 := by
      dsimp [u_max]; norm_num
    exact lt_of_lt_of_le hnum (hp_lo.trans hc_lo)
  · have hnum :
        1 - u_min ^ 2 / 2 + u_min ^ 4 / 24 - u_min ^ 6 / 720 + u_min ^ 8 / 40320 -
          u_min ^ 10 / 3628800 + u_min ^ 12 / 479001600 < (86795523755 / 10 ^ 11 : ℝ) := by
      dsimp [u_min]; norm_num
    exact lt_of_le_of_lt (hc_hi.trans hp_hi) hnum

theorem besselRoot5D_sq_sub_three_pos : 0 < besselRoot5D ^ 2 - 3 := by
  have hy := besselRoot5D_gt_rat
  nlinarith

theorem sin_besselRoot5D_eq :
    Real.sin besselRoot5D =
      -(3 * besselRoot5D * Real.cos besselRoot5D) / (besselRoot5D ^ 2 - 3) := by
  have hg := g7Num_besselRoot5D
  unfold g7Num at hg
  have hne : besselRoot5D ^ 2 - 3 ≠ 0 := besselRoot5D_sq_sub_three_pos.ne'
  rw [eq_div_iff hne]
  linarith

theorem omega5_besselRoot5D_eq :
    omega5 besselRoot5D = -(3 * Real.cos besselRoot5D) / (besselRoot5D ^ 2 - 3) := by
  have hy0 : besselRoot5D ≠ 0 := besselRoot5D_pos.ne'
  have hne : besselRoot5D ^ 2 - 3 ≠ 0 := besselRoot5D_sq_sub_three_pos.ne'
  rw [omega5_of_ne_zero hy0, sin_besselRoot5D_eq]
  field_simp [hy0, hne]
  ring

theorem sinc_besselRoot5D_eq :
    Real.sinc besselRoot5D = omega5 besselRoot5D := by
  have hy0 : besselRoot5D ≠ 0 := besselRoot5D_pos.ne'
  have hne : besselRoot5D ^ 2 - 3 ≠ 0 := besselRoot5D_sq_sub_three_pos.ne'
  rw [Real.sinc_of_ne_zero hy0, sin_besselRoot5D_eq, omega5_besselRoot5D_eq]
  field_simp [hy0, hne]

theorem omega5_besselRoot5D_neg : omega5 besselRoot5D < 0 := by
  rw [omega5_besselRoot5D_eq]
  have hc : 0 < Real.cos besselRoot5D := lt_trans (by norm_num) cos_besselRoot5D_bounds.1
  exact div_neg_of_neg_of_pos (by linarith) besselRoot5D_sq_sub_three_pos

theorem antitoneOn_omega5_Icc_besselRoot :
    AntitoneOn omega5 (Set.Icc 0 besselRoot5D) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 besselRoot5D) continuous_omega5.continuousOn
    (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Icc] at ht
    exact (hasDerivAt_omega5_omega7 ht.1.ne').differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht
    rw [(hasDerivAt_omega5_omega7 ht.1.ne').deriv]
    have hom7 := omega7_pos_of_lt_besselRoot5D ht.1 ht.2
    nlinarith [ht.1]

theorem monotoneOn_omega5_Icc_besselRoot_nine :
    MonotoneOn omega5 (Set.Icc besselRoot5D 9) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc besselRoot5D 9) continuous_omega5.continuousOn
    (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Icc] at ht
    exact (hasDerivAt_omega5_omega7 (lt_trans besselRoot5D_pos ht.1).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht
    have ht_pos : 0 < t := lt_trans besselRoot5D_pos ht.1
    rw [(hasDerivAt_omega5_omega7 ht_pos.ne').deriv]
    have hom7 := omega7_neg_of_gt_besselRoot5D_le_nine ht.1 ht.2.le
    nlinarith

/-- **Global Minimum Theorem for `Ω₅`**:
The five-dimensional spherical Bessel profile `omega5` achieves its global minimum on `ℝ` at
`± besselRoot5D`: `omega5 besselRoot5D ≤ omega5 t` for every `t ∈ ℝ`. -/
theorem omega5_ge_besselRoot5D (t : ℝ) : omega5 besselRoot5D ≤ omega5 t := by
  wlog ht : 0 ≤ t generalizing t
  · push Not at ht
    have h := this (-t) (by linarith)
    rwa [omega5_neg] at h
  · by_cases h1 : t ≤ besselRoot5D
    · exact antitoneOn_omega5_Icc_besselRoot ⟨ht, h1⟩ ⟨besselRoot5D_pos.le, le_rfl⟩ h1
    · push Not at h1
      by_cases h9 : t ≤ 9
      · exact monotoneOn_omega5_Icc_besselRoot_nine ⟨le_rfl, besselRoot5D_lt_rat.le.trans (by norm_num)⟩
          ⟨h1.le, h9⟩ h1.le
      · push Not at h9
        have htail := abs_omega5_le_tail (lt_trans (by norm_num : (0 : ℝ) < 9) h9)
        have hsmall : 3 * (t + 1) / t ^ 3 ≤ (10 / 243 : ℝ) := by
          rw [div_le_iff₀ (pow_pos (by linarith : (0 : ℝ) < t) 3)]
          nlinarith [sq_nonneg (t - 9)]
        have hom_lb : -(10 / 243 : ℝ) ≤ omega5 t := by
          have := (abs_le.mp (htail.trans hsmall)).1
          linarith
        have hroot_ub : omega5 besselRoot5D < -(10 / 243 : ℝ) := by
          rw [omega5_besselRoot5D_eq]
          have hc := cos_besselRoot5D_bounds.1
          have hy := besselRoot5D_lt_rat
          have hy_pos := besselRoot5D_pos
          have hden : 0 < besselRoot5D ^ 2 - 3 := besselRoot5D_sq_sub_three_pos
          rw [div_lt_iff₀ hden]
          nlinarith
        linarith

/-! ## Closed-Form Bessel-Extremal Constant `B₅* = besselDualOpt` and Sharp Rational Bracket -/

/-- Common denominator `y₀² - 3 + (y₀² + 3) cos y₀ > 0` of the closed-form 5D dual weights. -/
def besselDualDen : ℝ :=
  besselRoot5D ^ 2 - 3 + (besselRoot5D ^ 2 + 3) * Real.cos besselRoot5D

theorem besselDualDen_pos : 0 < besselDualDen := by
  unfold besselDualDen
  have hc : 0 < Real.cos besselRoot5D := lt_trans (by norm_num) cos_besselRoot5D_bounds.1
  have hy := besselRoot5D_sq_sub_three_pos
  nlinarith

/-- The exact closed-form Bessel-extremal upper bound `B₅* = 3 cos y₀ / (y₀² - 3 + (y₀² + 3) cos y₀)`
for the radial-derivative spectral dual in `ℝ⁵` (`≈ 0.0422344850146194`). -/
def besselDualOpt : ℝ :=
  3 * Real.cos besselRoot5D / besselDualDen

theorem besselDualOpt_pos : 0 < besselDualOpt := by
  unfold besselDualOpt
  have hc : 0 < Real.cos besselRoot5D := lt_trans (by norm_num) cos_besselRoot5D_bounds.1
  exact div_pos (by linarith) besselDualDen_pos

theorem besselDualOpt_gt_rat : (4223448501 / 100000000000 : ℝ) < besselDualOpt := by
  unfold besselDualOpt besselDualDen
  have hy_hi := besselRoot5D_lt_rat
  have hy_pos := besselRoot5D_pos
  have hc_lo := cos_besselRoot5D_bounds.1
  have hden_pos := besselDualDen_pos
  unfold besselDualDen at hden_pos
  rw [lt_div_iff₀ hden_pos]
  have hy2_hi : besselRoot5D ^ 2 < (57634591970 / 10000000000 : ℝ) ^ 2 :=
    sq_lt_sq' (by linarith) hy_hi
  nlinarith

theorem besselDualOpt_lt_rat : besselDualOpt < (2111724251 / 50000000000 : ℝ) := by
  unfold besselDualOpt besselDualDen
  have hy_lo := besselRoot5D_gt_rat
  have hc_hi := cos_besselRoot5D_bounds.2
  have hc_pos : 0 < Real.cos besselRoot5D := lt_trans (by norm_num) cos_besselRoot5D_bounds.1
  have hden_pos := besselDualDen_pos
  unfold besselDualDen at hden_pos
  rw [div_lt_iff₀ hden_pos]
  have hy2_lo : (57634591968 / 10000000000 : ℝ) ^ 2 < besselRoot5D ^ 2 :=
    sq_lt_sq' (by linarith) hy_lo
  nlinarith

/-! ## Factored Derivative and Global Nonnegativity of `extremalProfile` -/

/-- Exact closed-form 5D extremal radial dual profile
`H*(t) = B₅* + (1 + B₅*) Ω₅(t) - 3 B₅* sinc(t) + B₅* cos(t)`. -/
def extremalProfile (t : ℝ) : ℝ :=
  besselDualOpt + (1 + besselDualOpt) * omega5 t -
    3 * besselDualOpt * Real.sinc t + besselDualOpt * Real.cos t

theorem continuous_extremalProfile : Continuous extremalProfile := by
  unfold extremalProfile
  exact (((continuous_const.add (continuous_const.mul continuous_omega5)).sub
    (continuous_const.mul Real.continuous_sinc)).add (continuous_const.mul Real.continuous_cos))

@[simp]
theorem extremalProfile_zero : extremalProfile 0 = 1 := by
  unfold extremalProfile
  simp only [omega5_zero, Real.sinc_zero, Real.cos_zero]
  ring

theorem extremalProfile_besselRoot5D : extremalProfile besselRoot5D = 0 := by
  unfold extremalProfile
  rw [sinc_besselRoot5D_eq]
  have hrew :
      besselDualOpt + (1 + besselDualOpt) * omega5 besselRoot5D -
          3 * besselDualOpt * omega5 besselRoot5D + besselDualOpt * Real.cos besselRoot5D =
        omega5 besselRoot5D +
          besselDualOpt * (1 - 2 * omega5 besselRoot5D + Real.cos besselRoot5D) := by
    ring
  rw [hrew, omega5_besselRoot5D_eq]
  unfold besselDualOpt besselDualDen
  have hne1 : besselRoot5D ^ 2 - 3 ≠ 0 := besselRoot5D_sq_sub_three_pos.ne'
  have hne2 : besselRoot5D ^ 2 - 3 + (besselRoot5D ^ 2 + 3) * Real.cos besselRoot5D ≠ 0 :=
    besselDualDen_pos.ne'
  have hcomb :
      1 - 2 * (-(3 * Real.cos besselRoot5D) / (besselRoot5D ^ 2 - 3)) + Real.cos besselRoot5D =
        (besselRoot5D ^ 2 - 3 + (besselRoot5D ^ 2 + 3) * Real.cos besselRoot5D) /
          (besselRoot5D ^ 2 - 3) := by
    rw [eq_div_iff hne1]
    have h1 : (-(3 * Real.cos besselRoot5D) / (besselRoot5D ^ 2 - 3)) * (besselRoot5D ^ 2 - 3) =
        -(3 * Real.cos besselRoot5D) := div_mul_cancel₀ _ hne1
    nlinarith
  rw [hcomb]
  have hmul :
      3 * Real.cos besselRoot5D /
          (besselRoot5D ^ 2 - 3 + (besselRoot5D ^ 2 + 3) * Real.cos besselRoot5D) *
        ((besselRoot5D ^ 2 - 3 + (besselRoot5D ^ 2 + 3) * Real.cos besselRoot5D) /
          (besselRoot5D ^ 2 - 3)) =
        3 * Real.cos besselRoot5D / (besselRoot5D ^ 2 - 3) := by
    rw [div_mul_div_cancel₀ hne2]
  rw [hmul]
  ring

/-- **Exact Factored Derivative Identity for `extremalProfile`**:
For every `t ≠ 0`, `H*'(t) = (t / 15) * (B₅* t² - 3 (1 + B₅*)) * Ω₇(t)`. -/
theorem hasDerivAt_extremalProfile {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt extremalProfile
      ((t / 15) * (besselDualOpt * t ^ 2 - 3 * (1 + besselDualOpt)) * omega7 t) t := by
  unfold extremalProfile
  have hd_om5 := (hasDerivAt_omega5_omega7 ht).const_mul (1 + besselDualOpt)
  have hd_sinc := (hasDerivAt_sinc_omega5 ht).const_mul (3 * besselDualOpt)
  have hd_cos := (Real.hasDerivAt_cos t).const_mul besselDualOpt
  have htot := (((hasDerivAt_const t besselDualOpt).add hd_om5).sub hd_sinc).add hd_cos
  refine htot.congr_deriv ?_
  rw [omega5_of_ne_zero ht, omega7_of_ne_zero ht]
  field_simp [ht]
  ring

/-- **Pure-Algebraic Completing-the-Square Tail Positivity (`t ≥ 9`)**:
For every `t ≥ 9`, `0 < extremalProfile t`. -/
theorem extremalProfile_pos_of_nine_le {t : ℝ} (ht : 9 ≤ t) :
    0 < extremalProfile t := by
  have ht_pos : 0 < t := by linarith
  have h1c_nn : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  let u : ℝ := Real.sqrt (1 + Real.cos t)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 1 + Real.cos t := Real.sq_sqrt h1c_nn
  have hcos_eq : Real.cos t = u ^ 2 - 1 := by linarith
  have hsin_sq : Real.sin t ^ 2 ≤ 2 * u ^ 2 := by
    have hid : Real.sin t ^ 2 = (1 - Real.cos t) * (1 + Real.cos t) := by
      have := Real.sin_sq_add_cos_sq t; nlinarith
    have h1mc : 1 - Real.cos t ≤ 2 := by linarith [Real.neg_one_le_cos t]
    rw [hid, ← hu2]
    nlinarith [sq_nonneg u]
  have habs_sin_u : |Real.sin t| ≤ Real.sqrt 2 * u := by
    have h1 : |Real.sin t| ^ 2 ≤ (Real.sqrt 2 * u) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact hsin_sq
    have h2 : 0 ≤ Real.sqrt 2 * u := mul_nonneg (Real.sqrt_nonneg 2) hu_nn
    nlinarith [abs_nonneg (Real.sin t)]
  have hB_lo := besselDualOpt_gt_rat
  have hB_hi := besselDualOpt_lt_rat
  have hB_pos := besselDualOpt_pos
  have hexp :
      t ^ 2 * extremalProfile t =
        (besselDualOpt - 3 * (1 + besselDualOpt) / t ^ 2) * (t * u) ^ 2 -
          3 * besselDualOpt * t * Real.sin t +
          3 * (1 + besselDualOpt) + 3 * (1 + besselDualOpt) * Real.sin t / t := by
    unfold extremalProfile
    rw [omega5_of_ne_zero ht_pos.ne', Real.sinc_of_ne_zero ht_pos.ne', hcos_eq]
    field_simp [ht_pos.ne']
    ring
  let A : ℝ := besselDualOpt - 3 * (1 + besselDualOpt) / t ^ 2
  have ht2_ge : (81 : ℝ) ≤ t ^ 2 := by nlinarith
  have hdiv_le : 3 * (1 + besselDualOpt) / t ^ 2 ≤ 3 * (1 + besselDualOpt) / 81 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) ht2_ge
  have hA_lo : (36 / 10000 : ℝ) < A := by dsimp [A]; linarith
  let X : ℝ := t * u
  have htsin : t * Real.sin t ≤ Real.sqrt 2 * X := by
    dsimp [X]
    have h1 : Real.sin t ≤ |Real.sin t| := le_abs_self _
    have h2 : Real.sin t ≤ Real.sqrt 2 * u := h1.trans habs_sin_u
    nlinarith
  have hrem_lb : -(3 * (1 + besselDualOpt) / 9) ≤ 3 * (1 + besselDualOpt) * Real.sin t / t := by
    have h1 : -1 ≤ Real.sin t := Real.neg_one_le_sin t
    have h2 : -(3 * (1 + besselDualOpt)) ≤ 3 * (1 + besselDualOpt) * Real.sin t := by nlinarith
    have h3 : -(3 * (1 + besselDualOpt)) / t ≤ 3 * (1 + besselDualOpt) * Real.sin t / t :=
      div_le_div_of_nonneg_right h2 ht_pos.le
    have h4 : 3 * (1 + besselDualOpt) / t ≤ 3 * (1 + besselDualOpt) / 9 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) ht
    linarith [neg_div t (3 * (1 + besselDualOpt))]
  have hquad :
      0 < A * X ^ 2 - 3 * besselDualOpt * (Real.sqrt 2 * X) +
        3 * (1 + besselDualOpt) * (8 / 9 : ℝ) := by
    have hsq_complete :
        A * X ^ 2 - 3 * besselDualOpt * (Real.sqrt 2 * X) =
          A * (X - 3 * besselDualOpt * Real.sqrt 2 / (2 * A)) ^ 2 -
            9 * besselDualOpt ^ 2 / (2 * A) := by
      have hA_ne : A ≠ 0 := (lt_trans (by norm_num) hA_lo).ne'
      have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hA_ne]
      nlinarith [hrt2]
    rw [hsq_complete]
    have hnn : 0 ≤ A * (X - 3 * besselDualOpt * Real.sqrt 2 / (2 * A)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hA_pos : 0 < 2 * A := by linarith
    have hterm : 9 * besselDualOpt ^ 2 / (2 * A) < 3 * (1 + besselDualOpt) * (8 / 9 : ℝ) := by
      rw [div_lt_iff₀ hA_pos]
      nlinarith
    linarith
  have ht2_prof : 0 < t ^ 2 * extremalProfile t := by
    rw [hexp]
    dsimp [A, X] at hquad htsin ⊢
    nlinarith
  exact pos_of_mul_pos_right ht2_prof (sq_nonneg t)

/-- **Global Nonnegativity of the Closed-Form 5D Extremal Profile**:
`0 ≤ extremalProfile t` for every `t ≥ 0`. -/
theorem extremalProfile_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ extremalProfile t := by
  by_cases h1 : t ≤ besselRoot5D
  · have hanti : AntitoneOn extremalProfile (Set.Icc 0 besselRoot5D) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 besselRoot5D)
        continuous_extremalProfile.continuousOn (fun u hu => ?_) (fun u hu => ?_)
      · rw [interior_Icc] at hu
        exact (hasDerivAt_extremalProfile hu.1.ne').differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hu
        rw [(hasDerivAt_extremalProfile hu.1.ne').deriv]
        have hom7 := omega7_pos_of_lt_besselRoot5D hu.1 hu.2
        have hu_lt6 : u < 6 := lt_trans hu.2 (lt_trans besselRoot5D_lt_rat (by norm_num))
        have hfac_neg : besselDualOpt * u ^ 2 - 3 * (1 + besselDualOpt) < 0 := by
          have hu2 : u ^ 2 < 36 := by nlinarith [hu.1]
          nlinarith [besselDualOpt_lt_rat, besselDualOpt_pos]
        have hprod_neg : (besselDualOpt * u ^ 2 - 3 * (1 + besselDualOpt)) * omega7 u < 0 :=
          mul_neg_of_neg_of_pos hfac_neg hom7
        nlinarith [hu.1, hprod_neg]
    have hle := hanti ⟨ht, h1⟩ ⟨besselRoot5D_pos.le, le_rfl⟩ h1
    rwa [extremalProfile_besselRoot5D] at hle
  · push Not at h1
    by_cases h9 : 9 ≤ t
    · exact (extremalProfile_pos_of_nine_le h9).le
    · push Not at h9
      let t_crit : ℝ := Real.sqrt (3 * (1 + besselDualOpt) / besselDualOpt)
      have hB_pos := besselDualOpt_pos
      have hB_lo := besselDualOpt_gt_rat
      have hB_hi := besselDualOpt_lt_rat
      have htc_sq : t_crit ^ 2 = 3 * (1 + besselDualOpt) / besselDualOpt :=
        Real.sq_sqrt (div_nonneg (by linarith) hB_pos.le)
      have htc_gt_root : besselRoot5D < t_crit := by
        have hsq_gt : besselRoot5D ^ 2 < t_crit ^ 2 := by
          rw [htc_sq, lt_div_iff₀ hB_pos]
          have hy2 : besselRoot5D ^ 2 < 36 := by
            nlinarith [besselRoot5D_lt_rat, besselRoot5D_pos]
          nlinarith
        nlinarith [Real.sqrt_nonneg (3 * (1 + besselDualOpt) / besselDualOpt), besselRoot5D_pos]
      have htc_lt_nine : t_crit < 9 := by
        have hsq_lt : t_crit ^ 2 < 81 := by
          rw [htc_sq, div_lt_iff₀ hB_pos]
          linarith
        nlinarith [Real.sqrt_nonneg (3 * (1 + besselDualOpt) / besselDualOpt)]
      by_cases htc : t ≤ t_crit
      · have hmono : MonotoneOn extremalProfile (Set.Icc besselRoot5D t_crit) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc besselRoot5D t_crit)
            continuous_extremalProfile.continuousOn (fun u hu => ?_) (fun u hu => ?_)
          · rw [interior_Icc] at hu
            exact (hasDerivAt_extremalProfile (lt_trans besselRoot5D_pos hu.1).ne').differentiableAt.differentiableWithinAt
          · rw [interior_Icc] at hu
            have hu_pos : 0 < u := lt_trans besselRoot5D_pos hu.1
            rw [(hasDerivAt_extremalProfile hu_pos.ne').deriv]
            have hom7 := omega7_neg_of_gt_besselRoot5D_le_nine hu.1 (hu.2.trans htc_lt_nine).le
            have hu2_lt : u ^ 2 < t_crit ^ 2 :=
              sq_lt_sq' (by linarith [Real.sqrt_nonneg (3 * (1 + besselDualOpt) / besselDualOpt)]) hu.2
            have hfac_neg : besselDualOpt * u ^ 2 - 3 * (1 + besselDualOpt) < 0 := by
              rw [htc_sq] at hu2_lt
              have := (lt_div_iff₀ hB_pos).mp hu2_lt
              linarith
            have hprod_pos : 0 < (besselDualOpt * u ^ 2 - 3 * (1 + besselDualOpt)) * omega7 u :=
              mul_pos_of_neg_of_neg hfac_neg hom7
            nlinarith
        have hge := hmono ⟨le_rfl, htc_gt_root.le⟩ ⟨h1.le, htc⟩ h1.le
        rwa [extremalProfile_besselRoot5D] at hge
      · push Not at htc
        have hanti : AntitoneOn extremalProfile (Set.Icc t_crit 9) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc t_crit 9)
            continuous_extremalProfile.continuousOn (fun u hu => ?_) (fun u hu => ?_)
          · rw [interior_Icc] at hu
            exact (hasDerivAt_extremalProfile
              (lt_trans (lt_trans besselRoot5D_pos htc_gt_root) hu.1).ne').differentiableAt.differentiableWithinAt
          · rw [interior_Icc] at hu
            have hu_pos : 0 < u := lt_trans (lt_trans besselRoot5D_pos htc_gt_root) hu.1
            rw [(hasDerivAt_extremalProfile hu_pos.ne').deriv]
            have hom7 := omega7_neg_of_gt_besselRoot5D_le_nine (lt_trans htc_gt_root hu.1) hu.2.le
            have hu2_gt : t_crit ^ 2 < u ^ 2 :=
              sq_lt_sq' (by linarith [hu_pos, besselRoot5D_pos]) hu.1
            have hfac_pos : 0 < besselDualOpt * u ^ 2 - 3 * (1 + besselDualOpt) := by
              rw [htc_sq] at hu2_gt
              have := (div_lt_iff₀ hB_pos).mp hu2_gt
              linarith
            have hprod_neg : (besselDualOpt * u ^ 2 - 3 * (1 + besselDualOpt)) * omega7 u < 0 :=
              mul_neg_of_pos_of_neg hfac_pos hom7
            nlinarith
        have hge := hanti ⟨htc.le, h9.le⟩ ⟨htc_lt_nine.le, le_rfl⟩ h9.le
        exact le_trans (extremalProfile_pos_of_nine_le le_rfl).le hge

end

end TruthMines.UnitDistanceDensity5D
