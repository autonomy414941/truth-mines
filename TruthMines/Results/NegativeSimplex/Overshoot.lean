module

public import TruthMines.Results.NegativeSimplex.Lower

/-!
# A uniform second-moment bound for overshoots of squared normal scores
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Quantization

def posSq (x : ℝ) := (max x 0)^2

def excess (x y : ℝ) := (max (posSq x - posSq y) 0)^2

theorem posSq_le (x : ℝ) : posSq x ≤ x^2 := by
  unfold posSq
  rcases le_total x 0 with hx|hx
  · rw [max_eq_right hx]; simpa using sq_nonneg x
  rw [max_eq_left hx]

theorem excess_nonneg (x y : ℝ) : 0 ≤ excess x y := sq_nonneg _

theorem excess_le (x y : ℝ) : excess x y ≤ x^4 := by
  rw [show x^4 = (x^2)^2 by ring]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (sq_nonneg _)) _
  exact (sub_le_self _ (sq_nonneg _)).trans (posSq_le x)

private def barrier (a x : ℝ) := (x-a)^3 + 4*a*(x-a)^2 + 8*(x-a)
private def slope (a x : ℝ) := x*barrier a x - (3*(x-a)^2 + 8*a*(x-a) + 8)

private theorem barrier_deriv (a x : ℝ) :
    HasDerivAt (fun t => -barrier a t * bell t) (bell x * slope a x) x := by
  have ht := (hasDerivAt_id' x).sub_const a
  have hw := ((ht.pow 3).add ((ht.pow 2).const_mul (4*a))).add (ht.const_mul 8)
  unfold slope barrier
  convert (hw.neg.mul (bell_deriv x)) using 1
  simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply]
  ring

private theorem overshoot_point {a x : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) :
    (x^2-a^2)^2 ≤ slope a x + 8 := by
  unfold slope barrier
  linarith only [mul_nonneg ha (pow_nonneg (sub_nonneg.mpr hx) 3),
    sq_nonneg (x-a)]

private theorem overshoot_interval {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    (∫ x in a..b, bell x * (x^2-a^2)^2) ≤ 8 * ∫ x in a..b, bell x := by
  have hs : IntervalIntegrable (fun x => bell x * slope a x) volume a b :=
    Continuous.intervalIntegrable (by unfold slope barrier; fun_prop) _ _
  have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => barrier_deriv a x) hs
  have hw : 0 ≤ barrier a b := by
    have := sub_nonneg.mpr hb
    unfold barrier
    positivity
  have hu : (∫ x in a..b, bell x * slope a x) ≤ 0 := by
    rw [hc, show barrier a a = 0 by simp [barrier], neg_zero, zero_mul, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (bell_pos _).le
  have hi := continuous_bell.intervalIntegrable a b (μ := volume)
  have he := intervalIntegral.integral_mono_on (f := fun x => bell x * (x^2-a^2)^2)
    (g := fun x => bell x * slope a x + 8 * bell x) hb
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hs.add (hi.const_mul 8))
    (fun x hx => by
      have hh := mul_le_mul_of_nonneg_left (overshoot_point ha hx.1) (bell_pos x).le
      linarith)
  rw [intervalIntegral.integral_add hs (hi.const_mul 8), intervalIntegral.integral_const_mul] at he
  linarith

private theorem overshoot_integral {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in Ioi a, bell x * (x^2-a^2)^2) ≤ 8 * ∫ x in Ioi a, bell x := by
  by_cases h : IntegrableOn (fun x => bell x * (x^2-a^2)^2) (Ioi a)
  · apply le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral_Ioi a h tendsto_id)
      ((intervalIntegral_tendsto_integral_Ioi a bell_int.integrableOn tendsto_id).const_mul 8)
    filter_upwards [eventually_ge_atTop a] with b hb
    exact overshoot_interval ha hb
  rw [integral_undef h]
  exact mul_nonneg (by norm_num) (integral_nonneg (fun x => (bell_pos x).le))

theorem normal_overshoot (y : ℝ) :
    (∫ x, excess x y ∂normal) ≤ 8 * ∫ x, (if y < x then (1:ℝ) else 0) ∂normal := by
  let a := max y 0
  have ha : 0 ≤ a := le_max_right _ _
  have hh (x : ℝ) : bell x * excess x y =
      (Ioi a).indicator (fun z => bell z * (z^2-a^2)^2) x := by
    by_cases h : a < x
    · rw [indicator_of_mem (show x ∈ Ioi a from h), excess, posSq, max_eq_left (ha.trans h.le), posSq,
        max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ ha h.le 2))]
    rw [indicator_of_notMem (show x ∉ Ioi a from h), excess, max_eq_right (sub_nonpos.mpr
      (show posSq x ≤ posSq y from pow_le_pow_left₀ (le_max_right _ _)
        (max_le (le_of_not_gt h) ha) 2))]
    simp
  rw [normal_integral]
  simp_rw [hh]
  rw [integral_indicator measurableSet_Ioi]
  refine (overshoot_integral ha).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← integral_indicator measurableSet_Ioi, normal_integral]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => indicator_nonneg
    (fun x _ => (bell_pos x).le) _) ?_ ?_
  · refine (bell_int.indicator (measurableSet_Ioi (a := y))).congr (ae_of_all _ fun x => ?_)
    simp [Set.indicator]
  refine ae_of_all _ fun x => ?_
  simp only [Set.indicator, Set.mem_Ioi, mul_ite, mul_one, mul_zero]
  have := bell_pos x
  have : y ≤ a := le_max_left _ _
  split_ifs <;> linarith

theorem normal_fourth : (∫ x, x^4 ∂normal) ≤ 3 := by
  rw [normal_integral]
  by_cases hi : Integrable (fun x => bell x * x^4)
  · have hh (b : ℝ) (hb : 0 ≤ b) :
        (∫ x in -b..b, bell x * x^4) ≤ 3 * ∫ x in -b..b, bell x := by
      have hd (x : ℝ) (_ : x ∈ Set.uIcc (-b) b) : HasDerivAt
          (fun t => -(t^3 + 3*t) * bell t) (bell x*x^4 - 3*bell x) x := by
        have h := (((hasDerivAt_id' x).pow 3).add ((hasDerivAt_id' x).const_mul 3)).neg
        convert h.mul (bell_deriv x) using 1
        simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply]
        ring
      have h₁ := hi.intervalIntegrable (a := -b) (b := b)
      have h₂ := bell_int.intervalIntegrable (a := -b) (b := b)
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h₁.sub (h₂.const_mul 3))
      rw [intervalIntegral.integral_sub h₁ (h₂.const_mul 3), intervalIntegral.integral_const_mul,
        bell_even] at he
      have hx := bell_pos b
      linarith [show 0 ≤ b * bell b by positivity, show 0 ≤ b^3 * bell b by positivity]
    have h := le_of_tendsto_of_tendsto
      (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)
      ((intervalIntegral_tendsto_integral bell_int tendsto_neg_atTop_atBot tendsto_id).const_mul 3)
      (by filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb; exact hh b hb)
    simpa [bell_mass] using h
  rw [integral_undef hi]
  norm_num
