module

public import TruthMines.Results.AbcDensity.Interpolation
public import TruthMines.Results.AbcDensity.Optimization

/-!
# Optimizing the secondary coefficient

For a single restriction of exponent a the cost of the tilt
with parameter u is (1−a)u + 2/u. We can approach the infimum
even when a = 1. For a restriction on the product, the same
parameter is used three times.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {a b c d K r : ℝ}

lemma choose_tilt (ha : 0 ≤ a) (hK : 0 < K) (hr : 2*√(K*a) < r) :
    ∃ u : ℝ, 0 < u ∧ a*u + K/u < r := by
  rcases ha.eq_or_lt with he|ha
  · subst a
    simp only [mul_zero,sqrt_zero] at hr
    refine ⟨(K+1)/r,by positivity,?_⟩
    rw [zero_mul,zero_add,div_lt_iff₀ (by positivity),mul_div_cancel₀ _ hr.ne']
    linarith
  have hp := Real.sqrt_pos.mpr (mul_pos hK ha)
  refine ⟨K/√(K*a),by positivity,lt_of_eq_of_lt ?_ hr⟩
  have hKa := mul_pos ha hK
  field_simp
  rw [sq_sqrt hKa.le]; ring

theorem product_bound (h : Coverage (d-1)) (hd : 1 ≤ d) (hd' : d ≤ 3)
    (hr : 2*√(6*(3-d)) < r) :
    ∀ᶠ X : ℝ in atTop, ((box d X).ncard:ℝ) < estimate (d-1) r X := by
  obtain ⟨a,ha,hu⟩ := choose_tilt (by linarith) (by norm_num) hr
  have hh : (3-d)*a + 2/a + 2/a + 2/a < r := by convert hu using 1; ring
  filter_upwards [tilted_count h (mul_nonneg (by linarith) ha.le) ha ha ha hh zero_lt_one,
    tendsto_log_atTop.eventually (tilt_le a),tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_gt_atTop (0:ℝ)] with X he hs hl hx
  have hf := box_finite d X
  rw [Set.ncard_eq_toFinset_card _ hf,← one_mul (↑(#hf.toFinset):ℝ)]
  apply he
  intro t ht
  have ht' := hf.mem_toFinset.mp ht
  exact ⟨ht'.1.1,ht'.2,area_product_tilt hd hd' ha hx hl hs ht'⟩

def shift (a b c u v w : ℝ) := (1-a)*u + (1-b)*v + (1-c)*w

lemma choose_three (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hr : exponent a b c < r) :
    ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ shift a b c u v w + 2/u + 2/v + 2/w < r := by
  let δ := (r - exponent a b c)/3
  have hd : 0 < δ := div_pos (sub_pos.mpr hr) (by norm_num)
  obtain ⟨u,hu,hu'⟩ := choose_tilt (sub_nonneg.mpr ha) (by norm_num : (0:ℝ) < 2)
    (lt_add_of_pos_right _ hd)
  obtain ⟨v,hv,hv'⟩ := choose_tilt (sub_nonneg.mpr hb) (by norm_num : (0:ℝ) < 2)
    (lt_add_of_pos_right _ hd)
  obtain ⟨w,hw,hw'⟩ := choose_tilt (sub_nonneg.mpr hc) (by norm_num : (0:ℝ) < 2)
    (lt_add_of_pos_right _ hd)
  refine ⟨u,v,w,hu,hv,hw,?_⟩
  unfold δ exponent at hu' hv' hw'
  unfold shift
  linarith only [hu',hv',hw']

end TruthMines.Results.AbcDensity
