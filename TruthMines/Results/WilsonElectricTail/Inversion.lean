module

public import TruthMines.Results.WilsonElectricTail.Approximate

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

open Filter Topology

def pairAt (f : FunG) : FunG →L[ℝ] ℝ :=
  (av dg).comp (ContinuousLinearMap.mul ℝ FunG f)

theorem pairAt_apply (f g : FunG) : pairAt f g = ∫ x, f x * g x ∂dg := rfl

theorem smoothing (f : FunG) : Tendsto (fun t => pairAt f (smooth t)) atTop (𝓝 (f 1)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,_,hc⟩ := peak_modulus f (half_pos hε)
  have hl : Tendsto (fun t => C * (1-normalizedRatio 1 t)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (ratio_limit 1)).const_mul C
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos hε)), eventually_gt_atTop 0] with t hu ht
  have cs := (smooth t).continuous
  have ct := continuous_halfTrace
  have he : pairAt f (smooth t) - f 1 = ∫ x, (f x - f 1) * smooth t x ∂dg := by
    simp_rw [sub_mul]
    rw [integral_sub (cInt (by fun_prop)) (cInt (by fun_prop)), integral_const_mul,
      smooth_unit ht, mul_one, pairAt_apply]
  rw [Real.dist_eq, he]
  apply lt_of_le_of_lt abs_integral_le_integral_abs
  let J := fun x => ε/2 * smooth t x + C * (smooth t x - smooth t x * halfTrace x)
  have hJ : Continuous J := by unfold J; fun_prop
  apply lt_of_le_of_lt (b := ∫ x, J x ∂dg)
  · apply integral_mono (cInt (by fun_prop)) (cInt hJ)
    intro x
    dsimp only [J]
    rw [abs_mul, abs_of_pos (smooth_pos ht x)]
    exact (mul_le_mul_of_nonneg_right (hc x) (smooth_pos ht x).le).trans_eq (by ring)
  · unfold J
    rw [integral_add (cInt (by fun_prop)) (cInt (by fun_prop)), integral_const_mul,
      integral_const_mul, integral_sub (cInt cs) (cInt (by fun_prop)), smooth_mean ht,
      smooth_unit ht]
    linarith

def moment (f : FunG) (n : ℕ) : ℝ :=
  ((n : ℝ)+1) * ∫ x, f x * χ n x ∂dg

theorem smoothed_sum (f : FunG) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n => moment f n * normalizedRatio n t) (pairAt f (smooth t)) := by
  have h := (hasSum_wilsonNormalizedCharacterExpansion_uniform ht).map (pairAt f)
    (pairAt f).continuous
  unfold smooth
  convert h using 1
  funext n
  change moment f n * normalizedRatio n t =
    ∫ x, f x * ((((n+1 : ℕ) : ℝ) * wilsonNormalizedCoeff n t) * χ n x) ∂dg
  rw [wilsonNormalizedCoeff_eq_normalizedRatio n ht, moment]
  simp_rw [mul_left_comm (f _) (((n+1 : ℕ) : ℝ) * normalizedRatio n t), integral_const_mul]
  push_cast
  ring

/-- Positive character moments sum to the value at the identity. No centrality
of the tested function is needed. -/
theorem sum_moments (f : FunG) (h : ∀ n, 0 ≤ moment f n) : HasSum (moment f) (f 1) := by
  have hn (s : Finset ℕ) : ∑ n ∈ s, moment f n ≤ f 1 := by
    have hl : Tendsto (fun t => ∑ n ∈ s, moment f n * normalizedRatio n t)
        atTop (𝓝 (∑ n ∈ s, moment f n)) :=
      tendsto_finsetSum _ fun n _ => by simpa only [mul_one] using (ratio_limit n).const_mul (moment f n)
    apply le_of_tendsto_of_tendsto hl (smoothing f)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have he := smoothed_sum f ht
    rw [← he.tsum_eq]
    exact he.summable.sum_le_tsum _ fun n _ => mul_nonneg (h n) (normalizedRatio_nonneg _ ht)
  have hs := summable_of_sum_le (f := moment f) h hn
  have he : (∑' n, moment f n) = f 1 := by
    apply le_antisymm (le_of_tendsto hs.hasSum (Eventually.of_forall hn))
    apply le_of_tendsto (smoothing f)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hasSum_le (fun n => mul_le_of_le_one_right (h n) (normalizedRatio_le_one n ht))
      (smoothed_sum f ht) hs.hasSum
  exact he ▸ hs.hasSum

end TruthMines.Results.WilsonElectricTail
