import TruthMines.PlanarPhoton.Bounds

/-!
# Square-integrability of the logarithm of chord length
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real

open Real intervalIntegral

private theorem log_sq : IntervalIntegrable (fun x => log x ^ 2) volume (-2) 2 := by
  let F (x : ℝ) := x * (log x ^ 2 - 2*log x + 2)
  have hc : ContinuousOn F (Icc 0 2) := by
    have hg : Continuous (fun x : ℝ => 4 * (√x * log √x)^2 - 2 * (x * log x) + 2*x) :=
      (continuous_const.mul ((continuous_mul_log.comp continuous_sqrt).pow _)).sub
        (continuous_const.mul continuous_mul_log) |>.add (continuous_const.mul continuous_id)
    apply hg.continuousOn.congr
    intro x hx
    dsimp [F]
    rw [log_sqrt hx.1, mul_pow, sq_sqrt hx.1]
    ring
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 2) : HasDerivAt F (log x ^ 2) x := by
    have hl := Real.hasDerivAt_log hx.1.ne'
    convert! (hasDerivAt_id' x).mul (((hl.pow 2).sub (hl.const_mul 2)).add_const 2) using 1
    have := hx.1.ne'
    simp only [Pi.pow_apply, Pi.sub_apply]
    field_simp
    ring
  have hp : IntervalIntegrable (fun x => log x ^ 2) volume 0 2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 2)).mpr
      (integrableOn_deriv_of_nonneg hc hd (fun _ _ => sq_nonneg _))
  have hn := hp.comp_sub_left 0
  exact IntervalIntegrable.trans (by simpa using hn.symm) hp

private theorem shifted_log (r : ℝ) (hr : |r| ≤ 1) :
    MemLp (fun p : ℝ × ℝ => |log (p.2 - (p.1+r))|) 2 square := by
  let f (p : ℝ × ℝ) := log (p.2 - (p.1+r)) ^ 2
  have hf : Measurable f := by unfold f; fun_prop
  have h : MemLp (fun p : ℝ × ℝ => log (p.2 - (p.1+r))) 2 square := by
    rw [memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))]
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    have hl (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : -2 ≤ 0-(x+r) ∧ 1-(x+r) ≤ 2 :=
      ⟨by linarith [hx.2, (abs_le.mp hr).2], by linarith [hx.1, (abs_le.mp hr).1]⟩
    constructor
    · filter_upwards [in_unit] with x hx
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      have hh := log_sq.comp_sub_right (x+r)
      exact hh.mono_set (uIcc_subset_Icc
        ⟨by linarith [(hl _ hx).1], by linarith [(hl _ hx).2]⟩
        ⟨by linarith [(hl _ hx).1], by linarith [(hl _ hx).2]⟩ |>.trans Icc_subset_uIcc)
    · apply (integrable_const (μ := unit) (∫ x in (-2:ℝ)..2, log x ^ 2)).mono'
        hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      filter_upwards [in_unit] with x hx
      simp only [f, Real.norm_eq_abs, abs_pow, sq_abs]
      rw [abs_of_nonneg (integral_nonneg (fun y => sq_nonneg (log (y-(x+r)))))]
      rw [show (∫ y, log (y-(x+r)) ^ 2 ∂unit) = ∫ y in (0:ℝ)..1, log (y-(x+r)) ^ 2 by
        rw [integral_of_le zero_le_one], integral_comp_sub_right (fun y => log y ^ 2)]
      exact integral_mono_interval (hl x hx).1 (by linarith) (hl x hx).2
        (Eventually.of_forall fun _ => sq_nonneg _) log_sq
  simpa only [Real.norm_eq_abs] using h.norm

theorem Curve.log_mem {z : ℝ → ℂ} (h : Curve z) :
    MemLp (fun p => logChord z p.1 p.2) 2 square := by
  obtain ⟨c, hc, low⟩ := h.lower_chord
  obtain ⟨B,hb⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    ((h.cont.comp continuous_snd).sub (h.cont.comp continuous_fst)).continuousOn
  apply ((((memLp_const (|log c| + |log B|)).add (shifted_log 0 (by norm_num))).add
    (shifted_log 1 (by norm_num))).add (shifted_log (-1) (by norm_num))).mono'
    h.measurable_log.aestronglyMeasurable
  filter_upwards [in_square] with ⟨x,y⟩ hp
  rcases hp with ⟨⟨a,b⟩,⟨d,e⟩⟩
  simp only [Pi.add_apply, Real.norm_eq_abs, logChord, add_zero, ← sub_eq_add_neg]
  by_cases hn : z y - z x = 0
  · rw [hn, norm_zero, log_zero, abs_zero]
    positivity
  have top := log_le_log (norm_pos_iff.mpr hn)
    (hb (x,y) ⟨⟨a.le,b⟩,⟨d.le,e⟩⟩)
  have aux (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 2) (he : z t = z x) (hdy : |y-t| ≤ 1/2) :
      |log ‖z y-z x‖| ≤ |log c| + |log B| + |log (y-t)| := by
    have ne : y ≠ t := fun ht => hn (sub_eq_zero.mpr (ht ▸ he))
    have lh := low t ht y ⟨by linarith, by linarith⟩ hdy
    rw [he] at lh
    have hy := abs_pos.mpr (sub_ne_zero.mpr ne)
    have bot := log_le_log (mul_pos hc hy) lh
    rw [log_mul hc.ne' hy.ne', log_abs] at bot
    exact abs_le.mpr ⟨by linarith [neg_abs_le (log c), neg_abs_le (log (y-t)), abs_nonneg (log B)],
      by linarith [abs_nonneg (log c), le_abs_self (log B), abs_nonneg (log (y-t))]⟩
  by_cases hg : 1/2 < y-x
  · have := aux (x+1) ⟨by linarith, by linarith⟩ (h.periodic x)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    linarith [abs_nonneg (log (y-x)), abs_nonneg (log (y-(x-1)))]
  by_cases hl : y-x < -(1/2)
  · have := aux (x-1) ⟨by linarith, by linarith⟩ (by simpa using (h.periodic (x-1)).symm)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    linarith [abs_nonneg (log (y-x)), abs_nonneg (log (y-(x+1)))]
  have := aux x ⟨by linarith, by linarith⟩ rfl (abs_le.mpr ⟨by linarith, by linarith⟩)
  linarith [abs_nonneg (log (y-(x+1))), abs_nonneg (log (y-(x-1)))]

end TruthMines.PlanarPhoton
