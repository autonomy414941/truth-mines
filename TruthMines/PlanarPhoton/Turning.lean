import TruthMines.PlanarPhoton.Bounds

/-!
# Turning of the chord

The unit chord times the negative accumulated phase is constant on the
open parameter interval. At the two ends the chord directions approach
opposite unit tangents, so the total phase has cosine minus one.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real

open Complex intervalIntegral

private def phase (w : ℂ) := w / (‖w‖ : ℂ)

private theorem phase_deriv {w : ℝ → ℂ} {v : ℂ} {t : ℝ} {a : ℝ → ℝ}
    (hw : HasDerivAt w v t) (hn : w t ≠ 0) (ha : HasDerivAt a (v / w t).im t) :
    HasDerivAt (fun s => phase (w s) / exp (a s * I)) 0 t := by
  let g (s : ℝ) : ℂ := ↑(Real.log ‖w s‖) + a s * I
  have hd : HasDerivAt g (v / w t) t := by
    simpa only [re_add_im] using! (log_norm_deriv hw hn).ofReal_comp.add
      (ha.ofReal_comp.mul_const I)
  have he : HasDerivAt (fun s => w s / exp (g s)) 0 t := by
    convert! hw.div hd.cexp (exp_ne_zero _) using 1
    rw [show v * exp (g t) - w t * (exp (g t) * (v / w t)) = 0 by field_simp; ring,
      zero_div]
  apply he.congr_of_eventuallyEq
  filter_upwards [hw.continuousAt.eventually_ne hn] with s hs
  simp only [phase, g, exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.mpr hs),
    div_mul_eq_div_div]

private theorem phase_slope (z : ℝ → ℂ) {a s : ℝ} (h : a < s) :
    phase (slope z a s) = phase (z s-z a) := by
  have hp := sub_pos.mpr h
  simp only [phase, slope_def_module, Complex.real_smul, ofReal_inv, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, ofReal_mul]
  exact mul_div_mul_left _ _ (inv_ne_zero (ofReal_ne_zero.mpr hp.ne'))

private theorem phase_slope_neg (z : ℝ → ℂ) {a s : ℝ} (h : s < a) :
    phase (slope z a s) = -phase (z s-z a) := by
  rw [slope_comm, phase_slope z h, show z a-z s = -(z s-z a) by abel]
  simp only [phase, norm_neg, neg_div]

private theorem phase_tendsto {z : ℝ → ℂ} {a : ℝ} {v : ℂ}
    (hz : HasDerivAt z v a) (hv : v ≠ 0) :
    Tendsto (fun s => phase (slope z a s)) (𝓝[≠] a) (𝓝 (phase v)) :=
  hz.tendsto_slope.div (continuous_ofReal.continuousAt.tendsto.comp hz.tendsto_slope.norm)
    (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))

namespace Curve

variable {z : ℝ → ℂ} (h : Curve z)
include h

theorem angle_meas (x : ℝ) : Measurable (angle z x) :=
  h.measurable_angle.comp (measurable_const.prodMk measurable_id)

theorem angle_int {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (angle z x) volume x (x+1) := by
  obtain ⟨B,_,hb⟩ := h.angle_bound
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  apply (integrableOn_const measure_Ioc_lt_top.ne (C := B)).mono'
    (h.angle_meas x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact hb x hx y (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)

private theorem corrected {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ c : ℂ, ∀ s ∈ Ioo x (x+1),
      phase (z s-z x) / exp (↑(∫ u in x..s, angle z x u) * I) = c := by
  let f (s : ℝ) := phase (z s-z x) / exp (↑(∫ u in x..s, angle z x u) * I)
  have hd (s : ℝ) (hs : s ∈ Ioo x (x+1)) : HasDerivAt f 0 s := by
    have hn := sub_ne_zero.mpr (h.simple x s hs.1 hs.2).symm
    apply phase_deriv ((h.diff s).sub_const (z x)) hn
    have hc : ContinuousAt (angle z x) s := continuous_im.continuousAt.comp
      (h.vel.continuousAt.div (h.cont.continuousAt.sub continuousAt_const) hn)
    exact integral_hasDerivAt_right ((h.angle_int hx).mono_set
      (uIcc_subset_Icc (left_mem_Icc.mpr (by linarith)) (Ioo_subset_Icc_self hs) |>.trans
        Icc_subset_uIcc)) (h.angle_meas x).stronglyMeasurable.stronglyMeasurableAtFilter hc
  obtain ⟨y,hy⟩ := exists_between (by linarith : x < x+1)
  exact ⟨f y, fun s hs => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hd t ht).deriv)
    hs hy⟩

theorem cos_angle {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Real.cos (∫ s, angle z x s ∂unit) = -1 := by
  let g (s : ℝ) := exp (↑(∫ u in x..s, angle z x u) * I)
  obtain ⟨c, hc⟩ := h.corrected hx
  have eq (s : ℝ) (hs : s ∈ Ioo x (x+1)) : phase (z s-z x) = c * g s :=
    (div_eq_iff (exp_ne_zero _)).mp (hc s hs)
  have hlt : x < x+1 := by linarith
  have hg : ContinuousOn g (Icc x (x+1)) := by
    have hu := continuousOn_primitive_interval' (h.angle_int hx) left_mem_uIcc
    rw [uIcc_of_le hlt.le] at hu
    exact continuous_exp.comp_continuousOn ((continuous_ofReal.comp_continuousOn hu).mul
      continuousOn_const)
  have left : phase (deriv z x) = c * g x := by
    have he := (phase_tendsto (h.diff x) (h.regular x)).mono_left (nhdsGT_le_nhdsNE x)
    have ht : Tendsto g (𝓝[>] x) (𝓝 (g x)) := (hg x (left_mem_Icc.mpr hlt.le)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT hlt) Ioo_subset_Icc_self)))
    apply tendsto_nhds_unique he
    apply (ht.const_mul c).congr'
    filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
    rw [phase_slope z hs.1, eq s hs]
  have right : phase (deriv z (x+1)) = -(c * g (x+1)) := by
    have he := (phase_tendsto (h.diff (x+1)) (h.regular (x+1))).mono_left
      (nhdsLT_le_nhdsNE (x+1))
    have ht : Tendsto g (𝓝[<] (x+1)) (𝓝 (g (x+1))) :=
      (hg _ (right_mem_Icc.mpr hlt.le)).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsLT hlt) Ioo_subset_Icc_self)))
    apply tendsto_nhds_unique he
    apply (ht.const_mul c).neg.congr'
    filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
    rw [phase_slope_neg z hs.2, h.periodic, eq s hs]
  have h0 : g x = 1 := by simp [g]
  rw [h0, mul_one] at left
  rw [h.periodic_vel, left] at right
  have ne : c ≠ 0 := left ▸ div_ne_zero (h.regular x) (ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (h.regular x)))
  have he : g (x+1) = -1 := by
    apply mul_left_cancel₀ ne
    rw [mul_neg, mul_one]
    exact (neg_eq_iff_eq_neg.mp right.symm)
  have ha := (h.periodic_angle x).intervalIntegral_add_eq x 0
  rw [zero_add, integral_of_le zero_le_one] at ha
  dsimp only [g] at he
  rw [ha] at he
  rw [← exp_ofReal_mul_I_re, he, neg_re, one_re]

end Curve

end TruthMines.PlanarPhoton
