import TruthMines.BoussinesqPlaneBlowup.SegmentIncrement

/-!
# The Poincaré inequality on planar balls
-/

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal

namespace TruthMines.BoussinesqPlaneBlowup

/-- **Poincaré inequality on a planar ball**: some constant `c` satisfies
`∫_B (f - c)² ≤ 16 r² ∫_B |∇f|²`. -/
theorem exists_const_lintegral_sub_sq_le {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) {r : ℝ}
    (hr : 0 < r) :
    ∃ c : ℝ, ∫⁻ x in ball (0 : Plane) r, ENNReal.ofReal ((f x - c) ^ 2) ≤
      ENNReal.ofReal (16 * r ^ 2) *
        ∫⁻ x in ball (0 : Plane) r, ENNReal.ofReal (‖fderiv ℝ f x‖ ^ 2) := by
  set B : Set Plane := ball 0 r with hB
  have hBm : MeasurableSet B := measurableSet_ball
  set g : Plane → ℝ≥0∞ := B.indicator fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) with hg
  have hDc : Continuous fun z => ‖fderiv ℝ f z‖ := (hf.continuous_fderiv one_ne_zero).norm
  have hgm : Measurable g := (hDc.pow 2).measurable.ennreal_ofReal.indicator hBm
  set G := ∫⁻ x in B, ENNReal.ofReal (‖fderiv ℝ f x‖ ^ 2) with hG
  have hGg : ∫⁻ z, g z = G := lintegral_indicator hBm _
  have hvol0 : volume B ≠ 0 := (measure_ball_pos volume 0 hr).ne'
  have hvolT : volume B ≠ ∞ := measure_ball_lt_top.ne
  -- pointwise bound on the ball
  have hpt : ∀ x ∈ B, ∀ y ∈ B, ENNReal.ofReal ((f x - f y) ^ 2) ≤
      ENNReal.ofReal (4 * r ^ 2) * ∫⁻ s in Icc (0 : ℝ) 1, g (y + s • (x - y)) := by
    intro x hx y hy
    refine (sq_sub_le_lintegral hf x y).trans ?_
    have hxy : ‖x - y‖ ^ 2 ≤ 4 * r ^ 2 := by
      have h1 : ‖x‖ < r := by simpa [hB] using hx
      have h2 : ‖y‖ < r := by simpa [hB] using hy
      have h3 : ‖x - y‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith)
      nlinarith [norm_nonneg (x - y)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal hxy) (setLIntegral_mono' measurableSet_Icc ?_)
    intro s hs
    have hmem : y + s • (x - y) ∈ B :=
      (convex_ball (0 : Plane) r).add_smul_sub_mem hy hx hs
    simp [hg, indicator_of_mem hmem]
  -- for each parameter one of the two variables gives a good substitution
  have hslice : ∀ s ∈ Icc (0 : ℝ) 1,
      ∫⁻ y in B, ∫⁻ x in B, g (y + s • (x - y)) ≤ volume B * (4 * G) := by
    intro s hs
    have hmeas : Measurable fun q : Plane × Plane => g (q.1 + s • (q.2 - q.1)) :=
      hgm.comp (by fun_prop)
    rcases le_total (1 / 2) s with h | h
    · calc ∫⁻ y in B, ∫⁻ x in B, g (y + s • (x - y)) ≤ ∫⁻ _y in B, 4 * G := by
            refine lintegral_mono fun y => ?_
            calc ∫⁻ x in B, g (y + s • (x - y)) ≤ ∫⁻ x, g (y + s • (x - y)) :=
                  setLIntegral_le_lintegral _ _
              _ = ∫⁻ x, g ((y - s • y) + s • x) := by
                  congr 1; ext x; congr 1; rw [smul_sub]; abel
              _ ≤ 4 * G := by rw [← hGg]; exact lintegral_affine hgm _ h
        _ = volume B * (4 * G) := by rw [setLIntegral_const, mul_comm]
    · rw [lintegral_lintegral_swap hmeas.aemeasurable]
      calc ∫⁻ x in B, ∫⁻ y in B, g (y + s • (x - y)) ≤ ∫⁻ _x in B, 4 * G := by
            refine lintegral_mono fun x => ?_
            calc ∫⁻ y in B, g (y + s • (x - y)) ≤ ∫⁻ y, g (y + s • (x - y)) :=
                  setLIntegral_le_lintegral _ _
              _ = ∫⁻ y, g (s • x + (1 - s) • y) := by
                  congr 1; ext y; congr 1; rw [smul_sub, sub_smul, one_smul]; abel
              _ ≤ 4 * G := by rw [← hGg]; exact lintegral_affine hgm _ (by linarith)
        _ = volume B * (4 * G) := by rw [setLIntegral_const, mul_comm]
  -- the double integral
  have hdouble : ∫⁻ y in B, ∫⁻ x in B, ENNReal.ofReal ((f x - f y) ^ 2) ≤
      volume B * (ENNReal.ofReal (16 * r ^ 2) * G) := by
    have hm3 : Measurable fun q : (Plane × Plane) × ℝ => g (q.1.1 + q.2 • (q.1.2 - q.1.1)) :=
      hgm.comp (by fun_prop)
    calc ∫⁻ y in B, ∫⁻ x in B, ENNReal.ofReal ((f x - f y) ^ 2)
        ≤ ∫⁻ y in B, ∫⁻ x in B, ENNReal.ofReal (4 * r ^ 2) *
            ∫⁻ s in Icc (0 : ℝ) 1, g (y + s • (x - y)) :=
          setLIntegral_mono' hBm fun y hy => setLIntegral_mono' hBm fun x hx => hpt x hx y hy
      _ = ENNReal.ofReal (4 * r ^ 2) *
            ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ y in B, ∫⁻ x in B, g (y + s • (x - y)) := by
          have hin : ∀ y, Measurable fun x => ∫⁻ s in Icc (0 : ℝ) 1, g (y + s • (x - y)) := by
            intro y
            exact Measurable.lintegral_prod_right'
              (f := fun q : Plane × ℝ => g (y + q.2 • (q.1 - y))) (hgm.comp (by fun_prop))
          have hout : Measurable fun y =>
              ∫⁻ x in B, ∫⁻ s in Icc (0 : ℝ) 1, g (y + s • (x - y)) := by
            have h1 : Measurable fun q : Plane × Plane =>
                ∫⁻ s in Icc (0 : ℝ) 1, g (q.1 + s • (q.2 - q.1)) :=
              Measurable.lintegral_prod_right' hm3
            exact Measurable.lintegral_prod_right' h1
          simp_rw [lintegral_const_mul _ (hin _)]
          rw [lintegral_const_mul _ hout]
          congr 1
          have hsw : ∀ y, ∫⁻ x in B, ∫⁻ s in Icc (0 : ℝ) 1, g (y + s • (x - y)) =
              ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ x in B, g (y + s • (x - y)) := fun y =>
            lintegral_lintegral_swap (f := fun x s => g (y + s • (x - y)))
              (hgm.comp (by fun_prop)).aemeasurable
          simp_rw [hsw]
          refine lintegral_lintegral_swap
            (f := fun y s => ∫⁻ x in B, g (y + s • (x - y))) ?_
          exact (Measurable.lintegral_prod_right'
            (f := fun q : (Plane × ℝ) × Plane => g (q.1.1 + q.1.2 • (q.2 - q.1.1)))
            (hgm.comp (by fun_prop))).aemeasurable
      _ ≤ ENNReal.ofReal (4 * r ^ 2) * ∫⁻ _s in Icc (0 : ℝ) 1, volume B * (4 * G) := by
          exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc hslice)
      _ = volume B * (ENNReal.ofReal (16 * r ^ 2) * G) := by
          rw [setLIntegral_const, Real.volume_Icc]
          have : ENNReal.ofReal (16 * r ^ 2) = ENNReal.ofReal (4 * r ^ 2) * 4 := by
            rw [show (16 : ℝ) * r ^ 2 = 4 * r ^ 2 * 4 by ring, ENNReal.ofReal_mul (by positivity)]
            norm_num
          rw [this]; simp; ring
  -- some `y` does at least as well as the average
  by_contra hcon
  push Not at hcon
  have hlt : ∫⁻ _y in B, ENNReal.ofReal (16 * r ^ 2) * G <
      ∫⁻ y in B, ∫⁻ x in B, ENNReal.ofReal ((f x - f y) ^ 2) := by
    have hfinite : ENNReal.ofReal (16 * r ^ 2) * G ≠ ∞ := (hcon 0).ne_top
    refine setLIntegral_strict_mono hBm hvol0 ?_ ?_ (Filter.Eventually.of_forall fun y _ => hcon (f y))
    · exact Measurable.lintegral_prod_right'
        (f := fun q : Plane × Plane => ENNReal.ofReal ((f q.2 - f q.1) ^ 2))
        (by have := hf.continuous.measurable; fun_prop)
    · rw [setLIntegral_const]; exact ENNReal.mul_ne_top hfinite hvolT
  rw [setLIntegral_const, mul_comm] at hlt
  exact absurd hdouble (not_le.mpr hlt)

end TruthMines.BoussinesqPlaneBlowup
