import TruthMines.NeumannSlicing.Angle

/-!
# An angle adapted to the second moment

The density `f t = (√(1+t²) - |t|)²` has total mass `4/3` and satisfies

`(m + t²) f t ≥ m - m²` for all real `m` and `t`,

because the difference is a square. Along a path with potential `M` the rate of the angle is
the trace of `(M + T²) f(T)`, so it is at least `tr (M - M²)` for every boundary operator
`T`. The arctangent, with mass `π`, gives `tr M` when `M ≤ 1`. For a potential whose trace
comes mostly from small eigenvalues the new angle is better after rescaling.

The reciprocal value `s = 1/t` has density `1/(1+√(1+s²))²` with primitive
`z/2 + z³/6`, where `z = s/(1+√(1+s²))`.
-/

open Filter Topology

noncomputable section
namespace TruthMines.NeumannSlicing

/-- `√(1+t²)`. -/
private def root (t : ℝ) : ℝ := √(1 + t^2)

private lemma root_sq (t : ℝ) : root t^2 = 1 + t^2 := Real.sq_sqrt (by positivity)

private lemma one_le_root (t : ℝ) : 1 ≤ root t := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg t])

private lemma abs_le_root (t : ℝ) : |t| ≤ root t :=
  Real.abs_le_sqrt (by linarith)

private lemma root_neg (t : ℝ) : root (-t) = root t := by simp [root]

private lemma root_inv {t : ℝ} (ht : 0 < t) : root t⁻¹ = root t / t := by
  have h := one_le_root t
  have h1 : 1 + t⁻¹^2 = (root t / t)^2 := by
    rw [div_pow, root_sq]
    field_simp
    ring
  rw [root, h1, Real.sqrt_sq (by positivity)]

private lemma root_deriv (t : ℝ) : HasDerivAt root (t / root t) t := by
  have hr := one_le_root t
  have h : HasDerivAt root _ t :=
    (((hasDerivAt_id t).pow 2).const_add 1).sqrt (show 1 + t^2 ≠ 0 by positivity)
  refine h.congr_deriv ?_
  change ((2:ℕ):ℝ) * t^(2-1) * 1 / (2 * root t) = t / root t
  push_cast
  field_simp

private lemma root_lipschitz (s t : ℝ) : |root s - root t| ≤ |s - t| := by
  have hs := one_le_root s
  have ht := one_le_root t
  have h : (root s - root t) * (root s + root t) = (s - t) * (s + t) := by
    linear_combination root_sq s - root_sq t
  have h1 := congrArg abs h
  rw [abs_mul, abs_mul, abs_of_pos (show 0 < root s + root t by linarith)] at h1
  have h2 : |s + t| ≤ root s + root t :=
    (abs_add_le s t).trans (add_le_add (abs_le_root s) (abs_le_root t))
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (s - t))
  exact le_of_mul_le_mul_right (h1.trans_le h3) (by linarith)

private def ratio (s : ℝ) : ℝ := s / (1 + root s)

private def dualAngle (s : ℝ) : ℝ := ratio s / 2 + ratio s^3 / 6

private def dualDensity (s : ℝ) : ℝ := 1 / (1 + root s)^2

private lemma dual_deriv (s : ℝ) : HasDerivAt dualAngle (dualDensity s) s := by
  have hr := one_le_root s
  have h1 : HasDerivAt ratio (1 / (root s * (1 + root s))) s := by
    have h : HasDerivAt ratio _ s :=
      (hasDerivAt_id s).div ((root_deriv s).const_add 1) (show 1 + root s ≠ 0 by linarith)
    refine h.congr_deriv ?_
    change (1 * (1 + root s) - s * (s / root s)) / (1 + root s)^2 = _
    have e : s * (s / root s) = root s - 1 / root s := by
      field_simp
      linear_combination -root_sq s
    rw [e]
    field_simp
    ring
  have h2 : HasDerivAt dualAngle _ s := (h1.div_const 2).add ((h1.pow 3).div_const 6)
  refine h2.congr_deriv ?_
  change 1 / (root s * (1 + root s)) / 2 +
    ((3:ℕ):ℝ) * ratio s^(3-1) * (1 / (root s * (1 + root s))) / 6 = 1 / (1 + root s)^2
  have e : ratio s^(3-1) = (root s^2 - 1) / (1 + root s)^2 := by
    rw [ratio, div_pow, root_sq]
    ring
  rw [e]
  push_cast
  field_simp
  ring

private lemma dual_lipschitz (s t : ℝ) : |dualDensity s - dualDensity t| ≤ 4 * |s - t| := by
  have hs := one_le_root s
  have ht := one_le_root t
  have h : dualDensity s - dualDensity t = (root t - root s) *
      ((2 + root s + root t) / ((1 + root s)^2 * (1 + root t)^2)) := by
    have : 1 + root s ≠ 0 := by linarith
    have : 1 + root t ≠ 0 := by linarith
    simp only [dualDensity]
    field_simp
    ring
  have h1 : (2 + root s + root t) / ((1 + root s)^2 * (1 + root t)^2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h2 : 2 + root s + root t ≤ (1 + root s) * (1 + root t) := by nlinarith
    have h3 : 1 ≤ (1 + root s) * (1 + root t) := by nlinarith
    nlinarith
  have h0 : 0 ≤ (2 + root s + root t) / ((1 + root s)^2 * (1 + root t)^2) := by positivity
  rw [h, abs_mul, abs_of_nonneg h0]
  have h4 := root_lipschitz t s
  rw [abs_sub_comm t s] at h4
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (root t - root s)), abs_nonneg (s - t)]

private lemma dual_neg (s : ℝ) : dualAngle (-s) = -dualAngle s := by
  simp only [dualAngle, ratio, root_neg]
  ring

/-- The density `(√(1+t²) - |t|)²`. -/
def quadDensity (t : ℝ) : ℝ := (√(1 + t^2) - |t|)^2

private def gap (t : ℝ) : ℝ := root t - |t|

private lemma gap_nonneg (t : ℝ) : 0 ≤ gap t := sub_nonneg.mpr (abs_le_root t)

private lemma gap_eq (t : ℝ) : gap t^2 + 2 * |t| * gap t = 1 := by
  have h := root_sq t
  have h2 := sq_abs t
  simp only [gap]
  linear_combination h - h2

private lemma gap_le (t : ℝ) : gap t ≤ 1 := by
  nlinarith [gap_eq t, gap_nonneg t, mul_nonneg (abs_nonneg t) (gap_nonneg t)]

/-- The rate inequality behind the count. The difference is a square. -/
theorem quad_rate (m t : ℝ) : m - m^2 ≤ (m + t^2) * quadDensity t := by
  change _ ≤ (m + t^2) * gap t^2
  have h : t^2 * gap t^2 = ((1 - gap t^2) / 2)^2 := by
    rw [show 1 - gap t^2 = 2 * |t| * gap t by linarith [gap_eq t], ← sq_abs t]
    ring
  nlinarith [sq_nonneg (m - (1 - gap t^2) / 2)]

private lemma quad_lipschitz (s t : ℝ) : |quadDensity s - quadDensity t| ≤ 4 * |s - t| := by
  have h : quadDensity s - quadDensity t = (gap s - gap t) * (gap s + gap t) := by
    simp only [quadDensity, gap, root]
    ring
  have h1 : |gap s - gap t| ≤ 2 * |s - t| := by
    have e : gap s - gap t = (root s - root t) - (|s| - |t|) := by simp only [gap]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith [root_lipschitz s t, abs_abs_sub_abs_le s t]
  have h2 : 0 ≤ gap s + gap t := add_nonneg (gap_nonneg s) (gap_nonneg t)
  rw [h, abs_mul, abs_of_nonneg h2]
  nlinarith [gap_le s, gap_le t, abs_nonneg (gap s - gap t)]

private def quadAngle (t : ℝ) : ℝ := t * ((4 + gap t + gap t^2) / (3 * (1 + |t| + root t)))

private lemma quad_pos {t : ℝ} (ht : 0 < t) : quadAngle t = 2/3 - dualAngle t⁻¹ := by
  have hr := one_le_root t
  have h := root_sq t
  have h1 : ratio t⁻¹ = root t - t := by
    rw [ratio, root_inv ht, div_eq_iff (by positivity)]
    field_simp
    linear_combination -h
  have h2 : 1 + t + root t ≠ 0 := by positivity
  have h3 : t = (1 + t + root t) * (1 - (root t - t)) / 2 := by linear_combination h / 2
  rw [dualAngle, h1, quadAngle, gap, abs_of_pos ht]
  generalize root t - t = z at h3 ⊢
  calc t * ((4 + z + z^2) / (3 * (1 + t + root t))) =
      (1 + t + root t) * (1 - z) / 2 * ((4 + z + z^2) / (3 * (1 + t + root t))) := by
        rw [← h3]
    _ = _ := by
      field_simp
      ring

private lemma quad_neg (t : ℝ) : quadAngle (-t) = -quadAngle t := by
  simp only [quadAngle, gap, root_neg, abs_neg]
  ring

private lemma quad_of_neg {t : ℝ} (ht : t < 0) : quadAngle t = -(2/3) - dualAngle t⁻¹ := by
  have h := quad_pos (neg_pos.mpr ht)
  rw [quad_neg, inv_neg, dual_neg] at h
  linarith

private lemma dual_inv {t : ℝ} (ht : t ≠ 0) : dualDensity t⁻¹ = t^2 * quadDensity t := by
  have key {t : ℝ} (ht : 0 < t) : dualDensity t⁻¹ = t^2 * quadDensity t := by
    have hr := one_le_root t
    have h := gap_eq t
    change _ = t^2 * gap t^2
    have h1 : gap t * (t + root t) = 1 := by
      simp only [gap, abs_of_pos ht] at h ⊢
      linear_combination h
    rw [dualDensity, root_inv ht, div_eq_iff (by positivity)]
    have h2 : t * (1 + root t / t) = t + root t := by field_simp
    calc (1:ℝ) = (gap t * (t + root t))^2 := by rw [h1, one_pow]
      _ = _ := by rw [← h2]; ring
  rcases lt_or_gt_of_ne ht with h | h
  · have h1 := key (neg_pos.mpr h)
    simpa [dualDensity, quadDensity, inv_neg, root_neg] using h1
  · exact key h

private lemma quad_deriv (t : ℝ) : HasDerivAt quadAngle (quadDensity t) t := by
  have aux {t : ℝ} (ht : t ≠ 0) (c : ℝ) :
      HasDerivAt (fun s => c - dualAngle s⁻¹) (quadDensity t) t := by
    have h : HasDerivAt (fun s => c - dualAngle s⁻¹) _ t :=
      ((dual_deriv t⁻¹).comp t (hasDerivAt_inv ht)).const_sub c
    refine h.congr_deriv ?_
    rw [dual_inv ht]
    field_simp
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (aux ht.ne (-(2/3))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs using quad_of_neg hs
  · rw [hasDerivAt_iff_tendsto_slope]
    have hc : Continuous fun s : ℝ => (4 + gap s + gap s^2) / (3 * (1 + |s| + root s)) := by
      have hr : Continuous root := by unfold root; fun_prop
      have hg : Continuous gap := by unfold gap; fun_prop
      refine Continuous.div (by fun_prop) (by fun_prop) fun s => ?_
      have := one_le_root s
      positivity
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have h0 : (4 + gap 0 + gap 0^2) / (3 * (1 + |(0:ℝ)| + root 0)) = quadDensity 0 := by
      norm_num [gap, root, quadDensity]
    rw [h0] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    simp only [slope_def_field, quadAngle]
    field_simp
    ring
  · refine (aux ht.ne' (2/3)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using quad_pos hs

private lemma quad_abs_le {t : ℝ} (ht : 0 ≤ t) : 0 ≤ quadAngle t ∧ quadAngle t ≤ 2/3 := by
  have hr := one_le_root t
  have hg := gap_nonneg t
  refine ⟨by unfold quadAngle; positivity, ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · norm_num [quadAngle]
  · have h : 0 ≤ dualAngle t⁻¹ := by
      have := one_le_root t⁻¹
      unfold dualAngle ratio
      positivity
    linarith [quad_pos ht]

/-- The angle with density `(√(1+t²) - |t|)²`. -/
def quadPhase : Phase where
  Φ := quadAngle
  Ψ := dualAngle
  f := quadDensity
  g := dualDensity
  c := 2/3
  K := 4
  K_nonneg := by norm_num
  f_nonneg t := sq_nonneg _
  f_le_one t := pow_le_one₀ (gap_nonneg t) (gap_le t)
  taylor := taylor_of_lipschitz (by norm_num) quad_deriv quad_lipschitz
  taylor_dual := taylor_of_lipschitz (by norm_num) dual_deriv dual_lipschitz
  lower t := by
    rcases le_total 0 t with h | h
    · linarith [(quad_abs_le h).1]
    · have h1 := (quad_abs_le (neg_nonneg.mpr h)).2
      rw [quad_neg] at h1
      linarith
  upper t := by
    rcases le_total 0 t with h | h
    · exact (quad_abs_le h).2
    · have h1 := (quad_abs_le (neg_nonneg.mpr h)).1
      rw [quad_neg] at h1
      linarith
  of_pos := quad_pos
  of_neg := quad_of_neg
  dual := dual_inv

end TruthMines.NeumannSlicing
