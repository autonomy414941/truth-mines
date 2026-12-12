import TruthMines.UnitDistanceDensity5D.HypermetricProfile

/-!
# Error bound for linear interpolation in the radius

Apply positivity of the spherical kernel to two parallel increments. This bounds second
differences everywhere, even on a line passing through the origin. A maximum argument then
gives the interpolation error without differentiating a norm at zero.
-/

namespace TruthMines.UnitDistanceDensity5D.Hypermetric

noncomputable section

private theorem second_diff (X h : Space5) :
    |smooth ‖X+h‖ + smooth ‖X-h‖ - 2*smooth ‖X‖| ≤ 33/10*‖h‖^2 := by
  have hp := omega5_matrix_posSemidef besselRoot5D_pos.le ![X+h, X, h, 0] ![1,-1,1,-1]
  have hm := omega5_matrix_posSemidef besselRoot5D_pos.le ![X+h, X, h, 0] ![1,-1,-1,1]
  simp [Fin.sum_univ_succ, dist_eq_norm, show X - (X+h) = -h by abel,
    show h - (X+h) = -X by abel, norm_sub_rev h X, omega5_zero] at hp hm
  rw [← neg_add_rev, norm_neg] at hp hm
  have hs : dualWeightShell * besselRoot5D^2 ≤ 33/2 := by
    have hu := mul_le_mul shell_bounds.2.le
      (sq_le_sq' (by linarith [besselRoot5D_pos]) besselRoot5D_lt_rat.le)
      (sq_nonneg _) (by norm_num)
    linarith
  have hf := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖h‖)
  have hg := mul_le_mul_of_nonneg_left (omega5_quadratic_quartic_bounds
    (besselRoot5D*‖h‖)).1 dualWeightShell_pos.le
  unfold smooth
  rw [abs_le]
  constructor <;> linarith only [hf, hg, mul_nonneg dualWeightShell_pos.le hp,
    mul_nonneg dualWeightShell_pos.le hm]

private theorem chord (f : ℝ → ℝ) (hf : Continuous f)
    (hd : ∀ t d : ℝ, -(11/3000*d^2) ≤ f (t+d) + f (t-d) - 2*f t)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    f p - ((1-p)*f 0+p*f 1) ≤ 49/100000 := by
  let g (t : ℝ) := f t - ((1-t)*f 0+t*f 1) - 19/10000*t*(1-t)
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨p,hp⟩ hg.continuousOn
  have hm : g t ≤ 0 := by
    rcases ht.1.eq_or_lt with he | ht0
    · subst t
      simp [g]
    rcases ht.2.eq_or_lt with he | ht1
    · subst t
      simp [g]
    let d := min t (1-t)
    have hpos : 0 < d := lt_min ht0 (by linarith)
    have hd₁ : d ≤ t := min_le_left _ _
    have hd₂ : d ≤ 1-t := min_le_right _ _
    have hl := hmax (show t-d ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    have hr := hmax (show t+d ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    dsimp [g] at hl hr
    linarith only [hl, hr, hd t d, sq_pos_of_pos hpos]
  have h := (hmax hp).trans hm
  dsimp [g] at h
  linarith only [h, sq_nonneg (2*p-1)]

theorem interpolate {a b p : ℝ} (hab : a ≤ b) (hw : b-a ≤ 1/30)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {x : Space5} (hx : ‖x‖ = 1) (y : Space5) :
    |smooth (dist (((1-p)*a+p*b) • x) y) -
      ((1-p)*smooth (dist (a • x) y)+p*smooth (dist (b • x) y))| ≤ 49/100000 := by
  let r (t : ℝ) := (1-t)*a+t*b
  let f (t : ℝ) := smooth (dist (r t • x) y)
  have hf : Continuous f := by
    unfold f smooth r
    exact continuous_const.add (continuous_const.mul (continuous_omega5.comp (by fun_prop)))
  have hb (t d : ℝ) : |f (t+d)+f (t-d)-2*f t| ≤ 11/3000*d^2 := by
    have H := second_diff (r t • x - y) ((d*(b-a)) • x)
    rw [show r t • x - y + (d*(b-a)) • x = r (t+d) • x - y by
          rw [show r (t+d) = r t + d*(b-a) by unfold r; ring, add_smul (r t) (d*(b-a))]; abel,
        show r t • x - y - (d*(b-a)) • x = r (t-d) • x - y by
          rw [show r (t-d) = r t - d*(b-a) by unfold r; ring, sub_smul (r t) (d*(b-a))]; abel,
        norm_smul, hx, mul_one, Real.norm_eq_abs, sq_abs, mul_pow] at H
    dsimp [f]
    simp only [dist_eq_norm]
    have hw' := sq_le_sq' (by linarith : -(1/30) ≤ b-a) hw
    linarith only [H, mul_le_mul_of_nonneg_left hw' (sq_nonneg d)]
  have hu := chord f hf (fun t d => (abs_le.mp (hb t d)).1) hp
  have hl := chord (fun t => -f t) hf.neg
    (fun t d => by linarith only [(abs_le.mp (hb t d)).2]) hp
  simp only [f, r, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at hu hl
  exact abs_le.mpr ⟨by linarith, hu⟩

end

end TruthMines.UnitDistanceDensity5D.Hypermetric
