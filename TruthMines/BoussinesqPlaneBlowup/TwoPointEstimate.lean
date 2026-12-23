import TruthMines.BoussinesqPlaneBlowup.TwoPointOperator

/-!
# Energy estimate for the linear problem with both time endpoints prescribed

The estimate is uniform for the operators `(1 - s) + s T`, `0 ≤ s ≤ 1`.
-/

set_option autoImplicit false

open MeasureTheory Set intervalIntegral
open scoped RealInnerProductSpace NNReal

namespace TruthMines.BoussinesqPlaneBlowup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {τ : ℝ}
  {hτ : 0 < τ} {P : H →L[ℝ] H} {M₀ M₁ M₂ : C(Time τ, H →L[ℝ] H)} {R : ℝ}

namespace CoerciveProblem

omit [CompleteSpace H] in
theorem twoPointOp_apply (h : C(Time τ, H)) (t : Time τ) :
    twoPointOp hτ P M₀ M₁ M₂ h t = M₀ t (P (h t)) +
      (2 : ℝ) • M₁ t (greenDeriv hτ (mapTime τ P h) t) + M₂ t (green hτ (mapTime τ P h) t) +
        (h t - P (h t)) := rfl

/-- The quantities that enter the energy estimate, for the solution `w` with `w'' = P h`. -/
theorem energy (C : CoerciveProblem hτ P M₀ M₁ M₂ R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : C(Time τ, H)) :
    ∃ a c : ℝ, 0 ≤ a ∧ c = ∫ r in (0 : ℝ)..τ, ‖lift hτ (greenDeriv hτ (mapTime τ P h)) r‖ ^ 2 ∧
      (∀ t, ‖green hτ (mapTime τ P h) t‖ ^ 2 ≤ τ * c) ∧
      (∀ t, ‖green hτ (mapTime τ P h) t‖ ^ 2 ≤ R ^ 2 * (τ * a)) ∧
      c ≤ 2 * R ^ 2 * (a + τ * (R * ‖green hτ (mapTime τ P h)‖) ^ 2) ∧
      (1 - s) * c + s * (a / 2) ≤ τ * (‖(1 - s) • h + s • twoPointOp hτ P M₀ M₁ M₂ h‖ *
        ‖green hτ (mapTime τ P h)‖) := by
  have hR : 0 < R := zero_lt_one.trans_le C.one_le
  set y := mapTime τ P h with hy
  set w := green hτ y with hw
  set w' := greenDeriv hτ y with hw'
  set g := (1 - s) • h + s • twoPointOp hτ P M₀ M₁ M₂ h with hg
  have dw : IsTimeDeriv hτ w w' := isTimeDeriv_green hτ y
  have dw' : IsTimeDeriv hτ w' y := isTimeDeriv_greenDeriv hτ y
  have w0 : w (initialTime hτ) = 0 := green_initial hτ y
  have w1 : w (finalTime hτ) = 0 := green_final hτ y
  set Y := applyTime τ C.F w with hY
  set Y' := applyTime τ C.F' w + applyTime τ C.F w' with hY'
  set Y'' := applyTime τ C.F'' w + applyTime τ C.F' w' + (applyTime τ C.F' w' + applyTime τ C.F y)
    with hY''
  have dY : IsTimeDeriv hτ Y Y' := C.deriv.applyTime dw
  have dY' : IsTimeDeriv hτ Y' Y'' := (C.deriv'.applyTime dw).add (C.deriv.applyTime dw')
  have Y0 : Y (initialTime hτ) = 0 := by rw [hY, applyTime_apply, w0, map_zero]
  have Y1 : Y (finalTime hτ) = 0 := by rw [hY, applyTime_apply, w1, map_zero]
  have hyt : ∀ t, y t = P (h t) := fun t => rfl
  have Pw : ∀ t, P (w t) = w t := by
    have h1 : mapTime τ P y = y := by ext t; exact C.proj (h t)
    have h2 : mapTime τ P w = w := by rw [hw, mapTime_green, h1]
    exact fun t => congrArg (fun u : C(Time τ, H) => u t) h2
  have horth : ∀ t, ⟪h t - y t, w t⟫ = 0 := fun t => by
    rw [← Pw t, ← C.symm, hyt, map_sub, C.proj, sub_self, inner_zero_left]
  have hpt : ∀ t, ⟪g t, w t⟫ = (1 - s) * ⟪y t, w t⟫ + s * (⟪Y'' t, Y t⟫ + ⟪C.B t (w t), w t⟫) := by
    intro t
    have h1 : g t = (1 - s) • h t + s • (M₀ t (y t) + (2 : ℝ) • M₁ t (w' t) + M₂ t (w t) +
        (h t - y t)) := rfl
    have h2 : M₀ t (y t) + (2 : ℝ) • M₁ t (w' t) + M₂ t (w t) = C.Fs t (Y'' t) + C.B t (w t) := by
      have h3 : Y'' t = C.F'' t (w t) + C.F' t (w' t) + (C.F' t (w' t) + C.F t (y t)) := rfl
      rw [h3, C.eq₀, C.eq₁, C.eq₂, map_add, map_add, map_add, two_smul]
      abel
    have h4 : ⟪h t, w t⟫ = ⟪y t, w t⟫ := by
      have := horth t
      rw [inner_sub_left] at this
      linarith
    rw [h1, h2, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
      inner_add_left, horth, add_zero, C.adj, h4]
    rfl
  set a := ∫ r in (0 : ℝ)..τ, ‖lift hτ Y' r‖ ^ 2 with ha
  set c := ∫ r in (0 : ℝ)..τ, ‖lift hτ w' r‖ ^ 2 with hc
  have ha0 : 0 ≤ a := integral_nonneg hτ.le fun r _ => sq_nonneg _
  have cg := continuous_lift hτ g
  have cw := continuous_lift hτ w
  have cy := continuous_lift hτ y
  have cY := continuous_lift hτ Y
  have cY' := continuous_lift hτ Y'
  have cY'' := continuous_lift hτ Y''
  have cB := continuous_lift hτ (applyTime τ C.B w)
  have cμ := continuous_lift hτ C.μ
  have cw' := continuous_lift hτ w'
  have hYt : ∀ t, ‖Y t‖ ^ 2 ≤ τ * a := fun t => sq_norm_le_integral_deriv dY Y0 t
  have hint : ∫ r in (0 : ℝ)..τ, ⟪lift hτ g r, lift hτ w r⟫ =
      (1 - s) * -c + s * (-a + ∫ r in (0 : ℝ)..τ, ⟪lift hτ (applyTime τ C.B w) r, lift hτ w r⟫) := by
    rw [← integral_inner_deriv dw dw' w0 w1, ← integral_inner_deriv dY dY' Y0 Y1,
      ← integral_add ((cY''.inner cY).intervalIntegrable _ _)
        ((cB.inner cw).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← integral_add ((continuous_const.mul (cy.inner cw)).intervalIntegrable _ _)
        ((continuous_const.mul ((cY''.inner cY).add (cB.inner cw))).intervalIntegrable _ _)]
    refine integral_congr fun r hr => ?_
    rw [uIcc_of_le hτ.le] at hr
    simp only [lift_of_mem hτ _ hr]
    exact hpt ⟨r, hr⟩
  have hB : ∫ r in (0 : ℝ)..τ, ⟪lift hτ (applyTime τ C.B w) r, lift hτ w r⟫ ≤ a / 2 := by
    calc _ ≤ ∫ r in (0 : ℝ)..τ, lift hτ C.μ r * (τ * a) := by
          refine integral_mono_on hτ.le ((cB.inner cw).intervalIntegrable _ _)
            ((cμ.mul continuous_const).intervalIntegrable _ _) fun r hr => ?_
          simp only [lift_of_mem hτ _ hr]
          exact (C.form_le ⟨r, hr⟩ (w ⟨r, hr⟩)).trans
            (mul_le_mul_of_nonneg_left (hYt ⟨r, hr⟩) (C.nonneg _))
      _ = (τ * ∫ r in (0 : ℝ)..τ, lift hτ C.μ r) * a := by
          rw [intervalIntegral.integral_mul_const]; ring
      _ ≤ 1 / 2 * a := by gcongr; exact C.small
      _ = _ := by ring
  have hgw : -∫ r in (0 : ℝ)..τ, ⟪lift hτ g r, lift hτ w r⟫ ≤ τ * (‖g‖ * ‖w‖) := by
    have h1 : ‖∫ r in (0 : ℝ)..τ, ⟪lift hτ g r, lift hτ w r⟫‖ ≤ ‖g‖ * ‖w‖ * |τ - 0| :=
      norm_integral_le_of_norm_le_const fun r _ => (norm_inner_le_norm _ _).trans (by
        gcongr
        exacts [norm_lift_le hτ g r, norm_lift_le hτ w r])
    rw [sub_zero, abs_of_pos hτ, Real.norm_eq_abs] at h1
    linarith [neg_abs_le (∫ r in (0 : ℝ)..τ, ⟪lift hτ g r, lift hτ w r⟫)]
  refine ⟨a, c, ha0, rfl, fun t => sq_norm_le_integral_deriv dw w0 t, fun t => ?_, ?_, ?_⟩
  · calc ‖w t‖ ^ 2 ≤ (R * ‖Y t‖) ^ 2 := by gcongr; exact C.lower t (w t)
      _ = R ^ 2 * ‖Y t‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact hYt t
  · have h1 : ∀ r ∈ Icc (0 : ℝ) τ, ‖lift hτ w' r‖ ^ 2 ≤
        2 * R ^ 2 * (‖lift hτ Y' r‖ ^ 2 + (R * ‖w‖) ^ 2) := by
      intro r hr
      simp only [lift_of_mem hτ _ hr]
      set t : Time τ := ⟨r, hr⟩
      have h2 : ‖w' t‖ ≤ R * (‖Y' t‖ + R * ‖w‖) := by
        have h3 : C.F t (w' t) = Y' t - C.F' t (w t) := by
          have h4 : Y' t = C.F' t (w t) + C.F t (w' t) := rfl
          rw [h4]; abel
        calc ‖w' t‖ ≤ R * ‖C.F t (w' t)‖ := C.lower t _
          _ ≤ R * (‖Y' t‖ + ‖C.F' t (w t)‖) := by rw [h3]; gcongr; exact norm_sub_le _ _
          _ ≤ R * (‖Y' t‖ + R * ‖w‖) := by
              gcongr
              exact (C.bound' t _).trans (by gcongr; exact w.norm_coe_le_norm t)
      calc ‖w' t‖ ^ 2 ≤ (R * (‖Y' t‖ + R * ‖w‖)) ^ 2 := by gcongr
        _ = R ^ 2 * (‖Y' t‖ + R * ‖w‖) ^ 2 := by ring
        _ ≤ R ^ 2 * (2 * (‖Y' t‖ ^ 2 + (R * ‖w‖) ^ 2)) := by gcongr; exact add_sq_le
        _ = _ := by ring
    calc c ≤ ∫ r in (0 : ℝ)..τ, 2 * R ^ 2 * (‖lift hτ Y' r‖ ^ 2 + (R * ‖w‖) ^ 2) :=
          integral_mono_on hτ.le ((cw'.norm.pow 2).intervalIntegrable _ _)
            ((continuous_const.mul ((cY'.norm.pow 2).add continuous_const)).intervalIntegrable _ _)
            h1
      _ = _ := by
          have i1 : IntervalIntegrable (fun r => ‖lift hτ Y' r‖ ^ 2) volume 0 τ :=
            (cY'.norm.pow 2).intervalIntegrable _ _
          rw [intervalIntegral.integral_const_mul,
            integral_add i1 (continuous_const.intervalIntegrable _ _),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  · have h5 := mul_le_mul_of_nonneg_left hB hs.1
    calc (1 - s) * c + s * (a / 2) ≤ -∫ r in (0 : ℝ)..τ, ⟪lift hτ g r, lift hτ w r⟫ := by
          rw [hint]; linarith
      _ ≤ _ := hgw

omit [CompleteSpace H] in
/-- The pointwise consequence of the equation for the second derivative. -/
theorem norm_deriv2_le (C : CoerciveProblem hτ P M₀ M₁ M₂ R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : C(Time τ, H)) (t : Time τ) :
    ‖P (h t)‖ ≤ R ^ 2 * (‖(1 - s) • h + s • twoPointOp hτ P M₀ M₁ M₂ h‖ +
      2 * R ^ 2 * ‖greenDeriv hτ (mapTime τ P h) t‖ + 2 * R ^ 2 * ‖green hτ (mapTime τ P h)‖) ∧
    ‖h t - P (h t)‖ ≤ ‖(1 - s) • h + s • twoPointOp hτ P M₀ M₁ M₂ h‖ +
      (1 + R ^ 2) * ‖P (h t)‖ + 2 * R ^ 2 * ‖greenDeriv hτ (mapTime τ P h) t‖ +
        2 * R ^ 2 * ‖green hτ (mapTime τ P h)‖ := by
  have hR : 0 < R := zero_lt_one.trans_le C.one_le
  set w := green hτ (mapTime τ P h) with hw
  set w' := greenDeriv hτ (mapTime τ P h) with hw'
  set g := (1 - s) • h + s • twoPointOp hτ P M₀ M₁ M₂ h with hg
  set y := P (h t) with hy
  set k := (2 : ℝ) • M₁ t (w' t) + M₂ t (w t) with hk
  have hgt : g t = (1 - s) • h t + s • (M₀ t y + (2 : ℝ) • M₁ t (w' t) + M₂ t (w t) +
      (h t - y)) := rfl
  have h1 : g t = (1 - s) • y + s • M₀ t y + s • k + (h t - y) := by
    rw [hgt, hk]; module
  have hkn : ‖s • k‖ ≤ 2 * R ^ 2 * ‖w' t‖ + 2 * R ^ 2 * ‖w‖ := by
    have h2 : ‖k‖ ≤ 2 * R ^ 2 * ‖w' t‖ + 2 * R ^ 2 * ‖w‖ := by
      calc ‖k‖ ≤ ‖(2 : ℝ) • M₁ t (w' t)‖ + ‖M₂ t (w t)‖ := norm_add_le _ _
        _ ≤ 2 * (R ^ 2 * ‖w' t‖) + 2 * R ^ 2 * ‖w‖ := by
            rw [norm_smul, Real.norm_of_nonneg zero_le_two]
            gcongr
            · exact C.bound₁ t _
            · exact (C.bound₂ t _).trans (by gcongr; exact w.norm_coe_le_norm t)
        _ = _ := by ring
    calc ‖s • k‖ = s * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
      _ ≤ 1 * ‖k‖ := by gcongr; exact hs.2
      _ ≤ _ := by rw [one_mul]; exact h2
  have hgn : ‖g t‖ ≤ ‖g‖ := g.norm_coe_le_norm t
  constructor
  · have horth : ⟪h t - y, y⟫ = 0 := by
      rw [hy]
      nth_rewrite 2 [← C.proj (h t)]
      rw [← C.symm, map_sub, C.proj, sub_self, inner_zero_left]
    have h2 : (1 - s) * ‖y‖ ^ 2 + s * ‖C.F t y‖ ^ 2 = ⟪g t - s • k, y⟫ := by
      have h3 : g t - s • k = (1 - s) • y + s • M₀ t y + (h t - y) := by rw [h1]; abel
      rw [h3, inner_add_left, inner_add_left, horth, real_inner_smul_left, real_inner_smul_left,
        C.eq₀, C.adj, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, add_zero]
    have h4 : ‖y‖ ^ 2 ≤ R ^ 2 * ((1 - s) * ‖y‖ ^ 2 + s * ‖C.F t y‖ ^ 2) := by
      have h5 : ‖y‖ ^ 2 ≤ R ^ 2 * ‖C.F t y‖ ^ 2 := by
        calc ‖y‖ ^ 2 ≤ (R * ‖C.F t y‖) ^ 2 := by gcongr; exact C.lower t y
          _ = _ := by ring
      have h6 : 1 ≤ R ^ 2 := one_le_pow₀ C.one_le
      have h7 := mul_le_mul_of_nonneg_left h5 hs.1
      have h8 : 0 ≤ (1 - s) * ‖y‖ ^ 2 := mul_nonneg (by linarith [hs.2]) (sq_nonneg _)
      nlinarith [mul_nonneg (sub_nonneg.mpr h6) h8]
    have h9 : ⟪g t - s • k, y⟫ ≤ (‖g‖ + 2 * R ^ 2 * ‖w' t‖ + 2 * R ^ 2 * ‖w‖) * ‖y‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      gcongr
      calc _ ≤ ‖g t‖ + ‖s • k‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    rw [h2] at h4
    have h10 : ‖y‖ * ‖y‖ ≤ (R ^ 2 * (‖g‖ + 2 * R ^ 2 * ‖w' t‖ + 2 * R ^ 2 * ‖w‖)) * ‖y‖ := by
      calc ‖y‖ * ‖y‖ = ‖y‖ ^ 2 := (sq _).symm
        _ ≤ R ^ 2 * ((‖g‖ + 2 * R ^ 2 * ‖w' t‖ + 2 * R ^ 2 * ‖w‖) * ‖y‖) := h4.trans (by gcongr)
        _ = _ := by ring
    rcases (norm_nonneg y).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right h10 h0
  · have h2 : h t - y = g t - (1 - s) • y - s • M₀ t y - s • k := by rw [h1]; abel
    have h3 : ‖(1 - s) • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
      nlinarith [norm_nonneg y, hs.1]
    have h4 : ‖s • M₀ t y‖ ≤ R ^ 2 * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      calc s * ‖M₀ t y‖ ≤ 1 * (R ^ 2 * ‖y‖) := by gcongr; exacts [hs.2, C.bound₀ t y]
        _ = _ := one_mul _
    calc ‖h t - y‖ ≤ ‖g t‖ + ‖(1 - s) • y‖ + ‖s • M₀ t y‖ + ‖s • k‖ := by
          rw [h2]
          refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
          exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ _ := by linarith

end CoerciveProblem

end TruthMines.BoussinesqPlaneBlowup
