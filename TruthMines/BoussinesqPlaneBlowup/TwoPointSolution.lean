import TruthMines.BoussinesqPlaneBlowup.TwoPointEstimate

/-!
# Solving the linear problem with both time endpoints prescribed

The operator of a coercive problem is a bijection of `C([0, τ]; H)`, and the norm of its inverse is
at most `124 R^17`.
-/

set_option autoImplicit false

open MeasureTheory Set intervalIntegral
open scoped RealInnerProductSpace NNReal

namespace TruthMines.BoussinesqPlaneBlowup

/-- The algebra behind the bounds for `w`, `c = ∫ ‖w'‖²` in terms of `Γ = ‖g‖`. -/
theorem energy_algebra {R τ s a c W Γ : ℝ} (hR : 1 ≤ R) (hτ : 0 < τ) (hτR : τ ≤ R) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (ha : 0 ≤ a) (hc : 0 ≤ c) (hW : 0 ≤ W) (hΓ : 0 ≤ Γ) (h1 : W ^ 2 ≤ τ * c)
    (h2 : W ^ 2 ≤ R ^ 2 * (τ * a)) (h3 : c ≤ 2 * R ^ 2 * (a + τ * (R * W) ^ 2))
    (h4 : (1 - s) * c + s * (a / 2) ≤ τ * (Γ * W)) :
    W ≤ 2 * R ^ 4 * Γ ∧ τ * c ≤ (4 * R ^ 7 * Γ) ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  set D := (1 - s) * c + s * (a / 2) with hD
  have hsc : 0 ≤ (1 - s) * c := mul_nonneg (by linarith) hc
  have hsa : 0 ≤ s * a := mul_nonneg hs0 ha
  have h5 : W ^ 2 ≤ 2 * R ^ 2 * τ * D := by
    have e1 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - s)
    have e2 := mul_le_mul_of_nonneg_left h2 hs0
    have e3 : (1 - s) * (τ * c) ≤ 2 * R ^ 2 * τ * ((1 - s) * c) := by
      have : 0 ≤ (2 * R ^ 2 - 1) * (τ * ((1 - s) * c)) :=
        mul_nonneg (by linarith) (mul_nonneg hτ.le hsc)
      linarith
    calc W ^ 2 = (1 - s) * W ^ 2 + s * W ^ 2 := by ring
      _ ≤ 2 * R ^ 2 * τ * ((1 - s) * c) + s * (R ^ 2 * (τ * a)) := by linarith
      _ = _ := by rw [hD]; ring
  have h6 : W ≤ 2 * R ^ 4 * Γ := by
    have e1 : W * W ≤ (2 * R ^ 4 * Γ) * W := by
      calc W * W = W ^ 2 := (sq W).symm
        _ ≤ 2 * R ^ 2 * τ * (τ * (Γ * W)) := h5.trans (by gcongr)
        _ = 2 * R ^ 2 * (τ * τ) * (Γ * W) := by ring
        _ ≤ 2 * R ^ 2 * (R * R) * (Γ * W) := by gcongr
        _ = _ := by ring
    rcases hW.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right e1 h0
  refine ⟨h6, ?_⟩
  have h7 : D ≤ 2 * R ^ 5 * Γ ^ 2 := by
    calc D ≤ τ * (Γ * W) := h4
      _ ≤ R * (Γ * (2 * R ^ 4 * Γ)) := by gcongr
      _ = _ := by ring
  have h8 : c ≤ 4 * R ^ 2 * D + 2 * R ^ 5 * W ^ 2 := by
    have e1 := mul_le_mul_of_nonneg_left h3 hs0
    have e2 : 0 ≤ 2 * R ^ 2 * (τ * (R * W) ^ 2) := by positivity
    have e3 : 2 * R ^ 2 * (τ * (R * W) ^ 2) ≤ 2 * R ^ 5 * W ^ 2 := by
      calc _ ≤ 2 * R ^ 2 * (R * (R * W) ^ 2) := by gcongr
        _ = _ := by ring
    have e4 : (1 - s) * c ≤ 4 * R ^ 2 * ((1 - s) * c) := by
      have : 0 ≤ (4 * R ^ 2 - 1) * ((1 - s) * c) := mul_nonneg (by linarith) hsc
      linarith
    have e5 : s * (2 * R ^ 2 * (τ * (R * W) ^ 2)) ≤ 1 * (2 * R ^ 2 * (τ * (R * W) ^ 2)) := by
      gcongr
    calc c = (1 - s) * c + s * c := by ring
      _ ≤ 4 * R ^ 2 * ((1 - s) * c) + s * (2 * R ^ 2 * (a + τ * (R * W) ^ 2)) := by linarith
      _ = 4 * R ^ 2 * D + s * (2 * R ^ 2 * (τ * (R * W) ^ 2)) := by rw [hD]; ring
      _ ≤ _ := by linarith
  calc τ * c ≤ R * (4 * R ^ 2 * (2 * R ^ 5 * Γ ^ 2) + 2 * R ^ 5 * (2 * R ^ 4 * Γ) ^ 2) := by
        gcongr
        exact h8.trans (by gcongr)
    _ = 8 * R ^ 8 * Γ ^ 2 + 8 * R ^ 14 * Γ ^ 2 := by ring
    _ ≤ 8 * R ^ 14 * Γ ^ 2 + 8 * R ^ 14 * Γ ^ 2 := by
        have : R ^ 8 ≤ R ^ 14 := pow_le_pow_right₀ hR (by norm_num)
        gcongr
    _ = _ := by ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {τ : ℝ}
  {hτ : 0 < τ} {P : H →L[ℝ] H} {M₀ M₁ M₂ : C(Time τ, H →L[ℝ] H)} {R : ℝ}

namespace CoerciveProblem

/-- **A priori estimate**, uniform along the segment joining the operator to the identity. -/
theorem norm_le (C : CoerciveProblem hτ P M₀ M₁ M₂ R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : C(Time τ, H)) :
    ‖h‖ ≤ 124 * R ^ 17 * ‖(1 - s) • h + s • twoPointOp hτ P M₀ M₁ M₂ h‖ := by
  have hR := C.one_le
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨a, c, ha, hc, h1, h2, h3, h4⟩ := C.energy hs h
  have hpt := C.norm_deriv2_le hs h
  set y := mapTime τ P h with hy
  set w := green hτ y with hw
  set w' := greenDeriv hτ y with hw'
  set Γ := ‖(1 - s) • h + s • twoPointOp hτ P M₀ M₁ M₂ h‖ with hΓ
  have hΓ0 : 0 ≤ Γ := norm_nonneg _
  have hc0 : 0 ≤ c := hc ▸ integral_nonneg hτ.le fun r _ => sq_nonneg _
  have hsup : ∀ X : ℝ, 0 ≤ X → (∀ t, ‖w t‖ ^ 2 ≤ X) → ‖w‖ ^ 2 ≤ X := fun X hX hw => by
    have h5 : ‖w‖ ≤ √X := (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun t =>
      Real.le_sqrt_of_sq_le (hw t)
    calc ‖w‖ ^ 2 ≤ √X ^ 2 := by gcongr
      _ = X := Real.sq_sqrt hX
  obtain ⟨hW, hI⟩ := energy_algebra hR hτ C.time_le hs.1 hs.2 ha hc0 (norm_nonneg w) hΓ0
    (hsup _ (by positivity) h1) (hsup _ (by positivity) h2) h3 h4
  have cw' := (continuous_lift hτ w').norm
  have hI1 : ∫ r in (0 : ℝ)..τ, ‖lift hτ w' r‖ ≤ 4 * R ^ 7 * Γ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc _ ≤ τ * ∫ r in (0 : ℝ)..τ, ‖lift hτ w' r‖ ^ 2 := sq_integral_le hτ cw'
      _ ≤ _ := by rw [← hc]; exact hI
  have hpow : ∀ {m n : ℕ}, m ≤ n → R ^ m * Γ ≤ R ^ n * Γ := fun hmn => by gcongr
  have hV : ∀ t, ‖w' t‖ ≤ 13 * R ^ 11 * Γ := by
    intro t
    have e1 := norm_deriv_le_integral (isTimeDeriv_green hτ y) (isTimeDeriv_greenDeriv hτ y)
      (green_initial hτ y) (green_final hτ y) t
    have cy := (continuous_lift hτ y).norm
    calc ‖w' t‖ ≤ ∫ r in (0 : ℝ)..τ, ‖lift hτ y r‖ := e1
      _ ≤ ∫ r in (0 : ℝ)..τ, (R ^ 2 * (Γ + 2 * R ^ 2 * ‖w‖) + 2 * R ^ 4 * ‖lift hτ w' r‖) := by
          refine integral_mono_on hτ.le (cy.intervalIntegrable _ _)
            ((continuous_const.add (continuous_const.mul cw')).intervalIntegrable _ _)
            fun r hr => ?_
          simp only [lift_of_mem hτ _ hr]
          refine (hpt ⟨r, hr⟩).1.trans_eq ?_
          ring
      _ = τ * (R ^ 2 * (Γ + 2 * R ^ 2 * ‖w‖)) + 2 * R ^ 4 * ∫ r in (0 : ℝ)..τ, ‖lift hτ w' r‖ := by
          have i1 : IntervalIntegrable (fun r => 2 * R ^ 4 * ‖lift hτ w' r‖) volume 0 τ :=
            (continuous_const.mul cw').intervalIntegrable _ _
          rw [integral_add (continuous_const.intervalIntegrable _ _) i1,
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
            smul_eq_mul]
      _ ≤ R * (R ^ 2 * (Γ + 2 * R ^ 2 * (2 * R ^ 4 * Γ))) + 2 * R ^ 4 * (4 * R ^ 7 * Γ) := by
          gcongr; exact C.time_le
      _ = R ^ 3 * Γ + 4 * (R ^ 9 * Γ) + 8 * (R ^ 11 * Γ) := by ring
      _ ≤ R ^ 11 * Γ + 4 * (R ^ 11 * Γ) + 8 * (R ^ 11 * Γ) := by
          gcongr ?_ + 4 * ?_ + _
          exacts [hpow (by norm_num), hpow (by norm_num)]
      _ = _ := by ring
  have hyb : ∀ t, ‖P (h t)‖ ≤ 31 * R ^ 15 * Γ := by
    intro t
    calc _ ≤ R ^ 2 * (Γ + 2 * R ^ 2 * (13 * R ^ 11 * Γ) + 2 * R ^ 2 * (2 * R ^ 4 * Γ)) :=
          (hpt t).1.trans (by gcongr; exact hV t)
      _ = R ^ 2 * Γ + 26 * (R ^ 15 * Γ) + 4 * (R ^ 8 * Γ) := by ring
      _ ≤ R ^ 15 * Γ + 26 * (R ^ 15 * Γ) + 4 * (R ^ 15 * Γ) := by
          gcongr ?_ + _ + 4 * ?_
          exacts [hpow (by norm_num), hpow (by norm_num)]
      _ = _ := by ring
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  have hq : ‖h t - P (h t)‖ ≤ 93 * R ^ 17 * Γ := by
    calc _ ≤ Γ + (1 + R ^ 2) * (31 * R ^ 15 * Γ) + 2 * R ^ 2 * (13 * R ^ 11 * Γ) +
          2 * R ^ 2 * (2 * R ^ 4 * Γ) := (hpt t).2.trans (by gcongr; exacts [hyb t, hV t])
      _ = R ^ 0 * Γ + 31 * (R ^ 15 * Γ) + 31 * (R ^ 17 * Γ) + 26 * (R ^ 13 * Γ) +
          4 * (R ^ 6 * Γ) := by ring
      _ ≤ R ^ 17 * Γ + 31 * (R ^ 17 * Γ) + 31 * (R ^ 17 * Γ) + 26 * (R ^ 17 * Γ) +
          4 * (R ^ 17 * Γ) := by
          gcongr ?_ + 31 * ?_ + _ + 26 * ?_ + 4 * ?_
          exacts [hpow (by norm_num), hpow (by norm_num), hpow (by norm_num), hpow (by norm_num)]
      _ = _ := by ring
  calc ‖h t‖ = ‖P (h t) + (h t - P (h t))‖ := by rw [add_sub_cancel]
    _ ≤ 31 * R ^ 15 * Γ + 93 * R ^ 17 * Γ := (norm_add_le _ _).trans (add_le_add (hyb t) hq)
    _ = 31 * (R ^ 15 * Γ) + 93 * R ^ 17 * Γ := by ring
    _ ≤ 31 * (R ^ 17 * Γ) + 93 * R ^ 17 * Γ := by gcongr 31 * ?_ + _; exact hpow (by norm_num)
    _ = _ := by ring

end CoerciveProblem

/-- **Continuation.** If the operators on the segment from the identity to `T` satisfy a uniform
lower bound, then `T` is invertible. -/
theorem exists_equiv_of_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) {K : ℝ≥0}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ h, ‖h‖ ≤ K * ‖(1 - s) • h + s • T h‖) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = T ∧ ‖(e.symm : E →L[ℝ] E)‖₊ ≤ K := by
  set S : ℝ → E →L[ℝ] E := fun s => (1 - s) • ContinuousLinearMap.id ℝ E + s • T with hS
  have hinv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = S s →
      ‖(e.symm : E →L[ℝ] E)‖₊ ≤ K := by
    intro s hs e he
    refine ContinuousLinearMap.opNorm_le_bound _ K.2 fun x => ?_
    have h1 := hK s hs (e.symm x)
    have h2 : (1 - s) • e.symm x + s • T (e.symm x) = x := by
      calc _ = S s (e.symm x) := rfl
        _ = x := by rw [← he]; exact e.apply_symm_apply x
    rwa [h2] at h1
  set L := ‖T - ContinuousLinearMap.id ℝ E‖₊ with hL
  obtain ⟨n, hn⟩ := exists_nat_gt (K * L)
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℝ≥0) < n := zero_le.trans_lt hn
    exact_mod_cast this
  have key : ∀ k : ℕ, k ≤ n → ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = S (k / n) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨ContinuousLinearEquiv.refl ℝ E, ?_⟩
      ext x; simp [hS]
    | succ k ih =>
      intro hk
      obtain ⟨e, he⟩ := ih (Nat.le_of_succ_le hk)
      have hs : ((k : ℝ) / n) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn0).mpr (by exact_mod_cast Nat.le_of_succ_le hk)⟩
      refine exists_equiv_of_near e (hinv _ hs e he) ?_
      have h3 : S ((k + 1 : ℕ) / n) - e = (1 / n : ℝ) • (T - ContinuousLinearMap.id ℝ E) := by
        rw [he]
        ext x
        simp only [hS, sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply]
        push_cast
        module
      rw [h3, nnnorm_smul]
      have h4 : ‖(1 / n : ℝ)‖₊ = 1 / n := by
        ext; simp
      have hn1 : (0 : ℝ≥0) < n := zero_le.trans_lt hn
      calc K * (‖(1 / n : ℝ)‖₊ * L) = (K * L) / n := by rw [h4]; ring
        _ < 1 := (div_lt_one hn1).mpr hn
  obtain ⟨e, he⟩ := key n le_rfl
  have h1 : (n : ℝ) / n = 1 := div_self hn0.ne'
  have h2 : S 1 = T := by ext x; simp [hS]
  exact ⟨e, by rw [he, h1, h2], hinv 1 (right_mem_Icc.mpr zero_le_one) e (by rw [he, h1])⟩

/-- **The linear problem with both time endpoints prescribed is uniquely solvable.** -/
theorem CoerciveProblem.exists_equiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {τ : ℝ} {hτ : 0 < τ} {P : H →L[ℝ] H} {M₀ M₁ M₂ : C(Time τ, H →L[ℝ] H)}
    {R : ℝ≥0} (C : CoerciveProblem hτ P M₀ M₁ M₂ R) :
    ∃ e : C(Time τ, H) ≃L[ℝ] C(Time τ, H),
      (e : C(Time τ, H) →L[ℝ] C(Time τ, H)) = twoPointOp hτ P M₀ M₁ M₂ ∧
        ‖(e.symm : C(Time τ, H) →L[ℝ] C(Time τ, H))‖₊ ≤ 124 * R ^ 17 :=
  exists_equiv_of_segment _ fun s hs h => by
    have := C.norm_le hs h
    push_cast
    exact this

end TruthMines.BoussinesqPlaneBlowup
