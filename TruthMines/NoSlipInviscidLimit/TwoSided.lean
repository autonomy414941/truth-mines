module

public import TruthMines.NoSlipInviscidLimit.Estimates

/-!
# The velocity difference and the wall flux control each other

Both estimates hold for every viscosity `ν > 0` and every layer thickness `h ≤ h₀`, with constants
that depend only on the domain, the time interval and the Euler flow.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

variable {Ω : SmoothDomain} {T ν : ℝ} {u₀ : Plane → Plane} {ψ p : ℝ → Plane → ℝ}
  {u : ℝ → Plane → Plane} {G : ℝ → Plane → Plane →L[ℝ] Plane}

/-- The time integral of the drift term has size `√h`. -/
theorem two_mul_abs_drift_le (hE : IsEulerFlow Ω T u₀ ψ p)
    (hN : IsNoSlipNavierStokes Ω T ν u₀ u G) (hν : 0 < ν) {C h : ℝ} (hC : 0 ≤ C) (hh : 0 < h)
    (hb : ∀ s ∈ Icc 0 T,
      ∫ x in Ω.carrier, ‖wallLayer Ω h (fun y => deriv (fun r => ψ r y) s) x‖ ^ 2 ≤ C * h)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    2 * |∫ s in 0..t, layerDrift Ω h ψ s (u s)| ≤
      ((∫ x in Ω.carrier, ‖u₀ x‖ ^ 2) + C) * √h * T := by
  have hE0 : 0 ≤ ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have h1 : ∀ s ∈ Ι 0 t, ‖layerDrift Ω h ψ s (u s)‖ ≤
      ((∫ x in Ω.carrier, ‖u₀ x‖ ^ 2) + C) * √h / 2 := by
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hv : MemLp (wallLayer Ω h (fun y => deriv (fun r => ψ r y) s)) 2
        (volume.restrict Ω.carrier) :=
      memLp_carrier_of_continuous Ω (contDiff_wallLayer Ω h
        (contDiff_slice (f := fun s y => deriv (fun r => ψ r y) s)
          (contDiff_deriv_param hE.smooth_stream) s)).continuous
    have h2 := two_mul_abs_pairing_le hh (hN.memLp_slice s hsT) hv (hN.norm_sq_le hν hsT)
      (hb s hsT)
    rw [Real.norm_eq_abs, layerDrift]
    linarith
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h2
  calc 2 * |∫ s in 0..t, layerDrift Ω h ψ s (u s)|
      ≤ 2 * (((∫ x in Ω.carrier, ‖u₀ x‖ ^ 2) + C) * √h / 2 * t) := by gcongr
    _ = ((∫ x in Ω.carrier, ‖u₀ x‖ ^ 2) + C) * √h * t := by ring
    _ ≤ _ := by
        gcongr
        exact ht.2

/-- The time integral of the work of the strain is controlled by that of the energy of the
difference. -/
theorem abs_integral_strainWork_le (hE : IsEulerFlow Ω T u₀ ψ p)
    (hN : IsNoSlipNavierStokes Ω T ν u₀ u G) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω.carrier, ‖fderiv ℝ (rotGrad (ψ t)) x‖ ≤ C) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    |∫ s in 0..t, strainWork Ω (ψ s) (u s)| ≤
      C * ∫ s in 0..t, ∫ x in Ω.carrier, ‖u s x - rotGrad (ψ s) x‖ ^ 2 := by
  refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht.1 (intervalIntegrable_strainWork hE hN ht).abs
    ((intervalIntegrable_gap hE hN ht).const_mul C) fun s hs => ?_
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  exact abs_strainWork_le (contDiff_slice hE.smooth_stream s) (hN.memLp_slice s hsT) (hC s hsT)

/-- The velocity difference is bounded in terms of the initial energy. -/
theorem gap_le_four_mul (hE : IsEulerFlow Ω T u₀ ψ p) (hN : IsNoSlipNavierStokes Ω T ν u₀ u G)
    (hν : 0 < ν) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤ 4 * ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2 := by
  have i1 := integrable_norm_sq (hN.memLp_slice t ht)
  have he : MemLp (rotGrad (ψ t)) 2 (volume.restrict Ω.carrier) :=
    memLp_carrier_of_continuous Ω (contDiff_rotGrad (contDiff_slice hE.smooth_stream t)).continuous
  have i2 := integrable_norm_sq he
  calc ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2
      ≤ ∫ x in Ω.carrier, (2 * ‖u t x‖ ^ 2 + 2 * ‖rotGrad (ψ t) x‖ ^ 2) := by
        refine integral_mono (integrable_norm_sq ((hN.memLp_slice t ht).sub he))
          ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
        have h1 := norm_sub_le (u t x) (rotGrad (ψ t) x)
        have h2 := norm_nonneg (u t x - rotGrad (ψ t) x)
        simp only
        nlinarith [sq_nonneg (‖u t x‖ - ‖rotGrad (ψ t) x‖)]
    _ = 2 * (∫ x in Ω.carrier, ‖u t x‖ ^ 2) + 2 * ∫ x in Ω.carrier, ‖rotGrad (ψ t) x‖ ^ 2 := by
        rw [← integral_const_mul, ← integral_const_mul]
        exact integral_add (i1.const_mul 2) (i2.const_mul 2)
    _ ≤ 4 * ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2 := by
        rw [hE.energy_eq ht]
        have := hN.norm_sq_le hν ht
        linarith

/-- **The flux controls the velocity difference.** -/
theorem IsEulerFlow.gap_le_of_flux_le (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T) :
    ∃ K h₀ : ℝ, 0 < K ∧ 0 < h₀ ∧ ∀ ν > 0, ∀ (u : ℝ → Plane → Plane)
      (G : ℝ → Plane → Plane →L[ℝ] Plane), IsNoSlipNavierStokes Ω T ν u₀ u G →
        ∀ h, 0 < h → h ≤ h₀ → ∀ Φ, 0 ≤ Φ →
          (∀ t ∈ Icc 0 T, ∫ s in 0..t, wallFlux Ω h (ψ s) (u s) ≤ Φ) →
            ∀ t ∈ Icc 0 T, ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤
              K * (Φ + √h + ν / h) := by
  obtain ⟨C, h₀, hC1, hh₀, -, hstrain, hlayer⟩ := hE.exists_constants hT
  let E : ℝ := ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2
  have hE0 : 0 ≤ E := integral_nonneg fun _ => by positivity
  have hC0 : 0 < C := by linarith
  let K₁ : ℝ := 2 + (2 + T) * (E + C) + T * C
  have hK₁ : 0 < K₁ := by positivity
  refine ⟨2 * K₁ * Real.exp (2 * (2 * C) * T), h₀, by positivity, hh₀,
    fun ν hν u G hN h hh hle Φ hΦ hflux => ?_⟩
  have hl := hlayer h hh hle
  have hνh : 0 < ν / h := by positivity
  have hs : 0 < √h := Real.sqrt_pos.mpr hh
  let A : ℝ := 2 * Φ + (2 + T) * (E + C) * √h + T * C * (ν / h)
  have hA : A ≤ K₁ * (Φ + √h + ν / h) := by
    have e1 : 0 ≤ (2 + T) * (E + C) := by positivity
    have e2 : 0 ≤ T * C := by positivity
    have m1 : 0 ≤ ((2 + T) * (E + C) + T * C) * Φ := by positivity
    have m2 : 0 ≤ (2 + T * C) * √h := by positivity
    have m3 : 0 ≤ (2 + (2 + T) * (E + C)) * (ν / h) := by positivity
    calc A = K₁ * (Φ + √h + ν / h) - (((2 + T) * (E + C) + T * C) * Φ + (2 + T * C) * √h +
          (2 + (2 + T) * (E + C)) * (ν / h)) := by
          simp only [A, K₁]
          ring
      _ ≤ _ := by linarith
  have hgap0 : ∀ t ∈ Icc 0 T, 0 ≤ ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 :=
    fun t _ => integral_nonneg fun _ => by positivity
  have hgapB : ∀ t ∈ Icc 0 T, ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤ 4 * E :=
    fun t ht => gap_le_four_mul hE hN hν ht
  have hmain : ∀ t ∈ Icc 0 T, ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤
      A + 2 * C * ∫ s in 0..t, ∫ x in Ω.carrier, ‖u s x - rotGrad (ψ s) x‖ ^ 2 := by
    intro t ht
    have hv : ∀ s, MemLp (wallLayer Ω h (ψ s)) 2 (volume.restrict Ω.carrier) := fun s =>
      memLp_carrier_of_continuous Ω
        (contDiff_wallLayer Ω h (contDiff_slice hE.smooth_stream s)).continuous
    have b0 := energy_flux_balance hE hN hh ht
    have b1 := two_mul_abs_pairing_le hh (hN.memLp_slice t ht) (hv t) (hN.norm_sq_le hν ht)
      (hl t ht).1
    have b2 := two_mul_abs_pairing_le (E := E) hh hE.memLp_initial (hv 0) le_rfl
      (hl 0 (left_mem_Icc.mpr hT.le)).1
    have b3 := two_mul_abs_drift_le hE hN hν hC0.le hh (fun s hs => (hl s hs).2.1) ht
    have b4 := abs_integral_strainWork_le hE hN hstrain ht
    have b5 := mul_le_mul_of_nonneg_left (two_mul_abs_viscous_le hE hN two_pos
      (fun s hs => (hl s hs).2.2) ht) hν.le
    have b6 := hN.energy t ht
    have b7 : ν * (2⁻¹ * (C / h) * t) ≤ T * C * (ν / h) := by
      calc ν * (2⁻¹ * (C / h) * t) = C * (ν / h) * (2⁻¹ * t) := by ring
        _ ≤ C * (ν / h) * T := by
            have := ht.2
            have := ht.1
            gcongr
            linarith
        _ = _ := by ring
    have b8 := hflux t ht
    have b9 : ν * -(2 * |∫ s in 0..t, viscousPairing Ω h (ψ s) (G s)|) ≤
        ν * -(2 * ∫ s in 0..t, viscousPairing Ω h (ψ s) (G s)) := by
      have := le_abs_self (∫ s in 0..t, viscousPairing Ω h (ψ s) (G s))
      gcongr
    have c1 := neg_abs_le (∫ x in Ω.carrier, ⟪u t x, wallLayer Ω h (ψ t) x⟫)
    have c2 := le_abs_self (∫ x in Ω.carrier, ⟪u₀ x, wallLayer Ω h (ψ 0) x⟫)
    have c3 := le_abs_self (∫ s in 0..t, layerDrift Ω h ψ s (u s))
    have c4 := neg_abs_le (∫ s in 0..t, strainWork Ω (ψ s) (u s))
    simp only [A, E] at *
    linarith
  intro t ht
  have hgr := integral_gronwall (by positivity : 0 < 2 * C) hT.le
    (fun t ht => intervalIntegrable_gap hE hN ht) hgapB hgap0 hmain t ht
  calc ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2
      ≤ 2 * A * Real.exp (2 * (2 * C) * T) := hgr
    _ ≤ 2 * (K₁ * (Φ + √h + ν / h)) * Real.exp (2 * (2 * C) * T) := by gcongr
    _ = _ := by ring

/-- The loss of kinetic energy is controlled by the velocity difference. -/
theorem energy_defect_le (hE : IsEulerFlow Ω T u₀ ψ p) (hN : IsNoSlipNavierStokes Ω T ν u₀ u G)
    {Y : ℝ} (hY : 0 < Y) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hgap : ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤ Y) :
    (∫ x in Ω.carrier, ‖u₀ x‖ ^ 2) - ∫ x in Ω.carrier, ‖u t x‖ ^ 2 ≤
      (1 + ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2) * √Y := by
  have hs : 0 < √Y := Real.sqrt_pos.mpr hY
  have hut := hN.memLp_slice t ht
  have he : MemLp (rotGrad (ψ t)) 2 (volume.restrict Ω.carrier) :=
    memLp_carrier_of_continuous Ω (contDiff_rotGrad (contDiff_slice hE.smooth_stream t)).continuous
  have hd : MemLp (fun x => u t x - rotGrad (ψ t) x) 2 (volume.restrict Ω.carrier) := hut.sub he
  have h1 := abs_integral_inner_le hd he (inv_pos.mpr hs)
  rw [inv_inv, hE.energy_eq ht] at h1
  have h2 : (√Y)⁻¹ * (∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2) ≤ √Y := by
    calc (√Y)⁻¹ * (∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2) ≤ (√Y)⁻¹ * Y := by gcongr
      _ = √Y := by rw [inv_mul_eq_div, Real.div_sqrt]
  have h3 : ∫ x in Ω.carrier, ‖u t x‖ ^ 2 =
      (∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2) +
        2 * (∫ x in Ω.carrier, ⟪u t x - rotGrad (ψ t) x, rotGrad (ψ t) x⟫) +
          ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2 := by
    rw [← hE.energy_eq ht, ← integral_const_mul]
    have i1 := integrable_norm_sq hd
    have i2 := (integrable_inner hd he).const_mul 2
    refine Eq.trans ?_ ((integral_add (i1.add i2) (integrable_norm_sq he)).trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have := norm_add_sq_real (u t x - rotGrad (ψ t) x) (rotGrad (ψ t) x)
      rw [sub_add_cancel] at this
      exact this
    · congr 1
      exact integral_add i1 i2
  have h4 := neg_abs_le (∫ x in Ω.carrier, ⟪u t x - rotGrad (ψ t) x, rotGrad (ψ t) x⟫)
  have h5 : 0 ≤ ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 :=
    integral_nonneg fun _ => by positivity
  linarith

/-- **The velocity difference controls the flux.** -/
theorem IsEulerFlow.abs_flux_le_of_gap_le (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T) :
    ∃ K h₀ : ℝ, 0 < K ∧ 0 < h₀ ∧ ∀ ν > 0, ∀ (u : ℝ → Plane → Plane)
      (G : ℝ → Plane → Plane →L[ℝ] Plane), IsNoSlipNavierStokes Ω T ν u₀ u G →
        ∀ h, 0 < h → h ≤ h₀ → ∀ Y, 0 < Y →
          (∀ t ∈ Icc 0 T, ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤ Y) →
            ∀ t ∈ Icc 0 T, |∫ s in 0..t, wallFlux Ω h (ψ s) (u s)| ≤
              K * (√Y + Y + √h + √(ν / h)) := by
  obtain ⟨C, h₀, hC1, hh₀, -, hstrain, hlayer⟩ := hE.exists_constants hT
  let E : ℝ := ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2
  have hE0 : 0 ≤ E := integral_nonneg fun _ => by positivity
  have hC0 : 0 < C := by linarith
  let k₁ : ℝ := 1 + E
  let k₂ : ℝ := 1 + 2 * C * T
  let k₃ : ℝ := (2 + T) * (E + C)
  let k₄ : ℝ := E / 2 + C * T
  have hk₁ : 0 ≤ k₁ := by positivity
  have hk₂ : 0 < k₂ := by positivity
  have hk₃ : 0 ≤ k₃ := by positivity
  have hk₄ : 0 ≤ k₄ := by positivity
  refine ⟨k₁ + k₂ + k₃ + k₄, h₀, by positivity, hh₀,
    fun ν hν u G hN h hh hle Y hY hgap t ht => ?_⟩
  have hl := hlayer h hh hle
  have hνh : 0 < ν / h := by positivity
  have hs : 0 < √h := Real.sqrt_pos.mpr hh
  have hr : 0 < √(ν / h) := Real.sqrt_pos.mpr hνh
  have hsY : 0 < √Y := Real.sqrt_pos.mpr hY
  have hv : ∀ s, MemLp (wallLayer Ω h (ψ s)) 2 (volume.restrict Ω.carrier) := fun s =>
    memLp_carrier_of_continuous Ω
      (contDiff_wallLayer Ω h (contDiff_slice hE.smooth_stream s)).continuous
  have b0 := energy_flux_balance hE hN hh ht
  have b1 := two_mul_abs_pairing_le hh (hN.memLp_slice t ht) (hv t) (hN.norm_sq_le hν ht)
    (hl t ht).1
  have b2 := two_mul_abs_pairing_le (E := E) hh hE.memLp_initial (hv 0) le_rfl
    (hl 0 (left_mem_Icc.mpr hT.le)).1
  have b3 := two_mul_abs_drift_le hE hN hν hC0.le hh (fun s hs => (hl s hs).2.1) ht
  have b4 := abs_integral_strainWork_le hE hN hstrain ht
  have b4' : ∫ s in 0..t, ∫ x in Ω.carrier, ‖u s x - rotGrad (ψ s) x‖ ^ 2 ≤ T * Y := by
    calc ∫ s in 0..t, ∫ x in Ω.carrier, ‖u s x - rotGrad (ψ s) x‖ ^ 2
        ≤ ∫ _ in 0..t, Y :=
          intervalIntegral.integral_mono_on ht.1 (intervalIntegrable_gap hE hN ht)
            intervalIntegrable_const fun s hs => hgap s ⟨hs.1, hs.2.trans ht.2⟩
      _ = t * Y := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ T * Y := by
          gcongr
          exact ht.2
  have b4'' := mul_le_mul_of_nonneg_left b4' hC0.le
  have b5 := mul_le_mul_of_nonneg_left (two_mul_abs_viscous_le hE hN hr
    (fun s hs => (hl s hs).2.2) ht) hν.le
  have b6 := hN.energy t ht
  have b7 := energy_defect_le hE hN hY ht (hgap t ht)
  have hD := IsNoSlipNavierStokes.dissipation_nonneg (Ω := Ω) (G := G) ht.1
  have hU0 : 0 ≤ ∫ x in Ω.carrier, ‖u t x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have b8 : ν * (√(ν / h) * ∫ s in 0..t, ∫ x in Ω.carrier, frob (G s x) (G s x)) ≤
      E / 2 * √(ν / h) := by
    have h1 : ν * ∫ s in 0..t, ∫ x in Ω.carrier, frob (G s x) (G s x) ≤ E / 2 := by
      simp only [E]
      linarith
    calc ν * (√(ν / h) * ∫ s in 0..t, ∫ x in Ω.carrier, frob (G s x) (G s x))
        = (ν * ∫ s in 0..t, ∫ x in Ω.carrier, frob (G s x) (G s x)) * √(ν / h) := by ring
      _ ≤ _ := by gcongr
  have b9 : ν * ((√(ν / h))⁻¹ * (C / h) * t) ≤ C * T * √(ν / h) := by
    have h1 : (√(ν / h))⁻¹ * (ν / h) = √(ν / h) := by rw [inv_mul_eq_div, Real.div_sqrt]
    calc ν * ((√(ν / h))⁻¹ * (C / h) * t) = C * t * ((√(ν / h))⁻¹ * (ν / h)) := by ring
      _ = C * t * √(ν / h) := by rw [h1]
      _ ≤ _ := by
          gcongr
          exact ht.2
  have hgap0 : 0 ≤ ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 :=
    integral_nonneg fun _ => by positivity
  have hgapt := hgap t ht
  have hUle := hN.norm_sq_le hν ht
  have hV : 2 * ν * |∫ s in 0..t, viscousPairing Ω h (ψ s) (G s)| ≤ k₄ * √(ν / h) := by
    simp only [k₄]
    linarith
  have hV' : |2 * ν * ∫ s in 0..t, viscousPairing Ω h (ψ s) (G s)| ≤ k₄ * √(ν / h) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ν)]
    exact hV
  have hsum : 2 * |∫ s in 0..t, wallFlux Ω h (ψ s) (u s)| ≤
      k₁ * √Y + k₂ * Y + k₃ * √h + k₄ * √(ν / h) := by
    have c1 := abs_le.mp (le_refl |∫ x in Ω.carrier, ⟪u t x, wallLayer Ω h (ψ t) x⟫|)
    have c2 := abs_le.mp (le_refl |∫ x in Ω.carrier, ⟪u₀ x, wallLayer Ω h (ψ 0) x⟫|)
    have c3 := abs_le.mp (le_refl |∫ s in 0..t, layerDrift Ω h ψ s (u s)|)
    have c4 := abs_le.mp (le_refl |∫ s in 0..t, strainWork Ω (ψ s) (u s)|)
    have c5 := abs_le.mp hV'
    have hkY : 0 ≤ k₁ * √Y := by positivity
    rw [← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul, b0, abs_le]
    simp only [k₁, k₂, k₃, E] at *
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2]
  have hpos : 0 ≤ |∫ s in 0..t, wallFlux Ω h (ψ s) (u s)| := abs_nonneg _
  have m1 : 0 ≤ (k₂ + k₃ + k₄) * √Y := by positivity
  have m2 : 0 ≤ (k₁ + k₃ + k₄) * Y := by positivity
  have m3 : 0 ≤ (k₁ + k₂ + k₄) * √h := by positivity
  have m4 : 0 ≤ (k₁ + k₂ + k₃) * √(ν / h) := by positivity
  calc |∫ s in 0..t, wallFlux Ω h (ψ s) (u s)|
      ≤ k₁ * √Y + k₂ * Y + k₃ * √h + k₄ * √(ν / h) := by linarith
    _ ≤ k₁ * √Y + k₂ * Y + k₃ * √h + k₄ * √(ν / h) + ((k₂ + k₃ + k₄) * √Y +
          (k₁ + k₃ + k₄) * Y + (k₁ + k₂ + k₄) * √h + (k₁ + k₂ + k₃) * √(ν / h)) := by linarith
    _ = _ := by ring

end TruthMines.NoSlipInviscidLimit
