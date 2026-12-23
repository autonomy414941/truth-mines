module

public import TruthMines.NoSlipInviscidLimit.FluxBalance
public import TruthMines.NoSlipInviscidLimit.Gronwall

/-!
# Two-sided estimates

The energy of the velocity difference controls, and is controlled by, the time integral of the
momentum flux through the wall layer, up to errors that vanish when `h → 0` and `ν / h → 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

variable {Ω : SmoothDomain} {T ν : ℝ} {u₀ : Plane → Plane} {ψ p : ℝ → Plane → ℝ}
  {u : ℝ → Plane → Plane} {G : ℝ → Plane → Plane →L[ℝ] Plane}

theorem IsEulerFlow.memLp_initial (hE : IsEulerFlow Ω T u₀ ψ p) :
    MemLp u₀ 2 (volume.restrict Ω.carrier) := by
  refine (memLp_carrier_of_continuous Ω
    (contDiff_rotGrad (contDiff_slice hE.smooth_stream 0)).continuous).ae_eq ?_
  exact ae_restrict_of_forall_mem Ω.measurableSet_carrier fun x hx => hE.initial x hx

/-- **Energy-flux balance.** An exact identity for the momentum flux through the wall layer. -/
theorem energy_flux_balance (hE : IsEulerFlow Ω T u₀ ψ p)
    (hN : IsNoSlipNavierStokes Ω T ν u₀ u G) {h : ℝ} (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc 0 T) :
    2 * ∫ s in 0..t, wallFlux Ω h (ψ s) (u s) =
      (∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2) +
        ((∫ x in Ω.carrier, ‖u₀ x‖ ^ 2) - ∫ x in Ω.carrier, ‖u t x‖ ^ 2) +
        2 * (∫ x in Ω.carrier, ⟪u t x, wallLayer Ω h (ψ t) x⟫) -
        2 * (∫ x in Ω.carrier, ⟪u₀ x, wallLayer Ω h (ψ 0) x⟫) +
        2 * (∫ s in 0..t, strainWork Ω (ψ s) (u s)) -
        2 * (∫ s in 0..t, layerDrift Ω h ψ s (u s)) -
        2 * ν * ∫ s in 0..t, viscousPairing Ω h (ψ s) (G s) := by
  have hψ : ∀ s, ContDiff ℝ ∞ (ψ s) := contDiff_slice hE.smooth_stream
  have hut := hN.memLp_slice t ht
  have hu₀ := hE.memLp_initial
  have he : ∀ s, MemLp (rotGrad (ψ s)) 2 (volume.restrict Ω.carrier) := fun s =>
    memLp_carrier_of_continuous Ω (contDiff_rotGrad (hψ s)).continuous
  have hv : ∀ s, MemLp (wallLayer Ω h (ψ s)) 2 (volume.restrict Ω.carrier) := fun s =>
    memLp_carrier_of_continuous Ω (contDiff_wallLayer Ω h (hψ s)).continuous
  have hsplit : ∀ {U : Plane → Plane} (_ : MemLp U 2 (volume.restrict Ω.carrier)) (s : ℝ),
      ∫ x in Ω.carrier, ⟪U x, innerField Ω h (ψ s) x⟫ =
        (∫ x in Ω.carrier, ⟪U x, rotGrad (ψ s) x⟫) -
          ∫ x in Ω.carrier, ⟪U x, wallLayer Ω h (ψ s) x⟫ := by
    intro U hU s
    simp_rw [innerField_eq Ω h (hψ s), inner_sub_right]
    exact integral_sub (integrable_inner hU (he s)) (integrable_inner hU (hv s))
  have h1 := flux_identity hE hN hh ht
  rw [hsplit hut t, hsplit hu₀ 0] at h1
  have h2 : ∫ x in Ω.carrier, ⟪u₀ x, rotGrad (ψ 0) x⟫ = ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2 := by
    refine setIntegral_congr_fun Ω.measurableSet_carrier fun x hx => ?_
    simp only [hE.initial x hx, real_inner_self_eq_norm_sq]
  have h3 : ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 =
      (∫ x in Ω.carrier, ‖u t x‖ ^ 2) - 2 * (∫ x in Ω.carrier, ⟪u t x, rotGrad (ψ t) x⟫) +
        ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2 := by
    rw [← hE.energy_eq ht, ← integral_const_mul]
    have i1 := integrable_norm_sq hut
    have i2 := (integrable_inner hut (he t)).const_mul 2
    have i12 := i1.sub i2
    refine Eq.trans ?_ ((integral_add i12 (integrable_norm_sq (he t))).trans ?_)
    · exact integral_congr_ae (Eventually.of_forall fun x => norm_sub_sq_real _ _)
    · congr 1
      exact integral_sub i1 i2
  linarith

/-- The time derivative of the stream function also vanishes on the boundary. -/
theorem IsEulerFlow.deriv_boundary (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Icc 0 T) {z : Plane} (hz : Ω.ρ z = 0) : deriv (fun s => ψ s z) t = 0 := by
  have hcont : Continuous fun t => deriv (fun s => ψ s z) t :=
    (contDiff_deriv_param hE.smooth_stream).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hsub : Ioo 0 T ⊆ {t | deriv (fun s => ψ s z) t = 0} := by
    intro t ht
    have hev : (fun s => ψ s z) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hE.boundary s (Ioo_subset_Icc_self hs) z hz
    have h1 : deriv (fun s => ψ s z) t = 0 := by rw [hev.deriv_eq, deriv_const]
    exact h1
  have hcl := closure_minimal hsub (isClosed_eq hcont continuous_const)
  rw [closure_Ioo hT.ne] at hcl
  exact hcl ht

/-- Constants attached to a smooth Euler flow. -/
theorem IsEulerFlow.exists_constants (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T) :
    ∃ C h₀ : ℝ, 1 ≤ C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω.carrier, ‖fderiv ℝ (rotGrad (ψ t)) x‖ ≤ C) ∧
      ∀ h, 0 < h → h ≤ h₀ → ∀ t ∈ Icc 0 T,
        ∫ x in Ω.carrier, ‖wallLayer Ω h (ψ t) x‖ ^ 2 ≤ C * h ∧
        ∫ x in Ω.carrier, ‖wallLayer Ω h (fun y => deriv (fun r => ψ r y) t) x‖ ^ 2 ≤ C * h ∧
        ∫ x in Ω.carrier, frob (fderiv ℝ (innerField Ω h (ψ t)) x)
          (fderiv ℝ (innerField Ω h (ψ t)) x) ≤ C / h := by
  obtain ⟨C₁, h₁, hC₁, hh₁, hh₁', hb₁⟩ := exists_layer_bounds Ω hE.smooth_stream T
  obtain ⟨C₂, h₂, hC₂, hh₂, -, hb₂⟩ := exists_layer_bounds Ω
    (f := fun s y => deriv (fun r => ψ r y) s) (contDiff_deriv_param hE.smooth_stream) T
  have hc := (contDiff_fderiv_param (f := fun s x => rotGrad (ψ s) x)
    (contDiff_rotGrad_param hE.smooth_stream)).continuous
  obtain ⟨C₃, hC₃⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    Ω.isCompact_closure).exists_bound_of_continuousOn hc.continuousOn
  have hm₁ : C₁ ≤ max C₁ (max C₂ C₃) := le_max_left _ _
  have hm₂ : C₂ ≤ max C₁ (max C₂ C₃) := (le_max_left _ _).trans (le_max_right _ _)
  have hm₃ : C₃ ≤ max C₁ (max C₂ C₃) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max C₁ (max C₂ C₃), min h₁ h₂, hC₁.trans hm₁, lt_min hh₁ hh₂,
    (min_le_left _ _).trans hh₁', fun t ht x hx => ?_, fun h hh hle t ht => ⟨?_, ?_, ?_⟩⟩
  · exact (hC₃ (t, x) ⟨ht, subset_closure hx⟩).trans hm₃
  · refine ((hb₁ h hh (hle.trans (min_le_left _ _)) t ht (hE.boundary t ht)).2.1).trans ?_
    gcongr
  · refine ((hb₂ h hh (hle.trans (min_le_right _ _)) t ht
      fun z hz => hE.deriv_boundary hT ht hz).2.1).trans ?_
    gcongr
  · refine ((hb₁ h hh (hle.trans (min_le_left _ _)) t ht (hE.boundary t ht)).2.2).trans ?_
    gcongr

theorem IsNoSlipNavierStokes.dissipation_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∫ s in 0..t, ∫ x in Ω.carrier, frob (G s x) (G s x) :=
  intervalIntegral.integral_nonneg ht fun _ _ => integral_nonneg fun _ => frob_self_nonneg _

theorem IsNoSlipNavierStokes.norm_sq_le (hN : IsNoSlipNavierStokes Ω T ν u₀ u G) (hν : 0 < ν)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in Ω.carrier, ‖u t x‖ ^ 2 ≤ ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2 := by
  have h1 := hN.energy t ht
  have h2 := dissipation_nonneg (Ω := Ω) (G := G) ht.1
  have h3 : 0 ≤ 2 * ν * ∫ s in 0..t, ∫ x in Ω.carrier, frob (G s x) (G s x) := by positivity
  linarith

/-- Pairings with fields of squared norm at most `C h` have size `√h`. -/
theorem two_mul_abs_pairing_le {U V : Plane → Plane} {E C h : ℝ} (hh : 0 < h)
    (hU : MemLp U 2 (volume.restrict Ω.carrier)) (hV : MemLp V 2 (volume.restrict Ω.carrier))
    (hUE : ∫ x in Ω.carrier, ‖U x‖ ^ 2 ≤ E) (hVC : ∫ x in Ω.carrier, ‖V x‖ ^ 2 ≤ C * h) :
    2 * |∫ x in Ω.carrier, ⟪U x, V x⟫| ≤ (E + C) * √h := by
  have hs : 0 < √h := Real.sqrt_pos.mpr hh
  calc 2 * |∫ x in Ω.carrier, ⟪U x, V x⟫|
      ≤ √h * (∫ x in Ω.carrier, ‖U x‖ ^ 2) + (√h)⁻¹ * ∫ x in Ω.carrier, ‖V x‖ ^ 2 :=
        abs_integral_inner_le hU hV hs
    _ ≤ √h * E + (√h)⁻¹ * (C * h) := by gcongr
    _ = (E + C) * √h := by
        have h1 : (√h)⁻¹ * h = √h := by
          rw [inv_mul_eq_div, Real.div_sqrt]
        calc √h * E + (√h)⁻¹ * (C * h) = √h * E + C * ((√h)⁻¹ * h) := by ring
          _ = (E + C) * √h := by
              rw [h1]
              ring

theorem abs_strainWork_le {f : Plane → ℝ} {U : Plane → Plane} {C : ℝ}
    (hf : ContDiff ℝ ∞ f) (hU : MemLp U 2 (volume.restrict Ω.carrier))
    (hC : ∀ x ∈ Ω.carrier, ‖fderiv ℝ (rotGrad f) x‖ ≤ C) :
    |strainWork Ω f U| ≤ C * ∫ x in Ω.carrier, ‖U x - rotGrad f x‖ ^ 2 := by
  have hUe : MemLp (fun x => U x - rotGrad f x) 2 (volume.restrict Ω.carrier) :=
    hU.sub (memLp_carrier_of_continuous Ω (contDiff_rotGrad hf).continuous)
  rw [strainWork, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_norm_sq hUe).const_mul C) ?_
  refine ae_restrict_of_forall_mem Ω.measurableSet_carrier fun x hx => ?_
  calc ‖⟪U x - rotGrad f x, fderiv ℝ (rotGrad f) x (U x - rotGrad f x)⟫‖
      ≤ ‖U x - rotGrad f x‖ * ‖fderiv ℝ (rotGrad f) x (U x - rotGrad f x)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖U x - rotGrad f x‖ * (C * ‖U x - rotGrad f x‖) := by
        gcongr
        exact ((fderiv ℝ (rotGrad f) x).le_opNorm _).trans (by gcongr; exact hC x hx)
    _ = C * ‖U x - rotGrad f x‖ ^ 2 := by ring

theorem intervalIntegrable_dissipation (hN : IsNoSlipNavierStokes Ω T ν u₀ u G) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => ∫ x in Ω.carrier, frob (G s x) (G s x)) volume 0 t :=
  intervalIntegrable_of_spaceTime (g := fun s x => frob (G s x) (G s x))
    (integrable_frob hN.memLp_gradient hN.memLp_gradient) ht

/-- The viscous pairing is controlled by the dissipation, with a free weight. -/
theorem two_mul_abs_viscous_le (hE : IsEulerFlow Ω T u₀ ψ p)
    (hN : IsNoSlipNavierStokes Ω T ν u₀ u G) {h D c : ℝ} (hc : 0 < c)
    (hD : ∀ s ∈ Icc 0 T, ∫ x in Ω.carrier, frob (fderiv ℝ (innerField Ω h (ψ s)) x)
      (fderiv ℝ (innerField Ω h (ψ s)) x) ≤ D) {t : ℝ} (ht : t ∈ Icc 0 T) :
    2 * |∫ s in 0..t, viscousPairing Ω h (ψ s) (G s)| ≤
      c * (∫ s in 0..t, ∫ x in Ω.carrier, frob (G s x) (G s x)) + c⁻¹ * D * t := by
  have hG := (ae_restrict_iff' measurableSet_Icc).mp hN.memLp_gradient_slice
  have j1 := intervalIntegrable_viscousPairing hE hN h ht
  have j2 := intervalIntegrable_dissipation hN ht
  have j3 : IntervalIntegrable (fun _ : ℝ => c⁻¹ * D) volume 0 t := intervalIntegrable_const
  have hslice : ∀ᵐ s, s ∈ Icc 0 T → 2 * |viscousPairing Ω h (ψ s) (G s)| ≤
      c * (∫ x in Ω.carrier, frob (G s x) (G s x)) + c⁻¹ * D := by
    filter_upwards [hG] with s hGs hs
    have hw : MemLp (fun x => fderiv ℝ (innerField Ω h (ψ s)) x) 2 (volume.restrict Ω.carrier) :=
      memLp_carrier_of_continuous Ω
        ((contDiff_innerField Ω h (contDiff_slice hE.smooth_stream s)).continuous_fderiv (by simp))
    have k1 := integrable_frob (hGs hs) hw
    have k2 := (integrable_frob (hGs hs) (hGs hs)).const_mul c
    have k3 := (integrable_frob hw hw).const_mul c⁻¹
    calc 2 * |viscousPairing Ω h (ψ s) (G s)|
        ≤ 2 * ∫ x in Ω.carrier, |frob (G s x) (fderiv ℝ (innerField Ω h (ψ s)) x)| := by
          gcongr
          exact abs_integral_le_integral_abs
      _ = ∫ x in Ω.carrier, 2 * |frob (G s x) (fderiv ℝ (innerField Ω h (ψ s)) x)| :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ x in Ω.carrier, (c * frob (G s x) (G s x) +
            c⁻¹ * frob (fderiv ℝ (innerField Ω h (ψ s)) x)
              (fderiv ℝ (innerField Ω h (ψ s)) x)) :=
          integral_mono (k1.abs.const_mul 2) (k2.add k3) fun x => two_mul_abs_frob_le _ _ hc
      _ = c * (∫ x in Ω.carrier, frob (G s x) (G s x)) +
            c⁻¹ * ∫ x in Ω.carrier, frob (fderiv ℝ (innerField Ω h (ψ s)) x)
              (fderiv ℝ (innerField Ω h (ψ s)) x) := by
          rw [← integral_const_mul, ← integral_const_mul]
          exact integral_add k2 k3
      _ ≤ _ := by
          have : 0 ≤ c⁻¹ := by positivity
          gcongr
          exact hD s hs
  calc 2 * |∫ s in 0..t, viscousPairing Ω h (ψ s) (G s)|
      ≤ 2 * ∫ s in 0..t, |viscousPairing Ω h (ψ s) (G s)| := by
        gcongr
        exact intervalIntegral.abs_integral_le_integral_abs ht.1
    _ = ∫ s in 0..t, 2 * |viscousPairing Ω h (ψ s) (G s)| :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ s in 0..t, (c * (∫ x in Ω.carrier, frob (G s x) (G s x)) + c⁻¹ * D) := by
        refine intervalIntegral.integral_mono_ae_restrict ht.1 (j1.abs.const_mul 2)
          ((j2.const_mul c).add j3) ?_
        refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
        filter_upwards [hslice] with s hs1 hs2
        exact hs1 ⟨hs2.1, hs2.2.trans ht.2⟩
    _ = _ := by
        rw [intervalIntegral.integral_add (j2.const_mul c) j3,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
        ring

end TruthMines.NoSlipInviscidLimit
