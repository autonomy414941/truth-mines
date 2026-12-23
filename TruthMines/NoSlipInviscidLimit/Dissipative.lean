module

public import TruthMines.NoSlipInviscidLimit.Equivalence
public import TruthMines.NoSlipInviscidLimit.TraceGradient

/-!
# Flux in excess of the dissipation

For the convergence of the inviscid limit it is enough that the time-integrated wall flux does not
exceed the total viscous dissipation by more than a small amount. For a no-slip field the dissipation
is the integral of the squared vorticity, with the sharp constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

section Enstrophy

variable {Ω : SmoothDomain} {f φ : Plane → ℝ}

theorem fderiv_rotGrad_unit (hf : ContDiff ℝ ∞ f) (x : Plane) (j : Fin 2) :
    fderiv ℝ (rotGrad f) x (unit j) 0 = -pd j (pd 1 f) x ∧
      fderiv ℝ (rotGrad f) x (unit j) 1 = pd j (pd 0 f) x := by
  rw [fderiv_rotGrad hf, ContinuousLinearMap.comp_apply, rot_apply, pd_pd_eq j 1 hf,
    pd_pd_eq j 0 hf]
  constructor <;> simp

theorem frob_rotGrad (hf : ContDiff ℝ ∞ f) (x : Plane) :
    frob (fderiv ℝ (rotGrad f) x) (fderiv ℝ (rotGrad f) x) =
      pd 0 (pd 0 f) x ^ 2 + pd 0 (pd 1 f) x ^ 2 + pd 1 (pd 0 f) x ^ 2 + pd 1 (pd 1 f) x ^ 2 := by
  have h3 : ∀ v : Plane, ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [frob_self, Fin.sum_univ_two, h3, h3, (fderiv_rotGrad_unit hf x 0).1,
    (fderiv_rotGrad_unit hf x 0).2, (fderiv_rotGrad_unit hf x 1).1, (fderiv_rotGrad_unit hf x 1).2]
  ring

/-- For a no-slip field the integral of the squared vorticity equals that of the squared velocity
gradient. -/
theorem integral_lap_sq_eq (hφ : IsNoSlipStream Ω φ) :
    ∫ x in Ω.carrier, lap φ x ^ 2 =
      ∫ x in Ω.carrier, frob (fderiv ℝ (rotGrad φ) x) (fderiv ℝ (rotGrad φ) x) := by
  have hφs := hφ.smooth
  have p0 := contDiff_pd 0 hφs
  have p1 := contDiff_pd 1 hφs
  have hX : ContDiff ℝ ∞ fun y => pd 0 φ y * pd 1 (pd 1 φ) y := p0.mul (contDiff_pd 1 p1)
  have hY : ContDiff ℝ ∞ fun y => pd 0 φ y * pd 0 (pd 1 φ) y := p0.mul (contDiff_pd 0 p1)
  have h0 : ∀ z, Ω.ρ z = 0 → pd 0 φ z = 0 := fun z hz => by
    rw [pd, hφ.grad_zero z hz, zero_apply]
  have iX := integral_pd_carrier Ω 0 hX fun z hz => by rw [h0 z hz, zero_mul]
  have iY := integral_pd_carrier Ω 1 hY fun z hz => by rw [h0 z hz, zero_mul]
  have kX := (contDiff_pd 0 hX).continuous
  have kY := (contDiff_pd 1 hY).continuous
  have hpoint : ∀ x, frob (fderiv ℝ (rotGrad φ) x) (fderiv ℝ (rotGrad φ) x) =
      lap φ x ^ 2 - 2 * (pd 0 (fun y => pd 0 φ y * pd 1 (pd 1 φ) y) x -
        pd 1 (fun y => pd 0 φ y * pd 0 (pd 1 φ) y) x) := by
    intro x
    have e1 : pd 0 (pd 1 (pd 1 φ)) x = pd 1 (pd 0 (pd 1 φ)) x := congrFun (pd_comm 0 1 p1) x
    have e2 : pd 1 (pd 0 φ) x = pd 0 (pd 1 φ) x := congrFun (pd_comm 1 0 hφs) x
    rw [frob_rotGrad hφs, pd_mul 0 p0 (contDiff_pd 1 p1), pd_mul 1 p0 (contDiff_pd 0 p1), e1, e2,
      lap]
    ring
  have hd : Integrable (fun x => 2 * (pd 0 (fun y => pd 0 φ y * pd 1 (pd 1 φ) y) x -
      pd 1 (fun y => pd 0 φ y * pd 0 (pd 1 φ) y) x)) (volume.restrict Ω.carrier) :=
    integrable_carrier_of_continuous Ω (continuous_const.mul (kX.sub kY))
  have hl : Integrable (fun x => lap φ x ^ 2) (volume.restrict Ω.carrier) :=
    integrable_carrier_of_continuous Ω ((contDiff_lap hφs).continuous.pow 2)
  have hz : ∫ x in Ω.carrier, (pd 0 (fun y => pd 0 φ y * pd 1 (pd 1 φ) y) x -
      pd 1 (fun y => pd 0 φ y * pd 0 (pd 1 φ) y) x) = 0 := by
    refine (integral_sub (integrable_carrier_of_continuous Ω kX)
      (integrable_carrier_of_continuous Ω kY)).trans ?_
    rw [iX, iY, sub_zero]
  simp_rw [hpoint]
  refine Eq.symm ((integral_sub hl hd).trans ?_)
  rw [integral_const_mul, hz, mul_zero, sub_zero]

end Enstrophy

variable {Ω : SmoothDomain} {T : ℝ} {u₀ : Plane → Plane} {ψ p : ℝ → Plane → ℝ}

/-- **Only the flux in excess of the dissipation matters.** If the time-integrated wall flux at
thickness `h` exceeds the viscous dissipation by at most `Φ`, then the velocity difference is bounded
by a multiple of `Φ + √h + √(ν / h)`. -/
theorem IsEulerFlow.gap_le_of_excess_flux_le (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T) :
    ∃ K h₀ : ℝ, 0 < K ∧ 0 < h₀ ∧ ∀ ν > 0, ∀ (u : ℝ → Plane → Plane)
      (G : ℝ → Plane → Plane →L[ℝ] Plane), IsNoSlipNavierStokes Ω T ν u₀ u G →
        ∀ h, 0 < h → h ≤ h₀ → ∀ Φ, 0 ≤ Φ →
          (∀ t ∈ Icc 0 T, ∫ s in 0..t, wallFlux Ω h (ψ s) (u s) ≤
            Φ + ν * ∫ s in 0..t, ∫ x in Ω.carrier, frob (G s x) (G s x)) →
            ∀ t ∈ Icc 0 T, ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤
              K * (Φ + √h + √(ν / h)) := by
  obtain ⟨C, h₀, hC1, hh₀, -, hstrain, hlayer⟩ := hE.exists_constants hT
  let E : ℝ := ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2
  have hE0 : 0 ≤ E := integral_nonneg fun _ => by positivity
  have hC0 : 0 < C := by linarith
  let k₁ : ℝ := (2 + T) * (E + C)
  let k₂ : ℝ := E / 2 + C * T
  have hk₁ : 0 ≤ k₁ := by positivity
  have hk₂ : 0 ≤ k₂ := by positivity
  refine ⟨2 * (2 + k₁ + k₂) * Real.exp (2 * (2 * C) * T), h₀, by positivity, hh₀,
    fun ν hν u G hN h hh hle Φ hΦ hflux => ?_⟩
  have hl := hlayer h hh hle
  have hνh : 0 < ν / h := by positivity
  have hs : 0 < √h := Real.sqrt_pos.mpr hh
  have hr : 0 < √(ν / h) := Real.sqrt_pos.mpr hνh
  let A : ℝ := 2 * Φ + k₁ * √h + k₂ * √(ν / h)
  have hA : A ≤ (2 + k₁ + k₂) * (Φ + √h + √(ν / h)) := by
    have m1 : 0 ≤ (k₁ + k₂) * Φ := by positivity
    have m2 : 0 ≤ (2 + k₂) * √h := by positivity
    have m3 : 0 ≤ (2 + k₁) * √(ν / h) := by positivity
    calc A = (2 + k₁ + k₂) * (Φ + √h + √(ν / h)) -
          ((k₁ + k₂) * Φ + (2 + k₂) * √h + (2 + k₁) * √(ν / h)) := by
          simp only [A]
          ring
      _ ≤ _ := by linarith
  have hgap0 : ∀ t ∈ Icc 0 T, 0 ≤ ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 :=
    fun t _ => integral_nonneg fun _ => by positivity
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
    have b5 := mul_le_mul_of_nonneg_left (two_mul_abs_viscous_le hE hN hr
      (fun s hs => (hl s hs).2.2) ht) hν.le
    have b6 := hN.energy t ht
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
    have b10 := hflux t ht
    have b11 : ν * (2 * ∫ s in 0..t, viscousPairing Ω h (ψ s) (G s)) ≤
        ν * (2 * |∫ s in 0..t, viscousPairing Ω h (ψ s) (G s)|) := by
      gcongr
      exact le_abs_self _
    have c1 := neg_abs_le (∫ x in Ω.carrier, ⟪u t x, wallLayer Ω h (ψ t) x⟫)
    have c2 := le_abs_self (∫ x in Ω.carrier, ⟪u₀ x, wallLayer Ω h (ψ 0) x⟫)
    have c3 := le_abs_self (∫ s in 0..t, layerDrift Ω h ψ s (u s))
    have c4 := neg_abs_le (∫ s in 0..t, strainWork Ω (ψ s) (u s))
    simp only [A, E, k₁, k₂] at *
    linarith
  intro t ht
  have hgr := integral_gronwall (by positivity : 0 < 2 * C) hT.le
    (fun t ht => intervalIntegrable_gap hE hN ht) (fun t ht => gap_le_four_mul hE hN hν ht) hgap0
    hmain t ht
  calc ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2
      ≤ 2 * A * Real.exp (2 * (2 * C) * T) := hgr
    _ ≤ 2 * ((2 + k₁ + k₂) * (Φ + √h + √(ν / h))) * Real.exp (2 * (2 * C) * T) := by gcongr
    _ = _ := by ring

/-- Criterion with the flux in excess of the dissipation. -/
theorem IsEulerFlow.exists_excess_gap_criterion (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ ν > 0, ∀ (u : ℝ → Plane → Plane)
      (G : ℝ → Plane → Plane →L[ℝ] Plane), IsNoSlipNavierStokes Ω T ν u₀ u G →
        ∀ h, 0 < h → h ≤ η → ν / h ≤ η →
          (∀ t ∈ Icc 0 T, ∫ s in 0..t, wallFlux Ω h (ψ s) (u s) ≤
            η + ν * ∫ s in 0..t, ∫ x in Ω.carrier, frob (G s x) (G s x)) →
            ∀ t ∈ Icc 0 T, ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤ ε := by
  obtain ⟨K, h₀, hK, hh₀, hmain⟩ := hE.gap_le_of_excess_flux_le hT
  let r : ℝ := ε / (3 * K)
  have hr : 0 < r := by positivity
  refine ⟨min h₀ (min r (r ^ 2)), lt_min hh₀ (lt_min hr (by positivity)),
    fun ν hν u G hN h hh hle hνh hflux t ht => ?_⟩
  have h1 : √h ≤ r := by
    rw [Real.sqrt_le_left hr.le]
    exact hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2 : √(ν / h) ≤ r := by
    rw [Real.sqrt_le_left hr.le]
    exact hνh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h3 := hmain ν hν u G hN h hh (hle.trans (min_le_left _ _)) r hr.le
    (fun t ht => (hflux t ht).trans (by
      gcongr
      exact (min_le_right _ _).trans (min_le_left _ _))) t ht
  calc ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤ K * (r + √h + √(ν / h)) := h3
    _ ≤ K * (r + r + r) := by gcongr
    _ = ε := by
        simp only [r]
        field_simp
        ring

end TruthMines.NoSlipInviscidLimit
