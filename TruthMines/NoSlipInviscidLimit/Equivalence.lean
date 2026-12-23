module

public import TruthMines.NoSlipInviscidLimit.TwoSided

/-!
# The inviscid limit as a statement on the wall flux

Convergence to the Euler flow is equivalent to the vanishing of the time-integrated momentum flux
through wall layers. The layer thickness can be any function of the viscosity that tends to zero
more slowly than the viscosity, or it can be fixed while the viscosity tends to zero. Consequently
the open problem `InviscidLimitProblem` is equivalent to `WallFluxProblem`. Neither statement is
proved or refuted here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

variable {Ω : SmoothDomain} {T : ℝ} {u₀ : Plane → Plane} {ψ p : ℝ → Plane → ℝ}
  {u : ℝ → ℝ → Plane → Plane} {G : ℝ → ℝ → Plane → Plane →L[ℝ] Plane}

theorem convergesToEuler_iff_forall {v : ℝ → Plane → Plane} :
    ConvergesToEuler Ω T u v ↔ ∀ ε > 0, ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T,
      ∫ x in Ω.carrier, ‖u ν t x - v t x‖ ^ 2 ≤ ε := by
  have h0 : ∀ ν t, 0 ≤ ∫ x in Ω.carrier, ‖u ν t x - v t x‖ ^ 2 := fun ν t =>
    integral_nonneg fun _ => by positivity
  rw [ConvergesToEuler, Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with ν hν t ht
    have := hν t ht
    rw [dist_comm, Real.dist_0_eq_abs, abs_of_nonneg (h0 ν t)] at this
    exact this.le
  · intro h ε hε
    filter_upwards [h (ε / 2) (by positivity)] with ν hν t ht
    rw [dist_comm, Real.dist_0_eq_abs, abs_of_nonneg (h0 ν t)]
    linarith [hν t ht]

/-- The estimate behind the sufficiency statements: a flux bound at one scale bounds the velocity
difference. -/
theorem IsEulerFlow.exists_gap_criterion (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ ν > 0, ∀ (u : ℝ → Plane → Plane)
      (G : ℝ → Plane → Plane →L[ℝ] Plane), IsNoSlipNavierStokes Ω T ν u₀ u G →
        ∀ h, 0 < h → h ≤ η → ν / h ≤ η →
          (∀ t ∈ Icc 0 T, ∫ s in 0..t, wallFlux Ω h (ψ s) (u s) ≤ η) →
            ∀ t ∈ Icc 0 T, ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤ ε := by
  obtain ⟨K, h₀, hK, hh₀, hmain⟩ := hE.gap_le_of_flux_le hT
  let r : ℝ := ε / (3 * K)
  have hr : 0 < r := by positivity
  refine ⟨min h₀ (min r (r ^ 2)), lt_min hh₀ (lt_min hr (by positivity)),
    fun ν hν u G hN h hh hle hνh hflux t ht => ?_⟩
  have h1 : √h ≤ r := by
    rw [Real.sqrt_le_left hr.le]
    exact hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2 : ν / h ≤ r := hνh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 := hmain ν hν u G hN h hh (hle.trans (min_le_left _ _)) r hr.le
    (fun t ht => (hflux t ht).trans ((min_le_right _ _).trans (min_le_left _ _))) t ht
  calc ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤ K * (r + √h + ν / h) := h3
    _ ≤ K * (r + r + r) := by gcongr
    _ = ε := by
        simp only [r]
        field_simp
        ring

/-- **Sufficiency.** It is enough that the flux has small limsup along some sequence of fixed layer
thicknesses that tends to zero. Only an upper bound on the signed flux is needed. -/
theorem convergesToEuler_of_flux (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν))
    (hflux : ∀ ε > 0, ∀ δ > 0, ∃ h, 0 < h ∧ h ≤ δ ∧ ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T,
      ∫ s in 0..t, wallFlux Ω h (ψ s) (u ν s) ≤ ε) :
    ConvergesToEuler Ω T u fun t => rotGrad (ψ t) := by
  rw [convergesToEuler_iff_forall]
  intro ε hε
  obtain ⟨η, hη, hcrit⟩ := hE.exists_gap_criterion hT hε
  obtain ⟨h, hh, hle, hev⟩ := hflux η hη η hη
  filter_upwards [hev, Ioc_mem_nhdsGT (by positivity : 0 < η * h)] with ν hν hνh
  exact hcrit ν hνh.1 (u ν) (G ν) (hN ν hνh.1) h hh hle ((div_le_iff₀ hh).mpr hνh.2) hν

/-- **Sufficiency** for layers whose thickness depends on the viscosity. -/
theorem convergesToEuler_of_flux_scale (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν)) {δ : ℝ → ℝ}
    (hδ : Tendsto δ (𝓝[>] 0) (𝓝[>] 0)) (hνδ : Tendsto (fun ν => ν / δ ν) (𝓝[>] 0) (𝓝 0))
    (hflux : ∀ ε > 0, ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T,
      ∫ s in 0..t, wallFlux Ω (δ ν) (ψ s) (u ν s) ≤ ε) :
    ConvergesToEuler Ω T u fun t => rotGrad (ψ t) := by
  rw [convergesToEuler_iff_forall]
  intro ε hε
  obtain ⟨η, hη, hcrit⟩ := hE.exists_gap_criterion hT hε
  filter_upwards [hflux η hη, self_mem_nhdsWithin, hδ (Ioc_mem_nhdsGT hη),
    hνδ (Iic_mem_nhds hη)] with ν h1 hν h2 h3
  exact hcrit ν hν (u ν) (G ν) (hN ν hν) (δ ν) h2.1 h2.2 h3 h1

/-- **Necessity**, uniformly over all layer thicknesses between a large multiple of the viscosity
and a small constant. -/
theorem flux_small_of_convergesToEuler (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν))
    (hconv : ConvergesToEuler Ω T u fun t => rotGrad (ψ t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ h, 0 < h → h ≤ η → ν / h ≤ η → ∀ t ∈ Icc 0 T,
      |∫ s in 0..t, wallFlux Ω h (ψ s) (u ν s)| ≤ ε := by
  obtain ⟨K, h₀, hK, hh₀, hmain⟩ := hE.abs_flux_le_of_gap_le hT
  let r : ℝ := ε / (4 * K)
  have hr : 0 < r := by positivity
  have hY : 0 < min r (r ^ 2) := lt_min hr (by positivity)
  refine ⟨min h₀ (r ^ 2), lt_min hh₀ (by positivity), ?_⟩
  filter_upwards [convergesToEuler_iff_forall.mp hconv _ hY, self_mem_nhdsWithin] with ν h1 hν
  intro h hh hle hνh t ht
  have h2 := hmain ν hν (u ν) (G ν) (hN ν hν) h hh (hle.trans (min_le_left _ _)) _ hY h1 t ht
  have e1 : √(min r (r ^ 2)) ≤ r := by
    rw [Real.sqrt_le_left hr.le]
    exact min_le_right _ _
  have e2 : √h ≤ r := by
    rw [Real.sqrt_le_left hr.le]
    exact hle.trans (min_le_right _ _)
  have e3 : √(ν / h) ≤ r := by
    rw [Real.sqrt_le_left hr.le]
    exact hνh.trans (min_le_right _ _)
  calc |∫ s in 0..t, wallFlux Ω h (ψ s) (u ν s)|
      ≤ K * (√(min r (r ^ 2)) + min r (r ^ 2) + √h + √(ν / h)) := h2
    _ ≤ K * (r + r + r + r) := by
        gcongr
        exact min_le_left _ _
    _ = ε := by
        simp only [r]
        field_simp
        ring

/-- **Equivalence at a viscosity-dependent scale.** The thickness `δ ν` can be any function that
tends to zero while `ν / δ ν` tends to zero. -/
theorem convergesToEuler_iff_flux_scale (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν)) {δ : ℝ → ℝ}
    (hδ : Tendsto δ (𝓝[>] 0) (𝓝[>] 0)) (hνδ : Tendsto (fun ν => ν / δ ν) (𝓝[>] 0) (𝓝 0)) :
    (ConvergesToEuler Ω T u fun t => rotGrad (ψ t)) ↔
      TendstoUniformlyOn (fun ν t => ∫ s in 0..t, wallFlux Ω (δ ν) (ψ s) (u ν s)) (fun _ => 0)
        (𝓝[>] 0) (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  constructor
  · intro hconv ε hε
    obtain ⟨η, hη, hev⟩ := flux_small_of_convergesToEuler hE hT hN hconv (half_pos hε)
    filter_upwards [hev, hδ (Ioc_mem_nhdsGT hη), hνδ (Iic_mem_nhds hη)] with ν h1 h2 h3 t ht
    rw [dist_comm, Real.dist_0_eq_abs]
    linarith [h1 (δ ν) h2.1 h2.2 h3 t ht]
  · intro hflux
    refine convergesToEuler_of_flux_scale hE hT hN hδ hνδ fun ε hε => ?_
    filter_upwards [hflux ε hε] with ν hν t ht
    have := hν t ht
    rw [dist_comm, Real.dist_0_eq_abs] at this
    exact (le_abs_self _).trans this.le

/-- **Equivalence at fixed scales.** Here the viscosity tends to zero first and the thickness of the
layer afterwards, so no viscous length appears. -/
theorem convergesToEuler_iff_flux_macroscopic (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν)) :
    (ConvergesToEuler Ω T u fun t => rotGrad (ψ t)) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ h, 0 < h → h ≤ δ → ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T,
        |∫ s in 0..t, wallFlux Ω h (ψ s) (u ν s)| ≤ ε := by
  constructor
  · intro hconv ε hε
    obtain ⟨η, hη, hev⟩ := flux_small_of_convergesToEuler hE hT hN hconv hε
    refine ⟨η, hη, fun h hh hle => ?_⟩
    filter_upwards [hev, Ioc_mem_nhdsGT (by positivity : 0 < η * h)] with ν h1 h2
    exact h1 h hh hle ((div_le_iff₀ hh).mpr h2.2)
  · intro hflux
    refine convergesToEuler_of_flux hE hT hN fun ε hε δ hδ => ?_
    obtain ⟨η, hη, hev⟩ := hflux ε hε
    refine ⟨min η δ, lt_min hη hδ, min_le_right _ _, ?_⟩
    filter_upwards [hev _ (lt_min hη hδ) (min_le_left _ _)] with ν hν t ht
    exact (le_abs_self _).trans (hν t ht)

/-- **Flux at every scale.** If the velocity difference is not small at some time, then the
time-integrated flux is bounded below, by a fixed multiple of the difference, at every layer
thickness `h` for which `√h + ν / h` is small compared with the difference. -/
theorem IsEulerFlow.exists_flux_of_gap (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T) :
    ∃ K h₀ : ℝ, 0 < K ∧ 0 < h₀ ∧ ∀ ν > 0, ∀ (u : ℝ → Plane → Plane)
      (G : ℝ → Plane → Plane →L[ℝ] Plane), IsNoSlipNavierStokes Ω T ν u₀ u G →
        ∀ t ∈ Icc 0 T, 0 < ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 →
          ∀ h, 0 < h → h ≤ h₀ →
            K * (√h + ν / h) ≤ (∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2) / 2 →
              ∃ s ∈ Icc 0 T, (∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2) / (4 * K) <
                ∫ r in 0..s, wallFlux Ω h (ψ r) (u r) := by
  obtain ⟨K, h₀, hK, hh₀, hmain⟩ := hE.gap_le_of_flux_le hT
  refine ⟨K, h₀, hK, hh₀, fun ν hν u G hN t ht hpos h hh hle hsmall => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 := hmain ν hν u G hN h hh hle _ (by positivity) hcon t ht
  have h2 : K * ((∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2) / (4 * K)) =
      (∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2) / 4 := by
    field_simp
  rw [add_assoc, mul_add, h2] at h1
  linarith

/-- The energy of the velocity difference is at most twice the correlation defect, because the
Navier-Stokes flow has no more energy than the Euler flow. -/
theorem gap_le_correlation_defect (hE : IsEulerFlow Ω T u₀ ψ p) {ν : ℝ} (hν : 0 < ν)
    {U : ℝ → Plane → Plane} {A : ℝ → Plane → Plane →L[ℝ] Plane}
    (hN : IsNoSlipNavierStokes Ω T ν u₀ U A) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in Ω.carrier, ‖U t x - rotGrad (ψ t) x‖ ^ 2 ≤
      2 * ((∫ x in Ω.carrier, ‖u₀ x‖ ^ 2) - ∫ x in Ω.carrier, ⟪U t x, rotGrad (ψ t) x⟫) := by
  have hU := hN.memLp_slice t ht
  have he : MemLp (rotGrad (ψ t)) 2 (volume.restrict Ω.carrier) :=
    memLp_carrier_of_continuous Ω (contDiff_rotGrad (contDiff_slice hE.smooth_stream t)).continuous
  have i1 := integrable_norm_sq hU
  have i2 := (integrable_inner hU he).const_mul 2
  have h1 : ∫ x in Ω.carrier, ‖U t x - rotGrad (ψ t) x‖ ^ 2 =
      (∫ x in Ω.carrier, ‖U t x‖ ^ 2) - 2 * (∫ x in Ω.carrier, ⟪U t x, rotGrad (ψ t) x⟫) +
        ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2 := by
    rw [← hE.energy_eq ht, ← integral_const_mul]
    refine Eq.trans ?_ ((integral_add (i1.sub i2) (integrable_norm_sq he)).trans ?_)
    · exact integral_congr_ae (Eventually.of_forall fun x => norm_sub_sq_real _ _)
    · congr 1
      exact integral_sub i1 i2
  linarith [hN.norm_sq_le hν ht]

/-- **A scalar criterion.** Convergence is equivalent to convergence of the correlation of the
Navier-Stokes velocity with the Euler velocity to the initial energy, uniformly in time. -/
theorem convergesToEuler_iff_correlation (hE : IsEulerFlow Ω T u₀ ψ p)
    (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν)) :
    (ConvergesToEuler Ω T u fun t => rotGrad (ψ t)) ↔
      ∀ ε > 0, ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T,
        (∫ x in Ω.carrier, ‖u₀ x‖ ^ 2) - ∫ x in Ω.carrier, ⟪u ν t x, rotGrad (ψ t) x⟫ ≤ ε := by
  rw [convergesToEuler_iff_forall]
  constructor
  · intro h ε hε
    let E : ℝ := ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2
    have hE0 : 0 ≤ E := integral_nonneg fun _ => by positivity
    let r : ℝ := ε / (E + 1)
    have hr : 0 < r := by positivity
    filter_upwards [h (r ^ 2) (by positivity), self_mem_nhdsWithin] with ν h1 hν t ht
    have hU := (hN ν hν).memLp_slice t ht
    have he : MemLp (rotGrad (ψ t)) 2 (volume.restrict Ω.carrier) :=
      memLp_carrier_of_continuous Ω
        (contDiff_rotGrad (contDiff_slice hE.smooth_stream t)).continuous
    have h2 := abs_integral_inner_le (hU.sub he) he (inv_pos.mpr hr)
    rw [inv_inv, hE.energy_eq ht] at h2
    have h3 : ∫ x in Ω.carrier, ⟪(u ν t - rotGrad (ψ t)) x, rotGrad (ψ t) x⟫ =
        (∫ x in Ω.carrier, ⟪u ν t x, rotGrad (ψ t) x⟫) - E := by
      simp only [Pi.sub_apply, inner_sub_left, E]
      rw [← hE.energy_eq ht]
      simp_rw [← real_inner_self_eq_norm_sq]
      exact integral_sub (integrable_inner hU he) (integrable_inner he he)
    have h4 : r⁻¹ * (∫ x in Ω.carrier, ‖(u ν t - rotGrad (ψ t)) x‖ ^ 2) ≤ r := by
      calc r⁻¹ * (∫ x in Ω.carrier, ‖(u ν t - rotGrad (ψ t)) x‖ ^ 2) ≤ r⁻¹ * r ^ 2 := by
            gcongr
            exact h1 t ht
        _ = r := by field_simp
    have h5 : r * E + r = ε := by
      simp only [r]
      field_simp
    have h6 := neg_abs_le (∫ x in Ω.carrier, ⟪(u ν t - rotGrad (ψ t)) x, rotGrad (ψ t) x⟫)
    rw [h3] at h2 h6
    change E - _ ≤ ε
    change _ ≤ _ + r * E at h2
    linarith
  · intro h ε hε
    filter_upwards [h (ε / 2) (by positivity), self_mem_nhdsWithin] with ν h1 hν t ht
    linarith [gap_le_correlation_defect hE hν (hN ν hν) ht, h1 t ht]

/-- The wall flux formulation of the problem: for every admissible flow, the positive part of the
time-integrated momentum flux through the layer of thickness `√ν` tends to zero. -/
def WallFluxProblem : Prop :=
  ∀ (Ω : SmoothDomain) (u₀ : Plane → Plane), IsInitialVelocity Ω u₀ →
    ∀ T > 0, ∀ ψ p : ℝ → Plane → ℝ, IsEulerFlow Ω T u₀ ψ p →
      ∀ (u : ℝ → ℝ → Plane → Plane) (G : ℝ → ℝ → Plane → Plane →L[ℝ] Plane),
        (∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν)) →
          ∀ ε > 0, ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T,
            ∫ s in 0..t, wallFlux Ω (√ν) (ψ s) (u ν s) ≤ ε

theorem tendsto_sqrt_nhdsGT : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ν hν using Real.sqrt_pos.mpr hν

theorem tendsto_div_sqrt_nhdsGT : Tendsto (fun ν : ℝ => ν / √ν) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [Real.div_sqrt]
  exact (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds

/-- The open problem is equivalent to its wall flux formulation. -/
theorem inviscidLimitProblem_iff_wallFluxProblem : InviscidLimitProblem ↔ WallFluxProblem := by
  constructor
  · intro H Ω u₀ hu₀ T hT ψ p hE u G hN ε hε
    have h1 := (convergesToEuler_iff_flux_scale hE hT hN tendsto_sqrt_nhdsGT
      tendsto_div_sqrt_nhdsGT).mp (H Ω u₀ hu₀ T hT ψ p hE u G hN)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h1 ε hε] with ν hν t ht
    have := hν t ht
    rw [dist_comm, Real.dist_0_eq_abs] at this
    exact (le_abs_self _).trans this.le
  · intro H Ω u₀ hu₀ T hT ψ p hE u G hN
    exact convergesToEuler_of_flux_scale hE hT hN tendsto_sqrt_nhdsGT tendsto_div_sqrt_nhdsGT
      (H Ω u₀ hu₀ T hT ψ p hE u G hN)

end TruthMines.NoSlipInviscidLimit
