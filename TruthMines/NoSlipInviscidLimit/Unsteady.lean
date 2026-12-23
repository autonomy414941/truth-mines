module

public import TruthMines.NoSlipInviscidLimit.Equivalence
public import TruthMines.NoSlipInviscidLimit.HoleFilling
public import TruthMines.NoSlipInviscidLimit.TraceGradient

/-!
# Failure of the inviscid limit needs an unsteady wall layer

If the velocity is bounded near the wall and the space-time integral of `|∂ₜ u|` over the layer of
thickness `K ν` tends to zero for every `K`, then the Navier-Stokes solutions converge to the Euler
flow. The integral is invariant under the scaling of the equations: a layer of width `ν` that
changes by order one on its own time scale `ν` makes it of order one. Hence a failure of the limit
requires a layer of width comparable to `ν` that is unsteady, in the frame of the wall, on that time
scale. The open problem itself is not settled here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

variable {Ω : SmoothDomain}

/-- The wall flux of a no-slip field is the pairing of its vortex force with the wall layer
velocity. -/
theorem wallFlux_eq_vorticity {f φ : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ z, Ω.ρ z = 0 → f z = 0) (hφ : IsNoSlipStream Ω φ) (h : ℝ) :
    wallFlux Ω h f (rotGrad φ) =
      ∫ x in Ω.carrier, lap φ x * fderiv ℝ φ x (wallLayer Ω h f x) := by
  let g : Plane → ℝ := fun x => (1 - cutoff Ω h x) * f x
  have hg : ContDiff ℝ ∞ g := (contDiff_const.sub (contDiff_cutoff Ω h)).mul hf
  have hg0 : ∀ z, Ω.ρ z = 0 → g z = 0 := fun z hz => by simp only [g, hf0 z hz, mul_zero]
  have hu := contDiff_rotGrad hφ.smooth
  have hv : ContDiff ℝ ∞ (wallLayer Ω h f) := contDiff_wallLayer Ω h hf
  have hB : ContDiff ℝ ∞ fun z => (1 / 2 : ℝ) * ‖rotGrad φ z‖ ^ 2 :=
    contDiff_const.mul (hu.norm_sq ℝ)
  have hI : ContDiff ℝ ∞ fun z => ⟪rotGrad φ z, wallLayer Ω h f z⟫ := hu.inner ℝ hv
  have hpoint : ∀ x, ⟪rotGrad φ x, fderiv ℝ (wallLayer Ω h f) x (rotGrad φ x)⟫ =
      fderiv ℝ (fun z => ⟪rotGrad φ z, wallLayer Ω h f z⟫) x (rotGrad φ x) -
        fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad φ z‖ ^ 2) x (rotGrad g x) +
        lap φ x * fderiv ℝ φ x (wallLayer Ω h f x) := by
    intro x
    have h1 := inner_advection_rotGrad hφ.smooth g x
    have h2 := fderiv_inner_apply ℝ ((hu.differentiable (by simp)) x)
      ((hv.differentiable (by simp)) x) (rotGrad φ x)
    have h3 : rotGrad g x = wallLayer Ω h f x := rfl
    rw [h3] at h1 ⊢
    rw [h2, h1]
    ring
  have i1 : Integrable (fun x => fderiv ℝ (fun z => ⟪rotGrad φ z, wallLayer Ω h f z⟫) x
      (rotGrad φ x)) (volume.restrict Ω.carrier) := integrable_carrier_of_continuous Ω
    ((hI.continuous_fderiv (by simp)).clm_apply hu.continuous)
  have i2 : Integrable (fun x => fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad φ z‖ ^ 2) x
      (rotGrad g x)) (volume.restrict Ω.carrier) := integrable_carrier_of_continuous Ω
    ((hB.continuous_fderiv (by simp)).clm_apply (contDiff_rotGrad hg).continuous)
  have i3 : Integrable (fun x => lap φ x * fderiv ℝ φ x (wallLayer Ω h f x))
      (volume.restrict Ω.carrier) := integrable_carrier_of_continuous Ω
    ((contDiff_lap hφ.smooth).continuous.mul
      ((hφ.smooth.continuous_fderiv (by simp)).clm_apply hv.continuous))
  have e1 : ∫ x in Ω.carrier, (fderiv ℝ (fun z => ⟪rotGrad φ z, wallLayer Ω h f z⟫) x
      (rotGrad φ x) - fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad φ z‖ ^ 2) x (rotGrad g x)) = 0 := by
    rw [integral_sub i1 i2, integral_fderiv_rotGrad_carrier Ω hφ.smooth hφ.zero hI,
      integral_fderiv_rotGrad_carrier Ω hg hg0 hB, sub_zero]
  have e2 := integral_add (i1.sub i2) i3
  simp only [Pi.sub_apply] at e2
  rw [wallFlux]
  simp_rw [hpoint]
  rw [e2, e1, zero_add]

/-- The wall flux is controlled by the vorticity in the layer, with a free weight. -/
theorem abs_wallFlux_le {f φ : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ z, Ω.ρ z = 0 → f z = 0)
    (hφ : IsNoSlipStream Ω φ) {h W M ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (hM0 : 0 ≤ M)
    (hW : ∀ x ∈ Ω.carrier, ‖wallLayer Ω h f x‖ ≤ (Ω.strip h).indicator (fun _ => W) x)
    (hM : ∀ x ∈ Ω.strip h, ‖rotGrad φ x‖ ≤ M) :
    |wallFlux Ω h f (rotGrad φ)| ≤ 2 * M * W * (μ * (ν * ∫ x in Ω.strip h, lap φ x ^ 2) +
      volume.real (Ω.strip h) / (4 * μ * ν)) := by
  have hω : Continuous (lap φ) := (contDiff_lap hφ.smooth).continuous
  have h0 : ∀ x ∈ Ω.carrier \ Ω.strip h,
      lap φ x * fderiv ℝ φ x (wallLayer Ω h f x) = 0 := by
    intro x hx
    have h1 := hW x hx.1
    rw [indicator_of_notMem hx.2] at h1
    rw [norm_le_zero_iff.mp h1, map_zero, mul_zero]
  have hi1 : IntegrableOn (fun x => 2 * M * W * (μ * ν) * lap φ x ^ 2) (Ω.strip h) volume :=
    (integrableOn_strip Ω (hω.pow 2) h).const_mul _
  have hi2 : IntegrableOn (fun _ : Plane => 2 * M * W * (1 / (4 * μ * ν))) (Ω.strip h) volume :=
    integrableOn_const (volume_strip_ne_top Ω h)
  rw [wallFlux_eq_vorticity hf hf0 hφ h,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.measurableSet_carrier
      (fun x hx => hx.1) h0, ← Real.norm_eq_abs]
  calc ‖∫ x in Ω.strip h, lap φ x * fderiv ℝ φ x (wallLayer Ω h f x)‖
      ≤ ∫ x in Ω.strip h, (2 * M * W * (μ * ν) * lap φ x ^ 2 +
          2 * M * W * (1 / (4 * μ * ν))) := by
        refine norm_integral_le_of_norm_le (hi1.fun_add hi2) ?_
        refine ae_restrict_of_forall_mem (Ω.measurableSet_strip h) fun x hx => ?_
        have h1 : |fderiv ℝ φ x (wallLayer Ω h f x)| ≤ 2 * M * W := by
          have h2 := hW x hx.1
          rw [indicator_of_mem hx] at h2
          refine (abs_fderiv_apply_le _ _ _).trans ?_
          gcongr
          exact hM x hx
        have h3 : |lap φ x| ≤ μ * ν * lap φ x ^ 2 + 1 / (4 * μ * ν) := by
          have h4 : μ * ν * |lap φ x| ^ 2 + 1 / (4 * μ * ν) - |lap φ x| =
              (2 * μ * ν * |lap φ x| - 1) ^ 2 / (4 * μ * ν) := by
            field_simp
            ring
          have h5 : 0 ≤ (2 * μ * ν * |lap φ x| - 1) ^ 2 / (4 * μ * ν) := by positivity
          rw [← sq_abs (lap φ x)]
          linarith
        rw [Real.norm_eq_abs]
        calc |lap φ x * fderiv ℝ φ x (wallLayer Ω h f x)|
            ≤ (μ * ν * lap φ x ^ 2 + 1 / (4 * μ * ν)) * (2 * M * W) := abs_mul_le_of_le h3 h1
          _ = _ := by ring
    _ = 2 * M * W * (μ * ν) * (∫ x in Ω.strip h, lap φ x ^ 2) +
          2 * M * W * (1 / (4 * μ * ν)) * volume.real (Ω.strip h) := by
        rw [integral_add hi1 hi2, integral_const_mul, setIntegral_const, smul_eq_mul]
        ring
    _ = _ := by ring

/-- A classical description of a no-slip flow at the times `0 < t < T`. In the domain the velocity
is `rotGrad (φ t)`, where `φ t` is smooth up to the boundary and vanishes there together with its
gradient, and the momentum equation `∂ₜ u = ν Δ u - (u · ∇) u - ∇ q` holds pointwise with a smooth
pressure. In two dimensions Leray-Hopf solutions in a smooth domain are of this form by the
classical regularity theory; that fact is a hypothesis here. -/
structure IsClassicalNoSlipFlow (Ω : SmoothDomain) (T ν : ℝ) (u : ℝ → Plane → Plane)
    (φ q : ℝ → Plane → ℝ) : Prop where
  stream : ∀ t ∈ Ioo 0 T, IsNoSlipStream Ω (φ t)
  pressure : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (q t)
  velocity : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.carrier, u t x = rotGrad (φ t) x
  momentum : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.carrier,
    HasDerivAt (fun s => u s x) (acceleration ν (φ t) (q t) x) t

/-- The space-time integral of `|∂ₜ u|` over the wall layer `{0 < -ρ ≤ 2h}`. -/
def unsteadiness (Ω : SmoothDomain) (T h : ℝ) (u : ℝ → Plane → Plane) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω.strip h, ‖deriv (fun s => u s x) t‖ₑ

variable {T : ℝ} {u₀ : Plane → Plane} {ψ p : ℝ → Plane → ℝ}

/-- The enstrophy of a classical no-slip flow is controlled by its weak velocity gradient. -/
theorem ae_enstrophy_le {ν : ℝ} {u : ℝ → Plane → Plane} {G : ℝ → Plane → Plane →L[ℝ] Plane}
    {φ q : ℝ → Plane → ℝ} (hN : IsNoSlipNavierStokes Ω T ν u₀ u G)
    (hC : IsClassicalNoSlipFlow Ω T ν u φ q) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∫ x in Ω.carrier, lap (φ t) x ^ 2 ≤
      2 * ∫ x in Ω.carrier, frob (G t x) (G t x) := by
  have h1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), HasZeroTrace Ω (u t) (G t) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hN.noSlip
  have h2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemLp (G t) 2 (volume.restrict Ω.carrier) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hN.memLp_gradient_slice
  filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
  have hφ := (hC.stream t ht).smooth
  have h3 := h1.gradient_eq h2 (contDiff_rotGrad hφ) (hC.velocity t ht)
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_carrier_of_continuous Ω
    ((contDiff_lap hφ).continuous.pow 2)) ((integrable_frob h2 h2).const_mul 2) ?_
  filter_upwards [h3] with x hx
  have h4 : frob (G t x) (G t x) =
      frob (fderiv ℝ (rotGrad (φ t)) x) (fderiv ℝ (rotGrad (φ t)) x) := by
    simp only [frob, hx]
  rw [h4]
  exact lap_sq_le_frob hφ x

/-- **Quantitative form.** For every bound `M` and every `ε > 0` there are a thickness factor `K`, a
threshold `c` and a viscosity `ν₀` such that a no-slip flow with viscosity `ν ≤ ν₀`, with speed at
most `M` in the layer of thickness `K ν` and with unsteadiness at most `c` there, stays `ε`-close to
the Euler flow. -/
theorem IsEulerFlow.exists_unsteadiness_criterion (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K c ν₀ : ℝ, 0 < K ∧ 0 < c ∧ 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ →
      ∀ (u : ℝ → Plane → Plane) (G : ℝ → Plane → Plane →L[ℝ] Plane) (φ q : ℝ → Plane → ℝ),
        IsNoSlipNavierStokes Ω T ν u₀ u G → IsClassicalNoSlipFlow Ω T ν u φ q →
          (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.strip (K * ν), ‖u t x‖ ≤ M) →
            unsteadiness Ω T (K * ν) u ≤ ENNReal.ofReal c →
              ∀ t ∈ Icc 0 T, ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤ ε := by
  obtain ⟨η, hη, hcrit⟩ := hE.exists_gap_criterion hT hε
  obtain ⟨W, h₁, hW1, hh₁, -, hpt⟩ := exists_pointwise_bounds Ω hE.smooth_stream T
  obtain ⟨V, h₂, hV, hh₂, hvol⟩ := Ω.exists_strip_volume
  obtain ⟨N, hN1, hMN⟩ : ∃ N : ℝ, 1 ≤ N ∧ M ≤ N := ⟨max 1 M, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C, h₃, hC1, hh₃, hfill⟩ := exists_hole_filling Ω hN1
  obtain ⟨κ, hκ1, hκη⟩ : ∃ κ : ℝ, 1 ≤ κ ∧ 1 / κ ≤ η := by
    refine ⟨max 1 (1 / η), le_max_left _ _, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = η * (1 / η) := by field_simp
      _ ≤ η * max 1 (1 / η) := by
          gcongr
          exact le_max_right _ _
  have hκ0 : 0 < κ := by linarith
  let E : ℝ := ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2
  have hE0 : 0 ≤ E := integral_nonneg fun _ => by positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * N * W := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    positivity
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = A * V * κ * T / η + 1 := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by
    rw [hμ]
    positivity
  have hμη : A * V * κ * T ≤ μ * η := by
    rw [hμ, add_mul, div_mul_cancel₀ _ hη.ne']
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = η / (4 * A * μ * (T + E + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hδη : A * μ * δ * (T + E) ≤ η / 4 := by
    calc A * μ * δ * (T + E) ≤ A * μ * δ * (T + E + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = η / 4 := by
          rw [hδ]
          field_simp
  obtain ⟨K, hκK, hK⟩ := hfill δ hδ0 κ hκ1
  have hK0 : 0 < K := by linarith
  refine ⟨K, η / (4 * A * μ * C), min (h₃ / K) (min (η / κ) (min (h₁ / κ) (h₂ / κ))), hK0,
    by positivity, lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))), fun ν hν hνle u G φ q hNS hCl hbd huns => ?_⟩
  have hν1 : K * ν ≤ h₃ := by
    have h := hνle.trans (min_le_left _ _)
    rw [le_div_iff₀ hK0] at h
    linarith
  have hν2 : κ * ν ≤ η := by
    have h := hνle.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hκ0] at h
    linarith
  have hν3 : κ * ν ≤ h₁ := by
    have h := hνle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ hκ0] at h
    linarith
  have hν4 : κ * ν ≤ h₂ := by
    have h := hνle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ hκ0] at h
    linarith
  have hh : 0 < κ * ν := by positivity
  have hsub : Ω.strip (κ * ν) ⊆ Ω.strip (K * ν) := strip_mono Ω (by gcongr)
  -- the total dissipation
  let D : ℝ → ℝ := fun t => 2 * ν * ∫ x in Ω.carrier, frob (G t x) (G t x)
  have hD0 : ∀ t, 0 ≤ D t := fun t =>
    mul_nonneg (by positivity) (integral_nonneg fun _ => frob_self_nonneg _)
  have hTT : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have hDi : IntegrableOn D (Ioo 0 T) volume := by
    have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
      (intervalIntegrable_dissipation hNS hTT)
    exact h.const_mul _
  have hDE : ∫ t in Ioo 0 T, D t ≤ E := by
    have h1 := hNS.energy T hTT
    have h2 : 0 ≤ ∫ x in Ω.carrier, ‖u T x‖ ^ 2 := integral_nonneg fun _ => by positivity
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at h1
    simp only [D]
    rw [integral_const_mul]
    linarith
  -- the flux at almost every time
  let a₀ : ℝ := A * V * κ / (4 * μ) + A * μ * δ
  have ha₀ : 0 ≤ a₀ := by positivity
  have hflux : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖wallFlux Ω (κ * ν) (ψ t) (u t)‖ₑ ≤
      ENNReal.ofReal (a₀ + A * μ * δ * D t) +
        ENNReal.ofReal (A * μ * C) * ∫⁻ x in Ω.strip (K * ν), ‖deriv (fun s => u s x) t‖ₑ := by
    filter_upwards [ae_enstrophy_le hNS hCl, ae_restrict_mem measurableSet_Ioo] with t hens ht
    have htT : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hφ := hCl.stream t ht
    have hq := hCl.pressure t ht
    have hb : ∀ x ∈ Ω.strip (K * ν), ‖rotGrad (φ t) x‖ ≤ N := fun x hx => by
      rw [← hCl.velocity t ht x hx.1]
      exact (hbd t ht x hx).trans hMN
    have h1 : wallFlux Ω (κ * ν) (ψ t) (u t) = wallFlux Ω (κ * ν) (ψ t) (rotGrad (φ t)) :=
      setIntegral_congr_fun Ω.measurableSet_carrier fun x hx => by
        simp only [hCl.velocity t ht x hx]
    have h2 := abs_wallFlux_le (h := κ * ν) (W := W) (M := N) (contDiff_slice hE.smooth_stream t)
      (hE.boundary t htT) hφ hν hμ0 (by linarith)
      (fun x hx => (hpt _ hh hν3 t htT (hE.boundary t htT) x hx).1) fun x hx => hb x (hsub hx)
    have h3 := hK ν hν hν1 (φ t) (q t) hφ hq hb
    have h4 := hvol _ hh hν4
    have hAc := continuous_acceleration ν hφ.smooth hq
    have h5 : ENNReal.ofReal (∫ x in Ω.strip (K * ν), ‖acceleration ν (φ t) (q t) x‖) =
        ∫⁻ x in Ω.strip (K * ν), ‖deriv (fun s => u s x) t‖ₑ := by
      rw [ofReal_integral_norm_eq_lintegral_enorm (integrableOn_strip Ω hAc _)]
      exact setLIntegral_congr_fun (Ω.measurableSet_strip _) fun x hx => by
        simp only [(hCl.momentum t ht x hx.1).deriv]
    have h6 : ν * ∫ x in Ω.carrier, lap (φ t) x ^ 2 ≤ D t := by
      calc ν * ∫ x in Ω.carrier, lap (φ t) x ^ 2
          ≤ ν * (2 * ∫ x in Ω.carrier, frob (G t x) (G t x)) := by gcongr
        _ = D t := by
            simp only [D]
            ring
    have h7 : 0 ≤ ∫ x in Ω.strip (K * ν), ‖acceleration ν (φ t) (q t) x‖ :=
      integral_nonneg fun _ => norm_nonneg _
    have h8 : |wallFlux Ω (κ * ν) (ψ t) (u t)| ≤ (a₀ + A * μ * δ * D t) +
        A * μ * C * ∫ x in Ω.strip (K * ν), ‖acceleration ν (φ t) (q t) x‖ := by
      rw [h1]
      calc |wallFlux Ω (κ * ν) (ψ t) (rotGrad (φ t))|
          ≤ A * (μ * (ν * ∫ x in Ω.strip (κ * ν), lap (φ t) x ^ 2) +
              volume.real (Ω.strip (κ * ν)) / (4 * μ * ν)) := by
            rw [hA]
            exact h2
        _ ≤ A * (μ * (C * (∫ x in Ω.strip (K * ν), ‖acceleration ν (φ t) (q t) x‖) +
              δ * (1 + D t)) + V * (κ * ν) / (4 * μ * ν)) := by
            gcongr
            refine h3.trans ?_
            gcongr
        _ = _ := by
            simp only [a₀]
            field_simp
            ring
    rw [Real.enorm_eq_ofReal_abs, ← h5, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (add_nonneg ha₀ (mul_nonneg (by positivity) (hD0 t)))
        (mul_nonneg (by positivity) h7)]
    exact ENNReal.ofReal_le_ofReal h8
  -- integration in time
  have hint : IntegrableOn (fun t => a₀ + A * μ * δ * D t) (Ioo 0 T) volume :=
    (integrableOn_const (by simp)).fun_add (hDi.const_mul _)
  have htotal : ∫⁻ t in Ioo 0 T, ‖wallFlux Ω (κ * ν) (ψ t) (u t)‖ₑ ≤ ENNReal.ofReal η := by
    calc ∫⁻ t in Ioo 0 T, ‖wallFlux Ω (κ * ν) (ψ t) (u t)‖ₑ
        ≤ ∫⁻ t in Ioo 0 T, (ENNReal.ofReal (a₀ + A * μ * δ * D t) +
            ENNReal.ofReal (A * μ * C) *
              ∫⁻ x in Ω.strip (K * ν), ‖deriv (fun s => u s x) t‖ₑ) := lintegral_mono_ae hflux
      _ = (∫⁻ t in Ioo 0 T, ENNReal.ofReal (a₀ + A * μ * δ * D t)) +
            ENNReal.ofReal (A * μ * C) * unsteadiness Ω T (K * ν) u := by
          rw [lintegral_add_left' hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rfl
      _ ≤ ENNReal.ofReal (a₀ * T + A * μ * δ * E) +
            ENNReal.ofReal (A * μ * C) * ENNReal.ofReal (η / (4 * A * μ * C)) := by
          gcongr
          rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t =>
            add_nonneg ha₀ (mul_nonneg (by positivity) (hD0 t)))]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_add (integrableOn_const (by simp)) (hDi.const_mul _), integral_const_mul,
            setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hT.le, sub_zero, mul_comm T]
          gcongr
      _ = ENNReal.ofReal (a₀ * T + A * μ * δ * E + η / 4) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 2
          field_simp
      _ ≤ ENNReal.ofReal η := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : A * V * κ / (4 * μ) * T ≤ η / 4 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            linarith
          have h2 : a₀ * T + A * μ * δ * E = A * V * κ / (4 * μ) * T + A * μ * δ * (T + E) := by
            simp only [a₀]
            ring
          linarith
  refine hcrit ν hν u G hNS (κ * ν) hh hν2 ?_ ?_
  · rw [div_mul_cancel_right₀ hν.ne', ← one_div]
    exact hκη
  · intro t ht
    rw [intervalIntegral.integral_of_le ht.1]
    refine (le_abs_self _).trans ?_
    rw [← ENNReal.ofReal_le_ofReal_iff hη.le, ← Real.enorm_eq_ofReal_abs]
    calc ‖∫ s in Ioc 0 t, wallFlux Ω (κ * ν) (ψ s) (u s)‖ₑ
        ≤ ∫⁻ s in Ioc 0 t, ‖wallFlux Ω (κ * ν) (ψ s) (u s)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ s in Ioc 0 T, ‖wallFlux Ω (κ * ν) (ψ s) (u s)‖ₑ :=
          lintegral_mono_set (Ioc_subset_Ioc_right ht.2)
      _ = ∫⁻ s in Ioo 0 T, ‖wallFlux Ω (κ * ν) (ψ s) (u s)‖ₑ :=
          (setLIntegral_congr Ioo_ae_eq_Ioc).symm
      _ ≤ ENNReal.ofReal η := htotal

/-- **A time-derivative criterion for the inviscid limit.** Suppose that near the wall, in layers of
thickness proportional to `ν`, the speed is bounded by a fixed constant and the space-time integral
of `|∂ₜ u|` tends to zero. Then the no-slip flows converge to the Euler flow. -/
theorem convergesToEuler_of_unsteadiness {u : ℝ → ℝ → Plane → Plane}
    {G : ℝ → ℝ → Plane → Plane →L[ℝ] Plane} {φ q : ℝ → ℝ → Plane → ℝ}
    (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν))
    (hC : ∀ ν > 0, IsClassicalNoSlipFlow Ω T ν (u ν) (φ ν) (q ν)) {M : ℝ}
    (hM : ∀ K > 0, ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.strip (K * ν), ‖u ν t x‖ ≤ M)
    (hD : ∀ K > 0, Tendsto (fun ν => unsteadiness Ω T (K * ν) (u ν)) (𝓝[>] 0) (𝓝 0)) :
    ConvergesToEuler Ω T u fun t => rotGrad (ψ t) := by
  rw [convergesToEuler_iff_forall]
  intro ε hε
  obtain ⟨K, c, ν₀, hK, hc, hν₀, hcrit⟩ := hE.exists_unsteadiness_criterion hT M hε
  filter_upwards [hM K hK, (hD K hK).eventually_le_const (ENNReal.ofReal_pos.mpr hc),
    Ioc_mem_nhdsGT hν₀] with ν h1 h2 h3
  exact hcrit ν h3.1 h3.2 (u ν) (G ν) (φ ν) (q ν) (hN ν h3.1) (hC ν h3.1) h1 h2

/-- **Failure needs an unsteady layer.** If the speed near the wall is bounded and convergence
fails, then for some `K` the unsteadiness of the layer of thickness `K ν` is bounded below along a
sequence of viscosities that tends to zero. -/
theorem exists_unsteadiness_of_not_convergesToEuler {u : ℝ → ℝ → Plane → Plane}
    {G : ℝ → ℝ → Plane → Plane →L[ℝ] Plane} {φ q : ℝ → ℝ → Plane → ℝ}
    (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν))
    (hC : ∀ ν > 0, IsClassicalNoSlipFlow Ω T ν (u ν) (φ ν) (q ν)) {M : ℝ}
    (hM : ∀ K > 0, ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.strip (K * ν), ‖u ν t x‖ ≤ M)
    (hfail : ¬ ConvergesToEuler Ω T u fun t => rotGrad (ψ t)) :
    ∃ K > 0, ∃ c > 0, ∃ᶠ ν in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal c < unsteadiness Ω T (K * ν) (u ν) := by
  rw [convergesToEuler_iff_forall] at hfail
  push Not at hfail
  obtain ⟨ε, hε, hfreq⟩ := hfail
  obtain ⟨K, c, ν₀, hK, hc, hν₀, hcrit⟩ := hE.exists_unsteadiness_criterion hT M hε
  refine ⟨K, hK, c, hc, ?_⟩
  refine (hfreq.and_eventually ((hM K hK).and (Ioc_mem_nhdsGT hν₀))).mono ?_
  rintro ν ⟨⟨t, ht, hgap⟩, h1, h3⟩
  by_contra hcon
  exact absurd (hcrit ν h3.1 h3.2 (u ν) (G ν) (φ ν) (q ν) (hN ν h3.1) (hC ν h3.1) h1
    (not_lt.mp hcon) t ht) (not_le.mpr hgap)

end TruthMines.NoSlipInviscidLimit
