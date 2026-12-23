module

public import TruthMines.NoSlipInviscidLimit.Dissipative
public import TruthMines.NoSlipInviscidLimit.Frame
public import TruthMines.NoSlipInviscidLimit.SmoothFlow

/-!
# Integration in time over a shell

Tools that turn the estimate at a fixed time in a moving frame into an estimate for time integrals:
joint continuity of the quantities in it, the space-time integral of the rate of change of the
velocity seen from the frame, and an integration lemma that does not need integrability of the time
derivative up to the initial time.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

/-- If `P + y'` is bounded by `E` on `(0, T)`, where `y` has values in `[0, B]`, then the integrals
of `P` from `0` are bounded. The derivative `y'` need not be integrable up to the end points. -/
theorem abs_integral_le_of_hasDerivAt {T B : ℝ} {P Z y E : ℝ → ℝ} (hT : 0 < T)
    (hP : IntegrableOn P (Ioo 0 T) volume) (hE : IntegrableOn E (Ioo 0 T) volume)
    (hZ : ContinuousOn Z (Ioo 0 T)) (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y (Z t) t)
    (hy0 : ∀ t ∈ Ioo 0 T, 0 ≤ y t) (hyB : ∀ t ∈ Ioo 0 T, y t ≤ B)
    (h : ∀ t ∈ Ioo 0 T, |P t + Z t| ≤ E t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |∫ s in 0..t, P s| ≤ B + ∫ s in Ioo 0 T, E s := by
  have hPi : IntervalIntegrable P volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hP
  have hcont : ContinuousOn (fun t => ∫ s in 0..t, P s) (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hPi left_mem_uIcc
    rwa [uIcc_of_le hT.le] at h1
  have hE0 : ∀ t ∈ Ioo 0 T, 0 ≤ E t := fun t ht => (abs_nonneg _).trans (h t ht)
  have key : ∀ t₁ ∈ Ioo 0 T, ∀ t₂ ∈ Ioo 0 T, t₁ ≤ t₂ →
      |(∫ s in 0..t₂, P s) - ∫ s in 0..t₁, P s| ≤ B + ∫ s in Ioo 0 T, E s := by
    intro t₁ h₁ t₂ h₂ h₁₂
    have hsub : Icc t₁ t₂ ⊆ Ioo 0 T := fun s hs => ⟨h₁.1.trans_le hs.1, hs.2.trans_lt h₂.2⟩
    have hsub' : Ioc t₁ t₂ ⊆ Ioo 0 T := Ioc_subset_Icc_self.trans hsub
    have hi : ∀ r ∈ Ioo 0 T, IntervalIntegrable P volume 0 r := fun r hr => by
      refine hPi.mono_set ?_
      rw [uIcc_of_le hT.le, uIcc_of_le hr.1.le]
      exact Icc_subset_Icc_right hr.2.le
    have iP : IntervalIntegrable P volume t₁ t₂ := (hi t₁ h₁).symm.trans (hi t₂ h₂)
    have iZ : IntervalIntegrable Z volume t₁ t₂ := by
      refine (hZ.mono ?_).intervalIntegrable
      rwa [uIcc_of_le h₁₂]
    have e1 : ∫ s in t₁..t₂, Z s = y t₂ - y t₁ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => ?_) iZ
      rw [uIcc_of_le h₁₂] at hs
      exact hy s (hsub hs)
    have e2 : ∫ s in t₁..t₂, (P s + Z s) = (∫ s in t₁..t₂, P s) + ∫ s in t₁..t₂, Z s :=
      intervalIntegral.integral_add iP iZ
    have e3 : |∫ s in t₁..t₂, (P s + Z s)| ≤ ∫ s in Ioo 0 T, E s := by
      rw [intervalIntegral.integral_of_le h₁₂, ← Real.norm_eq_abs]
      calc ‖∫ s in Ioc t₁ t₂, (P s + Z s)‖ ≤ ∫ s in Ioc t₁ t₂, E s := by
            refine norm_integral_le_of_norm_le (hE.mono_set hsub') ?_
            exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => h s (hsub' hs)
        _ ≤ ∫ s in Ioo 0 T, E s := setIntegral_mono_set hE
            (ae_restrict_of_forall_mem measurableSet_Ioo hE0) hsub'.eventuallyLE
    rw [intervalIntegral.integral_interval_sub_left (hi t₂ h₂) (hi t₁ h₁)]
    rw [e2, e1] at e3
    have b1 := hy0 t₁ h₁
    have b2 := hyB t₁ h₁
    have b3 := hy0 t₂ h₂
    have b4 := hyB t₂ h₂
    rw [abs_le] at e3 ⊢
    constructor <;> linarith [e3.1, e3.2]
  have hclos : closure (Ioo 0 T ×ˢ Ioo 0 T) = Icc 0 T ×ˢ Icc 0 T := by
    rw [closure_prod_eq, closure_Ioo hT.ne]
  have hcl : ContinuousOn (fun z : ℝ × ℝ => |(∫ s in 0..z.2, P s) - ∫ s in 0..z.1, P s|)
      (closure (Ioo 0 T ×ˢ Ioo 0 T)) := by
    rw [hclos]
    exact ((hcont.comp continuousOn_snd fun z hz => hz.2).sub
      (hcont.comp continuousOn_fst fun z hz => hz.1)).abs
  have hmem : ((0 : ℝ), t) ∈ closure (Ioo 0 T ×ˢ Ioo 0 T) := by
    rw [hclos]
    exact ⟨left_mem_Icc.mpr hT.le, ht⟩
  have h1 := le_on_closure (g := fun _ => B + ∫ s in Ioo 0 T, E s) (fun z hz => ?_) hcl
    continuousOn_const hmem
  · simpa using h1
  · rcases le_total z.1 z.2 with h2 | h2
    · exact key z.1 hz.1 z.2 hz.2 h2
    · rw [abs_sub_comm]
      exact key z.2 hz.2 z.1 hz.1 h2

section Parameter

variable {φ q β : ℝ → Plane → ℝ}

theorem continuous_acceleration_param (ν : ℝ)
    (hφ : ContDiff ℝ ∞ fun z : ℝ × Plane => φ z.1 z.2)
    (hq : ContDiff ℝ ∞ fun z : ℝ × Plane => q z.1 z.2) :
    Continuous fun z : ℝ × Plane => acceleration ν (φ z.1) (q z.1) z.2 := by
  have hr := contDiff_rotGrad_param hφ
  have h1 : (fun z : ℝ × Plane => acceleration ν (φ z.1) (q z.1) z.2) = fun z : ℝ × Plane =>
      ν • rotGrad (lap (φ z.1)) z.2 - fderiv ℝ (rotGrad (φ z.1)) z.2 (rotGrad (φ z.1) z.2) -
        gradient (q z.1) z.2 :=
    funext fun z => acceleration_eq ν (contDiff_slice hφ z.1) (q z.1) z.2
  have h2 := contDiff_rotGrad_param (ψ := fun t => lap (φ t)) (contDiff_lap_param hφ)
  have h3 := contDiff_fderiv_param (f := fun t x => rotGrad (φ t) x) hr
  have h4 : Continuous fun z : ℝ × Plane => gradient (q z.1) z.2 :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (contDiff_fderiv_param hq).continuous
  rw [h1]
  exact ((h2.continuous.const_smul ν).sub (h3.continuous.clm_apply hr.continuous)).sub h4

theorem continuous_frameResidual_param (ν : ℝ)
    (hφ : ContDiff ℝ ∞ fun z : ℝ × Plane => φ z.1 z.2)
    (hq : ContDiff ℝ ∞ fun z : ℝ × Plane => q z.1 z.2)
    (hβ : ContDiff ℝ ∞ fun z : ℝ × Plane => β z.1 z.2) :
    Continuous fun z : ℝ × Plane => frameResidual ν (φ z.1) (q z.1) (β z.1) z.2 :=
  (continuous_acceleration_param ν hφ hq).add
    ((contDiff_fderiv_param (f := fun t x => rotGrad (φ t) x)
      (contDiff_rotGrad_param hφ)).continuous.clm_apply (contDiff_rotGrad_param hβ).continuous)

theorem continuous_lap_sub_param (hφ : ContDiff ℝ ∞ fun z : ℝ × Plane => φ z.1 z.2)
    (hβ : ContDiff ℝ ∞ fun z : ℝ × Plane => β z.1 z.2) :
    Continuous fun z : ℝ × Plane => lap (fun y => φ z.1 y - β z.1 y) z.2 :=
  (contDiff_lap_param (f := fun t y => φ t y - β t y) (hφ.sub hβ)).continuous

theorem continuous_layerWeight_param (Ω : SmoothDomain) (h a : ℝ)
    (hφ : ContDiff ℝ ∞ fun z : ℝ × Plane => φ z.1 z.2)
    (hβ : ContDiff ℝ ∞ fun z : ℝ × Plane => β z.1 z.2) :
    Continuous fun z : ℝ × Plane => layerWeight Ω h a (fun y => φ z.1 y - β z.1 y) z.2 :=
  ((contDiff_wallCut Ω h).continuous.comp continuous_snd).mul
    (((contDiff_infty_iff_deriv.mp (contDiff_trunc a)).2.continuous).comp (hφ.sub hβ).continuous)

end Parameter

section Scaling

variable {f : Plane → ℝ}

theorem rotGrad_const_mul (c : ℝ) (hf : ContDiff ℝ ∞ f) (x : Plane) :
    rotGrad (fun y => c * f y) x = c • rotGrad f x := by
  rw [rotGrad_eq, rotGrad_eq, fderiv_const_mul ((hf.differentiable (by simp)) x), map_smul]

/-- The wall flux is linear in the stream function of the test field. -/
theorem wallFlux_const_mul (Ω : SmoothDomain) (h c : ℝ) (hf : ContDiff ℝ ∞ f)
    (U : Plane → Plane) : wallFlux Ω h (fun y => c * f y) U = c * wallFlux Ω h f U := by
  have h1 : wallLayer Ω h (fun y => c * f y) = fun x => c • wallLayer Ω h f x := by
    funext x
    have h2 : (fun x => (1 - cutoff Ω h x) * (c * f x)) =
        fun x => c * ((1 - cutoff Ω h x) * f x) := funext fun x => by ring
    rw [wallLayer, wallLayer, h2]
    exact rotGrad_const_mul c ((contDiff_const.sub (contDiff_cutoff Ω h)).mul hf) x
  rw [wallFlux, wallFlux, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [h1, fderiv_fun_const_smul (((contDiff_wallLayer Ω h hf).differentiable (by simp)) x),
    smul_apply, inner_smul_right]

/-- The dissipation of a relative velocity, with a free weight. -/
theorem integral_lap_sub_sq_le (Ω : SmoothDomain) {φ : Plane → ℝ} {C θ : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) (hC : ∀ x ∈ Ω.carrier, |lap f x| ≤ C)
    (hθ : 0 < θ) : ∫ x in Ω.carrier, lap (fun y => φ y - f y) x ^ 2 ≤
      (1 + θ) * (∫ x in Ω.carrier, lap φ x ^ 2) +
        (1 + θ⁻¹) * (C ^ 2 * volume.real Ω.carrier) := by
  have hfin : volume Ω.carrier ≠ ⊤ := Ω.isBounded_carrier.measure_lt_top.ne
  have i1 : IntegrableOn (fun x => (1 + θ) * lap φ x ^ 2) Ω.carrier volume :=
    integrable_carrier_of_continuous Ω (continuous_const.mul ((contDiff_lap hφ).continuous.pow 2))
  have i2 : IntegrableOn (fun _ : Plane => (1 + θ⁻¹) * C ^ 2) Ω.carrier volume :=
    integrableOn_const hfin
  calc ∫ x in Ω.carrier, lap (fun y => φ y - f y) x ^ 2
      ≤ ∫ x in Ω.carrier, ((1 + θ) * lap φ x ^ 2 + (1 + θ⁻¹) * C ^ 2) := by
        refine setIntegral_mono_on (integrable_carrier_of_continuous Ω
          ((contDiff_lap (hφ.sub hf)).continuous.pow 2)) (i1.fun_add i2) Ω.measurableSet_carrier
          fun x hx => ?_
        rw [lap_sub hφ hf]
        have h1 : lap f x ^ 2 ≤ C ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hC x hx) 2
        have h2 : (1 + θ) * lap φ x ^ 2 + (1 + θ⁻¹) * lap f x ^ 2 - (lap φ x - lap f x) ^ 2 =
            θ⁻¹ * (θ * lap φ x + lap f x) ^ 2 := by
          field_simp
          ring
        have h3 : 0 ≤ θ⁻¹ * (θ * lap φ x + lap f x) ^ 2 := by positivity
        have h4 : (1 + θ⁻¹) * lap f x ^ 2 ≤ (1 + θ⁻¹) * C ^ 2 := by gcongr
        linarith
    _ = _ := by
        rw [integral_add i1 i2, integral_const_mul, setIntegral_const, smul_eq_mul]
        ring

end Scaling

variable {Ω : SmoothDomain} {T ν : ℝ} {u₀ : Plane → Plane} {u : ℝ → Plane → Plane}
  {G : ℝ → Plane → Plane →L[ℝ] Plane} {φ q β : ℝ → Plane → ℝ}

/-- For a classical no-slip flow the dissipation is the integral of the squared vorticity. -/
theorem ae_enstrophy_eq (hN : IsNoSlipNavierStokes Ω T ν u₀ u G)
    (hC : IsClassicalNoSlipFlow Ω T ν u φ q) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∫ x in Ω.carrier, lap (φ t) x ^ 2 =
      ∫ x in Ω.carrier, frob (G t x) (G t x) := by
  have h1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), HasZeroTrace Ω (u t) (G t) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hN.noSlip
  have h2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemLp (G t) 2 (volume.restrict Ω.carrier) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hN.memLp_gradient_slice
  filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
  have h3 := h1.gradient_eq h2 (contDiff_rotGrad (hC.stream t ht).smooth) (hC.velocity t ht)
  rw [integral_lap_sq_eq (hC.stream t ht)]
  refine integral_congr_ae ?_
  filter_upwards [h3] with x hx
  simp only [frob, hx]

/-- The space-time integral, over the shell `{2h < -ρ ≤ 2k}`, of the rate of change of the velocity
seen by an observer who moves with the velocity `b`. -/
def frameUnsteadiness (Ω : SmoothDomain) (T h k : ℝ) (b u : ℝ → Plane → Plane) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω.strip k \ Ω.strip h,
    ‖deriv (fun s => u s x) t + fderiv ℝ (u t) x (b t x)‖ₑ

theorem frameUnsteadiness_add_le {h k l : ℝ} (hhk : h ≤ k) (hkl : k ≤ l)
    (b u : ℝ → Plane → Plane) :
    frameUnsteadiness Ω T h k b u + frameUnsteadiness Ω T k l b u ≤
      frameUnsteadiness Ω T h l b u := by
  refine (le_lintegral_add _ _).trans (lintegral_mono fun t => ?_)
  have hdisj : Disjoint (Ω.strip k \ Ω.strip h) (Ω.strip l \ Ω.strip k) :=
    Set.disjoint_left.mpr fun x hx hy => hy.2 hx.1
  rw [← lintegral_union ((Ω.measurableSet_strip l).diff (Ω.measurableSet_strip k)) hdisj]
  refine lintegral_mono_set ?_
  rintro x (hx | hx)
  · exact ⟨strip_mono Ω hkl hx.1, hx.2⟩
  · exact ⟨hx.1, fun hc => hx.2 (strip_mono Ω hhk hc)⟩

theorem frameUnsteadiness_mono {h h' k k' : ℝ} (hh : h' ≤ h) (hk : k ≤ k')
    (b u : ℝ → Plane → Plane) :
    frameUnsteadiness Ω T h k b u ≤ frameUnsteadiness Ω T h' k' b u :=
  lintegral_mono fun _ => lintegral_mono_set fun _ hx =>
    ⟨strip_mono Ω hk hx.1, fun hc => hx.2 (strip_mono Ω hh hc)⟩

namespace IsSmoothNoSlipFlow

theorem residual_eq (hC : IsSmoothNoSlipFlow Ω T ν u φ q) {t : ℝ} (ht : t ∈ Ioo 0 T) {x : Plane}
    (hx : x ∈ Ω.carrier) (f : Plane → ℝ) :
    deriv (fun s => u s x) t + fderiv ℝ (u t) x (rotGrad f x) =
      frameResidual ν (φ t) (q t) f x := by
  have h1 : u t =ᶠ[𝓝 x] rotGrad (φ t) := by
    filter_upwards [Ω.isOpen_carrier.mem_nhds hx] with y hy using hC.velocity t ht y hy
  rw [(hC.classical.momentum t ht x hx).deriv, h1.fderiv_eq, frameResidual]

/-- The time integral of the frame residual over a part of the domain is controlled by the
unsteadiness seen from the frame. -/
theorem integral_residual_le (hC : IsSmoothNoSlipFlow Ω T ν u φ q)
    (hβ : ContDiff ℝ ∞ fun z : ℝ × Plane => β z.1 z.2) {S : Set Plane} (hS : MeasurableSet S)
    {h k η : ℝ} (hη : 0 ≤ η) (hSh : S ⊆ Ω.strip k \ Ω.strip h)
    (hun : frameUnsteadiness Ω T h k (fun t x => rotGrad (β t) x) u ≤ ENNReal.ofReal η) :
    IntegrableOn (fun t => ∫ x in S, ‖frameResidual ν (φ t) (q t) (β t) x‖) (Ioo 0 T) volume ∧
      ∫ t in Ioo 0 T, ∫ x in S, ‖frameResidual ν (φ t) (q t) (β t) x‖ ≤ η := by
  have hSc : S ⊆ Ω.carrier := fun x hx => (hSh hx).1.1
  have hcont : ContinuousOn (fun t => ∫ x in S, ‖frameResidual ν (φ t) (q t) (β t) x‖)
      (Ioo 0 T) :=
    hC.continuousOn_integral hSc (fun f p t x => ‖frameResidual ν f p (β t) x‖)
      fun φ' q' h1 h2 => (continuous_frameResidual_param ν h1 h2 hβ).norm
  have hmeas := hcont.aestronglyMeasurable (μ := volume) measurableSet_Ioo
  have h0 : ∀ t, 0 ≤ ∫ x in S, ‖frameResidual ν (φ t) (q t) (β t) x‖ := fun t =>
    integral_nonneg fun _ => norm_nonneg _
  have hle : ∫⁻ t in Ioo 0 T, ENNReal.ofReal (∫ x in S, ‖frameResidual ν (φ t) (q t) (β t) x‖) ≤
      ENNReal.ofReal η := by
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) hun
    have h1 := continuous_frameResidual ν (hC.classical.stream t ht).smooth
      (hC.classical.pressure t ht) (contDiff_slice hβ t)
    rw [ofReal_integral_norm_eq_lintegral_enorm
      (IntegrableOn.mono_set (integrable_carrier_of_continuous Ω h1) hSc)]
    calc ∫⁻ x in S, ‖frameResidual ν (φ t) (q t) (β t) x‖ₑ
        = ∫⁻ x in S, ‖deriv (fun s => u s x) t + fderiv ℝ (u t) x (rotGrad (β t) x)‖ₑ :=
          setLIntegral_congr_fun hS fun x hx => by
            simp only [hC.residual_eq ht (hSc hx) (β t)]
      _ ≤ _ := lintegral_mono_set hSh
  have hint : IntegrableOn (fun t => ∫ x in S, ‖frameResidual ν (φ t) (q t) (β t) x‖) (Ioo 0 T)
      volume :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)).mpr
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hη,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h0)]
  exact hle

end IsSmoothNoSlipFlow

end TruthMines.NoSlipInviscidLimit
