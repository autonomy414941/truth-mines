module

public import TruthMines.NoSlipInviscidLimit.ShellTime

/-!
# One frozen shell is enough

Let `e` be the Euler velocity and `c` a real number. This file measures how fast a no-slip flow
changes for an observer who moves with the velocity `c e`, in one shell
`{2 s ν < -ρ ≤ 2 (A s) ^ N ν}` near the wall. If this rate is small in the space-time mean over the
shell, then the dissipation in the layer equals `c` times the momentum flux through it, up to a
small error. For `c ≤ 0` and for `1 ≤ c` this forces convergence to the Euler flow. The shell may lie
at any height above a large multiple of `ν`, and what happens below it plays no role.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

/-- Heights of consecutive shells, in units of the viscosity. -/
def shellScale (A s : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => s
  | i + 1 => (A * shellScale A s N i) ^ N

theorem shellScale_two_eq {A : ℝ} (hA : 0 < A) (s : ℝ) (i : ℕ) :
    shellScale A s 2 i = (A ^ 2 * s) ^ 2 ^ i / A ^ 2 := by
  induction i with
  | zero =>
    rw [shellScale, pow_zero, pow_one]
    field_simp
  | succ i ih =>
    rw [shellScale, ih, pow_succ 2 i, pow_mul]
    field_simp

theorem one_le_shellScale {A s : ℝ} (hA : 1 ≤ A) (hs : 1 ≤ s) (N i : ℕ) :
    1 ≤ shellScale A s N i := by
  induction i with
  | zero => rwa [shellScale]
  | succ i ih =>
    rw [shellScale]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hA ih)

theorem monotone_shellScale {A s : ℝ} {N : ℕ} (hA : 1 ≤ A) (hs : 1 ≤ s) (hN : N ≠ 0) :
    Monotone (shellScale A s N) :=
  monotone_nat_of_le_succ fun i => by
    have h := one_le_shellScale hA hs N i
    rw [shellScale]
    calc shellScale A s N i ≤ A * shellScale A s N i := le_mul_of_one_le_left (by linarith) hA
      _ ≤ (A * shellScale A s N i) ^ N :=
          le_self_pow₀ (one_le_mul_of_one_le_of_one_le hA h) hN

/-- The shell `{2h < -ρ ≤ 2k}` is almost frozen in the frame that moves with the velocity `c e`,
where `e` is the velocity with stream function `ψ`. The speed below the height `2k` is at most `M`. -/
structure IsFrozenShell (Ω : SmoothDomain) (T M c η h k : ℝ) (ψ : ℝ → Plane → ℝ)
    (u : ℝ → Plane → Plane) : Prop where
  speed : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.strip k, ‖u t x‖ ≤ M
  frozen : frameUnsteadiness Ω T h k (fun t x => c • rotGrad (ψ t) x) u ≤ ENNReal.ofReal η

variable {Ω : SmoothDomain} {T : ℝ} {u₀ : Plane → Plane} {ψ p : ℝ → Plane → ℝ}

/-- Integrability on `(0, T)` gives interval integrability on `[0, t]`. -/
theorem intervalIntegrable_of_Ioo {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 T) volume) {t : ℝ}
    (ht : t ∈ Icc 0 T) : IntervalIntegrable f volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
    (hf.mono_set (Ioo_subset_Ioo_right ht.2))

/-- **Dissipation law for a frozen shell.** If a shell near the wall is almost frozen in the frame
that moves with the velocity `c e`, then there is a height `h` in the shell such that the time
integral of a weighted dissipation `W` equals `c` times the time integral of the momentum flux at the
height `h`, up to `δ`. The weight lies between `0` and `1` and equals `1` below the shell. -/
theorem IsEulerFlow.exists_frozen_shell_law (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T) (M c : ℝ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ (A s₀ h₀ η : ℝ) (N : ℕ), 1 ≤ A ∧ 1 ≤ s₀ ∧ 0 < h₀ ∧ 0 < η ∧ 1 ≤ N ∧
      ∀ s, s₀ ≤ s → ∀ ν, 0 < ν → (A * s) ^ N * ν ≤ h₀ →
        ∀ (u : ℝ → Plane → Plane) (G : ℝ → Plane → Plane →L[ℝ] Plane) (φ q : ℝ → Plane → ℝ),
          IsNoSlipNavierStokes Ω T ν u₀ u G → IsSmoothNoSlipFlow Ω T ν u φ q →
            IsFrozenShell Ω T M c η (s * ν) ((A * s) ^ N * ν) ψ u →
              ∃ (h : ℝ) (W : ℝ → ℝ), s * ν ≤ h ∧ h ≤ (A * s) ^ N * ν ∧
                IntegrableOn W (Ioo 0 T) volume ∧
                (∀ t ∈ Ioo 0 T,
                  ν * (∫ x in Ω.strip (s * ν), lap (fun y => φ t y - c * ψ t y) x ^ 2) ≤ W t ∧
                  W t ≤ ν * ∫ x in Ω.carrier, lap (fun y => φ t y - c * ψ t y) x ^ 2) ∧
                ∀ t ∈ Icc 0 T,
                  |(∫ r in 0..t, W r) - c * ∫ r in 0..t, wallFlux Ω h (ψ r) (u r)| ≤ δ := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → Plane → ℝ, β = fun t y => c * ψ t y := ⟨_, rfl⟩
  have hβs : ContDiff ℝ ∞ fun z : ℝ × Plane => β z.1 z.2 := by
    rw [hβ]
    exact contDiff_const.mul hE.smooth_stream
  have hβ0 : ∀ t ∈ Icc 0 T, ∀ z, Ω.ρ z = 0 → β t z = 0 := fun t ht z hz => by
    simp only [hβ, hE.boundary t ht z hz, mul_zero]
  obtain ⟨C, r, hC, hr, hF⟩ := exists_frameBound hβs T hβ0
  obtain ⟨L, hML, hL0⟩ : ∃ L : ℝ, M ≤ L ∧ 0 ≤ L := ⟨max M 0, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨A, D, h₁, hA, hD, hh₁, -, hstep⟩ := exists_frame_step Ω hC hr hL0
  obtain ⟨V, h₂, hV, hh₂, hvol⟩ := Ω.exists_strip_volume
  have hA1 : 1 ≤ A := by linarith
  have hD0 : 0 < D := by linarith
  let E : ℝ := ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2
  have hE0 : 0 ≤ E := integral_nonneg fun _ => by positivity
  let P : ℝ := C ^ 2 * volume.real Ω.carrier
  have hP0 : 0 ≤ P := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = E + 2 * P * T + 1 := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQ]
    positivity
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 8 * T * D / δ := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlam]
    positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * D * lam * Q / δ)
  have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = T * D + L ^ 2 * V + 1 := ⟨_, rfl⟩
  have hJ0 : 0 < J := by
    rw [hJ]
    positivity
  refine ⟨2 * A ^ 2, max 1 (8 * D * (T + Q) / δ), min h₁ (min h₂ (min 1 (δ / (8 * J)))),
    δ / (8 * D), 2 ^ n, ?_, le_max_left _ _, ?_, by positivity, Nat.one_le_two_pow, ?_⟩
  · have := one_le_pow₀ (n := 2) hA1
    linarith
  · exact lt_min hh₁ (lt_min hh₂ (lt_min one_pos (by positivity)))
  intro s hs ν hν hsν u G φ q hN hS hfr
  have hcl := hS.classical
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hsQ : 8 * D * (T + Q) / δ ≤ s := (le_max_right _ _).trans hs
  -- the scales
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 * A ^ 2 * s) ^ 2 ^ n := ⟨_, rfl⟩
  rw [← hK] at hsν hfr ⊢
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, σ = shellScale A (2 * s) 2 := ⟨_, rfl⟩
  have h2s : 1 ≤ 2 * s := by linarith
  have hσ0 : σ 0 = 2 * s := by rw [hσ, shellScale]
  have hσs : ∀ i, σ (i + 1) = (A * σ i) ^ 2 := fun i => by rw [hσ, shellScale]
  have hσ1 : ∀ i, 1 ≤ σ i := fun i => by
    rw [hσ]
    exact one_le_shellScale hA1 h2s 2 i
  have hσm : Monotone σ := by
    rw [hσ]
    exact monotone_shellScale hA1 h2s two_ne_zero
  have hσK : σ n ≤ K := by
    rw [hσ, hK, shellScale_two_eq (by linarith), show A ^ 2 * (2 * s) = 2 * A ^ 2 * s by ring]
    exact div_le_self (by positivity) (one_le_pow₀ hA1)
  have hsσ : ∀ i, 2 * s ≤ σ i := fun i => by
    rw [← hσ0]
    exact hσm (Nat.zero_le i)
  have hK1 : 1 ≤ K := (hσ1 n).trans hσK
  have hν1 : ν ≤ 1 := by
    have h1 : ν ≤ K * ν := le_mul_of_one_le_left hν.le hK1
    exact h1.trans (hsν.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hKh₁ : K * ν ≤ h₁ := hsν.trans (min_le_left _ _)
  have hKh₂ : K * ν ≤ h₂ := hsν.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKJ : K * ν ≤ δ / (8 * J) := hsν.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  -- the dissipation of the relative velocity and its parts
  have hcs : ∀ t ∈ Ioo 0 T, Continuous fun x => lap (fun y => φ t y - β t y) x ^ 2 := fun t ht =>
    (contDiff_lap ((hcl.stream t ht).smooth.sub (contDiff_slice hβs t))).continuous.pow 2
  have hlapc : ∀ φ' q' : ℝ → Plane → ℝ, ContDiff ℝ ∞ (fun z : ℝ × Plane => φ' z.1 z.2) →
      ContDiff ℝ ∞ (fun z : ℝ × Plane => q' z.1 z.2) →
        Continuous fun z : ℝ × Plane => lap (fun y => φ' z.1 y - β z.1 y) z.2 ^ 2 :=
    fun φ' _ h1 _ => (continuous_lap_sub_param h1 hβs).pow 2
  let X : ℝ → ℝ := fun t => ν * ∫ x in Ω.carrier, lap (fun y => φ t y - β t y) x ^ 2
  let Y : ℕ → ℝ → ℝ := fun i t => ν * ∫ x in Ω.strip ((A * σ i) ^ 2 * ν) \ Ω.strip (σ i * ν),
    lap (fun y => φ t y - β t y) x ^ 2
  have hXc : ContinuousOn X (Ioo 0 T) := continuousOn_const.mul
    (hS.continuousOn_integral Subset.rfl (fun f _ t x => lap (fun y => f y - β t y) x ^ 2) hlapc)
  have hYc : ∀ i, ContinuousOn (Y i) (Ioo 0 T) := fun i => continuousOn_const.mul
    (hS.continuousOn_integral (fun _ hx => hx.1.1)
      (fun f _ t x => lap (fun y => f y - β t y) x ^ 2) hlapc)
  have hX0 : ∀ t, 0 ≤ X t := fun t =>
    mul_nonneg hν.le (integral_nonneg fun _ => sq_nonneg _)
  have hY0 : ∀ i t, 0 ≤ Y i t := fun i t =>
    mul_nonneg hν.le (integral_nonneg fun _ => sq_nonneg _)
  have hXle : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      X t ≤ 2 * ν * (∫ x in Ω.carrier, frob (G t x) (G t x)) + 2 * P := by
    filter_upwards [ae_enstrophy_eq hN hcl, ae_restrict_mem measurableSet_Ioo] with t h1 ht
    have h2 := integral_lap_sub_sq_le Ω (hcl.stream t ht).smooth (contDiff_slice hβs t)
      (hF t (Ioo_subset_Icc_self ht)).vorticity one_pos
    rw [h1] at h2
    have h3 : ν * (2 * P) ≤ 1 * (2 * P) := by gcongr
    calc X t ≤ ν * ((1 + 1) * (∫ x in Ω.carrier, frob (G t x) (G t x)) + (1 + 1⁻¹) * P) :=
          mul_le_mul_of_nonneg_left h2 hν.le
      _ = 2 * ν * (∫ x in Ω.carrier, frob (G t x) (G t x)) + ν * (2 * P) := by ring
      _ ≤ _ := by linarith
  have hTT : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have hdi : IntegrableOn (fun t => 2 * ν * ∫ x in Ω.carrier, frob (G t x) (G t x)) (Ioo 0 T)
      volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
      (intervalIntegrable_dissipation hN hTT)).const_mul _
  have hPi : IntegrableOn (fun _ : ℝ => 2 * P) (Ioo 0 T) volume := integrableOn_const (by simp)
  have hXi : IntegrableOn X (Ioo 0 T) volume := by
    refine Integrable.mono' (hdi.fun_add hPi) (hXc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [hXle] with t ht
    rwa [Real.norm_eq_abs, abs_of_nonneg (hX0 t)]
  have hXQ : ∫ t in Ioo 0 T, X t ≤ Q := by
    have h1 := hN.energy T hTT
    have h2 : 0 ≤ ∫ x in Ω.carrier, ‖u T x‖ ^ 2 := integral_nonneg fun _ => by positivity
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at h1
    calc ∫ t in Ioo 0 T, X t
        ≤ ∫ t in Ioo 0 T, (2 * ν * (∫ x in Ω.carrier, frob (G t x) (G t x)) + 2 * P) :=
          integral_mono_ae hXi (hdi.fun_add hPi) hXle
      _ = 2 * ν * (∫ t in Ioo 0 T, ∫ x in Ω.carrier, frob (G t x) (G t x)) + 2 * P * T := by
          rw [integral_add hdi hPi, integral_const_mul, setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioo_of_le hT.le, sub_zero, mul_comm T]
      _ ≤ Q := by
          rw [hQ]
          simp only [E]
          linarith
  have hYX : ∀ i, ∀ t ∈ Ioo 0 T, Y i t ≤ X t := fun i t ht =>
    mul_le_mul_of_nonneg_left (setIntegral_mono_set
      (integrable_carrier_of_continuous Ω (hcs t ht))
      (Eventually.of_forall fun _ => sq_nonneg _)
      (LE.le.eventuallyLE fun _ hx => hx.1.1)) hν.le
  have hYi : ∀ i, IntegrableOn (Y i) (Ioo 0 T) volume := fun i => by
    refine Integrable.mono' hXi ((hYc i).aestronglyMeasurable measurableSet_Ioo) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hY0 i t)]
    exact hYX i t ht
  have hYsum : ∀ t ∈ Ioo 0 T, ∑ i ∈ Finset.range n, Y i t ≤ X t := by
    intro t ht
    let I : ℕ → ℝ := fun i => ν * ∫ x in Ω.strip (σ i * ν), lap (fun y => φ t y - β t y) x ^ 2
    have h1 : ∀ i, Y i t = I (i + 1) - I i := fun i => by
      simp only [Y, I]
      rw [← hσs i, setIntegral_sdiff (Ω.measurableSet_strip _) (integrableOn_strip Ω (hcs t ht) _)
        (strip_mono Ω (by
          gcongr
          exact hσm (Nat.le_succ i))), mul_sub]
    have h2 : 0 ≤ I 0 := mul_nonneg hν.le (integral_nonneg fun _ => sq_nonneg _)
    have h3 : I n ≤ X t := mul_le_mul_of_nonneg_left (setIntegral_mono_set
      (integrable_carrier_of_continuous Ω (hcs t ht))
      (Eventually.of_forall fun _ => sq_nonneg _)
      (LE.le.eventuallyLE fun _ hx => hx.1)) hν.le
    simp_rw [h1]
    rw [Finset.sum_range_sub I]
    linarith
  -- a shell with little dissipation
  obtain ⟨i, hin, hi⟩ : ∃ i < n, ∫ t in Ioo 0 T, Y i t ≤ Q / n := by
    have hne : (Finset.range n).Nonempty := by
      rw [Finset.nonempty_range_iff]
      rintro rfl
      simp at hn0
    have h1 : ∑ i ∈ Finset.range n, ∫ t in Ioo 0 T, Y i t ≤ ∑ _i ∈ Finset.range n, Q / n := by
      rw [← integral_finsetSum _ (fun i _ => hYi i), Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_div_cancel₀ _ hn0.ne']
      exact (setIntegral_mono_on (integrable_finsetSum _ fun i _ => hYi i) hXi measurableSet_Ioo
        hYsum).trans hXQ
    obtain ⟨i, h2, h3⟩ := Finset.exists_le_of_sum_le hne h1
    exact ⟨i, Finset.mem_range.mp h2, h3⟩
  obtain ⟨h, hh⟩ : ∃ h, h = (A * σ i) ^ 2 * ν := ⟨_, rfl⟩
  have hhK : h ≤ K * ν := by
    rw [hh, ← hσs i]
    gcongr
    exact (hσm hin).trans hσK
  have hσi : σ i ≤ σ (i + 1) := hσm (Nat.le_succ i)
  have hσh : σ i * ν ≤ h := by
    rw [hh, ← hσs i]
    gcongr
  have hσ0' : 0 < σ i := by linarith [hσ1 i]
  have hbd : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.strip h, ‖rotGrad (φ t) x‖ ≤ L := fun t ht x hx => by
    rw [← hS.velocity t ht x hx.1]
    exact (hfr.speed t ht x (strip_mono Ω hhK hx)).trans hML
  have hst := fun t (ht : t ∈ Ioo 0 T) => hstep (σ i) (hσ1 i) ν hν (by
    rw [← hh]
    exact hhK.trans hKh₁) (φ t) (q t) (β t) (hcl.stream t ht) (hcl.pressure t ht)
      (contDiff_slice hβs t) (hβ0 t (Ioo_subset_Icc_self ht)) (hF t (Ioo_subset_Icc_self ht)) (by
        rw [← hh]
        exact hbd t ht)
  simp only [← hh] at hst
  let W : ℝ → ℝ := fun t => ν * ∫ x in Ω.carrier, layerWeight Ω h (A * σ i * ν)
    (fun y => φ t y - β t y) x * lap (fun y => φ t y - β t y) x ^ 2
  let Z : ℝ → ℝ := fun t => ∫ x in Ω.carrier, wallCut Ω (σ i * ν) x *
    ⟪acceleration ν (φ t) (q t) x, rotGrad (φ t) x⟫
  let y : ℝ → ℝ := fun t => ∫ x in Ω.carrier, wallCut Ω (σ i * ν) x *
    ((1 / 2 : ℝ) * ‖rotGrad (φ t) x‖ ^ 2)
  let R : ℝ → ℝ := fun t => ∫ x in Ω.strip h \ Ω.strip (σ i * ν / 2),
    ‖frameResidual ν (φ t) (q t) (β t) x‖
  have hWc : ContinuousOn W (Ioo 0 T) := continuousOn_const.mul
    (hS.continuousOn_integral Subset.rfl (fun f _ t x => layerWeight Ω h (A * σ i * ν)
      (fun y => f y - β t y) x * lap (fun y => f y - β t y) x ^ 2) fun φ' q' h1 h2 =>
        (continuous_layerWeight_param Ω _ _ h1 hβs).mul (hlapc φ' q' h1 h2))
  have hZc : ContinuousOn Z (Ioo 0 T) :=
    hS.continuousOn_integral Subset.rfl (fun f p _ x => wallCut Ω (σ i * ν) x *
      ⟪acceleration ν f p x, rotGrad f x⟫) fun φ' q' h1 h2 =>
        ((contDiff_wallCut Ω _).continuous.comp continuous_snd).mul
          ((continuous_acceleration_param ν h1 h2).inner (contDiff_rotGrad_param h1).continuous)
  have hWm : ∀ t ∈ Ioo 0 T, Continuous fun x => layerWeight Ω h (A * σ i * ν)
      (fun y => φ t y - β t y) x * lap (fun y => φ t y - β t y) x ^ 2 := fun t ht =>
    (continuous_layerWeight _ _ ((hcl.stream t ht).smooth.sub
      (contDiff_slice hβs t)).continuous).mul (hcs t ht)
  have hW0 : ∀ t, 0 ≤ W t := fun t => mul_nonneg hν.le
    (integral_nonneg fun _ => mul_nonneg (layerWeight_nonneg _ _ _ _) (sq_nonneg _))
  have hWX : ∀ t ∈ Ioo 0 T, W t ≤ X t := fun t ht => mul_le_mul_of_nonneg_left
    (integral_mono (integrable_carrier_of_continuous Ω (hWm t ht))
      (integrable_carrier_of_continuous Ω (hcs t ht)) fun x =>
        mul_le_of_le_one_left (sq_nonneg _) (layerWeight_le_one _ _ _ _)) hν.le
  have hWlow : ∀ t ∈ Ioo 0 T,
      ν * (∫ x in Ω.strip (s * ν), lap (fun y => φ t y - β t y) x ^ 2) ≤ W t := by
    intro t ht
    refine mul_le_mul_of_nonneg_left ?_ hν.le
    have hsub : Ω.strip (s * ν) ⊆ Ω.strip (σ i * ν) := strip_mono Ω (by
      gcongr
      linarith [hsσ i])
    calc ∫ x in Ω.strip (s * ν), lap (fun y => φ t y - β t y) x ^ 2
        = ∫ x in Ω.strip (s * ν), layerWeight Ω h (A * σ i * ν)
            (fun y => φ t y - β t y) x * lap (fun y => φ t y - β t y) x ^ 2 :=
          setIntegral_congr_fun (Ω.measurableSet_strip _) fun x hx => by
            simp only [(hst t ht).1 x (hsub hx), one_mul]
      _ ≤ _ := setIntegral_mono_set (integrable_carrier_of_continuous Ω (hWm t ht))
          (Eventually.of_forall fun _ => mul_nonneg (layerWeight_nonneg _ _ _ _) (sq_nonneg _))
          (LE.le.eventuallyLE fun _ hx => hx.1)
  have hWi : IntegrableOn W (Ioo 0 T) volume := by
    refine Integrable.mono' hXi (hWc.aestronglyMeasurable measurableSet_Ioo) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hW0 t)]
    exact hWX t ht
  have hFi : IntegrableOn (fun t => wallFlux Ω h (ψ t) (u t)) (Ioo 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
      (intervalIntegrable_wallFlux hE hN h hTT)
  -- the kinetic energy in the cut-off layer
  have hy0 : ∀ t ∈ Ioo 0 T, 0 ≤ y t := fun t _ => integral_nonneg fun x =>
    mul_nonneg (wallCut_nonneg Ω _ x) (by positivity)
  have hyB : ∀ t ∈ Ioo 0 T, y t ≤ L ^ 2 * V * (K * ν) := by
    intro t ht
    have hσν : 0 < σ i * ν := by positivity
    have hc : Continuous fun x => wallCut Ω (σ i * ν) x * ((1 / 2 : ℝ) * ‖rotGrad (φ t) x‖ ^ 2) :=
      (contDiff_wallCut Ω _).continuous.mul (continuous_const.mul
        ((contDiff_rotGrad (hcl.stream t ht).smooth).continuous.norm.pow 2))
    have h1 : y t = ∫ x in Ω.strip (σ i * ν),
        wallCut Ω (σ i * ν) x * ((1 / 2 : ℝ) * ‖rotGrad (φ t) x‖ ^ 2) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.measurableSet_carrier
        (fun x hx => hx.1) fun x hx => ?_
      have h2 : 2 * (σ i * ν) < -(Ω.ρ x) := by
        by_contra hcon
        exact hx.2 ⟨hx.1, not_lt.mp hcon⟩
      rw [(wallCut_eventuallyEq_zero Ω hσν h2).self_of_nhds, zero_mul]
    rw [h1]
    calc ∫ x in Ω.strip (σ i * ν), wallCut Ω (σ i * ν) x * ((1 / 2 : ℝ) * ‖rotGrad (φ t) x‖ ^ 2)
        ≤ ∫ _x in Ω.strip (σ i * ν), L ^ 2 := by
          refine setIntegral_mono_on (integrableOn_strip Ω hc _)
            (integrableOn_const (volume_strip_ne_top Ω _)) (Ω.measurableSet_strip _) fun x hx => ?_
          have h2 := hbd t ht x (strip_mono Ω hσh hx)
          have h3 : ‖rotGrad (φ t) x‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
          calc wallCut Ω (σ i * ν) x * ((1 / 2 : ℝ) * ‖rotGrad (φ t) x‖ ^ 2)
              ≤ 1 * ((1 / 2 : ℝ) * ‖rotGrad (φ t) x‖ ^ 2) := by
                gcongr
                exact wallCut_le_one Ω _ x
            _ ≤ L ^ 2 := by linarith [sq_nonneg L]
      _ = volume.real (Ω.strip (σ i * ν)) * L ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ V * (σ i * ν) * L ^ 2 := by
          gcongr
          exact hvol _ hσν ((hσh.trans hhK).trans hKh₂)
      _ ≤ V * (K * ν) * L ^ 2 := by
          gcongr
          exact (hσm hin.le).trans hσK
      _ = _ := by ring
  -- the rate of change seen from the frame
  have hRs := hS.integral_residual_le hβs (S := Ω.strip h \ Ω.strip (σ i * ν / 2))
    ((Ω.measurableSet_strip _).diff (Ω.measurableSet_strip _)) (h := s * ν) (k := K * ν)
    (η := δ / (8 * D)) (by positivity)
    (fun x hx => ⟨strip_mono Ω hhK hx.1, fun hc => hx.2 (strip_mono Ω (by
      have := mul_le_mul_of_nonneg_right (hsσ i) hν.le
      linarith) hc)⟩) (by
        refine le_trans (le_of_eq ?_) hfr.frozen
        rw [hβ]
        simp only [rotGrad_const_mul c (contDiff_slice hE.smooth_stream _)])
  -- integration in time
  have hE1 : IntegrableOn (fun _ : ℝ => D * h + D / lam + D / σ i) (Ioo 0 T) volume :=
    integrableOn_const (by simp)
  have hE2 : IntegrableOn (fun t => D * lam * Y i t) (Ioo 0 T) volume := (hYi i).const_mul _
  have hE3 : IntegrableOn (fun t => D / σ i * X t) (Ioo 0 T) volume := hXi.const_mul _
  have hE4 : IntegrableOn (fun t => D * R t) (Ioo 0 T) volume := hRs.1.const_mul _
  have hmain := fun t (ht : t ∈ Icc 0 T) => abs_integral_le_of_hasDerivAt hT
    (P := fun t => W t - c * wallFlux Ω h (ψ t) (u t)) (Z := Z) (y := y)
    (E := fun t => (D * h + D / lam + D / σ i) + (D * lam * Y i t + (D / σ i * X t + D * R t)))
    (B := L ^ 2 * V * (K * ν)) (hWi.sub (hFi.const_mul c))
    (hE1.fun_add (hE2.fun_add (hE3.fun_add hE4))) hZc
    (fun t ht => hS.hasDerivAt_energy (contDiff_wallCut Ω _) ht) hy0 hyB (fun t ht => by
      have h1 := (hst t ht).2 lam hlam0
      have h2 : wallFlux Ω h (β t) (rotGrad (φ t)) = c * wallFlux Ω h (ψ t) (u t) := by
        rw [hβ, wallFlux_const_mul Ω h c (contDiff_slice hE.smooth_stream t)]
        congr 1
        exact setIntegral_congr_fun Ω.measurableSet_carrier fun x hx => by
          simp only [hS.velocity t ht x hx]
      rw [h2] at h1
      refine h1.trans (le_of_eq ?_)
      simp only [Y, X, R, hh]
      ring) ht
  have hrhs : ∫ t in Ioo 0 T, ((D * h + D / lam + D / σ i) +
      (D * lam * Y i t + (D / σ i * X t + D * R t))) =
        T * (D * h + D / lam + D / σ i) + (D * lam * (∫ t in Ioo 0 T, Y i t) +
          (D / σ i * (∫ t in Ioo 0 T, X t) + D * ∫ t in Ioo 0 T, R t)) := by
    have e2 : ∫ t in Ioo 0 T, D * lam * Y i t = D * lam * ∫ t in Ioo 0 T, Y i t :=
      integral_const_mul _ _
    have e3 : ∫ t in Ioo 0 T, D / σ i * X t = D / σ i * ∫ t in Ioo 0 T, X t :=
      integral_const_mul _ _
    have e4 : ∫ t in Ioo 0 T, D * R t = D * ∫ t in Ioo 0 T, R t := integral_const_mul _ _
    rw [integral_add hE1 (hE2.fun_add (hE3.fun_add hE4)), integral_add hE2 (hE3.fun_add hE4),
      integral_add hE3 hE4, e2, e3, e4, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le hT.le, sub_zero]
  have hfinal : L ^ 2 * V * (K * ν) + (T * (D * h + D / lam + D / σ i) +
      (D * lam * (∫ t in Ioo 0 T, Y i t) +
        (D / σ i * (∫ t in Ioo 0 T, X t) + D * ∫ t in Ioo 0 T, R t))) ≤ δ := by
    have b1 : L ^ 2 * V * (K * ν) + T * (D * h) ≤ δ / 8 := by
      calc L ^ 2 * V * (K * ν) + T * (D * h) ≤ L ^ 2 * V * (K * ν) + T * (D * (K * ν)) := by gcongr
        _ = (T * D + L ^ 2 * V) * (K * ν) := by ring
        _ ≤ J * (δ / (8 * J)) := by
            gcongr
            rw [hJ]
            linarith
        _ = δ / 8 := by field_simp
    have b2 : T * (D / lam) = δ / 8 := by
      rw [hlam]
      field_simp
    have b3 : T * (D / σ i) + D / σ i * (∫ t in Ioo 0 T, X t) ≤ δ / 8 := by
      calc T * (D / σ i) + D / σ i * (∫ t in Ioo 0 T, X t) ≤ T * (D / σ i) + D / σ i * Q := by
            gcongr
        _ = D * (T + Q) / σ i := by ring
        _ ≤ δ / 8 := by
            rw [div_le_iff₀ hσ0']
            rw [div_le_iff₀ hδ] at hsQ
            have h1 : s * δ ≤ σ i * δ := by
              gcongr
              linarith [hsσ i]
            linarith
    have b4 : D * lam * (∫ t in Ioo 0 T, Y i t) ≤ δ / 8 := by
      calc D * lam * (∫ t in Ioo 0 T, Y i t) ≤ D * lam * (Q / n) := by gcongr
        _ = D * lam * Q / n := by ring
        _ ≤ δ / 8 := by
            rw [div_le_iff₀ hn0]
            rw [div_lt_iff₀ hδ] at hn
            linarith
    have b5 : D * (∫ t in Ioo 0 T, R t) ≤ δ / 8 := by
      calc D * (∫ t in Ioo 0 T, R t) ≤ D * (δ / (8 * D)) := by
            gcongr
            exact hRs.2
        _ = δ / 8 := by field_simp
    have b6 : T * (D * h + D / lam + D / σ i) = T * (D * h) + T * (D / lam) + T * (D / σ i) := by
      ring
    rw [b6]
    linarith
  subst hβ
  refine ⟨h, W, ?_, hhK, hWi, fun t ht => ⟨hWlow t ht, hWX t ht⟩, fun t ht => ?_⟩
  · refine le_trans ?_ hσh
    gcongr
    linarith [hsσ i]
  · have iW := intervalIntegrable_of_Ioo hWi ht
    have iF := (intervalIntegrable_wallFlux hE hN h ht).const_mul c
    have h1 : ∫ r in 0..t, (W r - c * wallFlux Ω h (ψ r) (u r)) =
        (∫ r in 0..t, W r) - c * ∫ r in 0..t, wallFlux Ω h (ψ r) (u r) := by
      refine (intervalIntegral.integral_sub iW iF).trans ?_
      congr 1
      exact intervalIntegral.integral_const_mul _ _
    rw [← h1]
    refine (hmain t ht).trans ?_
    rw [hrhs]
    exact hfinal

/-- The integral of a function between `0` and the end of the time interval is monotone. -/
theorem intervalIntegral_le_of_Ioo {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 T) volume)
    (hg : IntegrableOn g (Ioo 0 T) volume) (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), f t ≤ g t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ∫ r in 0..t, f r ≤ ∫ r in 0..t, g r := by
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_mono_ae (hf.mono_set hsub) (hg.mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub h)

/-- **One frozen shell forces convergence.** Let `c ≤ 0` or `1 ≤ c`. For every `ε > 0` there are
constants such that the following holds for all `s ≥ s₀`. If the shell between the heights `s ν` and
`(A s) ^ N ν` is almost frozen in the frame that moves with the velocity `c e`, where `e` is the
Euler velocity, and if `(A s) ^ N ν ≤ h₀`, then the no-slip flow stays `ε`-close to the Euler flow.
Nothing is assumed about the time derivative below the shell. -/
theorem IsEulerFlow.exists_frozen_shell_criterion (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (M : ℝ) {c : ℝ} (hc : c ≤ 0 ∨ 1 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A s₀ h₀ η : ℝ) (N : ℕ), 1 ≤ A ∧ 1 ≤ s₀ ∧ 0 < h₀ ∧ 0 < η ∧ 1 ≤ N ∧
      ∀ s, s₀ ≤ s → ∀ ν, 0 < ν → (A * s) ^ N * ν ≤ h₀ →
        ∀ (u : ℝ → Plane → Plane) (G : ℝ → Plane → Plane →L[ℝ] Plane) (φ q : ℝ → Plane → ℝ),
          IsNoSlipNavierStokes Ω T ν u₀ u G → IsSmoothNoSlipFlow Ω T ν u φ q →
            IsFrozenShell Ω T M c η (s * ν) ((A * s) ^ N * ν) ψ u →
              ∀ t ∈ Icc 0 T, ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤ ε := by
  obtain ⟨κ, hκ, hcrit⟩ := hE.exists_excess_gap_criterion hT hε
  have hTT : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  -- it is enough to bound the flux at a height in or below the shell
  have hdiss : ∀ (G : ℝ → Plane → Plane →L[ℝ] Plane) (ν : ℝ), 0 < ν → ∀ t ∈ Icc 0 T,
      0 ≤ ν * ∫ r in 0..t, ∫ x in Ω.carrier, frob (G r x) (G r x) := fun G ν hν t ht =>
    mul_nonneg hν.le (IsNoSlipNavierStokes.dissipation_nonneg ht.1)
  have hratio : ∀ s₀ s ν h : ℝ, 1 / κ ≤ s₀ → 0 < s₀ → s₀ ≤ s → 0 < ν → s * ν ≤ h → ν / h ≤ κ := by
    intro s₀ s ν h h1 h0 h2 hν h3
    have hs : 0 < s := h0.trans_le h2
    have h4 : 0 < h := lt_of_lt_of_le (by positivity) h3
    rw [div_le_iff₀ h4]
    have h5 : 1 ≤ κ * s := by
      rw [div_le_iff₀ hκ] at h1
      calc 1 ≤ s₀ * κ := h1
        _ ≤ s * κ := by gcongr
        _ = κ * s := mul_comm _ _
    calc ν = 1 * ν := (one_mul ν).symm
      _ ≤ κ * s * ν := by gcongr
      _ = κ * (s * ν) := by ring
      _ ≤ κ * h := by gcongr
  rcases hc with hc | hc
  · rcases hc.lt_or_eq with hc | rfl
    · -- the frame moves against the Euler flow
      have hc' : 0 < -c := by linarith
      obtain ⟨A, s₀, h₀, η, N, hA, hs₀, hh₀, hη, hN1, hlaw⟩ :=
        hE.exists_frozen_shell_law hT M c (mul_pos hc' hκ)
      refine ⟨A, max s₀ (1 / κ), min h₀ κ, η, N, hA, hs₀.trans (le_max_left _ _),
        lt_min hh₀ hκ, hη, hN1, fun s hs ν hν hsν u G φ q hN hS hfr => ?_⟩
      obtain ⟨h, W, h1, h2, hWi, hWb, hW⟩ := hlaw s ((le_max_left _ _).trans hs) ν hν
        (hsν.trans (min_le_left _ _)) u G φ q hN hS hfr
      have hs0 : 0 < s := by linarith [(le_max_left _ _).trans hs]
      refine hcrit ν hν u G hN h (lt_of_lt_of_le (by positivity) h1)
        (h2.trans (hsν.trans (min_le_right _ _)))
        (hratio _ s ν h (le_max_right _ _) (lt_of_lt_of_le (by linarith) (le_max_left _ _)) hs hν h1)
        fun t ht => ?_
      have h3 := (abs_le.mp (hW t ht)).2
      have h4 : 0 ≤ ∫ r in 0..t, W r := by
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_nonneg measurableSet_Ioo fun r hr => ?_
        exact (mul_nonneg hν.le (integral_nonneg fun _ => sq_nonneg _)).trans
          (hWb r ⟨hr.1, hr.2.trans_le ht.2⟩).1
      have h5 : -c * (∫ r in 0..t, wallFlux Ω h (ψ r) (u r)) ≤ -c * κ := by linarith
      have h6 := le_of_mul_le_mul_left h5 hc'
      linarith [hdiss G ν hν t ht]
    · -- the frame of the wall
      obtain ⟨W₀, h₁, hW₀, hh₁, -, hpt⟩ := exists_pointwise_bounds Ω hE.smooth_stream T
      obtain ⟨V, h₂, hV, hh₂, hvol⟩ := Ω.exists_strip_volume
      obtain ⟨L, hML, hL0⟩ : ∃ L : ℝ, M ≤ L ∧ 0 ≤ L :=
        ⟨max M 0, le_max_left _ _, le_max_right _ _⟩
      obtain ⟨b, hb1, hbκ⟩ : ∃ b : ℝ, 1 ≤ b ∧ 1 / κ ≤ b :=
        ⟨max 1 (1 / κ), le_max_left _ _, le_max_right _ _⟩
      have hb0 : 0 < b := by linarith
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * L * W₀ + 1 := ⟨_, rfl⟩
      have ha0 : 0 < a := by
        rw [ha]
        positivity
      obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = a * V * b * T / κ + 1 := ⟨_, rfl⟩
      have hμ0 : 0 < μ := by
        rw [hμ]
        positivity
      have hμκ : a * V * b * T ≤ μ * κ := by
        rw [hμ, add_mul, div_mul_cancel₀ _ hκ.ne']
        linarith
      obtain ⟨A, s₀, h₀, η, N, hA, hs₀, hh₀, hη, hN1, hlaw⟩ :=
        hE.exists_frozen_shell_law hT M 0 (by positivity : 0 < κ / (4 * a * μ))
      refine ⟨A, max s₀ b, min h₀ (min κ (min h₁ h₂)), η, N, hA, hs₀.trans (le_max_left _ _),
        lt_min hh₀ (lt_min hκ (lt_min hh₁ hh₂)), hη, hN1,
        fun s hs ν hν hsν u G φ q hN hS hfr => ?_⟩
      obtain ⟨h, W, h1, h2, hWi, hWb, hW⟩ := hlaw s ((le_max_left _ _).trans hs) ν hν
        (hsν.trans (min_le_left _ _)) u G φ q hN hS hfr
      have hbs : b * ν ≤ s * ν := by
        gcongr
        exact (le_max_right _ _).trans hs
      have hbK : b * ν ≤ (A * s) ^ N * ν := hbs.trans (h1.trans h2)
      have hbm := hbK.trans (hsν.trans (min_le_right _ _))
      have hbh₁ : b * ν ≤ h₁ := hbm.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hbh₂ : b * ν ≤ h₂ := hbm.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hcl := hS.classical
      refine hcrit ν hν u G hN (b * ν) (by positivity) (hbm.trans (min_le_left _ _))
        (hratio b b ν (b * ν) hbκ hb0 le_rfl hν le_rfl) fun t ht => ?_
      have hflux : ∀ᵐ r ∂(volume.restrict (Ioo 0 T)), wallFlux Ω (b * ν) (ψ r) (u r) ≤
          a * μ * W r + a * V * b / (4 * μ) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_
        have hrT := Ioo_subset_Icc_self hr
        have e1 : wallFlux Ω (b * ν) (ψ r) (u r) = wallFlux Ω (b * ν) (ψ r) (rotGrad (φ r)) :=
          setIntegral_congr_fun Ω.measurableSet_carrier fun x hx => by
            simp only [hS.velocity r hr x hx]
        have e2 := abs_wallFlux_le (h := b * ν) (W := W₀) (M := L)
          (contDiff_slice hE.smooth_stream r) (hE.boundary r hrT) (hcl.stream r hr) hν hμ0 hL0
          (fun x hx => (hpt _ (by positivity) hbh₁ r hrT (hE.boundary r hrT) x hx).1) fun x hx => by
            rw [← hS.velocity r hr x hx.1]
            exact (hfr.speed r hr x (strip_mono Ω hbK hx)).trans hML
        have e3 : ν * (∫ x in Ω.strip (b * ν), lap (φ r) x ^ 2) ≤ W r := by
          refine le_trans (mul_le_mul_of_nonneg_left ?_ hν.le) (hWb r hr).1
          simp only [zero_mul, sub_zero]
          exact setIntegral_mono_set (integrableOn_strip Ω
            ((contDiff_lap (hcl.stream r hr).smooth).continuous.pow 2) _)
            (Eventually.of_forall fun _ => sq_nonneg _) (strip_mono Ω hbs).eventuallyLE
        have e4 := hvol (b * ν) (by positivity) hbh₂
        rw [e1]
        calc wallFlux Ω (b * ν) (ψ r) (rotGrad (φ r))
            ≤ 2 * L * W₀ * (μ * (ν * ∫ x in Ω.strip (b * ν), lap (φ r) x ^ 2) +
                volume.real (Ω.strip (b * ν)) / (4 * μ * ν)) := (le_abs_self _).trans e2
          _ ≤ a * (μ * W r + V * (b * ν) / (4 * μ * ν)) := by
              gcongr
              rw [ha]
              linarith
          _ = _ := by field_simp
      have hFi : IntegrableOn (fun r => wallFlux Ω (b * ν) (ψ r) (u r)) (Ioo 0 T) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
          (intervalIntegrable_wallFlux hE hN _ hTT)
      have h3 := intervalIntegral_le_of_Ioo hFi
        ((hWi.const_mul (a * μ)).fun_add (integrableOn_const (by simp))) hflux ht
      have h4 : ∫ r in 0..t, (a * μ * W r + a * V * b / (4 * μ)) =
          a * μ * (∫ r in 0..t, W r) + t * (a * V * b / (4 * μ)) := by
        refine (intervalIntegral.integral_add ((intervalIntegrable_of_Ioo hWi ht).const_mul _)
          intervalIntegrable_const).trans ?_
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        congr 1
        exact intervalIntegral.integral_const_mul _ _
      have h5 : ∫ r in 0..t, W r ≤ κ / (4 * a * μ) := by
        have h6 := (abs_le.mp (hW t ht)).2
        rwa [zero_mul, sub_zero] at h6
      have h7 : a * μ * (∫ r in 0..t, W r) ≤ κ / 4 := by
        calc a * μ * (∫ r in 0..t, W r) ≤ a * μ * (κ / (4 * a * μ)) := by gcongr
          _ = κ / 4 := by field_simp
      have h8 : t * (a * V * b / (4 * μ)) ≤ κ / 4 := by
        calc t * (a * V * b / (4 * μ)) ≤ T * (a * V * b / (4 * μ)) := by
              gcongr
              exact ht.2
          _ = a * V * b * T / (4 * μ) := by ring
          _ ≤ κ / 4 := by
              rw [div_le_iff₀ (by positivity)]
              linarith
      rw [h4] at h3
      linarith [hdiss G ν hν t ht]
  · -- the frame moves at least as fast as the Euler flow
    have hβs : ContDiff ℝ ∞ fun z : ℝ × Plane => c * ψ z.1 z.2 :=
      contDiff_const.mul hE.smooth_stream
    obtain ⟨C, hC⟩ := exists_bound_continuous Ω
      (contDiff_lap_param (f := fun t y => c * ψ t y) hβs).continuous T
    obtain ⟨E, hE'⟩ : ∃ E : ℝ, E = ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2 := ⟨_, rfl⟩
    have hE0 : 0 ≤ E := by
      rw [hE']
      exact integral_nonneg fun _ => by positivity
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = κ / (2 * (E + 1)) := ⟨_, rfl⟩
    have hθ0 : 0 < θ := by
      rw [hθ]
      positivity
    have hθE : θ * (E / 2) ≤ κ / 4 := by
      rw [hθ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (1 + θ⁻¹) * (C ^ 2 * volume.real Ω.carrier) := ⟨_, rfl⟩
    have hP0 : 0 ≤ P := by
      rw [hP]
      positivity
    obtain ⟨A, s₀, h₀, η, N, hA, hs₀, hh₀, hη, hN1, hlaw⟩ :=
      hE.exists_frozen_shell_law hT M c (by positivity : 0 < κ / 4)
    refine ⟨A, max s₀ (1 / κ), min h₀ (min κ (κ / (4 * (P * T + 1)))), η, N, hA,
      hs₀.trans (le_max_left _ _), lt_min hh₀ (lt_min hκ (by positivity)), hη, hN1,
      fun s hs ν hν hsν u G φ q hN hS hfr => ?_⟩
    obtain ⟨h, W, h1, h2, hWi, hWb, hW⟩ := hlaw s ((le_max_left _ _).trans hs) ν hν
      (hsν.trans (min_le_left _ _)) u G φ q hN hS hfr
    have hs1 : 1 ≤ s := hs₀.trans ((le_max_left _ _).trans hs)
    have hs0 : 0 < s := by linarith
    have hcl := hS.classical
    refine hcrit ν hν u G hN h (lt_of_lt_of_le (by positivity) h1)
      (h2.trans (hsν.trans ((min_le_right _ _).trans (min_le_left _ _))))
      (hratio _ s ν h (le_max_right _ _) (lt_of_lt_of_le (by linarith) (le_max_left _ _)) hs hν h1)
      fun t ht => ?_
    have hνP : ν * P * T ≤ κ / 4 := by
      have h3 : ν ≤ κ / (4 * (P * T + 1)) := (le_mul_of_one_le_left hν.le hs1).trans
        (h1.trans (h2.trans (hsν.trans ((min_le_right _ _).trans (min_le_right _ _)))))
      rw [le_div_iff₀ (by positivity)] at h3
      linarith
    have hWle : ∀ᵐ r ∂(volume.restrict (Ioo 0 T)),
        W r ≤ (1 + θ) * ν * (∫ x in Ω.carrier, frob (G r x) (G r x)) + ν * P := by
      filter_upwards [ae_enstrophy_eq hN hcl, ae_restrict_mem measurableSet_Ioo] with r h3 hr
      have h4 := integral_lap_sub_sq_le Ω (f := fun y => c * ψ r y) (C := C)
        (hcl.stream r hr).smooth (contDiff_slice (f := fun t y => c * ψ t y) hβs r)
        (fun x hx => by
          rw [← Real.norm_eq_abs]
          exact hC r (Ioo_subset_Icc_self hr) x hx) hθ0
      rw [h3, ← hP] at h4
      calc W r ≤ ν * ∫ x in Ω.carrier, lap (fun y => φ r y - c * ψ r y) x ^ 2 := (hWb r hr).2
        _ ≤ ν * ((1 + θ) * (∫ x in Ω.carrier, frob (G r x) (G r x)) + P) :=
            mul_le_mul_of_nonneg_left h4 hν.le
        _ = _ := by ring
    have hdi : IntegrableOn (fun r => (1 + θ) * ν * ∫ x in Ω.carrier, frob (G r x) (G r x))
        (Ioo 0 T) volume := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
          (intervalIntegrable_dissipation hN hTT)).const_mul _
    have hPi : IntegrableOn (fun _ : ℝ => ν * P) (Ioo 0 T) volume := integrableOn_const (by simp)
    obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ν * ∫ r in 0..t, ∫ x in Ω.carrier, frob (G r x) (G r x) :=
      ⟨_, rfl⟩
    have h3 := intervalIntegral_le_of_Ioo hWi (hdi.fun_add hPi) hWle ht
    have h4 : ∫ r in 0..t, ((1 + θ) * ν * (∫ x in Ω.carrier, frob (G r x) (G r x)) + ν * P) =
        I + θ * I + t * (ν * P) := by
      rw [intervalIntegral.integral_add (intervalIntegrable_of_Ioo hdi ht) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        hI]
      ring
    have h5 := hN.energy t ht
    have h6 : 0 ≤ ∫ x in Ω.carrier, ‖u t x‖ ^ 2 := integral_nonneg fun _ => by positivity
    have h7 := hdiss G ν hν t ht
    have h8 : θ * I ≤ θ * (E / 2) := by
      gcongr
      rw [hI, hE']
      linarith
    have h9 : t * (ν * P) ≤ κ / 4 := by
      calc t * (ν * P) ≤ T * (ν * P) := by
            gcongr
            exact ht.2
        _ = ν * P * T := by ring
        _ ≤ κ / 4 := hνP
    have h10 : c * (∫ r in 0..t, wallFlux Ω h (ψ r) (u r)) ≤ κ + I := by
      have h11 := (abs_le.mp (hW t ht)).1
      rw [h4] at h3
      linarith
    rw [← hI] at h7 ⊢
    rcases le_total (∫ r in 0..t, wallFlux Ω h (ψ r) (u r)) 0 with h11 | h11
    · linarith
    · exact (le_mul_of_one_le_left h11 hc).trans h10

/-- **Bounded unsteadiness is enough.** For all `M`, `B` and `ε > 0` there are `K` and `ν₀` such that a
no-slip flow with viscosity `ν ≤ ν₀` stays `ε`-close to the Euler flow if, in the layer of thickness
`K ν`, its speed is at most `M` and its unsteadiness in the frame with velocity `c e` is at most `B`.
The bound `B` need not be small. -/
theorem IsEulerFlow.exists_bounded_unsteadiness_criterion (hE : IsEulerFlow Ω T u₀ ψ p)
    (hT : 0 < T) (M B : ℝ) {c : ℝ} (hc : c ≤ 0 ∨ 1 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ν₀ : ℝ, 0 < K ∧ 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ →
      ∀ (u : ℝ → Plane → Plane) (G : ℝ → Plane → Plane →L[ℝ] Plane) (φ q : ℝ → Plane → ℝ),
        IsNoSlipNavierStokes Ω T ν u₀ u G → IsSmoothNoSlipFlow Ω T ν u φ q →
          IsFrozenShell Ω T M c B 0 (K * ν) ψ u →
            ∀ t ∈ Icc 0 T, ∫ x in Ω.carrier, ‖u t x - rotGrad (ψ t) x‖ ^ 2 ≤ ε := by
  obtain ⟨A, s₀, h₀, η, N, hA, hs₀, hh₀, hη, hN1, hcrit⟩ :=
    hE.exists_frozen_shell_criterion hT M hc hε
  obtain ⟨m, hm⟩ := exists_nat_gt (max (B / η) 0)
  have hm0 : 0 < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hmB : B < m * η := by
    rw [← div_lt_iff₀ hη]
    exact (le_max_left _ _).trans_lt hm
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = shellScale A s₀ N := ⟨_, rfl⟩
  have hbs : ∀ j, (A * b j) ^ N = b (j + 1) := fun j => by rw [hb, shellScale]
  have hb0 : b 0 = s₀ := by rw [hb, shellScale]
  have hbpos : ∀ j, 0 < b j := fun j => by
    rw [hb]
    exact lt_of_lt_of_le one_pos (one_le_shellScale hA hs₀ N j)
  have hbm : Monotone b := by
    rw [hb]
    exact monotone_shellScale hA hs₀ (by omega)
  have hbmpos := hbpos m
  refine ⟨b m, h₀ / b m, hbmpos, by positivity, fun ν hν hνle u G φ q hN hS hfr => ?_⟩
  rw [le_div_iff₀ hbmpos] at hνle
  let U : ℕ → ℝ≥0∞ := fun j => frameUnsteadiness Ω T (b j * ν) (b (j + 1) * ν)
    (fun t x => c • rotGrad (ψ t) x) u
  have hsum : ∀ k, ∑ j ∈ Finset.range k, U j ≤ frameUnsteadiness Ω T (b 0 * ν) (b k * ν)
      (fun t x => c • rotGrad (ψ t) x) u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      refine le_trans ?_ (frameUnsteadiness_add_le (k := b k * ν) ?_ ?_ _ _)
      · gcongr
      · gcongr
        exact hbm (Nat.zero_le k)
      · gcongr
        exact hbm (Nat.le_succ k)
  have htot : ∑ j ∈ Finset.range m, U j ≤ ENNReal.ofReal B := by
    refine (hsum m).trans ((frameUnsteadiness_mono ?_ le_rfl _ _).trans hfr.frozen)
    have := hbpos 0
    positivity
  obtain ⟨j, hj, hU⟩ : ∃ j < m, U j ≤ ENNReal.ofReal η := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.card_nsmul_le_sum (Finset.range m) U (ENNReal.ofReal η)
      fun j hj => (hcon j (Finset.mem_range.mp hj)).le
    rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg m)] at h1
    exact absurd (h1.trans htot) (not_le.mpr
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hmB))
  have hjm : b (j + 1) * ν ≤ b m * ν := by
    gcongr
    exact hbm hj
  have hsj : s₀ ≤ b j := by
    rw [← hb0]
    exact hbm (Nat.zero_le j)
  refine hcrit (b j) hsj ν hν ?_ u G φ q hN hS ?_
  · rw [hbs]
    linarith
  · rw [hbs]
    exact ⟨fun t ht x hx => hfr.speed t ht x (strip_mono Ω hjm hx), hU⟩

section Family

variable {u : ℝ → ℝ → Plane → Plane} {G : ℝ → ℝ → Plane → Plane →L[ℝ] Plane}
  {φ q : ℝ → ℝ → Plane → ℝ}

/-- **Convergence from bounded unsteadiness.** Suppose that in the layers of thickness `K ν` the
speed and the space-time integral of `|∂ₜ u + c (e · ∇) u|` have bounds that do not depend on `K`,
for all small viscosities, where `c ≤ 0` or `1 ≤ c`. Then the no-slip flows converge to the Euler
flow. For `c = 0` this concerns the time derivative of the velocity at fixed points. -/
theorem convergesToEuler_of_bounded_unsteadiness (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν))
    (hS : ∀ ν > 0, IsSmoothNoSlipFlow Ω T ν (u ν) (φ ν) (q ν)) {M B c : ℝ} (hc : c ≤ 0 ∨ 1 ≤ c)
    (hB : ∀ K > 0, ∀ᶠ ν in 𝓝[>] (0 : ℝ), IsFrozenShell Ω T M c B 0 (K * ν) ψ (u ν)) :
    ConvergesToEuler Ω T u fun t => rotGrad (ψ t) := by
  rw [convergesToEuler_iff_forall]
  intro ε hε
  obtain ⟨K, ν₀, hK, hν₀, hcrit⟩ := hE.exists_bounded_unsteadiness_criterion hT M B hc hε
  filter_upwards [hB K hK, Ioc_mem_nhdsGT hν₀] with ν h1 h2
  exact hcrit ν h2.1 h2.2 (u ν) (G ν) (φ ν) (q ν) (hN ν h2.1) (hS ν h2.1) h1

/-- **Failure needs unsteadiness at every height.** Let the speed be bounded near the wall and let
convergence fail. Then for `c ≤ 0` and for `1 ≤ c` there is a sequence of viscosities that tends to
zero along which every shell between `s ν` and `(A s) ^ N ν`, with `s ≥ s₀` and `(A s) ^ N ν ≤ h₀`,
has unsteadiness larger than a fixed `η > 0` in the frame that moves with the velocity `c e`. -/
theorem exists_unsteady_shells_of_not_convergesToEuler (hE : IsEulerFlow Ω T u₀ ψ p) (hT : 0 < T)
    (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν))
    (hS : ∀ ν > 0, IsSmoothNoSlipFlow Ω T ν (u ν) (φ ν) (q ν)) {M h₁ : ℝ} (hh₁ : 0 < h₁)
    (hM : ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.strip h₁, ‖u ν t x‖ ≤ M)
    (hfail : ¬ ConvergesToEuler Ω T u fun t => rotGrad (ψ t)) {c : ℝ} (hc : c ≤ 0 ∨ 1 ≤ c) :
    ∃ (A s₀ h₀ η : ℝ) (N : ℕ), 1 ≤ A ∧ 1 ≤ s₀ ∧ 0 < h₀ ∧ 0 < η ∧ 1 ≤ N ∧
      ∃ᶠ ν in 𝓝[>] (0 : ℝ), ∀ s, s₀ ≤ s → (A * s) ^ N * ν ≤ h₀ →
        ENNReal.ofReal η < frameUnsteadiness Ω T (s * ν) ((A * s) ^ N * ν)
          (fun t x => c • rotGrad (ψ t) x) (u ν) := by
  rw [convergesToEuler_iff_forall] at hfail
  push Not at hfail
  obtain ⟨ε, hε, hfreq⟩ := hfail
  obtain ⟨A, s₀, h₀, η, N, hA, hs₀, hh₀, hη, hN1, hcrit⟩ :=
    hE.exists_frozen_shell_criterion hT M hc hε
  refine ⟨A, s₀, min h₀ h₁, η, N, hA, hs₀, lt_min hh₀ hh₁, hη, hN1, ?_⟩
  refine (hfreq.and_eventually (hM.and self_mem_nhdsWithin)).mono ?_
  rintro ν ⟨⟨t, ht, hgap⟩, h1, h2⟩ s hs hsν
  by_contra hcon
  have hν : 0 < ν := h2
  refine absurd (hcrit s hs ν hν (hsν.trans (min_le_left _ _)) (u ν) (G ν) (φ ν) (q ν) (hN ν hν)
    (hS ν hν) ⟨fun t ht x hx => ?_, not_lt.mp hcon⟩ t ht) (not_le.mpr hgap)
  exact h1 t ht x (strip_mono Ω (hsν.trans (min_le_right _ _)) hx)

/-- **Failure needs unbounded unsteadiness.** If the speed is bounded near the wall and convergence
fails, then the space-time integral of `|∂ₜ u + c (e · ∇) u|` over the layers of thickness `K ν` is
unbounded, for `c ≤ 0` and for `1 ≤ c`. -/
theorem exists_unbounded_unsteadiness_of_not_convergesToEuler (hE : IsEulerFlow Ω T u₀ ψ p)
    (hT : 0 < T) (hN : ∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν))
    (hS : ∀ ν > 0, IsSmoothNoSlipFlow Ω T ν (u ν) (φ ν) (q ν)) {M : ℝ}
    (hM : ∀ K > 0, ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω.strip (K * ν), ‖u ν t x‖ ≤ M)
    (hfail : ¬ ConvergesToEuler Ω T u fun t => rotGrad (ψ t)) {c : ℝ} (hc : c ≤ 0 ∨ 1 ≤ c)
    (B : ℝ) : ∃ K > 0, ∃ᶠ ν in 𝓝[>] (0 : ℝ), ENNReal.ofReal B <
      frameUnsteadiness Ω T 0 (K * ν) (fun t x => c • rotGrad (ψ t) x) (u ν) := by
  rw [convergesToEuler_iff_forall] at hfail
  push Not at hfail
  obtain ⟨ε, hε, hfreq⟩ := hfail
  obtain ⟨K, ν₀, hK, hν₀, hcrit⟩ := hE.exists_bounded_unsteadiness_criterion hT M B hc hε
  refine ⟨K, hK, (hfreq.and_eventually ((hM K hK).and (Ioc_mem_nhdsGT hν₀))).mono ?_⟩
  rintro ν ⟨⟨t, ht, hgap⟩, h1, h3⟩
  by_contra hcon
  exact absurd (hcrit ν h3.1 h3.2 (u ν) (G ν) (φ ν) (q ν) (hN ν h3.1) (hS ν h3.1)
    ⟨h1, not_lt.mp hcon⟩ t ht) (not_le.mpr hgap)

end Family

end TruthMines.NoSlipInviscidLimit
