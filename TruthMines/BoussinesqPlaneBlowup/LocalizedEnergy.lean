import TruthMines.BoussinesqPlaneBlowup.Flux
import TruthMines.BoussinesqPlaneBlowup.EnergyIdentity

/-!
# Growth rate of the localized energy of the difference of two solutions
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ t : ℝ} {u v f : ℝ → Plane → Plane} {θ p φ q g : ℝ → Plane → ℝ}

theorem energyDensity_nonneg (t : ℝ) (x : Plane) : 0 ≤ energyDensity u v θ φ t x := by
  unfold energyDensity; positivity

theorem norm_sub_sq_le_energyDensity (t : ℝ) (x : Plane) :
    ‖u t x - v t x‖ ^ 2 ≤ energyDensity u v θ φ t x := by
  unfold energyDensity; nlinarith [sq_nonneg (θ t x - φ t x)]

theorem continuous_energyDensity (h₁ : IsApproximateSolution τ u θ p f g)
    (h₂ : IsRegularSolution τ v φ q) (ht : t ∈ Icc 0 τ) :
    Continuous (energyDensity u v θ φ t) := by
  have hs : ∀ {F : Type} [TopologicalSpace F] {f : ℝ → Plane → F},
      ContinuousOn (Function.uncurry f) (Icc 0 τ ×ˢ univ) → Continuous (f t) := fun hf =>
    hf.comp_continuous (Continuous.prodMk_right t) fun x => ⟨ht, mem_univ x⟩
  exact (((hs h₁.continuousOn_u).sub (hs h₂.continuousOn_u)).norm.pow 2).add
    (((hs h₁.continuousOn_θ).sub (hs h₂.continuousOn_θ)).pow 2)

/-- The energy of the difference is finite, uniformly in time. -/
theorem exists_energy_bound (h₁ : IsApproximateSolution τ u θ p f g)
    (h₂ : IsRegularSolution τ v φ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 τ, Integrable (energyDensity u v θ φ t) ∧
      ∫ x, energyDensity u v θ φ t x ≤ M := by
  obtain ⟨C₁, hC₁⟩ := h₁.energy
  obtain ⟨C₂, hC₂⟩ := h₂.energy
  refine ⟨|2 * C₁ + 2 * C₂ + (2 * C₁ + 2 * C₂)|, abs_nonneg _, fun t ht => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hC₁ t ht
  obtain ⟨b1, b2, b3, b4⟩ := hC₂ t ht
  have hg : Integrable fun x => (2 * ‖u t x‖ ^ 2 + 2 * ‖v t x‖ ^ 2) +
      (2 * θ t x ^ 2 + 2 * φ t x ^ 2) :=
    ((a1.const_mul 2).add (b1.const_mul 2)).add ((a2.const_mul 2).add (b2.const_mul 2))
  have hle : ∀ x, energyDensity u v θ φ t x ≤ (2 * ‖u t x‖ ^ 2 + 2 * ‖v t x‖ ^ 2) +
      (2 * θ t x ^ 2 + 2 * φ t x ^ 2) := by
    intro x
    have h1 : ‖u t x - v t x‖ ^ 2 ≤ (‖u t x‖ + ‖v t x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    unfold energyDensity
    nlinarith [sq_nonneg (‖u t x‖ - ‖v t x‖), sq_nonneg (θ t x + φ t x)]
  have hint : Integrable (energyDensity u v θ φ t) :=
    hg.mono' (continuous_energyDensity h₁ h₂ ht).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (energyDensity_nonneg t x)]; exact hle x)
  refine ⟨hint, (integral_mono hint hg hle).trans (le_trans ?_ (le_abs_self _))⟩
  have i1 : Integrable fun x => 2 * ‖u t x‖ ^ 2 + 2 * ‖v t x‖ ^ 2 :=
    (a1.const_mul 2).add (b1.const_mul 2)
  have i2 : Integrable fun x => 2 * θ t x ^ 2 + 2 * φ t x ^ 2 :=
    (a2.const_mul 2).add (b2.const_mul 2)
  rw [integral_add i1 i2, integral_add (a1.const_mul 2) (b1.const_mul 2),
    integral_add (a2.const_mul 2) (b2.const_mul 2)]
  simp only [integral_const_mul]
  linarith

/-- The pressure gradient of the difference is square integrable, uniformly in time. -/
theorem exists_pressure_bound (h₁ : IsApproximateSolution τ u θ p f g)
    (h₂ : IsRegularSolution τ v φ q) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ t ∈ Ioo 0 τ,
      Integrable (fun x => ‖fderiv ℝ (fun y => p t y - q t y) x‖ ^ 2) ∧
      ∫ x, ‖fderiv ℝ (fun y => p t y - q t y) x‖ ^ 2 ≤ P := by
  obtain ⟨C₁, hC₁⟩ := h₁.pressure
  obtain ⟨C₂, hC₂⟩ := h₂.pressure
  refine ⟨|2 * C₁ + 2 * C₂|, abs_nonneg _, fun t ht => ?_⟩
  obtain ⟨a1, a2⟩ := hC₁ t ht
  obtain ⟨b1, b2⟩ := hC₂ t ht
  have hp := h₁.contDiff_p t ht
  have hq := h₂.contDiff_p t ht
  have hg : Integrable fun x => 2 * ‖fderiv ℝ (p t) x‖ ^ 2 + 2 * ‖fderiv ℝ (q t) x‖ ^ 2 :=
    (a1.const_mul 2).add (b1.const_mul 2)
  have hle : ∀ x, ‖fderiv ℝ (fun y => p t y - q t y) x‖ ^ 2 ≤
      2 * ‖fderiv ℝ (p t) x‖ ^ 2 + 2 * ‖fderiv ℝ (q t) x‖ ^ 2 := by
    intro x
    have h : HasFDerivAt (fun y => p t y - q t y) (fderiv ℝ (p t) x - fderiv ℝ (q t) x) x :=
      (hp.differentiable one_ne_zero x).hasFDerivAt.sub (hq.differentiable one_ne_zero x).hasFDerivAt
    rw [h.fderiv]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (fderiv ℝ (p t) x) (fderiv ℝ (q t) x)) 2
    nlinarith [sq_nonneg (‖fderiv ℝ (p t) x‖ - ‖fderiv ℝ (q t) x‖)]
  have hint : Integrable (fun x => ‖fderiv ℝ (fun y => p t y - q t y) x‖ ^ 2) :=
    hg.mono' (((hp.sub hq).continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hle x)
  refine ⟨hint, (integral_mono hint hg hle).trans (le_trans ?_ (le_abs_self _))⟩
  rw [integral_add (a1.const_mul 2) (b1.const_mul 2)]
  simp only [integral_const_mul]
  linarith

/-- The energy localized at scale `R` grows at rate at most `2 + 3 L`, up to the residual and to
fluxes through one annulus. -/
theorem localized_rate_le (h₁ : IsApproximateSolution τ u θ p f g)
    (h₂ : IsRegularSolution τ v φ q)
    (ht : t ∈ Ioo 0 τ) {L U C₀ R l P M ρ : ℝ} (hL : 0 ≤ L)
    (hLv : ∀ x, ‖fderiv ℝ (v t) x‖ ≤ L) (hLφ : ∀ x, ‖fderiv ℝ (φ t) x‖ ≤ L)
    (hU : ∀ x, ‖u t x‖ ≤ U) (hC₀ : 0 < C₀)
    (hcut : ∀ R : ℝ, 0 < R → ∀ x, ‖fderiv ℝ (cutoff R) x‖ ≤ C₀ / R) (hR : 0 < R) (hl : 0 < l)
    (hPi : Integrable fun x => ‖fderiv ℝ (fun y => p t y - q t y) x‖ ^ 2)
    (hP : ∫ x, ‖fderiv ℝ (fun y => p t y - q t y) x‖ ^ 2 ≤ P)
    (hei : Integrable (energyDensity u v θ φ t)) (hM : ∫ x, energyDensity u v θ φ t x ≤ M)
    (hri : Integrable (residualDensity f g t)) (hr : ∫ x, residualDensity f g t x ≤ ρ) :
    ∫ x, cutoff R x * deriv (fun s => energyDensity u v θ φ s x) t ≤
      (2 + 3 * L) * (∫ x, cutoff R x * energyDensity u v θ φ t x) + ρ +
        (2 * C₀ * (64 * l * P + l⁻¹ * ∫ x in annulus R, ‖u t x - v t x‖ ^ 2) + C₀ * U / R * M) := by
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0)
  have hut := contDiff_slice h₁.contDiffOn_u ht
  have hvt := contDiff_slice h₂.contDiffOn_u ht
  have hw : ContDiff ℝ 1 fun x => u t x - v t x := hut.sub hvt
  have hdiv : ∀ x, divergence (fun y => u t y - v t y) x = 0 := fun x => by
    rw [divergence_sub (hut.differentiable one_ne_zero) (hvt.differentiable one_ne_zero),
      h₁.div_free t ht x, h₂.div_free t ht x, sub_zero]
  have hp := h₁.contDiff_p t ht
  have hq := h₂.contDiff_p t ht
  have hπ : ContDiff ℝ 1 fun y => p t y - q t y := hp.sub hq
  have hDπ : ∀ x y, fderiv ℝ (fun y => p t y - q t y) x y =
      fderiv ℝ (p t) x y - fderiv ℝ (q t) x y := fun x y => by
    have h : HasFDerivAt (fun y => p t y - q t y) (fderiv ℝ (p t) x - fderiv ℝ (q t) x) x :=
      (hp.differentiable one_ne_zero x).hasFDerivAt.sub (hq.differentiable one_ne_zero x).hasFDerivAt
    rw [h.fderiv, sub_apply]
  have he : ContDiff ℝ 1 (energyDensity u v θ φ t) :=
    contDiff_slice (contDiffOn_energyDensity h₁ h₂) ht
  have hpt : ∀ x, deriv (fun s => energyDensity u v θ φ s x) t ≤
      (2 + 3 * L) * energyDensity u v θ φ t x + residualDensity f g t x
        - 2 * fderiv ℝ (fun y => p t y - q t y) x (u t x - v t x)
        - fderiv ℝ (energyDensity u v θ φ t) x (u t x) := by
    intro x
    have h := energy_pointwise h₁ h₂ ht x
    set w := u t x - v t x
    set η := θ t x - φ t x
    have hE : energyDensity u v θ φ t x = ‖w‖ ^ 2 + η ^ 2 := rfl
    have a : |w 1| ≤ ‖w‖ := PiLp.norm_apply_le w 1
    have b : |⟪w, fderiv ℝ (v t) x w⟫| ≤ L * ‖w‖ ^ 2 := by
      calc _ ≤ ‖w‖ * ‖fderiv ℝ (v t) x w‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖w‖ * (L * ‖w‖) := by
            gcongr; exact ((fderiv ℝ (v t) x).le_opNorm w).trans (by gcongr; exact hLv x)
        _ = _ := by ring
    have c : |fderiv ℝ (φ t) x w| ≤ L * ‖w‖ :=
      ((fderiv ℝ (φ t) x).le_opNorm w).trans (by gcongr; exact hLφ x)
    have a' : η * w 1 ≤ |η| * ‖w‖ := by
      calc η * w 1 ≤ |η * w 1| := le_abs_self _
        _ = |η| * |w 1| := abs_mul _ _
        _ ≤ _ := by gcongr
    have c' : -(η * fderiv ℝ (φ t) x w) ≤ |η| * (L * ‖w‖) := by
      calc -(η * fderiv ℝ (φ t) x w) ≤ |η * fderiv ℝ (φ t) x w| := neg_le_abs _
        _ = |η| * |fderiv ℝ (φ t) x w| := abs_mul _ _
        _ ≤ _ := by gcongr
    have d : 2 * (|η| * ‖w‖) ≤ η ^ 2 + ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg (|η| - ‖w‖), sq_abs η]
    have d' : L * (2 * (|η| * ‖w‖)) ≤ L * (η ^ 2 + ‖w‖ ^ 2) := by gcongr
    have b' := (abs_le.mp b).1
    have r1 : 2 * ⟪w, f t x⟫ ≤ ‖w‖ ^ 2 + ‖f t x‖ ^ 2 := by
      nlinarith [real_inner_le_norm w (f t x), sq_nonneg (‖w‖ - ‖f t x‖)]
    have r2 : 2 * (η * g t x) ≤ η ^ 2 + g t x ^ 2 := by nlinarith [sq_nonneg (η - g t x)]
    rw [hDπ, hE]
    unfold residualDensity
    nlinarith [mul_nonneg hL (sq_nonneg η), mul_nonneg hL (sq_nonneg ‖w‖)]
  have hχ := contDiff_cutoff R
  have hχs := hasCompactSupport_cutoff hR
  have i0 := (hasDerivAt_integral_mul hχ.continuous hχs (contDiffOn_energyDensity h₁ h₂) ht).1
  have i1 : Integrable fun x => cutoff R x * energyDensity u v θ φ t x :=
    (hχ.continuous.mul he.continuous).integrable_of_hasCompactSupport hχs.mul_right
  have i2 : Integrable fun x =>
      cutoff R x * fderiv ℝ (fun y => p t y - q t y) x (u t x - v t x) :=
    (hχ.continuous.mul ((hπ.continuous_fderiv one_ne_zero).clm_apply
      hw.continuous)).integrable_of_hasCompactSupport hχs.mul_right
  have ir : Integrable fun x => cutoff R x * residualDensity f g t x :=
    hri.bdd_mul hχ.continuous.aestronglyMeasurable (c := 1) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (cutoff_nonneg R x)]; exact cutoff_le_one R x)
  have irle : ∫ x, cutoff R x * residualDensity f g t x ≤ ρ := by
    refine (integral_mono ir hri fun x => ?_).trans hr
    exact mul_le_of_le_one_left (by unfold residualDensity; positivity) (cutoff_le_one R x)
  have i3 : Integrable fun x => cutoff R x * fderiv ℝ (energyDensity u v θ φ t) x (u t x) :=
    (hχ.continuous.mul ((he.continuous_fderiv one_ne_zero).clm_apply
      hut.continuous)).integrable_of_hasCompactSupport hχs.mul_right
  have hstep : ∫ x, cutoff R x * deriv (fun s => energyDensity u v θ φ s x) t ≤
      ∫ x, ((2 + 3 * L) * (cutoff R x * energyDensity u v θ φ t x)
        + cutoff R x * residualDensity f g t x
        - 2 * (cutoff R x * fderiv ℝ (fun y => p t y - q t y) x (u t x - v t x))
        - cutoff R x * fderiv ℝ (energyDensity u v θ φ t) x (u t x)) := by
    refine integral_mono i0 ((((i1.const_mul _).add ir).sub (i2.const_mul 2)).sub i3) fun x => ?_
    have := mul_le_mul_of_nonneg_left (hpt x) (cutoff_nonneg R x)
    dsimp only
    linarith
  have j0 : Integrable fun x => (2 + 3 * L) * (cutoff R x * energyDensity u v θ φ t x) :=
    i1.const_mul _
  have j1 : Integrable fun x => (2 + 3 * L) * (cutoff R x * energyDensity u v θ φ t x)
      + cutoff R x * residualDensity f g t x := j0.add ir
  have j2 : Integrable fun x =>
      2 * (cutoff R x * fderiv ℝ (fun y => p t y - q t y) x (u t x - v t x)) := i2.const_mul 2
  have j3 : Integrable fun x => (2 + 3 * L) * (cutoff R x * energyDensity u v θ φ t x)
      + cutoff R x * residualDensity f g t x
      - 2 * (cutoff R x * fderiv ℝ (fun y => p t y - q t y) x (u t x - v t x)) := j1.sub j2
  rw [integral_sub j3 i3, integral_sub j1 j2, integral_add j0 ir, integral_const_mul, integral_const_mul,
    integral_cutoff_mul_fderiv hχ hχs he hut (h₁.div_free t ht)] at hstep
  have f1 := pressure_flux_le hπ hPi hw hdiv hC₀ hcut hR hl
  have f2 := convective_flux_le hei (energyDensity_nonneg t) hU hC₀ hcut hR
  have g1 := (abs_le.mp f1).1
  have g2 := (abs_le.mp f2).2
  have g3 : C₀ * U / R * ∫ x, energyDensity u v θ φ t x ≤ C₀ * U / R * M := by gcongr
  have g4 : C₀ * (64 * l * (∫ x, ‖fderiv ℝ (fun y => p t y - q t y) x‖ ^ 2) +
      l⁻¹ * ∫ x in annulus R, ‖u t x - v t x‖ ^ 2) ≤
      C₀ * (64 * l * P + l⁻¹ * ∫ x in annulus R, ‖u t x - v t x‖ ^ 2) := by gcongr
  linarith

end TruthMines.BoussinesqPlaneBlowup
