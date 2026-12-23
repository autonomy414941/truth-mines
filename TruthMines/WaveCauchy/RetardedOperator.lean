import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.WaveCauchy.RetardedPotential
import TruthMines.WaveCauchy.SmoothFixedPoint

/-!
# The retarded potential as a bounded operator

On the space of bounded continuous functions on space-time, with time clamped to `[0, S]`, the
retarded potential with the weight `exp (-λ (t - σ))` is a bounded operator of norm at most
`λ⁻²`. It commutes with translations in space.
-/

open MeasureTheory Set Filter TruthMines.Core.OrthogonalHaar TruthMines.WaveComparison
open scoped BoundedContinuousFunction Topology

namespace TruthMines.WaveCauchy

/-- Bounded continuous functions on space-time. -/
abbrev BX := (ℝ × E3) →ᵇ ℝ

/-- Time clamped to `[0, S]`. -/
noncomputable def clamp (S t : ℝ) : ℝ := max 0 (min t S)

theorem clamp_nonneg (S t : ℝ) : 0 ≤ clamp S t := le_max_left _ _

theorem clamp_le {S : ℝ} (hS : 0 ≤ S) (t : ℝ) : clamp S t ≤ S := max_le hS (min_le_right _ _)

theorem clamp_of_mem {S t : ℝ} (ht : t ∈ Icc 0 S) : clamp S t = t := by
  rw [clamp, min_eq_left ht.2, max_eq_right ht.1]

theorem continuous_clamp (S : ℝ) : Continuous (clamp S) :=
  continuous_const.max (continuous_id.min continuous_const)

section Operator

/-- The kernel of the retarded potential with an exponential weight. -/
noncomputable def wKer (lam : ℝ) (g : ℝ × E3 → ℝ) (σ : ℝ) (z : ℝ × E3) : ℝ :=
  Real.exp (-lam * z.1) * retKer₀ g σ z

theorem continuous_wKer (lam : ℝ) {g : ℝ × E3 → ℝ} (hg : Continuous g) :
    Continuous (Function.uncurry (wKer lam g)) :=
  (Real.continuous_exp.comp (f := fun q : ℝ × (ℝ × E3) => -lam * q.2.1) (by fun_prop)).mul
    (continuous_retKer₀ hg)

theorem integrable_ker₀ {g : ℝ × E3 → ℝ} (hg : Continuous g) (σ : ℝ) (z : ℝ × E3) :
    Integrable (ker₀ g σ z) (orthHaar 3) :=
  integrable_of_continuous ((continuous_fix (continuous_ker₀ hg) σ).uncurry_left z)

theorem abs_retKer₀_le {g : ℝ × E3 → ℝ} {C : ℝ} (hC : ∀ z, |g z| ≤ C) (σ : ℝ) {z : ℝ × E3}
    (hz : 0 ≤ z.1) : |retKer₀ g σ z| ≤ z.1 * C := by
  have h := norm_integral_le_of_norm_le_const (μ := orthHaar 3) (f := ker₀ g σ z) (C := z.1 * C)
    (Eventually.of_forall fun e => by
      rw [Real.norm_eq_abs, ker₀, abs_mul, abs_of_nonneg hz]
      exact mul_le_mul_of_nonneg_left (hC _) hz)
  rw [retKer₀]
  simpa using h

/-- The total mass of the weighted kernel. -/
theorem integral_weight {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    ∫ σ in (0 : ℝ)..c, Real.exp (-lam * (c - σ)) * (c - σ)
      = 1 / lam ^ 2 - (c / lam + 1 / lam ^ 2) * Real.exp (-lam * c) := by
  have hder : ∀ σ ∈ uIcc 0 c, HasDerivAt
      (fun σ => ((c - σ) / lam + 1 / lam ^ 2) * Real.exp (-lam * (c - σ)))
      (Real.exp (-lam * (c - σ)) * (c - σ)) σ := by
    intro σ _
    have h1 : HasDerivAt (fun σ : ℝ => c - σ) (-1) σ := by
      simpa using (hasDerivAt_id σ).const_sub c
    have h2 := ((h1.div_const lam).add_const (1 / lam ^ 2)).mul ((h1.const_mul (-lam)).exp)
    refine h2.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Continuous.mul (by fun_prop) (by fun_prop)).intervalIntegrable _ _)]
  simp

theorem abs_coneInt_wKer_le {lam : ℝ} (hlam : 0 < lam) {g : ℝ × E3 → ℝ} {C : ℝ}
    (hC : ∀ z, |g z| ≤ C) {c : ℝ} (hc : 0 ≤ c) (x : E3) :
    |coneInt (wKer lam g) (c, x)| ≤ C / lam ^ 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hb : ‖coneInt (wKer lam g) (c, x)‖
      ≤ ∫ σ in (0 : ℝ)..c, C * (Real.exp (-lam * (c - σ)) * (c - σ)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hc (Eventually.of_forall fun σ hσ => ?_)
      ((Continuous.mul (by fun_prop) (Continuous.mul (by fun_prop)
        (by fun_prop))).intervalIntegrable _ _)
    have h1 := abs_retKer₀_le hC σ (z := (c - σ, x)) (sub_nonneg.2 hσ.2)
    rw [Real.norm_eq_abs, wKer, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-lam * (c - σ)) * |retKer₀ g σ (c - σ, x)|
        ≤ Real.exp (-lam * (c - σ)) * ((c - σ) * C) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = C * (Real.exp (-lam * (c - σ)) * (c - σ)) := by ring
  rw [intervalIntegral.integral_const_mul, integral_weight hlam] at hb
  have h2 : 0 ≤ (c / lam + 1 / lam ^ 2) * Real.exp (-lam * c) := by positivity
  calc |coneInt (wKer lam g) (c, x)| ≤ _ := hb
    _ ≤ C * (1 / lam ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hC0
    _ = C / lam ^ 2 := by ring

theorem retKer₀_add {f g : ℝ × E3 → ℝ} (hf : Continuous f) (hg : Continuous g) (σ : ℝ)
    (z : ℝ × E3) : retKer₀ (fun w => f w + g w) σ z = retKer₀ f σ z + retKer₀ g σ z := by
  rw [retKer₀, retKer₀, retKer₀, ← integral_add (integrable_ker₀ hf σ z) (integrable_ker₀ hg σ z)]
  exact integral_congr_ae (Eventually.of_forall fun e => mul_add _ _ _)

theorem retKer₀_smul (a : ℝ) (g : ℝ × E3 → ℝ) (σ : ℝ) (z : ℝ × E3) :
    retKer₀ (fun w => a * g w) σ z = a * retKer₀ g σ z := by
  rw [retKer₀, retKer₀, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun e => mul_left_comm _ _ _)

theorem intervalIntegrable_wKer (lam : ℝ) {g : ℝ × E3 → ℝ} (hg : Continuous g) (z : ℝ × E3) :
    IntervalIntegrable (fun σ => wKer lam g σ (z.1 - σ, z.2)) volume 0 z.1 :=
  ((continuous_shift (continuous_wKer lam hg)).uncurry_left z).intervalIntegrable _ _

theorem coneInt_wKer_add (lam : ℝ) {f g : ℝ × E3 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (z : ℝ × E3) : coneInt (wKer lam fun w => f w + g w) z
      = coneInt (wKer lam f) z + coneInt (wKer lam g) z := by
  rw [coneInt, coneInt, coneInt, ← intervalIntegral.integral_add (intervalIntegrable_wKer lam hf z)
    (intervalIntegrable_wKer lam hg z)]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  simp only [wKer, retKer₀_add hf hg, mul_add]

theorem coneInt_wKer_smul (lam a : ℝ) (g : ℝ × E3 → ℝ) (z : ℝ × E3) :
    coneInt (wKer lam fun w => a * g w) z = a * coneInt (wKer lam g) z := by
  rw [coneInt, coneInt, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  simp only [wKer, retKer₀_smul]
  ring

/-- The weighted retarded potential with clamped time, as a bounded continuous function. -/
noncomputable def retBX {lam : ℝ} (hlam : 0 < lam) (S : ℝ) (g : BX) : BX :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : ℝ × E3 => coneInt (wKer lam g) (clamp S z.1, z.2))
    ((continuous_coneInt (continuous_wKer lam g.continuous)).comp
      (((continuous_clamp S).comp continuous_fst).prodMk continuous_snd))
    (‖g‖ / lam ^ 2)
    (fun z => abs_coneInt_wKer_le hlam (fun w => g.norm_coe_le_norm w) (clamp_nonneg S z.1) z.2)

theorem norm_retBX_le {lam : ℝ} (hlam : 0 < lam) (S : ℝ) (g : BX) :
    ‖retBX hlam S g‖ ≤ 1 / lam ^ 2 * ‖g‖ :=
  (BoundedContinuousFunction.norm_le (by positivity)).2 fun z =>
    (abs_coneInt_wKer_le hlam (fun w => g.norm_coe_le_norm w) (clamp_nonneg S z.1) z.2).trans_eq
      (by ring)

/-- The weighted retarded potential with clamped time, as a bounded operator. -/
noncomputable def retOp {lam : ℝ} (hlam : 0 < lam) (S : ℝ) : BX →L[ℝ] BX :=
  LinearMap.mkContinuous
    { toFun := retBX hlam S
      map_add' := fun f g => BoundedContinuousFunction.ext fun _ =>
        coneInt_wKer_add lam f.continuous g.continuous _
      map_smul' := fun a g => BoundedContinuousFunction.ext fun _ => coneInt_wKer_smul lam a g _ }
    (1 / lam ^ 2) (norm_retBX_le hlam S)

theorem retOp_apply {lam : ℝ} (hlam : 0 < lam) (S : ℝ) (g : BX) (z : ℝ × E3) :
    retOp hlam S g z = coneInt (wKer lam g) (clamp S z.1, z.2) := rfl

theorem norm_retOp_le {lam : ℝ} (hlam : 0 < lam) (S : ℝ) (g : BX) :
    ‖retOp hlam S g‖ ≤ ‖g‖ / lam ^ 2 :=
  (norm_retBX_le hlam S g).trans_eq (by ring)

/-- Translation in space on bounded functions on space-time. -/
noncomputable def shift (h : E3) (g : BX) : BX :=
  g.compContinuous ⟨fun z => (z.1, z.2 + h), by fun_prop⟩

@[simp]
theorem shift_apply (h : E3) (g : BX) (z : ℝ × E3) : shift h g z = g (z.1, z.2 + h) := rfl

/-- The retarded potential commutes with translations in space. -/
theorem retOp_shift {lam : ℝ} (hlam : 0 < lam) (S : ℝ) (h : E3) (g : BX) :
    retOp hlam S (shift h g) = shift h (retOp hlam S g) := by
  refine BoundedContinuousFunction.ext fun z => ?_
  simp only [shift_apply, retOp_apply, coneInt, wKer, retKer₀, ker₀, pt, add_right_comm]

/-- The weighted potential of `exp (-λ σ) g` is `exp (-λ t)` times the retarded potential. -/
theorem retOp_weight {lam : ℝ} (hlam : 0 < lam) {S t : ℝ} (ht : t ∈ Icc 0 S) (x : E3) {f g : BX}
    (hfg : ∀ σ ∈ Icc 0 S, ∀ y, f (σ, y) = Real.exp (-lam * σ) * g (σ, y)) :
    retOp hlam S f (t, x) = Real.exp (-lam * t) * ret g (t, x) := by
  rw [retOp_apply, ret]
  simp only [clamp_of_mem ht, coneInt]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [uIcc_of_le ht.1] at hσ
  have h1 : retKer₀ f σ (t - σ, x) = Real.exp (-lam * σ) * retKer₀ g σ (t - σ, x) := by
    rw [← retKer₀_smul]
    refine integral_congr_ae (Eventually.of_forall fun e => ?_)
    simp only [ker₀, hfg σ ⟨hσ.1, hσ.2.trans ht.2⟩]
  simp only [wKer, h1, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

end Operator

section Smoothness

/-- A bounded function whose translates depend `C²` on the translation has jointly continuous
spatial derivatives up to order two. -/
theorem spatialC2_of_shift {g : BX} (hg : ContDiff ℝ 2 (fun h => shift h g)) :
    ∃ g' g'', SpatialC2 g g' g'' := by
  let 𝒯 : E3 → BX := fun h => shift h g
  let D₁ : E3 → E3 →L[ℝ] BX := fderiv ℝ 𝒯
  let D₂ : E3 →L[ℝ] E3 →L[ℝ] BX := fderiv ℝ D₁ 0
  let ev : ℝ × E3 → BX →L[ℝ] ℝ := fun z => BoundedContinuousFunction.evalCLM ℝ z
  have hD₁ : ∀ h, HasFDerivAt 𝒯 (D₁ h) h := fun h =>
    (hg.differentiable (by norm_num) h).hasFDerivAt
  have hC₁ : ContDiff ℝ 1 D₁ := hg.fderiv_right (by norm_num)
  have hD₂ : HasFDerivAt D₁ D₂ 0 := (hC₁.differentiable (by norm_num) 0).hasFDerivAt
  -- the derivative at `h` is the translate of the derivative at `0`
  have htr : ∀ (h w : E3) (t : ℝ) (x : E3), D₁ h w (t, x) = D₁ 0 w (t, x + h) := by
    intro h w t x
    have h1 : HasFDerivAt (fun k => 𝒯 (h + k) (t, x)) ((ev (t, x)).comp (D₁ h)) 0 := by
      have h2 : HasFDerivAt (fun k : E3 => h + k) (ContinuousLinearMap.id ℝ E3) 0 :=
        (hasFDerivAt_id 0).const_add h
      have h3 : HasFDerivAt 𝒯 (D₁ h) (h + 0) := by rw [add_zero]; exact hD₁ h
      exact (ev (t, x)).hasFDerivAt.comp 0 (h3.comp 0 h2)
    have h4 : HasFDerivAt (fun k => 𝒯 k (t, x + h)) ((ev (t, x + h)).comp (D₁ 0)) 0 :=
      (ev (t, x + h)).hasFDerivAt.comp 0 (hD₁ 0)
    have h5 : (fun k => 𝒯 (h + k) (t, x)) = fun k => 𝒯 k (t, x + h) := by
      funext k
      simp only [𝒯, shift_apply, add_assoc]
    rw [h5] at h1
    exact congrArg (fun L : E3 →L[ℝ] ℝ => L w) (h1.unique h4)
  have hsub : ∀ y : E3, HasFDerivAt (fun x : E3 => x - y) (ContinuousLinearMap.id ℝ E3) y :=
    fun y => (hasFDerivAt_id y).sub_const y
  refine ⟨fun z => (ev z).comp (D₁ 0),
    fun z => (ContinuousLinearMap.compL ℝ E3 BX ℝ (ev z)).comp D₂, g.continuous,
    continuous_clm_apply.2 fun w => (D₁ 0 w).continuous,
    continuous_clm_apply.2 fun v => continuous_clm_apply.2 fun w => (D₂ v w).continuous,
    fun σ y => ?_, fun σ y => ?_⟩
  · have h1 : (fun x => g (σ, x)) = fun x => 𝒯 (x - y) (σ, y) := by
      funext x
      simp [𝒯]
    rw [h1]
    have h2 : HasFDerivAt 𝒯 (D₁ 0) (y - y) := by rw [sub_self]; exact hD₁ 0
    exact (ev (σ, y)).hasFDerivAt.comp y
      (HasFDerivAt.comp (g := 𝒯) (f := fun x => x - y) y h2 (hsub y))
  · have h1 : (fun x => (ev (σ, x)).comp (D₁ 0))
        = fun x => ContinuousLinearMap.compL ℝ E3 BX ℝ (ev (σ, y)) (D₁ (x - y)) := by
      funext x
      refine ContinuousLinearMap.ext fun w => ?_
      have h2 := htr (x - y) w σ y
      rw [add_sub_cancel] at h2
      exact h2.symm
    rw [h1]
    have h2 : HasFDerivAt D₁ D₂ (y - y) := by rw [sub_self]; exact hD₂
    exact (ContinuousLinearMap.compL ℝ E3 BX ℝ (ev (σ, y))).hasFDerivAt.comp y
      (HasFDerivAt.comp (g := D₁) (f := fun x => x - y) y h2 (hsub y))

end Smoothness

end TruthMines.WaveCauchy
