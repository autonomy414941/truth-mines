import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TruthMines.InhomogeneousLandauCoulomb.Basic

/-!
# Integrating a derivative along a flow which scales the measure

If a flow `Φ` multiplies a measure by `exp (-m s)` and `H` is the derivative of `G` along `Φ`, then
`∫ H = -m ∫ G`. `G` needs to be differentiable only along the flow, so weights which are singular
at a fixed point are allowed.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

lemma integrable_comp_flow {Ψ : E → E} (hΨ : Measurable Ψ) {c : ℝ}
    (hmap : μ.map Ψ = ENNReal.ofReal c • μ) {H : E → ℝ} (hH : Integrable H μ) :
    Integrable (fun z => H (Ψ z)) μ := by
  have h1 : Integrable H (μ.map Ψ) := by
    rw [hmap]; exact hH.smul_measure ENNReal.ofReal_ne_top
  exact h1.comp_measurable hΨ

lemma integral_comp_flow {Ψ : E → E} (hΨ : Measurable Ψ) {c : ℝ} (hc : 0 ≤ c)
    (hmap : μ.map Ψ = ENNReal.ofReal c • μ) {H : E → ℝ} (hH : Integrable H μ) :
    ∫ z, H (Ψ z) ∂μ = c * ∫ z, H z ∂μ := by
  have h1 : AEStronglyMeasurable H (μ.map Ψ) := by
    rw [hmap]; exact (hH.smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable
  rw [← integral_map hΨ.aemeasurable h1, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal hc, smul_eq_mul]

/-- **Derivative along a flow.** -/
theorem integral_flow_deriv [SFinite μ] {Φ : ℝ → E → E} (hΦ : Measurable (Function.uncurry Φ))
    (h0 : ∀ z, Φ 0 z = z) {m : ℝ}
    (hmap : ∀ s, μ.map (Φ s) = ENNReal.ofReal (Real.exp (-m * s)) • μ)
    {G H : E → ℝ} (hHm : Measurable H) (hG : Integrable G μ) (hH : Integrable H μ)
    (hd : ∀ z s, HasDerivAt (fun s => G (Φ s z)) (H (Φ s z)) s)
    (hcont : ∀ z, Continuous fun s => H (Φ s z)) :
    ∫ z, H z ∂μ = -m * ∫ z, G z ∂μ := by
  have hΦs : ∀ s, Measurable (Φ s) := fun s => hΦ.comp measurable_prodMk_left
  have hprod : Integrable (Function.uncurry fun (s : ℝ) (z : E) => H (Φ s z))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod μ) := by
    have hmeas : Measurable (Function.uncurry fun (s : ℝ) (z : E) => H (Φ s z)) := hHm.comp hΦ
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun s => integrable_comp_flow (hΦs s) (hmap s) hH, ?_⟩
    have h1 : (fun s => ∫ z, ‖Function.uncurry (fun (s : ℝ) (z : E) => H (Φ s z)) (s, z)‖ ∂μ)
        = fun s => Real.exp (-m * s) * ∫ z, ‖H z‖ ∂μ := by
      funext s
      exact integral_comp_flow (hΦs s) (Real.exp_pos _).le (hmap s) hH.norm
    rw [h1]
    have h2 : Continuous fun s : ℝ => Real.exp (-m * s) * ∫ z, ‖H z‖ ∂μ := by fun_prop
    rw [uIoc_of_le zero_le_one]
    exact (h2.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  have hftc : ∀ z, ∫ s in (0 : ℝ)..1, H (Φ s z) = G (Φ 1 z) - G z := by
    intro z
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd z s)
      ((hcont z).intervalIntegrable _ _), h0]
  have hswap : ∫ s in (0 : ℝ)..1, (∫ z, H (Φ s z) ∂μ) = ∫ z, (∫ s in (0 : ℝ)..1, H (Φ s z)) ∂μ :=
    intervalIntegral_integral_swap hprod
  have hL : ∫ s in (0 : ℝ)..1, (∫ z, H (Φ s z) ∂μ)
      = (∫ s in (0 : ℝ)..1, Real.exp (-m * s)) * ∫ z, H z ∂μ := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun s _ => ?_
    exact integral_comp_flow (hΦs s) (Real.exp_pos _).le (hmap s) hH
  have hR : ∫ z, (∫ s in (0 : ℝ)..1, H (Φ s z)) ∂μ = (Real.exp (-m) - 1) * ∫ z, G z ∂μ := by
    simp only [hftc]
    rw [integral_sub (integrable_comp_flow (hΦs 1) (hmap 1) hG) hG,
      integral_comp_flow (hΦs 1) (Real.exp_pos _).le (hmap 1) hG]
    ring_nf
  have hJ : -m * ∫ s in (0 : ℝ)..1, Real.exp (-m * s) = Real.exp (-m) - 1 := by
    rw [← intervalIntegral.integral_const_mul]
    have h1 : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => Real.exp (-m * s)) (-m * Real.exp (-m * s)) s := by
      intro s _
      have := ((hasDerivAt_id s).const_mul (-m)).exp
      simpa [mul_comm] using this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      ((by fun_prop : Continuous fun s : ℝ => -m * Real.exp (-m * s)).intervalIntegrable _ _)]
    simp
  have hJ0 : 0 < ∫ s in (0 : ℝ)..1, Real.exp (-m * s) :=
    intervalIntegral.intervalIntegral_pos_of_pos
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (-m * s)).intervalIntegrable _ _)
      (fun s => Real.exp_pos _) one_pos
  rw [hL, hR, ← hJ] at hswap
  have := mul_left_cancel₀ hJ0.ne' (hswap.trans (by ring :
    _ = (∫ s in (0 : ℝ)..1, Real.exp (-m * s)) * (-m * ∫ z, G z ∂μ)))
  exact this

/-! ### Integrability of `|z|^{-α} (1 + |z|)^{-k}` -/

lemma integrable_japanese {k : ℝ} (hk : 3 < k) :
    Integrable fun z : V => (1 + ‖z‖) ^ (-k) :=
  integrable_one_add_norm (by simpa using hk)

lemma integrable_inv_sq_japanese {k : ℝ} (hk : 3 < k) :
    Integrable fun z : V => (‖z‖ ^ 2)⁻¹ * (1 + ‖z‖) ^ (-k) := by
  rw [integrable_fun_norm_addHaar (volume : Measure V)
    (f := fun y : ℝ => (y ^ 2)⁻¹ * (1 + y) ^ (-k))]
  have h1 : IntegrableOn (fun y : ℝ => (1 + y) ^ (-k)) (Ioi 0) := by
    have h2 := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := k)
      (by simp; linarith)).integrableOn (s := Ioi (0 : ℝ))
    refine h2.congr_fun (fun y (hy : 0 < y) => ?_) measurableSet_Ioi
    simp [abs_of_pos hy]
  refine h1.congr_fun (fun y (hy : 0 < y) => ?_) measurableSet_Ioi
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  norm_num
  field_simp

lemma integrable_inv_japanese {k : ℝ} (hk : 3 < k) :
    Integrable fun z : V => ‖z‖⁻¹ * (1 + ‖z‖) ^ (-k) := by
  refine ((integrable_japanese hk).add (integrable_inv_sq_japanese hk)).mono' (by fun_prop)
    (ae_of_all _ fun z => ?_)
  have h0 : 0 ≤ (1 + ‖z‖) ^ (-k) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖z‖⁻¹ ≤ 1 + (‖z‖ ^ 2)⁻¹ := by
    rw [← inv_pow]
    nlinarith [sq_nonneg (‖z‖⁻¹ - 1), inv_nonneg.mpr (norm_nonneg z)]
  calc _ ≤ (1 + (‖z‖ ^ 2)⁻¹) * (1 + ‖z‖) ^ (-k) := by gcongr
    _ = _ := by simp only [Pi.add_apply]; ring

end TruthMines.LandauCoulomb
