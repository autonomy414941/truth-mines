-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.ZeroFrequencyCentralCoefficients4
public import TruthMines.Results.GL4BeyondEndoscopy.DirichletMellinFubini4
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Absolute Mellin moments as holomorphic weighted Laplace transforms

This applies directly to the regular characteristic coefficient locus with
the actual normalized orbital weight and logarithmic discriminant. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Complex
open scoped Classical BigOperators Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def weightedLaplaceIntegrand4 (θ : X→ℂ) (g : X→ℝ) (s : ℂ) (x : X) : ℂ :=
  θ x*Complex.exp (s*(g x:ℂ))

theorem measurable_weightedLaplaceIntegrand4 (θ : X→ℂ) (g : X→ℝ)
    (hθ : Measurable θ) (hg : Measurable g) (s : ℂ) :
    Measurable (weightedLaplaceIntegrand4 θ g s) :=
  hθ.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp hg)))

omit [MeasurableSpace X] in
theorem norm_weightedLaplaceIntegrand4 (θ : X→ℂ) (g : X→ℝ) (s : ℂ) (x : X) :
    ‖weightedLaplaceIntegrand4 θ g s x‖=‖θ x‖*Real.exp (s.re*g x) := by
  simp [weightedLaplaceIntegrand4,Complex.norm_exp,Complex.mul_re]

theorem integrable_weightedLaplaceIntegrand4 (θ : X→ℂ) (g : X→ℝ)
    (hθ : Measurable θ) (hg : Measurable g) (s : ℂ)
    (h : Integrable (fun x=>‖θ x‖*Real.exp (s.re*g x)) μ) :
    Integrable (weightedLaplaceIntegrand4 θ g s) μ :=
  h.mono' (measurable_weightedLaplaceIntegrand4 θ g hθ hg s).aestronglyMeasurable
    (Eventually.of_forall fun x=>(norm_weightedLaplaceIntegrand4 θ g s x).le)

private theorem exp_mul_derivative_bound4 (δ a x b : ℝ) (hδ : 0<δ)
    (hb₁ : a-δ≤b) (hb₂ : b≤a+δ) :
    |x| * Real.exp (b*x)≤δ⁻¹*(Real.exp ((a-2*δ)*x)+Real.exp ((a+2*δ)*x)) := by
  have he : |x|≤δ⁻¹*Real.exp (δ*|x|) := by
    have h := Real.add_one_le_exp (δ*|x|)
    apply (le_inv_mul_iff₀ hδ).mpr
    linarith
  calc
    _ ≤ (δ⁻¹*Real.exp (δ*|x|))*Real.exp (b*x) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = δ⁻¹*Real.exp (δ*|x|+b*x) := by rw [mul_assoc,←Real.exp_add]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hδ.le)
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]
        apply le_add_of_nonneg_of_le (Real.exp_pos _).le
        exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hb₂) h])
      · rw [abs_of_nonpos h]
        apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
        exact Real.exp_le_exp.mpr (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb₁) h])

/-- True absolute endpoint moments justify complex differentiation of
the actual integral on the whole intermediate strip. -/
theorem weightedLaplace4_differentiableAt (θ : X→ℂ) (g : X→ℝ)
    (hθ : Measurable θ) (hg : Measurable g) (s : ℂ) (δ : ℝ) (hδ : 0<δ)
    (h₀ : Integrable (fun x=>‖θ x‖*Real.exp (s.re*g x)) μ)
    (hMinus : Integrable (fun x=>‖θ x‖*Real.exp ((s.re-2*δ)*g x)) μ)
    (hPlus : Integrable (fun x=>‖θ x‖*Real.exp ((s.re+2*δ)*g x)) μ) :
    DifferentiableAt ℂ (fun z=>∫ x,weightedLaplaceIntegrand4 θ g z x ∂μ) s := by
  let F := weightedLaplaceIntegrand4 θ g
  let F' (z : ℂ) (x : X) := F z x*(g x:ℂ)
  let B (x : X) := δ⁻¹*(‖θ x‖*Real.exp ((s.re-2*δ)*g x)+
      ‖θ x‖*Real.exp ((s.re+2*δ)*g x))
  have hB : Integrable B μ := (hMinus.add hPlus).const_mul _
  have hF (z : ℂ) : Measurable (F z) := measurable_weightedLaplaceIntegrand4 θ g hθ hg z
  have hd (z : ℂ) (x : X) : HasDerivAt (fun z=>F z x) (F' z x) z := by
    have h := (((hasDerivAt_id' z).mul_const (g x:ℂ)).cexp).const_mul (θ x)
    convert h using 1
    · rfl
    · change θ x*Complex.exp (z*(g x:ℂ))*(g x:ℂ)=θ x*(Complex.exp (z*(g x:ℂ))*(1*(g x:ℂ)))
      ring
  have hb : ∀ᵐ x ∂μ,∀ z∈Metric.ball s δ, ‖F' z x‖≤B x := by
    filter_upwards with x z hz
    have hr₁ : s.re-δ≤z.re := by
      have h := (Complex.abs_re_le_norm (z-s)).trans (mem_ball_iff_norm.mp hz).le
      rw [Complex.sub_re,abs_le] at h
      linarith [h.1]
    have hr₂ : z.re≤s.re+δ := by
      have h := (Complex.abs_re_le_norm (z-s)).trans (mem_ball_iff_norm.mp hz).le
      rw [Complex.sub_re,abs_le] at h
      linarith [h.2]
    rw [show ‖F' z x‖=‖θ x‖*(|g x| * Real.exp (z.re*g x)) by
      unfold F' F
      rw [norm_mul,norm_weightedLaplaceIntegrand4,Complex.norm_real,Real.norm_eq_abs]
      ring]
    have hh := mul_le_mul_of_nonneg_left (exp_mul_derivative_bound4 δ s.re (g x) z.re hδ hr₁ hr₂) (norm_nonneg (θ x))
    convert hh using 1
    unfold B
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds _ hδ)
    (Eventually.of_forall fun z=>(hF z).aestronglyMeasurable)
    (integrable_weightedLaplaceIntegrand4 θ g hθ hg s h₀)
    ((hF s).mul (Complex.continuous_ofReal.measurable.comp hg)).aestronglyMeasurable
    hb hB (Eventually.of_forall fun x z _=>hd z x)).2.differentiableAt

/-- Absolute two-variable exchange on the real line, with the genuine
complex phase on each logarithmic discriminant fibre. -/
theorem weightedLaplace4_mellinFubini (θ : X→ℂ) (g : X→ℝ)
    [SigmaFinite μ] (hθ : Measurable θ) (hg : Measurable g)
    (a b σ : ℝ) (H : ℝ→ℂ) (hH : Measurable H) (hHI : Integrable H)
    (hθI : Integrable (fun x=>‖θ x‖*Real.exp ((a+b*σ)*g x)) μ) :
    Integrable (fun p : X×ℝ=>weightedLaplaceIntegrand4 θ g ((a:ℂ)+(b:ℂ)*vertical4 σ p.2) p.1*H p.2)
      (μ.prod volume) ∧
    (∫ x,(∫ t : ℝ,weightedLaplaceIntegrand4 θ g ((a:ℂ)+(b:ℂ)*vertical4 σ t) x*H t) ∂μ)=
      ∫ t : ℝ,(∫ x,weightedLaplaceIntegrand4 θ g ((a:ℂ)+(b:ℂ)*vertical4 σ t) x ∂μ)*H t := by
  let F (p : X×ℝ) := weightedLaplaceIntegrand4 θ g ((a:ℂ)+(b:ℂ)*vertical4 σ p.2) p.1*H p.2
  have hZ : Measurable (fun p : X×ℝ=>(a:ℂ)+(b:ℂ)*vertical4 σ p.2) :=
    measurable_const.add (measurable_const.mul ((show Continuous (vertical4 σ) by fun_prop).measurable.comp measurable_snd))
  have hF : Measurable F := ((hθ.comp measurable_fst).mul
    (Complex.continuous_exp.measurable.comp (hZ.mul
      (Complex.continuous_ofReal.measurable.comp (hg.comp measurable_fst))))).mul (hH.comp measurable_snd)
  have hNorm (p : X×ℝ) : ‖F p‖=(‖θ p.1‖*Real.exp ((a+b*σ)*g p.1))*‖H p.2‖ := by
    rw [show F p=weightedLaplaceIntegrand4 θ g ((a:ℂ)+(b:ℂ)*vertical4 σ p.2) p.1*H p.2 from rfl,
      norm_mul,norm_weightedLaplaceIntegrand4]
    simp [vertical4,Complex.mul_re,Complex.add_re]
  have hI : Integrable F (μ.prod volume) :=
    (hθI.mul_prod hHI.norm).mono' hF.aestronglyMeasurable (Eventually.of_forall fun p=>(hNorm p).le)
  refine ⟨hI,?_⟩
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  exact Eventually.of_forall fun t=>integral_mul_const _ _

end TruthMines.Results.GL4BeyondEndoscopy
