-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.WeightedLaplace4
public import TruthMines.Results.GL4BeyondEndoscopy.GaussianMellinInversion4
public import TruthMines.Results.GL4BeyondEndoscopy.MellinKernelDecay4

/-! # Exact absolute Mellin inversion and exchange for a logarithmic-discriminant moment -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Complex
open scoped Classical BigOperators Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

def logWeightedKernel4 (θ : X→ℂ) (g : X→ℝ) (a b : ℝ) (ψ : ℝ→ℂ) (m : ℝ) (x : X) : ℂ :=
  weightedLaplaceIntegrand4 θ g (a:ℂ) x * ψ (m/Real.exp (b*g x))

theorem logWeightedKernel4_mellinExchange (θ : X→ℂ) (g : X→ℝ)
    (hθ : Measurable θ) (hg : Measurable g) (a b σ : ℝ)
    (H : ℝ→ℂ) (hH : Measurable H) (hHI : Integrable H)
    (hθI : Integrable (fun x=>‖θ x‖*Real.exp ((a+b*σ)*g x)) μ)
    (ψ : ℝ→ℂ) (hψ : ∀ y : ℝ,0<y→ψ y=((2*Real.pi:ℝ):ℂ)⁻¹*
      (∫ t : ℝ,(y:ℂ)^(-vertical4 σ t)*H t)) (m : ℝ) (hm : 0<m) :
    Integrable (logWeightedKernel4 θ g a b ψ m) μ ∧
      (∫ x,logWeightedKernel4 θ g a b ψ m x ∂μ)=
      ((2*Real.pi:ℝ):ℂ)⁻¹*∫ t : ℝ,
        (∫ x,weightedLaplaceIntegrand4 θ g ((a:ℂ)+(b:ℂ)*vertical4 σ t) x ∂μ)*((m:ℂ)^(-vertical4 σ t)*H t) := by
  let Hm (t : ℝ) := (m:ℂ)^(-vertical4 σ t)*H t
  have hpow : Continuous (fun t : ℝ=>(m:ℂ)^(-vertical4 σ t)) := by
    apply Continuous.const_cpow (by fun_prop)
    exact Or.inl (Complex.ofReal_ne_zero.mpr hm.ne')
  have hHm : Measurable Hm := hpow.measurable.mul hH
  have hNorm (t : ℝ) : ‖Hm t‖=m^(-σ)*‖H t‖ := by
    unfold Hm
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hm]
    simp [vertical4]
  have hHmI : Integrable Hm := (hHI.norm.const_mul _).mono' hHm.aestronglyMeasurable
    (Eventually.of_forall fun t=>(hNorm t).le)
  obtain ⟨hI,hEq⟩ := weightedLaplace4_mellinFubini θ g hθ hg a b σ Hm hHm hHmI hθI
  let F (x : X) (t : ℝ) :=
    weightedLaplaceIntegrand4 θ g ((a:ℂ)+(b:ℂ)*vertical4 σ t) x*Hm t
  have hPoint (x : X) :
      logWeightedKernel4 θ g a b ψ m x=((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,F x t) := by
    have hy : 0<m/Real.exp (b*g x) := div_pos hm (Real.exp_pos _)
    unfold logWeightedKernel4
    rw [hψ _ hy,mul_left_comm,←integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    unfold F Hm weightedLaplaceIntegrand4
    have hpowEq : ((m/Real.exp (b*g x):ℝ):ℂ)^(-vertical4 σ t)=
        (m:ℂ)^(-vertical4 σ t)*Complex.exp (((b:ℂ)*vertical4 σ t)*(g x:ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne'),
        ←Complex.ofReal_log hy.le,←Complex.ofReal_log hm.le,Real.log_div hm.ne' (Real.exp_pos _).ne',
        Real.log_exp,←Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hpowEq]
    rw [add_mul,Complex.exp_add]
    ring
  have hInt : Integrable (fun x=>∫ t : ℝ,F x t) μ := hI.integral_prod_left
  refine ⟨?_,?_⟩
  · rw [show logWeightedKernel4 θ g a b ψ m=(fun x=>((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,F x t)) from funext hPoint]
    exact hInt.const_mul _
  · simp_rw [hPoint]
    rw [integral_const_mul]
    exact congrArg ((fun z : ℂ=>((2*Real.pi:ℝ):ℂ)⁻¹*z)) hEq

end TruthMines.Results.GL4BeyondEndoscopy
