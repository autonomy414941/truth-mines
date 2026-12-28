-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.ZeroModeNormalizedKernel4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticAveragedZeroMode4
public import TruthMines.Results.GL4BeyondEndoscopy.ZeroModePoleProducts4

/-! # Absolute Dirichlet summation of each of the true primary and dual Mellin moments -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Complex
open scoped Classical BigOperators Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3→ℝ

theorem zeroFreqZetaSeries4_lineContinuous (p k : ℕ) (hp : p.Prime) (x : ℝ) (hx : 1/2<x) :
    Continuous (fun t : ℝ=>zeroFreqZetaSeries4 p k (vertical4 x t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  let w := vertical4 x t
  have hw : 0<w.re := by simp [w,vertical4]; linarith
  have hw' : 1/2<w.re := by simpa [w,vertical4] using hx
  have h2 : w≠1/2 := fun h=>by rw [h] at hw'; norm_num at hw'
  have h3 : w≠1/3 := fun h=>by rw [h] at hw'; norm_num at hw'
  have h4 : w≠1/4 := fun h=>by rw [h] at hw'; norm_num at hw'
  let H := zetaRegularNumerator4 p k
  let P := realPoleProduct4 intermediateAbscissae4
  have hP : P w≠0 := by unfold P; rw [intermediateAbscissae4_prod]; exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h2) (sub_ne_zero.mpr h3)) (sub_ne_zero.mpr h4)
  have hH : ContinuousAt H w := ((zetaRegularNumerator4_differentiableOn p k hp).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw)).continuousAt
  have hPc : Continuous P := by
    unfold P realPoleProduct4
    exact continuous_finset_prod _ (fun _ _=>continuous_id.sub continuous_const)
  have hE : zeroFreqZetaSeries4 p k =ᶠ[𝓝 w] fun z=>H z/P z := by
    filter_upwards [eventually_ne_nhds h2,eventually_ne_nhds h3,eventually_ne_nhds h4] with z hz2 hz3 hz4
    have hn : P z≠0 := by unfold P; rw [intermediateAbscissae4_prod]; exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz2) (sub_ne_zero.mpr hz3)) (sub_ne_zero.mpr hz4)
    exact (eq_div_iff hn).mpr (zetaRegularNumerator4_eq p k z hz2 hz3 hz4).symm
  have hZ : ContinuousAt (zeroFreqZetaSeries4 p k) w := (hH.div hPc.continuousAt hP).congr hE.symm
  have hV : ContinuousAt (vertical4 x) t := (continuous_vertical4 x).continuousAt
  have hcomp : ContinuousAt ((zeroFreqZetaSeries4 p k) ∘ vertical4 x) t := ContinuousAt.comp (f:=vertical4 x) (g:=zeroFreqZetaSeries4 p k) hZ hV
  exact hcomp

theorem coefficientDirichletMean4_hasSum (p k : ℕ) (hp : p.Prime) (ε : ℤ) (he : ε=1∨ε= -1) (w : ℂ) (hw : 1/2<w.re) :
    HasSum (quarticDirichletTerm4 (fun m=>quarticCoefficientMean4 (ε*(p:ℤ)^k) (m+1)) w)
      (zeroFreqZetaSeries4 p k w) := by
  apply (quarticCoefficientMean4_hasSum p hp k ε he w hw).congr_fun
  intro m
  unfold quarticDirichletTerm4
  rw [Complex.cpow_neg,div_eq_mul_inv]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- Exchange the true Dirichlet series with the full Mellin moment.
The arbitrary real shift ν is 1 on the primary side and 0 on the dual. -/
theorem logKernelDirichlet_hasSum4 (p k : ℕ) (hp : p.Prime) (ε : ℤ) (he : ε=1∨ε= -1)
    (θ : X→ℂ) (g : X→ℝ) (hθ : Measurable θ) (hg : Measurable g)
    (a b σ ν : ℝ) (hν : 1/2<ν+σ)
    (H : ℝ→ℂ) (hH : Measurable H) (hHI : Integrable H)
    (hθI : Integrable (fun x=>‖θ x‖*Real.exp ((a+b*σ)*g x)) μ)
    (ψ : ℝ→ℂ) (hψ : ∀ y : ℝ,0<y→ψ y=((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,(y:ℂ)^(-vertical4 σ t)*H t)) :
    Integrable (fun t : ℝ=>(∫ x,weightedLaplaceIntegrand4 θ g ((a:ℂ)+(b:ℂ)*vertical4 σ t) x ∂μ)*H t*
      zeroFreqZetaSeries4 p k (vertical4 (ν+σ) t)) ∧
    HasSum (fun m : ℕ=>quarticCoefficientMean4 (ε*(p:ℤ)^k) (m+1)*(((m+1:ℕ):ℂ)^(-(ν:ℂ)))*
      (∫ x,logWeightedKernel4 θ g a b ψ (m+1:ℕ) x ∂μ))
      (((2*Real.pi:ℝ):ℂ)⁻¹*∫ t : ℝ,
        (∫ x,weightedLaplaceIntegrand4 θ g ((a:ℂ)+(b:ℂ)*vertical4 σ t) x ∂μ)*H t*
          zeroFreqZetaSeries4 p k (vertical4 (ν+σ) t)) := by
  let Q (t : ℝ) := ∫ x,weightedLaplaceIntegrand4 θ g ((a:ℂ)+(b:ℂ)*vertical4 σ t) x ∂μ
  let J (t : ℝ) := Q t*H t
  have hQm : Measurable Q := by
    have hM : Measurable (fun z : ℝ×X=>weightedLaplaceIntegrand4 θ g ((a:ℂ)+(b:ℂ)*vertical4 σ z.1) z.2) := by
      unfold weightedLaplaceIntegrand4
      exact (hθ.comp measurable_snd).mul (Complex.continuous_exp.measurable.comp
        (((show Continuous (fun t : ℝ=>(a:ℂ)+(b:ℂ)*vertical4 σ t) by fun_prop).measurable.comp measurable_fst).mul
          (Complex.continuous_ofReal.measurable.comp (hg.comp measurable_snd))))
    exact hM.stronglyMeasurable.integral_prod_right.measurable
  have hJm : Measurable J := hQm.mul hH
  let C := ∫ x,‖θ x‖*Real.exp ((a+b*σ)*g x) ∂μ
  have hC : 0≤C := integral_nonneg (fun _=>by positivity)
  have hQ (t : ℝ) : ‖Q t‖≤C := by
    unfold Q C
    apply (norm_integral_le_integral_norm _).trans_eq
    simp_rw [norm_weightedLaplaceIntegrand4]
    congr 1
    funext x
    simp [vertical4,Complex.add_re,Complex.mul_re]
  have hJI : Integrable J := (hHI.norm.const_mul C).mono' hJm.aestronglyMeasurable
    (Eventually.of_forall fun t=>by unfold J; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hQ t) (norm_nonneg _))
  let A (m : ℕ) := quarticCoefficientMean4 (ε*(p:ℤ)^k) (m+1)
  let L := zeroFreqZetaSeries4 p k
  have hS (t : ℝ) : HasSum (quarticDirichletTerm4 A (vertical4 (ν+σ) t)) (L (vertical4 (ν+σ) t)) :=
    coefficientDirichletMean4_hasSum p k hp ε he _ (by simpa [vertical4] using hν)
  obtain ⟨hI,hSum⟩ := dirichletMellin_exchange4 A L (ν+σ) (zeroFreqZetaSeries4_lineContinuous p k hp _ hν) hS J hJI
  refine ⟨hI,?_⟩
  apply (hSum.mul_left ((2*Real.pi:ℝ):ℂ)⁻¹).congr_fun
  intro m
  let M := m+1
  have hM : 0<(M:ℝ) := by positivity
  have hM0 : (M:ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero m
  have he' := (logWeightedKernel4_mellinExchange θ g hθ hg a b σ H hH hHI hθI ψ hψ (M:ℝ) hM).2
  symm
  change _=A m*(M:ℂ)^(-(ν:ℂ))*(∫ x,logWeightedKernel4 θ g a b ψ (M:ℝ) x ∂μ)
  rw [he']
  calc
    _ = ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,A m*(M:ℂ)^(-(ν:ℂ))*(Q t*((M:ℂ)^(-vertical4 σ t)*H t))) := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      unfold J quarticDirichletTerm4
      change Q t*H t*(A m/(M:ℂ)^(vertical4 (ν+σ) t))=
        A m*(M:ℂ)^(-(ν:ℂ))*(Q t*((M:ℂ)^(-vertical4 σ t)*H t))
      rw [div_eq_mul_inv,←Complex.cpow_neg,show -vertical4 (ν+σ) t= -(ν:ℂ)+(-vertical4 σ t) by unfold vertical4; push_cast; ring,
        Complex.cpow_add _ _ hM0]
      ring
    _ = _ := by rw [integral_const_mul]; simp only [Complex.ofReal_natCast,Q]; ring

end TruthMines.Results.GL4BeyondEndoscopy
