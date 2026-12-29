-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.AFEChartJets4
public import TruthMines.Results.GL4BeyondEndoscopy.UniformFourierJets4

/-! # Absolute integration of the genuine chart Fourier transforms -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Set Filter MeasureTheory MeasureTheory.Measure
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.NumberTheory.Automorphic

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V3" => Fin 3→ℝ
local notation "U4" => Fin 3→Fin 4→ℝ

theorem measurable_orbitChart4_joint (j : Fin 13) (c : ℝ) (hc : c≠0) :
    Measurable (fun z : V3×U4=>orbitChart4 j z.1 c hc z.2) := by
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  let : MeasurableMul₂ RealGL4 := ⟨continuous_mul.measurable⟩
  let P (z : V3×U4) := unitsOfMatrix4 (freeFrame4 z.2)
  let C (z : V3×U4) := unitsOfMatrix4 (companionMatrix4 (quarticCompanionCoeff4 z.1 c))
  have hP : Measurable P := measurable_unitsOfMatrix4.comp (continuous_freeFrame4.measurable.comp measurable_snd)
  have hCmat : Continuous (fun b : V3=>companionMatrix4 (quarticCompanionCoeff4 b c)) := by
    rw [show (fun b : V3=>companionMatrix4 (quarticCompanionCoeff4 b c))=
      (fun b : V3=>companionMatrix4 (quarticCompanionCoeff4 (0:V3) c)+companionCoeffLinear4 b)
      from funext fun b=>companionMatrix4_affine b c]
    exact continuous_const.add companionCoeffLinear4.continuous
  have hC : Measurable C := measurable_unitsOfMatrix4.comp (hCmat.measurable.comp measurable_fst)
  have he (z : V3×U4) : C z=quarticCompanionGL4 z.1 c hc := by
    apply Units.ext
    change (unitsOfMatrix4 (companionMatrix4 (quarticCompanionCoeff4 z.1 c))).val=_
    rw [unitsOfMatrix4_val _ (by rw [companionMatrix4_det]; change -(-c)≠0; simpa using hc)]
    rfl
  rw [show (fun z : V3×U4=>orbitChart4 j z.1 c hc z.2)=
      (fun z=>gridChange4 j*(P z*C z*(P z)⁻¹)*(gridChange4 j)⁻¹) from by funext z; rw [he]; rfl]
  exact (measurable_const.mul ((hP.mul hC).mul hP.inv)).mul measurable_const

theorem measurable_afeChart4_joint (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k N : ℕ) (hp : p.Prime) (c : ℝ) (hc : c≠0) (m α : ℝ) (hm : 1≤m)
    (hα : 0<α) (hα' : α<1) (j : Fin 13) :
    Measurable (fun z : V3×U4=>afeChart4 f p k N c hc m α j z.1 z.2) := by
  have hG := (measurable_orbitChart4_joint j c hc).comp
    (((rescaleQuarticCoeff4_contDiff p k).continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  have hval : Measurable (fun g : RealGL4=>g.val) := (realGL_chart 4).measurableEmbedding.measurable
  have hF : Measurable (fun z : V3×U4=>weightedChartTest4 f N j (rescaleQuarticCoeff4 p k z.1) c hc z.2) := by
    unfold weightedChartTest4
    exact ((continuous_freeFrame4.matrix_det.abs.measurable.inv.pow_const 3).comp measurable_snd).smul
      ((Complex.continuous_ofReal.measurable.comp ((cyclicWeight4_measurable N j).comp (hval.comp hG))).mul
        ((admissibleArchTest4_continuous f hf).measurable.comp hG))
  have hc' : c*(p:ℝ)^k≠0 := mul_ne_zero hc (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  exact hF.mul ((coefficientFlatAFEWeight4_contDiff _ m α hc' hm hα hα').continuous.measurable.comp measurable_fst)

section Fubini

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [SigmaFinite μ]

private theorem phaseNorm4 (x ξ : V3) :
    ‖Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((∑ i,x i*ξ i:ℝ):ℂ))‖=1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem integrable_fiberPhase4 (G : V3→U→ℂ) (hG : Measurable (Function.uncurry G))
    (K : Set U) (hK : MeasurableSet K) (hKfin : μ K≠∞) (X : Set V3) (hX : IsCompact X)
    (B : ℝ) (hB : 0≤B) (hsK : ∀ x u,u∉K→G x u=0) (hsX : ∀ x u,x∉X→G x u=0)
    (hb : ∀ x u,‖G x u‖≤B) (ξ : V3) :
    Integrable (fun z : V3×U=>G z.1 z.2*Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((∑ i,z.1 i*ξ i:ℝ):ℂ)))
      (volume.prod μ) := by
  let H (z : V3×U) := G z.1 z.2*Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((∑ i,z.1 i*ξ i:ℝ):ℂ))
  have hH : Measurable H := hG.mul ((show Continuous (fun x : V3=>Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((∑ i,x i*ξ i:ℝ):ℂ))) by fun_prop).measurable.comp measurable_fst)
  have hvol : (volume.prod μ) (X×ˢK)≠∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hX.measure_lt_top.ne hKfin
  have hI : Integrable ((X×ˢK).indicator (fun _ : V3×U=>B)) (volume.prod μ) :=
    (integrableOn_const hvol).integrable_indicator (hX.measurableSet.prod hK)
  refine hI.mono' hH.aestronglyMeasurable (Eventually.of_forall fun z=>?_)
  rw [show ‖H z‖=‖G z.1 z.2‖ by unfold H; rw [norm_mul,phaseNorm4,mul_one]]
  by_cases hz : z∈X×ˢK
  · rw [indicator_of_mem hz]; exact hb _ _
  · rw [indicator_of_notMem hz]
    by_cases hx : z.1∈X
    · rw [hsK _ _ (fun hu=>hz ⟨hx,hu⟩),norm_zero]
    · rw [hsX _ _ hx,norm_zero]

theorem fiberIntegral_Fourier4 (G : V3→U→ℂ) (hG : Measurable (Function.uncurry G))
    (K : Set U) (hK : MeasurableSet K) (hKfin : μ K≠∞) (R : ℝ) (hR : 0<R)
    (hsK : ∀ x u,u∉K→G x u=0) (hsX : ∀ x u,(∃ i,R < |x i|)→G x u=0)
    (B : ℝ) (hB : 0≤B) (hb : ∀ x u,‖G x u‖≤B) (ξ : V3) :
    Integrable (fun x : V3=>(∫ u,G x u ∂μ)*Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((∑ i,x i*ξ i:ℝ):ℂ))) ∧
    quarticFourier4 (fun x=>∫ u,G x u ∂μ) ξ=
      ∫ u,quarticFourier4 (fun x=>G x u) ξ ∂μ := by
  let X := Icc (fun _ : Fin 3=>-R) (fun _ : Fin 3=>R)
  have hX : IsCompact X := isCompact_Icc
  have hsX' (x : V3) (u : U) (hx : x∉X) : G x u=0 := by
    apply hsX
    by_contra! hn
    exact hx ⟨fun i=>(abs_le.mp (hn i)).1,fun i=>(abs_le.mp (hn i)).2⟩
  have hI := integrable_fiberPhase4 G hG K hK hKfin X hX B hB hsK hsX' hb ξ
  have hI₁ := hI.integral_prod_left
  simp_rw [integral_mul_const] at hI₁
  refine ⟨hI₁,?_⟩
  unfold quarticFourier4
  simp_rw [←integral_mul_const]
  exact integral_integral_swap hI

/-- The Fourier transform of the integrated family has one uniform
product-decay estimate, using only the genuine compact-frame support. -/
theorem fiberIntegral_Fourier_bound4 (G : V3→U→ℂ) (hG : Measurable (Function.uncurry G))
    (K : Set U) (hK : MeasurableSet K) (hKfin : μ K≠∞) (R : ℝ) (hR : 0<R)
    (hsK : ∀ x u,u∉K→G x u=0) (hsX : ∀ x u,(∃ i,R < |x i|)→G x u=0)
    (hs : ∀ u,ContDiff ℝ (⊤:ℕ∞) (fun x=>G x u))
    (B : ℝ) (hB : 0≤B) (hb : ∀ i≤6,∀ x u,‖iteratedFDeriv ℝ i (fun y=>G y u) x‖≤B)
    (C : ℝ) (hC : 0≤C)
    (hCb : ∀ (g : V3→ℂ),ContDiff ℝ (⊤:ℕ∞) g→
      (∀ x : V3,(∃ i,R < |x i|)→g x=0)→∀ B : ℝ,0≤B→
      (∀ (i : ℕ),i≤6→∀ x,‖iteratedFDeriv ℝ i g x‖≤B)→∀ ξ : V3,
      ‖quarticFourier4 g ξ‖≤C*B*∏ i : Fin 3,(1+(ξ i)^2)⁻¹) (ξ : V3) :
    ‖quarticFourier4 (fun x=>∫ u,G x u ∂μ) ξ‖≤μ.real K*C*B*∏ i : Fin 3,(1+(ξ i)^2)⁻¹ := by
  have hzero (u : U) (hu : u∉K) : quarticFourier4 (fun x=>G x u) ξ=0 := by
    unfold quarticFourier4
    simp [hsK _ _ hu]
  have h0 : ∀ x u,‖G x u‖≤B := fun x u=>by simpa only [norm_iteratedFDeriv_zero] using hb 0 (by omega) x u
  rw [(fiberIntegral_Fourier4 G hG K hK hKfin R hR hsK hsX B hB h0 ξ).2]
  let F := fun u=>quarticFourier4 (fun x=>G x u) ξ
  let D := C*B*∏ i : Fin 3,(1+(ξ i)^2)⁻¹
  have hD : 0≤D := by unfold D; positivity
  have hFm : Measurable F := by
    unfold F quarticFourier4
    exact (hG.mul ((show Continuous (fun x : V3=>Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((∑ i,x i*ξ i:ℝ):ℂ))) by fun_prop).measurable.comp measurable_fst)).stronglyMeasurable.integral_prod_left.measurable
  have hI : Integrable F μ := by
    have hI' : Integrable (K.indicator (fun _:U=>D)) μ := (integrableOn_const hKfin).integrable_indicator hK
    refine hI'.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun u=>?_)
    by_cases hu : u∈K
    · rw [indicator_of_mem hu]; exact hCb (fun x=>G x u) (hs u) (fun x hx=>hsX x u hx) B hB (fun i hi x=>hb i hi x u) ξ
    · rw [indicator_of_notMem hu,show F u=0 from hzero u hu,norm_zero]
  calc
    ‖∫ u,F u ∂μ‖≤∫ u,‖F u‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ u in K,‖F u‖ ∂μ := by
      apply (setIntegral_eq_integral_of_ae_compl_eq_zero _).symm
      filter_upwards with u hu
      rw [show F u=0 from hzero u hu,norm_zero]
    _ ≤ ∫ _ : U in K,D ∂μ := setIntegral_mono_on hI.norm.integrableOn (integrableOn_const hKfin) hK
      (fun u _=>hCb (fun x=>G x u) (hs u) (fun x hx=>hsX x u hx) B hB (fun i hi x=>hb i hi x u) ξ)
    _ = _ := by rw [setIntegral_const,smul_eq_mul]; unfold D; ring

end Fubini

end TruthMines.Results.GL4BeyondEndoscopy
