/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteLoopGeometry
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.LinkChargeRescaling
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MaxwellEnergyJensen
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Periodic plaquette-fiber lower bound

Rather than divide by a discrete Gaussian normalizing sum, pair each
small-field slice with its two translated slices. The quadratic
parallelogram identity guarantees that at least one of those translations
has bounded Maxwell energy cost. The two translates both lie outside
the small-field slice, and the exact Haar translations preserve the
specified harmonic box.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem exists_period_multiple (P : ℝ) (hP : 0<P) :
    ∃ n : ℕ, 1≤(n:ℝ)*P ∧ (n:ℝ)*P≤max 2 P := by
  by_cases h : 1≤P
  · exact ⟨1,by simpa using h,by simp⟩
  · let n := ⌈P⁻¹⌉₊
    have hn := Nat.le_ceil P⁻¹
    have hn' := Nat.ceil_lt_add_one (inv_nonneg.mpr hP.le : 0≤P⁻¹)
    refine ⟨n,?_,?_⟩
    · calc
        1 = P⁻¹*P := (inv_mul_cancel₀ hP.ne').symm
        _ ≤ (n:ℝ)*P := mul_le_mul_of_nonneg_right hn hP.le
    · have hlt := mul_lt_mul_of_pos_right hn' hP
      change (n:ℝ)*P<(P⁻¹+1)*P at hlt
      rw [add_mul,inv_mul_cancel₀ hP.ne',one_mul] at hlt
      exact (hlt.le.trans (by linarith : 1+P≤2)).trans (le_max_left _ _)

omit [∀ μ, NeZero (L μ)] in
theorem plaquetteLoop_period_multiple (e₀ : ℝ) (_he : 0<e₀) (x : Site4D L)
    (μ ν : Fin 4) (n : ℕ) :
    ∃ k : Link4D L→ℤ,
      ((n:ℝ)*(8*Real.pi/e₀))•plaquetteUnitLoop x μ ν = fun p ↦ (2*Real.pi/e₀)*(k p:ℝ) := by
  choose j hj using (plaquetteLoop_integer x μ ν)
  refine ⟨fun p ↦ (n:ℤ)*j p,?_⟩
  funext p
  simp only [plaquetteUnitLoop,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast,hj p]
  ring

theorem maxwellAction_parallelogram (A U : NoncompactGaugeConfig L) :
    maxwellAction (A+U)+maxwellAction (A-U)=2*maxwellAction A+2*maxwellAction U := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ]
  unfold maxwellAction
  simp_rw [fieldStrength_add,fieldStrength_smul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  ring

theorem gaugeFixingAction_add_divergenceZero (ξ : ℝ) (A U : NoncompactGaugeConfig L)
    (hU : gaugeDivergence U=0) :
    gaugeFixingAction ξ (A+U)=gaugeFixingAction ξ A := by
  unfold gaugeFixingAction
  simp_rw [gaugeDivergence_add,congrFun hU,Pi.zero_apply,add_zero]

theorem maxwellWeight_periodic_pairing (ξ E : ℝ) (A U : NoncompactGaugeConfig L)
    (hS : maxwellAction U≤E) (hD : gaugeDivergence U=0)
    (W : NoncompactGaugeConfig L→ℝ) (hW0 : ∀ A,0≤W A)
    (hp : ∀ A,W (A+U)=W A) :
    freeMaxwellBoltzmannWeight L ξ A*W A ≤ Real.exp E*
      (freeMaxwellBoltzmannWeight L ξ (A+U)*W (A+U)+
        freeMaxwellBoltzmannWeight L ξ (A-U)*W (A-U)) := by
  have hn (A : NoncompactGaugeConfig L) : W (A-U)=W A := by
    have h := hp (A-U)
    rw [sub_add_cancel] at h
    exact h.symm
  have hD' : gaugeDivergence (-U)=0 := by
    change gaugeDivergenceLinear L (-U)=0
    rw [map_neg,show gaugeDivergenceLinear L U=0 from hD,neg_zero]
  have hg₁ := gaugeFixingAction_add_divergenceZero ξ A U hD
  have hg₂ : gaugeFixingAction ξ (A-U)=gaugeFixingAction ξ A := by
    rw [sub_eq_add_neg,gaugeFixingAction_add_divergenceZero ξ A (-U) hD']
  have h := maxwellAction_parallelogram A U
  have hp' : maxwellAction (A+U)≤maxwellAction A+E ∨
      maxwellAction (A-U)≤maxwellAction A+E := by
    by_contra! hbad
    linarith
  rw [hp,hn,mul_add]
  rcases hp' with h₁|h₂
  · have hle : freeMaxwellBoltzmannWeight L ξ A≤Real.exp E*freeMaxwellBoltzmannWeight L ξ (A+U) := by
      rw [freeMaxwellBoltzmannWeight,freeMaxwellBoltzmannWeight,hg₁,← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hh := mul_le_mul_of_nonneg_right hle (hW0 A)
    rw [mul_assoc] at hh
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hW0 A))))
  · have hle : freeMaxwellBoltzmannWeight L ξ A≤Real.exp E*freeMaxwellBoltzmannWeight L ξ (A-U) := by
      rw [freeMaxwellBoltzmannWeight,freeMaxwellBoltzmannWeight,hg₂,← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hh := mul_le_mul_of_nonneg_right hle (hW0 A)
    rw [mul_assoc] at hh
    exact hh.trans (le_add_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hW0 A))))

theorem periodicFiber_variance_lower (e₀ ξ : ℝ) (M P : ℝ) (hM : 2≤M) (hP : 1≤P) (hPM : P≤M)
    (v : NoncompactGaugeConfig L) (hmean : harmonicMean L v=0) (hdiv : gaugeDivergence v=0)
    (hS : maxwellAction v≤16)
    (ℓ : NoncompactGaugeConfig L→ₗ[ℝ] ℝ) (hℓ : ℓ v=1)
    (W : NoncompactGaugeConfig L→ℝ) (hW0 : ∀ A,0≤W A)
    (hp : ∀ A,W (A+P•v)=W A)
    (hI : IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A) (zeroModeDomain L e₀))
    (hI₂ : IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*(ℓ A)^2) (zeroModeDomain L e₀))
    (hZ : 0<shiftedFermionIntegral e₀ ξ W 0) :
    (1/36:ℝ)*Real.exp (-17*M^2)≤fermionWeightedExpectation e₀ ξ W (fun A ↦ (ℓ A)^2) := by
  classical
  let μ := volume.restrict (zeroModeDomain L e₀)
  let w (A : NoncompactGaugeConfig L) := freeMaxwellBoltzmannWeight L ξ A*W A
  have hw (A : NoncompactGaugeConfig L) : 0≤w A := mul_nonneg (Real.exp_nonneg _) (hW0 A)
  let U := P•v
  have hU : harmonicMean L U=0 := by unfold U; rw [map_smul,hmean,smul_zero]
  have hU' : harmonicMean L (-U)=0 := by rw [map_neg,hU,neg_zero]
  have hd : gaugeDivergence U=0 := by
    change gaugeDivergenceLinear L (P•v)=0
    rw [map_smul,show gaugeDivergenceLinear L v=0 from hdiv,smul_zero]
  have hSU : maxwellAction U≤16*M^2 := by
    unfold U
    rw [maxwellAction_dilate]
    nlinarith [mul_le_mul_of_nonneg_left hS (sq_nonneg P),pow_le_pow_left₀ (by linarith : 0≤P) hPM 2]
  have hℓU : ℓ U=P := by unfold U; rw [map_smul,hℓ,smul_eq_mul,mul_one]
  have hpair A := maxwellWeight_periodic_pairing ξ (16*M^2) A U hSU hd W hW0 hp
  let s : Set (NoncompactGaugeConfig L) := {A | |ℓ A|<1/6}
  have hs : MeasurableSet s := (isOpen_lt ℓ.continuous_of_finiteDimensional.abs continuous_const).measurableSet
  let N := s.indicator w
  let F := sᶜ.indicator w
  have hiN : Integrable N μ := hI.indicator hs
  have hiF : Integrable F μ := hI.indicator hs.compl
  have hnon (A : NoncompactGaugeConfig L) : 0≤F A := Set.indicator_nonneg (fun a _ ↦ hw a) A
  have hpt (A : NoncompactGaugeConfig L) :
      N A≤Real.exp (16*M^2)*(F (A+U)+F (A-U)) := by
    by_cases hA : A∈s
    · have hA' : |ℓ A|<1/6 := hA
      have hl := abs_lt.mp hA'
      have h₁ : A+U∉s := by
        intro h
        have hh := abs_lt.mp (show |ℓ (A+U)|<1/6 from h)
        rw [map_add,hℓU] at hh
        linarith [hh.2,hl.1]
      have h₂ : A-U∉s := by
        intro h
        have hh := abs_lt.mp (show |ℓ (A-U)|<1/6 from h)
        rw [map_sub,hℓU] at hh
        linarith [hh.1,hl.2]
      simp only [N,F,Set.indicator_of_mem hA,
        Set.indicator_of_mem (show A+U∈sᶜ from h₁),Set.indicator_of_mem (show A-U∈sᶜ from h₂)]
      exact hpair A
    · rw [show N A=0 from Set.indicator_of_notMem hA _]
      exact mul_nonneg (Real.exp_nonneg _) (add_nonneg (hnon _) (hnon _))
  let Tplus := MeasurableEquiv.addRight U
  let Tminus := MeasurableEquiv.addRight (-U)
  have hTplus := zeroModeDomain_measurePreserving_meanZeroShift e₀ U hU
  have hTminus := zeroModeDomain_measurePreserving_meanZeroShift e₀ (-U) hU'
  have hIplus : Integrable (fun A ↦ F (A+U)) μ := hTplus.integrable_comp_of_integrable hiF
  have hIminus : Integrable (fun A ↦ F (A-U)) μ := by
    simp_rw [sub_eq_add_neg]
    exact hTminus.integrable_comp_of_integrable hiF
  have hFplus : (∫ A,F (A+U) ∂μ)=∫ A,F A ∂μ := hTplus.integral_comp' F
  have hFminus : (∫ A,F (A-U) ∂μ)=∫ A,F A ∂μ := by
    simp_rw [sub_eq_add_neg]
    exact hTminus.integral_comp' F
  have hNF := integral_mono hiN ((hIplus.add hIminus).const_mul (Real.exp (16*M^2))) hpt
  simp only [Pi.add_apply,integral_const_mul,integral_add hIplus hIminus,hFplus,hFminus] at hNF
  have hsum : (∫ A,w A ∂μ)=(∫ A,N A ∂μ)+(∫ A,F A ∂μ) := by
    rw [← integral_add hiN hiF]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun A ↦ by
      by_cases hA : A∈s <;> simp [N,F,hA]
  have hfar : 0≤∫ A,F A ∂μ := integral_nonneg hnon
  have hZ' : (∫ A,w A ∂μ)=shiftedFermionIntegral e₀ ξ W 0 := by simp [w,μ,shiftedFermionIntegral]
  have hmass : shiftedFermionIntegral e₀ ξ W 0≤Real.exp (17*M^2)*∫ A,F A ∂μ := by
    rw [← hZ',hsum]
    have h₁ : 1≤Real.exp (16*M^2) := Real.one_le_exp_iff.mpr (by positivity)
    have h₂ : (3:ℝ)≤Real.exp (M^2) := by
      linarith [Real.add_one_le_exp (M^2),sq_nonneg (M-2)]
    have h₃ : 2*Real.exp (16*M^2)+1≤Real.exp (17*M^2) := by
      rw [show 17*M^2=16*M^2+M^2 by ring,Real.exp_add]
      nlinarith [mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg (16*M^2))]
    nlinarith [mul_le_mul_of_nonneg_right h₃ hfar]
  have hm : (1/36:ℝ)*(∫ A,F A ∂μ)≤∫ A,w A*(ℓ A)^2 ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono (hiF.const_mul _) hI₂
    intro A
    by_cases hA : A∈s
    · simp only [F,Set.indicator_of_notMem (show A∉sᶜ from by simpa using hA),mul_zero]
      exact mul_nonneg (hw A) (sq_nonneg _)
    · have hh : (1/6:ℝ)≤|ℓ A| := le_of_not_gt hA
      have hsq : (1/36:ℝ)≤(ℓ A)^2 := by nlinarith [sq_abs (ℓ A),pow_le_pow_left₀ (by norm_num : 0≤(1/6:ℝ)) hh 2]
      simp only [F,Set.indicator_of_mem (show A∈sᶜ from hA)]
      rw [mul_comm (1/36:ℝ)]
      exact mul_le_mul_of_nonneg_left hsq (hw A)
  have hmul : Real.exp (-17*M^2)*shiftedFermionIntegral e₀ ξ W 0≤∫ A,F A ∂μ := by
    rw [show -17*M^2= -(17*M^2) by ring,Real.exp_neg]
    have h := mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr (Real.exp_nonneg (17*M^2)))
    rw [← mul_assoc,inv_mul_cancel₀ (Real.exp_pos _).ne',one_mul] at h
    exact h
  unfold fermionWeightedExpectation
  apply (le_div_iff₀ hZ).mpr
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hmul (by norm_num : 0≤(1/36:ℝ))).trans hm

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
