/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RegularizedMaxwellPotential

/-! # Exact regularized source energy and resolvent residual estimate -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem linkSourceLinear_parseval (J A : NoncompactGaugeConfig L) :
    linkSourceLinear J A=(Fintype.card (Site4D L):ℝ)⁻¹*
      ∑ q : Site4D L,∑ ν : Fin 4,(realLinkFourier J q ν*star (realLinkFourier A q ν)).re := by
  have hν (ν : Fin 4) :
      (∑ q : Site4D L,(realLinkFourier J q ν*star (realLinkFourier A q ν)).re)=
        (Fintype.card (Site4D L):ℝ)*∑ x : Site4D L,J (x,ν)*A (x,ν) := by
    have h := congrArg Complex.re (finiteLatticeFourier_cross_parseval
      (fun x ↦ (J (x,ν):ℂ)) (fun x ↦ (A (x,ν):ℂ)))
    change (∑ q : Site4D L,realLinkFourier J q ν*star (realLinkFourier A q ν)).re=_ at h
    rw [Complex.re_sum] at h
    simpa only [← starRingEnd_apply,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,Complex.re_sum,Complex.im_sum,zero_mul,
      mul_zero,sub_zero,add_zero] using h
  change (∑ x : Site4D L,∑ ν : Fin 4,J (x,ν)*A (x,ν))=_
  rw [Finset.sum_comm,Finset.sum_comm (f := fun q ν ↦
    (realLinkFourier J q ν*star (realLinkFourier A q ν)).re)]
  simp_rw [hν,← Finset.mul_sum,← mul_assoc]
  rw [inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]

def regularizedSourceQuadratic (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L) : ℝ :=
  linkSourceLinear J (regularizedSourcePotential δ hδ J)

theorem regularizedSourceQuadratic_fourier (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L) :
    regularizedSourceQuadratic δ hδ J=(Fintype.card (Site4D L):ℝ)⁻¹*
      ∑ q : Site4D L,(δ+finiteMomentumSq q)⁻¹*∑ ν : Fin 4,Complex.normSq (realLinkFourier J q ν) := by
  unfold regularizedSourceQuadratic
  rw [linkSourceLinear_parseval]
  simp_rw [regularizedSourcePotential_fourier]
  have h (q : Site4D L) (ν : Fin 4) :
      (realLinkFourier J q ν*star (realLinkFourier J q ν/((δ:ℂ)+(finiteMomentumSq q:ℂ)))).re=
        (δ+finiteMomentumSq q)⁻¹*Complex.normSq (realLinkFourier J q ν) := by
    change (realLinkFourier J q ν*(starRingEnd ℂ)
      (realLinkFourier J q ν/((δ:ℂ)+(finiteMomentumSq q:ℂ)))).re=_
    rw [map_div₀,map_add,Complex.conj_ofReal,Complex.conj_ofReal,← mul_div_assoc,Complex.mul_conj,
      ← Complex.ofReal_add,← Complex.ofReal_div,Complex.ofReal_re]
    ring
  simp_rw [h,Finset.mul_sum]

theorem regularizedSourceQuadratic_nonneg (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L) :
    0≤regularizedSourceQuadratic δ hδ J := by
  rw [regularizedSourceQuadratic_fourier]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ ↦
    mul_nonneg (inv_nonneg.mpr (add_nonneg hδ.le (finiteMomentumSq_nonneg q)))
      (Finset.sum_nonneg fun ν _ ↦ Complex.normSq_nonneg _))

theorem regularizedSourceQuadratic_le_free (δ : ℝ) (hδ : 0<δ) (e₀ : ℝ) (he : 0<e₀)
    (J : NoncompactGaugeConfig L) (hJ : ∀ ν,∑ x : Site4D L,J (x,ν)=0) :
    regularizedSourceQuadratic δ hδ J≤freeMaxwellExpectation L e₀ 1 (fun A ↦ (linkSourceLinear J A)^2) := by
  rw [regularizedSourceQuadratic_fourier,freeMaxwellSource_fourierVariance e₀ he J hJ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro q _
  by_cases hq : q=0
  · subst q
    simp [realLinkFourier_zero J hJ]
  · exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (finiteMomentumSq_pos q hq) (by linarith))
      (Finset.sum_nonneg fun ν _ ↦ Complex.normSq_nonneg _)

theorem regularizedSourcePotential_square_norm (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L) :
    ∑ x : Site4D L,∑ ν : Fin 4,(regularizedSourcePotential δ hδ J (x,ν))^2=
      (Fintype.card (Site4D L):ℝ)⁻¹*∑ q : Site4D L,(δ+finiteMomentumSq q)⁻¹^2*
        ∑ ν : Fin 4,Complex.normSq (realLinkFourier J q ν) := by
  let v := regularizedSourcePotential δ hδ J
  simp only [pow_two]
  change linkSourceLinear v v=_
  rw [linkSourceLinear_parseval]
  have h (q : Site4D L) (ν : Fin 4) :
      (realLinkFourier v q ν*star (realLinkFourier v q ν)).re=
        (δ+finiteMomentumSq q)⁻¹^2*Complex.normSq (realLinkFourier J q ν) := by
    rw [← starRingEnd_apply,Complex.mul_conj,Complex.ofReal_re]
    change Complex.normSq (realLinkFourier (regularizedSourcePotential δ hδ J) q ν)=_
    rw [regularizedSourcePotential_fourier,Complex.normSq_div,← Complex.ofReal_add,Complex.normSq_ofReal]
    rw [← pow_two,div_eq_mul_inv,← inv_pow]
    ring
  simp_rw [h,pow_two,Finset.mul_sum]

theorem regularizedSourcePotential_pairing (δ : ℝ) (hδ : 0<δ) (J A : NoncompactGaugeConfig L) :
    (∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,
        fwdDiff μ (fun y ↦ A (y,ν)) x*
          fwdDiff μ (fun y ↦ regularizedSourcePotential δ hδ J (y,ν)) x)=
      linkSourceLinear J A-δ*linkSourceLinear (regularizedSourcePotential δ hδ J) A := by
  let v := regularizedSourcePotential δ hδ J
  have h (ν : Fin 4) (x : Site4D L) :
      gaugeDivergence (gaugeGradient (fun y ↦ v (y,ν))) x=δ*v (x,ν)-J (x,ν) := by
    have he := congrFun (regularizedSiteInverse_eq δ hδ (fun x ↦ J (x,ν))) x
    rw [regularizedSiteOperator_apply] at he
    change δ*v (x,ν)-gaugeDivergence (gaugeGradient (fun y ↦ v (y,ν))) x=J (x,ν) at he
    linarith
  calc
    _ = ∑ ν : Fin 4,∑ x : Site4D L,∑ μ : Fin 4,
        gaugeGradient (fun y ↦ v (y,ν)) (x,μ)*gaugeGradient (fun y ↦ A (y,ν)) (x,μ) := by
      simp_rw [gaugeGradient]
      calc
        _ = ∑ x : Site4D L,∑ ν : Fin 4,∑ μ : Fin 4,
            fwdDiff μ (fun y ↦ v (y,ν)) x*fwdDiff μ (fun y ↦ A (y,ν)) x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro ν _
          apply Finset.sum_congr rfl
          intro μ _
          exact mul_comm _ _
        _ = _ := Finset.sum_comm
    _ = _ := by
      have he (ν : Fin 4) : (∑ x : Site4D L,∑ μ : Fin 4,
          gaugeGradient (fun y ↦ v (y,ν)) (x,μ)*gaugeGradient (fun y ↦ A (y,ν)) (x,μ))=
          ∑ x : Site4D L,(J (x,ν)-δ*v (x,ν))*A (x,ν) := by
        rw [sum_gradient_mul,← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [h ν x]
        ring
      simp_rw [he,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
      change _=(∑ x : Site4D L,∑ ν : Fin 4,J (x,ν)*A (x,ν))-
        δ*∑ x : Site4D L,∑ ν : Fin 4,v (x,ν)*A (x,ν)
      rw [Finset.sum_comm (f := fun x ν ↦ J (x,ν)*A (x,ν)),
        Finset.sum_comm (f := fun x ν ↦ v (x,ν)*A (x,ν))]


theorem regularizedMaxwell_energy_identity (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L) :
    2*(maxwellAction (regularizedSourcePotential δ hδ J)+
      gaugeFixingAction 1 (regularizedSourcePotential δ hδ J))+
        δ*(∑ x : Site4D L,∑ ν : Fin 4,(regularizedSourcePotential δ hδ J (x,ν))^2)=
      regularizedSourceQuadratic δ hδ J := by
  rw [maxwellAction_hodge]
  have h := regularizedSourcePotential_pairing δ hδ J (regularizedSourcePotential δ hδ J)
  unfold regularizedSourceQuadratic
  simp only [pow_two] at *
  change _+δ*linkSourceLinear (regularizedSourcePotential δ hδ J) (regularizedSourcePotential δ hδ J)=_
  linarith

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
