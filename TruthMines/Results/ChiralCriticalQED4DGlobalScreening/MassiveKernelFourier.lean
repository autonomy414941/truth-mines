/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RegularizedMaxwellEnergy
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveWardSawtooth
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteLawTranslation

/-! # Finite convolution and the midpoint Fourier phase

Fourier analysis is on the actual periodic lattice.  The translated
kernel is indexed with its first and second link directions in the
same order as the bilinear convolution.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem finiteLatticeFourier_translate (f : Site4D L→ℂ) (q z : Site4D L) :
    finiteLatticeFourier (fun x ↦ f (x+z)) q=
      latticeCharacter q z*finiteLatticeFourier f q := by
  unfold finiteLatticeFourier
  rw [Finset.mul_sum]
  have he (x : Site4D L) :
      f (x+z)*star (latticeCharacter q x)=latticeCharacter q z*
        (f (x+z)*star (latticeCharacter q (x+z))) := by
    rw [latticeCharacter_add,star_mul]
    have hz : latticeCharacter q z*star (latticeCharacter q z)=1 := by
      rw [← starRingEnd_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,latticeCharacter_norm]
      norm_num
    calc
      _ = (latticeCharacter q z*star (latticeCharacter q z))*
        (f (x+z)*star (latticeCharacter q x)) := by rw [hz,one_mul]
      _ = _ := by ring
  simp_rw [he]
  exact Equiv.sum_comp (siteTranslationEquiv z) (fun x ↦ latticeCharacter q z*(f x*star (latticeCharacter q x)))

def latticeKernelQuadratic (K : Fin 4→Fin 4→Site4D L→ℝ) (v : NoncompactGaugeConfig L) : ℝ :=
  ∑ μ : Fin 4,∑ ν : Fin 4,∑ z : Site4D L,K μ ν z*
    ∑ x : Site4D L,v (x,μ)*v (x+z,ν)

def latticeKernelFourierSymbol (K : Fin 4→Fin 4→Site4D L→ℝ) (q : Site4D L)
    (μ ν : Fin 4) : ℂ :=
  ∑ z : Site4D L,(K μ ν z:ℂ)*star (latticeCharacter q z)

theorem realLinkCrossCorrelation_fourier (v : NoncompactGaugeConfig L) (μ ν : Fin 4) (z : Site4D L) :
    ∑ x : Site4D L,v (x,μ)*v (x+z,ν)=
      (Fintype.card (Site4D L):ℝ)⁻¹*∑ q : Site4D L,
        (realLinkFourier v q μ*star (realLinkFourier v q ν)*star (latticeCharacter q z)).re := by
  have h := congrArg Complex.re (finiteLatticeFourier_cross_parseval
    (fun x ↦ (v (x,μ):ℂ)) (fun x ↦ (v (x+z,ν):ℂ)))
  simp_rw [finiteLatticeFourier_translate (fun x ↦ (v (x,ν):ℂ)) _ z] at h
  change (∑ q : Site4D L,realLinkFourier v q μ*star (latticeCharacter q z*realLinkFourier v q ν)).re=_ at h
  have hj (q : Site4D L) :
      realLinkFourier v q μ*star (latticeCharacter q z*realLinkFourier v q ν)=
        realLinkFourier v q μ*star (realLinkFourier v q ν)*star (latticeCharacter q z) := by
    rw [star_mul]; ring
  simp_rw [hj,Complex.re_sum] at h
  have h' : (∑ q : Site4D L,(realLinkFourier v q μ*star (realLinkFourier v q ν)*star (latticeCharacter q z)).re)=
      (Fintype.card (Site4D L):ℝ)*∑ x : Site4D L,v (x,μ)*v (x+z,ν) := by
    simpa only [← starRingEnd_apply,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,Complex.re_sum,Complex.im_sum,zero_mul,
      mul_zero,sub_zero,add_zero] using h
  rw [h',← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]

theorem latticeKernelQuadratic_fourier (K : Fin 4→Fin 4→Site4D L→ℝ) (v : NoncompactGaugeConfig L) :
    latticeKernelQuadratic K v=(Fintype.card (Site4D L):ℝ)⁻¹*
      ∑ q : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,
        (realLinkFourier v q μ*star (realLinkFourier v q ν)*latticeKernelFourierSymbol K q μ ν).re := by
  unfold latticeKernelQuadratic latticeKernelFourierSymbol
  simp_rw [realLinkCrossCorrelation_fourier]
  have h (μ ν : Fin 4) (z : Site4D L) :
      K μ ν z*((Fintype.card (Site4D L):ℝ)⁻¹*∑ q : Site4D L,
        (realLinkFourier v q μ*star (realLinkFourier v q ν)*star (latticeCharacter q z)).re)=
      (Fintype.card (Site4D L):ℝ)⁻¹*∑ q : Site4D L,
        (realLinkFourier v q μ*star (realLinkFourier v q ν)*
          ((K μ ν z:ℂ)*star (latticeCharacter q z))).re := by
    rw [mul_left_comm,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    rw [show realLinkFourier v q μ*star (realLinkFourier v q ν)*((K μ ν z:ℂ)*star (latticeCharacter q z))=
      (K μ ν z:ℂ)*(realLinkFourier v q μ*star (realLinkFourier v q ν)*star (latticeCharacter q z)) by ring]
    simp [Complex.mul_re]
  simp_rw [h,← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum,Complex.re_sum]
  have hcomm (μ ν : Fin 4) :
      (∑ z : Site4D L,∑ q : Site4D L,(realLinkFourier v q μ*star (realLinkFourier v q ν)*
          ((K μ ν z:ℂ)*star (latticeCharacter q z))).re)=
      ∑ q : Site4D L,∑ z : Site4D L,(realLinkFourier v q μ*star (realLinkFourier v q ν)*
          ((K μ ν z:ℂ)*star (latticeCharacter q z))).re := Finset.sum_comm
  simp_rw [hcomm]
  have hc (μ : Fin 4) :
      (∑ ν : Fin 4,∑ q : Site4D L,∑ z : Site4D L,(realLinkFourier v q μ*star (realLinkFourier v q ν)*
          ((K μ ν z:ℂ)*star (latticeCharacter q z))).re)=
      ∑ q : Site4D L,∑ ν : Fin 4,∑ z : Site4D L,(realLinkFourier v q μ*star (realLinkFourier v q ν)*
          ((K μ ν z:ℂ)*star (latticeCharacter q z))).re := Finset.sum_comm
  simp_rw [hc]
  exact Finset.sum_comm

/-- Complex Schur bound using both rows and columns; no positivity
of the operator itself is assumed. -/
theorem complexMatrixQuadratic_le_schur (M : Fin 4→Fin 4→ℂ) (u : Fin 4→ℂ) (C : ℝ)
    (hrow : ∀ μ,∑ ν,‖M μ ν‖≤C) (hcol : ∀ ν,∑ μ,‖M μ ν‖≤C) :
    (∑ μ,∑ ν,(u μ*star (u ν)*M μ ν).re)≤C*∑ μ,Complex.normSq (u μ) := by
  calc
    _ ≤ ∑ μ : Fin 4,∑ ν : Fin 4,‖M μ ν‖*((Complex.normSq (u μ)+Complex.normSq (u ν))/2) := by
      apply Finset.sum_le_sum
      intro μ _
      apply Finset.sum_le_sum
      intro ν _
      have hb := Complex.re_le_norm (u μ*star (u ν)*M μ ν)
      simp only [norm_mul,norm_star] at hb
      rw [mul_comm (‖u μ‖*‖u ν‖)] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (by
        simp only [Complex.normSq_eq_norm_sq]
        nlinarith [sq_nonneg (‖u μ‖-‖u ν‖)]) (norm_nonneg _))
    _ = (1/2:ℝ)*((∑ μ : Fin 4,Complex.normSq (u μ)*∑ ν : Fin 4,‖M μ ν‖)+
        ∑ ν : Fin 4,Complex.normSq (u ν)*∑ μ : Fin 4,‖M μ ν‖) := by
      simp_rw [← mul_div_assoc,mul_add,add_div,Finset.sum_add_distrib,← Finset.sum_div,Finset.mul_sum]
      rw [Finset.sum_comm (f := fun μ ν ↦ ‖M μ ν‖*Complex.normSq (u ν))]
      ring_nf
      simp only [Finset.sum_mul]
      simp [mul_comm,mul_left_comm,mul_assoc]
    _ ≤ (1/2:ℝ)*((∑ μ : Fin 4,Complex.normSq (u μ)*C)+
        ∑ ν : Fin 4,Complex.normSq (u ν)*C) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (Finset.sum_le_sum fun μ _ ↦ mul_le_mul_of_nonneg_left (hrow μ) (Complex.normSq_nonneg _))
        (Finset.sum_le_sum fun ν _ ↦ mul_le_mul_of_nonneg_left (hcol ν) (Complex.normSq_nonneg _))) (by norm_num)
    _ = _ := by rw [← Finset.sum_mul]; ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
