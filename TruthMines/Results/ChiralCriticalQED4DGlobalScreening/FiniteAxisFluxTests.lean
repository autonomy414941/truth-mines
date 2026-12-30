/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteAxisFluxFourier
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteScreeningTheorems

/-! # Real field-strength tests realizing the full momentum flux mode -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

def axisFluxPlaquetteTest (α : Fin 4) (q : Site4D L) (x : Site4D L) (μ ν : Fin 4) : ℂ :=
  if μ=α then -star (finiteWavehat q ν)*latticeCharacter (-q) x else 0

def axisFluxRealTest (α : Fin 4) (q : Site4D L) : Site4D L→Fin 4→Fin 4→ℝ :=
  fun x μ ν ↦ (axisFluxPlaquetteTest α q x μ ν).re

def axisFluxImagTest (α : Fin 4) (q : Site4D L) : Site4D L→Fin 4→Fin 4→ℝ :=
  fun x μ ν ↦ (axisFluxPlaquetteTest α q x μ ν).im

def axisFluxRealSource (α : Fin 4) (q : Site4D L) : NoncompactGaugeConfig L :=
  fun p ↦ (axisFluxComplexSource α q p.1 p.2).re

def axisFluxImagSource (α : Fin 4) (q : Site4D L) : NoncompactGaugeConfig L :=
  fun p ↦ (axisFluxComplexSource α q p.1 p.2).im

theorem axisFluxRealSource_mean (α : Fin 4) (q : Site4D L) (hq : q≠0) (ν : Fin 4) :
    ∑ x : Site4D L,axisFluxRealSource α q (x,ν)=0 := by
  unfold axisFluxRealSource
  rw [← Complex.re_sum,axisFluxComplexSource_sum α q hq ν,Complex.zero_re]

theorem axisFluxImagSource_mean (α : Fin 4) (q : Site4D L) (hq : q≠0) (ν : Fin 4) :
    ∑ x : Site4D L,axisFluxImagSource α q (x,ν)=0 := by
  unfold axisFluxImagSource
  rw [← Complex.im_sum,axisFluxComplexSource_sum α q hq ν,Complex.zero_im]

theorem axisFluxPlaquetteTest_pairing (A : NoncompactGaugeConfig L) (α : Fin 4) (q : Site4D L) :
    ∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,axisFluxPlaquetteTest α q x μ ν*(fieldStrength A μ ν x:ℂ)=
      ∑ x : Site4D L,∑ ν : Fin 4,axisFluxComplexSource α q x ν*(A (x,ν):ℂ) := by
  calc
    _ = ∑ x : Site4D L,∑ ν : Fin 4,
        (-star (finiteWavehat q ν))*latticeCharacter (-q) x*(fieldStrength A α ν x:ℂ) := by
      apply Finset.sum_congr rfl
      intro x _
      unfold axisFluxPlaquetteTest
      rw [Finset.sum_eq_single α]
      · simp
      · intro μ _ hμ; simp [hμ]
      · simp
    _ = ∑ ν : Fin 4,(-star (finiteWavehat q ν))*
        finiteLatticeFourier (fun x ↦ (fieldStrength A α ν x:ℂ)) q := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ν _
      unfold finiteLatticeFourier
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [latticeCharacter_conj]
      ring
    _ = finiteLatticeFourier (fun x ↦ (axisFluxDiv A α x:ℂ)) q := by
      simp_rw [axisFluxDiv_full_sum,Complex.ofReal_sum,finiteLatticeFourier_sum,
        finiteLatticeFourier_bwdDiff]
    _ = _ := by
      rw [axisFluxDiv_fourier]
      unfold realLinkFourier finiteLatticeFourier axisFluxComplexSource
      simp_rw [Finset.mul_sum,latticeCharacter_conj]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro ν _
      ring

theorem axisFluxRealTest_pairing (A : NoncompactGaugeConfig L) (α : Fin 4) (q : Site4D L) :
    fieldStrengthPairing (axisFluxRealTest α q) A=linkSourceLinear (axisFluxRealSource α q) A := by
  have h := congrArg Complex.re (axisFluxPlaquetteTest_pairing A α q)
  unfold fieldStrengthPairing axisFluxRealTest linkSourceLinear axisFluxRealSource
  simpa only [LinearMap.coe_mk,AddHom.coe_mk,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using h

theorem axisFluxImagTest_pairing (A : NoncompactGaugeConfig L) (α : Fin 4) (q : Site4D L) :
    fieldStrengthPairing (axisFluxImagTest α q) A=linkSourceLinear (axisFluxImagSource α q) A := by
  have h := congrArg Complex.im (axisFluxPlaquetteTest_pairing A α q)
  unfold fieldStrengthPairing axisFluxImagTest linkSourceLinear axisFluxImagSource
  simpa only [LinearMap.coe_mk,AddHom.coe_mk,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add] using h

theorem fullMomentumAxisFluxMode_normSq_split (A : NoncompactGaugeConfig L) (α : Fin 4) (k : Fin 4→ℤ)
    (hk : 0<axisMomentumSq L α k) :
    Complex.normSq (fullMomentumAxisFluxMode α k A)=
      (axisMomentumSq L α k*(Fintype.card (Site4D L):ℝ))⁻¹*
        ((fieldStrengthPairing (axisFluxRealTest α (fun i ↦ (k i:ZMod (L i)))) A)^2+
         (fieldStrengthPairing (axisFluxImagTest α (fun i ↦ (k i:ZMod (L i)))) A)^2) := by
  rw [fullMomentumAxisFluxMode_source,Complex.normSq_mul,Complex.normSq_ofReal]
  have hcard : 0<(Fintype.card (Site4D L):ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : 0≤axisMomentumSq L α k*(Fintype.card (Site4D L):ℝ) := (mul_pos hk hcard).le
  rw [one_div,← pow_two,inv_pow,Real.sq_sqrt hs,Complex.normSq_apply]
  rw [axisFluxRealTest_pairing,axisFluxImagTest_pairing]
  congr 1
  unfold linkSourceLinear axisFluxRealSource axisFluxImagSource
  simp only [LinearMap.coe_mk,AddHom.coe_mk,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,zero_add]
  ring

theorem freeMaxwell_axisFlux_pair_variance (e₀ : ℝ) (he : 0<e₀) (α : Fin 4) (q : Site4D L) (hq : q≠0) :
    freeMaxwellExpectation L e₀ 1 (fun A ↦ (fieldStrengthPairing (axisFluxRealTest α q) A)^2)+
      freeMaxwellExpectation L e₀ 1 (fun A ↦ (fieldStrengthPairing (axisFluxImagTest α q) A)^2)=
        (Fintype.card (Site4D L):ℝ)*transverseMomentumSq α q := by
  simp_rw [axisFluxRealTest_pairing,axisFluxImagTest_pairing]
  rw [freeMaxwellSource_fourierVariance e₀ he _ (axisFluxRealSource_mean α q hq),
    freeMaxwellSource_fourierVariance e₀ he _ (axisFluxImagSource_mean α q hq)]
  rw [← mul_add]
  simp only [realLinkFourier,axisFluxRealSource,axisFluxImagSource]
  -- Exchange the component and momentum sums before combining re/im energy.
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k ν ↦ (finiteMomentumSq k)⁻¹*
      Complex.normSq (finiteLatticeFourier (fun x ↦ (axisFluxComplexSource α q x ν).re) k)),
    Finset.sum_comm (f := fun k ν ↦ (finiteMomentumSq k)⁻¹*
      Complex.normSq (finiteLatticeFourier (fun x ↦ (axisFluxComplexSource α q x ν).im) k)),
    ← Finset.sum_add_distrib]
  simp_rw [finiteWeightedFourier_energy_re_im]
  rw [axisFluxComplexSource_energy α q hq]
  have hn : (Fintype.card (Site4D L):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hn]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
