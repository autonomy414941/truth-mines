/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteComplexFourier

/-! # Exact full momentum flux test on the finite torus -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

private theorem erase_univ_eq_filter (α : Fin 4) :
    (Finset.univ : Finset (Fin 4)).erase α=Finset.univ.filter (·≠α) := by
  ext ν
  simp

def transverseMomentumSq (α : Fin 4) (q : Site4D L) : ℝ :=
  ∑ ν ∈ Finset.univ.filter (·≠α),Complex.normSq (finiteWavehat q ν)

theorem axisMomentumSq_eq_transverse (α : Fin 4) (q : Fin 4→ℤ) :
    axisMomentumSq L α q=transverseMomentumSq α (fun μ ↦ (q μ:ZMod (L μ))) := by
  unfold axisMomentumSq transverseMomentumSq
  apply Finset.sum_congr rfl
  intro ν _
  have h : finiteWavehat (L := L) (fun μ ↦ (q μ:ZMod (L μ))) ν=
      brillouinWavehat (fun μ ↦ 2*Real.pi*(q μ:ℝ)/(L μ:ℝ)) ν := by
    unfold finiteWavehat brillouinWavehat
    rw [ZMod.stdAddChar_coe]
    congr 2
    push_cast
    ring
  rw [h,brillouinWavehat_normSq]
  congr 3
  ring

theorem transverseMomentumSq_add (α : Fin 4) (q : Site4D L) :
    transverseMomentumSq α q+Complex.normSq (finiteWavehat q α)=finiteMomentumSq q := by
  unfold transverseMomentumSq finiteMomentumSq
  rw [← Finset.sum_erase_add _ _ (mem_univ α)]
  congr 1
  rw [erase_univ_eq_filter]

def axisFluxAmplitude (α : Fin 4) (q : Site4D L) (ν : Fin 4) : ℂ :=
  if ν=α then (transverseMomentumSq α q:ℂ) else -star (finiteWavehat q ν)*finiteWavehat q α

theorem axisFluxAmplitude_normSq (α : Fin 4) (q : Site4D L) :
    ∑ ν : Fin 4,Complex.normSq (axisFluxAmplitude α q ν)=
      transverseMomentumSq α q*finiteMomentumSq q := by
  rw [← Finset.sum_erase_add _ _ (mem_univ α)]
  simp only [axisFluxAmplitude,ite_true,Complex.normSq_ofReal]
  have h (ν : Fin 4) (hν : ν∈(Finset.univ : Finset (Fin 4)).erase α) :
      Complex.normSq (if ν=α then (transverseMomentumSq α q:ℂ)
        else -star (finiteWavehat q ν)*finiteWavehat q α)=
      Complex.normSq (finiteWavehat q ν)*Complex.normSq (finiteWavehat q α) := by
    rw [ite_eq_right (Finset.ne_of_mem_erase hν),Complex.normSq_mul,Complex.normSq_neg,
      ← starRingEnd_apply,Complex.normSq_conj]
  rw [Finset.sum_congr rfl h,← Finset.sum_mul]
  rw [erase_univ_eq_filter,← transverseMomentumSq,← transverseMomentumSq_add α q]
  ring

omit [∀ μ, NeZero (L μ)] in
theorem axisFluxDiv_full_sum (A : NoncompactGaugeConfig L) (α : Fin 4) (x : Site4D L) :
    axisFluxDiv A α x=∑ ν : Fin 4,bwdDiff ν (fun y ↦ fieldStrength A α ν y) x := by
  unfold axisFluxDiv
  rw [← erase_univ_eq_filter,← Finset.sum_erase_add _ _ (mem_univ α)]
  simp [fieldStrength,bwdDiff]

theorem fieldStrength_fourier (A : NoncompactGaugeConfig L) (q : Site4D L) (μ ν : Fin 4) :
    finiteLatticeFourier (fun x ↦ (fieldStrength A μ ν x:ℂ)) q=
      finiteWavehat q μ*realLinkFourier A q ν-finiteWavehat q ν*realLinkFourier A q μ := by
  have he : (fun x ↦ (fieldStrength A μ ν x:ℂ))=
      (fun x ↦ (fwdDiff μ (fun y ↦ A (y,ν)) x:ℂ))-
      (fun x ↦ (fwdDiff ν (fun y ↦ A (y,μ)) x:ℂ)) := by
    funext x; simp [fieldStrength]
  rw [he,finiteLatticeFourier_sub,finiteLatticeFourier_fwdDiff,finiteLatticeFourier_fwdDiff]
  rfl

theorem axisFluxDiv_fourier (A : NoncompactGaugeConfig L) (q : Site4D L) (α : Fin 4) :
    finiteLatticeFourier (fun x ↦ (axisFluxDiv A α x:ℂ)) q=
      ∑ ν : Fin 4,axisFluxAmplitude α q ν*realLinkFourier A q ν := by
  simp_rw [axisFluxDiv_full_sum,Complex.ofReal_sum,finiteLatticeFourier_sum,finiteLatticeFourier_bwdDiff,
    fieldStrength_fourier]
  rw [← Finset.sum_erase_add _ _ (mem_univ α),
    ← Finset.sum_erase_add _ (fun ν ↦ axisFluxAmplitude α q ν*realLinkFourier A q ν) (mem_univ α)]
  simp only [sub_self,mul_zero,add_zero,axisFluxAmplitude,ite_true]
  have he (ν : Fin 4) (hν : ν∈(Finset.univ : Finset (Fin 4)).erase α) :
      (-star (finiteWavehat q ν))*(finiteWavehat q α*realLinkFourier A q ν-
        finiteWavehat q ν*realLinkFourier A q α)=
      (-star (finiteWavehat q ν)*finiteWavehat q α)*realLinkFourier A q ν+
        (Complex.normSq (finiteWavehat q ν):ℂ)*realLinkFourier A q α := by
    rw [← Complex.mul_conj,starRingEnd_apply]
    ring
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,← Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro ν hν
    rw [ite_eq_right (Finset.ne_of_mem_erase hν)]
  · congr 1
    unfold transverseMomentumSq
    rw [erase_univ_eq_filter,Complex.ofReal_sum]

def axisFluxComplexSource (α : Fin 4) (q : Site4D L) (x : Site4D L) (ν : Fin 4) : ℂ :=
  axisFluxAmplitude α q ν*latticeCharacter (-q) x

theorem fullMomentumAxisFluxMode_source (A : NoncompactGaugeConfig L) (α : Fin 4) (q : Fin 4→ℤ) :
    fullMomentumAxisFluxMode α q A=
      ((1/Real.sqrt (axisMomentumSq L α q*(Fintype.card (Site4D L):ℝ)):ℝ):ℂ)*
      ∑ x : Site4D L,∑ ν : Fin 4,axisFluxComplexSource α (fun i ↦ (q i:ZMod (L i))) x ν*(A (x,ν):ℂ) := by
  unfold fullMomentumAxisFluxMode
  simp_rw [fullMomentumPhase_eq_character]
  change _*finiteLatticeFourier (fun x ↦ (axisFluxDiv A α x:ℂ)) _=_
  rw [axisFluxDiv_fourier]
  congr 1
  unfold realLinkFourier finiteLatticeFourier axisFluxComplexSource
  simp_rw [Finset.mul_sum,latticeCharacter_conj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro ν _
  ring

theorem axisFluxComplexSource_fourier (α : Fin 4) (q k : Site4D L) (ν : Fin 4) :
    finiteLatticeFourier (fun x ↦ axisFluxComplexSource α q x ν) k=
      if -q=k then axisFluxAmplitude α q ν*(Fintype.card (Site4D L):ℂ) else 0 :=
  finiteLatticeFourier_character (-q) k (axisFluxAmplitude α q ν)

theorem axisFluxComplexSource_sum (α : Fin 4) (q : Site4D L) (hq : q≠0) (ν : Fin 4) :
    ∑ x : Site4D L,axisFluxComplexSource α q x ν=0 := by
  unfold axisFluxComplexSource
  rw [← Finset.mul_sum,latticeCharacter_sum,ite_eq_right (neg_ne_zero.mpr hq),mul_zero]

theorem axisFluxComplexSource_energy (α : Fin 4) (q : Site4D L) (hq : q≠0) :
    ∑ ν : Fin 4,∑ k : Site4D L,(finiteMomentumSq k)⁻¹*
      Complex.normSq (finiteLatticeFourier (fun x ↦ axisFluxComplexSource α q x ν) k)=
      (Fintype.card (Site4D L):ℝ)^2*transverseMomentumSq α q := by
  have h (ν : Fin 4) :
      (∑ k : Site4D L,(finiteMomentumSq k)⁻¹*
        Complex.normSq (finiteLatticeFourier (fun x ↦ axisFluxComplexSource α q x ν) k))=
      (finiteMomentumSq q)⁻¹*(Complex.normSq (axisFluxAmplitude α q ν)*(Fintype.card (Site4D L):ℝ)^2) := by
    rw [Finset.sum_eq_single (-q)]
    · simp only [axisFluxComplexSource_fourier,ite_true,finiteMomentumSq_neg,Complex.normSq_mul,
        Complex.normSq_natCast,pow_two]
    · intro k _ hk
      rw [axisFluxComplexSource_fourier,ite_eq_right (Ne.symm hk),map_zero,mul_zero]
    · simp
  simp_rw [h,← Finset.mul_sum,← Finset.sum_mul,axisFluxAmplitude_normSq]
  field_simp [(finiteMomentumSq_pos q hq).ne']

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
