/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteMaxwellFourierCovariance

/-! # Complex-valued finite source Fourier energy

The real and imaginary parts of an actual complex test have total
spectral energy equal to that of the complex test; the treatment includes
self-conjugate (Nyquist) frequencies.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem finiteLatticeFourier_const_mul (a : ℂ) (f : Site4D L→ℂ) (q : Site4D L) :
    finiteLatticeFourier (fun x ↦ a*f x) q=a*finiteLatticeFourier f q := by
  unfold finiteLatticeFourier
  rw [Finset.mul_sum]
  simp_rw [mul_assoc]

theorem finiteLatticeFourier_star (f : Site4D L→ℂ) (q : Site4D L) :
    finiteLatticeFourier (fun x ↦ star (f x)) q=star (finiteLatticeFourier f (-q)) := by
  unfold finiteLatticeFourier
  simp [star_mul,mul_comm,latticeCharacter_conj]

theorem finiteLatticeFourier_ofReal_re (f : Site4D L→ℂ) (q : Site4D L) :
    finiteLatticeFourier (fun x ↦ (f x).re) q=
      (2:ℂ)⁻¹*(finiteLatticeFourier f q+star (finiteLatticeFourier f (-q))) := by
  have h : (fun x : Site4D L ↦ ((f x).re:ℂ))=
      fun x ↦ (2:ℂ)⁻¹*(f x+star (f x)) := by
    funext x
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.inv_re,Complex.inv_im] <;> ring
  rw [h,finiteLatticeFourier_const_mul]
  change _=(2:ℂ)⁻¹*_
  rw [show (fun x ↦ f x+star (f x))=f+(fun x ↦ star (f x)) from rfl,
    finiteLatticeFourier_add,finiteLatticeFourier_star]

theorem finiteLatticeFourier_ofReal_im (f : Site4D L→ℂ) (q : Site4D L) :
    finiteLatticeFourier (fun x ↦ (f x).im) q=
      (-Complex.I/2)*(finiteLatticeFourier f q-star (finiteLatticeFourier f (-q))) := by
  have h : (fun x : Site4D L ↦ ((f x).im:ℂ))=
      fun x ↦ (-Complex.I/2)*(f x-star (f x)) := by
    funext x
    apply Complex.ext <;>
      norm_num [div_eq_mul_inv,Complex.mul_re,Complex.mul_im,Complex.inv_re,Complex.inv_im] <;> ring
  rw [h,finiteLatticeFourier_const_mul]
  rw [show (fun x ↦ f x-star (f x))=f-(fun x ↦ star (f x)) from rfl,
    finiteLatticeFourier_sub,finiteLatticeFourier_star]

theorem finiteLatticeFourier_re_im_normSq (f : Site4D L→ℂ) (q : Site4D L) :
    Complex.normSq (finiteLatticeFourier (fun x ↦ (f x).re) q)+
      Complex.normSq (finiteLatticeFourier (fun x ↦ (f x).im) q)=
    (Complex.normSq (finiteLatticeFourier f q)+Complex.normSq (finiteLatticeFourier f (-q)))/2 := by
  rw [finiteLatticeFourier_ofReal_re,finiteLatticeFourier_ofReal_im]
  simp only [Complex.normSq_mul,Complex.normSq_inv,Complex.normSq_div,Complex.normSq_neg,
    Complex.normSq_I]
  have h : Complex.normSq (2:ℂ)=4 := by norm_num [Complex.normSq_apply]
  rw [h]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    ← starRingEnd_apply,Complex.conj_re,Complex.conj_im]
  ring

theorem finiteWavehat_neg (q : Site4D L) (μ : Fin 4) :
    finiteWavehat (-q) μ=star (finiteWavehat q μ) := by
  unfold finiteWavehat
  rw [star_sub,star_one]
  let z := ZMod.stdAddChar (q μ)
  have h : ZMod.stdAddChar ((-q) μ)*z=1 := by
    change ZMod.stdAddChar (-q μ)*ZMod.stdAddChar (q μ)=1
    rw [← ZMod.stdAddChar.map_add_eq_mul,neg_add_cancel,ZMod.stdAddChar.map_zero_eq_one]
  have hn : ‖z‖=1 := by simp [z,ZMod.stdAddChar_apply]
  have hz : z≠0 := by intro hz; rw [hz,norm_zero] at hn; exact zero_ne_one hn
  have hc : star z*z=1 := by
    rw [mul_comm]
    change z*(starRingEnd ℂ) z=1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    norm_num
  rw [mul_right_cancel₀ hz (h.trans hc.symm)]

theorem finiteMomentumSq_neg (q : Site4D L) :
    finiteMomentumSq (-q)=finiteMomentumSq q := by
  unfold finiteMomentumSq
  simp_rw [finiteWavehat_neg,← starRingEnd_apply,Complex.normSq_conj]

theorem finiteWeightedFourier_energy_re_im (f : Site4D L→ℂ) :
    (∑ q : Site4D L,(finiteMomentumSq q)⁻¹*Complex.normSq (finiteLatticeFourier (fun x ↦ (f x).re) q))+
    (∑ q : Site4D L,(finiteMomentumSq q)⁻¹*Complex.normSq (finiteLatticeFourier (fun x ↦ (f x).im) q))=
      ∑ q : Site4D L,(finiteMomentumSq q)⁻¹*Complex.normSq (finiteLatticeFourier f q) := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add,finiteLatticeFourier_re_im_normSq,← mul_div_assoc,mul_add,add_div,
    Finset.sum_add_distrib,← Finset.sum_div]
  have h := Equiv.sum_comp (Equiv.neg (Site4D L))
    (fun q ↦ (finiteMomentumSq q)⁻¹*Complex.normSq (finiteLatticeFourier f q))
  simp only [Equiv.neg_apply,finiteMomentumSq_neg] at h
  rw [h]
  ring

theorem finiteLatticeFourier_character (r q : Site4D L) (a : ℂ) :
    finiteLatticeFourier (fun x ↦ a*latticeCharacter r x) q=
      if r=q then a*(Fintype.card (Site4D L):ℂ) else 0 := by
  rw [finiteLatticeFourier_const_mul]
  unfold finiteLatticeFourier
  simp_rw [latticeCharacter_conj,← latticeCharacter_add_freq]
  rw [latticeCharacter_sum]
  simp [← sub_eq_add_neg,sub_eq_zero]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
