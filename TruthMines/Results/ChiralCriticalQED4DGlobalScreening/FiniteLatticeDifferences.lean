/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteLatticeFourier
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.BrillouinCovarianceBounds

/-! # Exact symbols of the actual periodic differences and Laplacian -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

def finiteWavehat (q : Site4D L) (μ : Fin 4) : ℂ :=
  ZMod.stdAddChar (q μ)-1

def finiteMomentumSq (q : Site4D L) : ℝ :=
  ∑ μ : Fin 4,Complex.normSq (finiteWavehat q μ)

theorem finiteMomentumSq_nonneg (q : Site4D L) : 0≤finiteMomentumSq q :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

theorem finiteMomentumSq_pos (q : Site4D L) (hq : q≠0) : 0<finiteMomentumSq q := by
  classical
  have h : ∃ μ : Fin 4, q μ≠0 := by
    by_contra! h
    exact hq (funext h)
  obtain ⟨i,hi⟩ := h
  have hn : finiteWavehat q i≠0 := by
    unfold finiteWavehat
    intro h
    apply hi
    apply ZMod.injective_stdAddChar
    simpa only [ZMod.stdAddChar.map_zero_eq_one] using sub_eq_zero.mp h
  exact (Complex.normSq_pos.mpr hn).trans_le
    (Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg (finiteWavehat q i)) (mem_univ i))

theorem finiteWavehat_zero (μ : Fin 4) : finiteWavehat (L := L) 0 μ=0 := by
  simp [finiteWavehat]

theorem finiteMomentumSq_zero : finiteMomentumSq (L := L) 0=0 := by
  simp [finiteMomentumSq,finiteWavehat_zero]

theorem finiteLatticeFourier_add (f g : Site4D L→ℂ) (q : Site4D L) :
    finiteLatticeFourier (f+g) q=finiteLatticeFourier f q+finiteLatticeFourier g q := by
  simp [finiteLatticeFourier,add_mul,Finset.sum_add_distrib]

theorem finiteLatticeFourier_sub (f g : Site4D L→ℂ) (q : Site4D L) :
    finiteLatticeFourier (f-g) q=finiteLatticeFourier f q-finiteLatticeFourier g q := by
  simp [finiteLatticeFourier,sub_mul,Finset.sum_sub_distrib]

theorem finiteLatticeFourier_unshift (f : Site4D L→ℂ) (q : Site4D L) (μ : Fin 4) :
    finiteLatticeFourier (fun x ↦ f (unshiftSite x μ)) q=
      star (ZMod.stdAddChar (q μ))*finiteLatticeFourier f q := by
  let a := ZMod.stdAddChar (q μ)
  have h := finiteLatticeFourier_shift (fun x ↦ f (unshiftSite x μ)) q μ
  simp only [unshift_shiftSite] at h
  have ha : ‖a‖=1 := by simp [a,ZMod.stdAddChar_apply]
  have h₁ : star a*a=1 := by
    change (starRingEnd ℂ) a*a=1
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]
    norm_num
  rw [h]
  change _=star a*(a*_)
  rw [← mul_assoc,h₁,one_mul]

theorem finiteLatticeFourier_fwdDiff (f : Site4D L→ℝ) (q : Site4D L) (μ : Fin 4) :
    finiteLatticeFourier (fun x ↦ ((fwdDiff μ f x:ℝ):ℂ)) q=
      finiteWavehat q μ*finiteLatticeFourier (fun x ↦ (f x:ℂ)) q := by
  have h : (fun x ↦ ((fwdDiff μ f x:ℝ):ℂ)) =
      (fun x ↦ (f (shiftSite x μ):ℂ))-(fun x ↦ (f x:ℂ)) := by
    funext x
    simp [fwdDiff]
  rw [h,finiteLatticeFourier_sub,finiteLatticeFourier_shift (fun x ↦ (f x:ℂ)) q μ,finiteWavehat,sub_mul,one_mul]

theorem finiteLatticeFourier_bwdDiff (f : Site4D L→ℝ) (q : Site4D L) (μ : Fin 4) :
    finiteLatticeFourier (fun x ↦ ((bwdDiff μ f x:ℝ):ℂ)) q=
      (-star (finiteWavehat q μ))*finiteLatticeFourier (fun x ↦ (f x:ℂ)) q := by
  have h : (fun x ↦ ((bwdDiff μ f x:ℝ):ℂ)) =
      (fun x ↦ (f x:ℂ))-(fun x ↦ (f (unshiftSite x μ):ℂ)) := by
    funext x
    simp [bwdDiff]
  rw [h,finiteLatticeFourier_sub,finiteLatticeFourier_unshift (fun x ↦ (f x:ℂ)) q μ,finiteWavehat,star_sub,star_one]
  ring

theorem finiteLatticeFourier_sum {ι : Type*} [Fintype ι] (f : ι→Site4D L→ℂ) (q : Site4D L) :
    finiteLatticeFourier (fun x ↦ ∑ i,f i x) q=∑ i,finiteLatticeFourier (f i) q := by
  unfold finiteLatticeFourier
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

theorem finiteLatticeFourier_laplacian (f : Site4D L→ℝ) (q : Site4D L) :
    finiteLatticeFourier (fun x ↦ ((gaugeDivergence (gaugeGradient f) x:ℝ):ℂ)) q =
      -(finiteMomentumSq q:ℂ)*finiteLatticeFourier (fun x ↦ (f x:ℂ)) q := by
  have he : (fun x ↦ ((gaugeDivergence (gaugeGradient f) x:ℝ):ℂ)) =
      fun x ↦ ∑ μ : Fin 4, ((bwdDiff μ (fwdDiff μ f) x:ℝ):ℂ) := by
    funext x
    simp [gaugeDivergence,gaugeGradient]
  rw [he,finiteLatticeFourier_sum]
  simp_rw [finiteLatticeFourier_bwdDiff,finiteLatticeFourier_fwdDiff,← mul_assoc]
  have hm (μ : Fin 4) : -star (finiteWavehat q μ)*finiteWavehat q μ=
      -(Complex.normSq (finiteWavehat q μ):ℂ) := by
    rw [neg_mul,mul_comm]
    change -(finiteWavehat q μ*(starRingEnd ℂ) (finiteWavehat q μ))=_
    rw [Complex.mul_conj]
  simp_rw [hm,← Finset.sum_mul,Finset.sum_neg_distrib]
  unfold finiteMomentumSq
  push_cast
  ring

def finiteWavevector (q : Site4D L) (μ : Fin 4) : ℝ :=
  2*Real.pi*((q μ).val:ℝ)/(L μ:ℝ)

theorem finiteWavehat_brillouin (q : Site4D L) (μ : Fin 4) :
    finiteWavehat q μ=brillouinWavehat (finiteWavevector q) μ := by
  unfold finiteWavehat brillouinWavehat finiteWavevector
  have h : ZMod.stdAddChar (q μ)=ZMod.stdAddChar ((Int.ofNat (q μ).val : ℤ) : ZMod (L μ)) := by
    congr 1
    simp
  rw [h,ZMod.stdAddChar_coe]
  congr 2
  push_cast
  rw [show ((Int.ofNat (q μ).val : ℤ):ℂ) = ((q μ).val:ℂ) from Int.cast_natCast _]
  ring

theorem finiteMomentumSq_brillouin (q : Site4D L) :
    finiteMomentumSq q=brillouinMomentumSq (finiteWavevector q) := by
  unfold finiteMomentumSq
  rw [brillouinMomentumSq_eq_sum_normSq]
  simp_rw [finiteWavehat_brillouin]

theorem fullMomentumPhase_eq_character (q : Fin 4→ℤ) (x : Site4D L) :
    fullMomentumPhase q x=star (latticeCharacter (fun μ ↦ (q μ:ZMod (L μ))) x) := by
  rw [latticeCharacter_conj]
  unfold fullMomentumPhase latticeCharacter
  have he (μ : Fin 4) :
      ZMod.stdAddChar ((-(fun i ↦ (q i:ZMod (L i)))) μ*x μ)=
        Complex.exp (-((2*Real.pi*(q μ:ℝ)*((x μ).val:ℝ)/(L μ:ℝ):ℝ):ℂ)*Complex.I) := by
    have h : (-(fun i ↦ (q i:ZMod (L i)))) μ*x μ =
      ((-q μ*(Int.ofNat (x μ).val):ℤ):ZMod (L μ)) := by
      push_cast
      simp
    rw [h,ZMod.stdAddChar_coe]
    congr 1
    push_cast
    rw [show ((Int.ofNat (x μ).val : ℤ):ℂ) = ((x μ).val:ℂ) from Int.cast_natCast _]
    ring
  simp_rw [he,← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum,← Finset.sum_mul,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro μ _
  ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
