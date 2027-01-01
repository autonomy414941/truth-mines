/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ExternalPartitionContinuity
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PeriodicBoundaryShift
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredReflectionSigns
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ExternalFieldZeroElimination
import Mathlib.Tactic.Ring

/-!
# Actual lattice translation and harmonic period invariance

Wilson hopping is literally reindexed by a torus shift.
Staggered hopping additionally acquires the actual site-parity
phase (including periodic wraparound). The frozen antiperiodic
temporal boundary condition is removed by the previously proved
half-period link conjugation, not ignored.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open scoped BigOperators Matrix ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Translate the actual complex link values by one lattice shift. -/
def shiftComplexLinks (α : Fin 4) (U : Link4D L → ℂ) : Link4D L → ℂ :=
  fun p ↦ U (shiftSite p.1 α,p.2)

omit [∀ μ, NeZero (L μ)] in
private theorem shiftSite_forward_iff (α μ : Fin 4) (x y : Site4D L) :
    shiftSite y α = shiftSite (shiftSite x α) μ ↔ y = shiftSite x μ := by
  rw [shiftSite_comm x α μ]
  exact (noncompactShiftEquiv α).injective.eq_iff

theorem wilsonLinkMatrix_shift_det (α : Fin 4) (κ : ℝ) (U : Link4D L → ℂ) :
    (wilsonLinkMatrix κ (shiftComplexLinks α U)).det = (wilsonLinkMatrix κ U).det := by
  let e := Equiv.prodCongr (noncompactShiftEquiv (L := L) α) (Equiv.refl (Fin 4))
  have h : wilsonLinkMatrix κ (shiftComplexLinks α U) = (wilsonLinkMatrix κ U).submatrix e e := by
    ext p q
    change wilsonLinkMatrix κ (shiftComplexLinks α U) p q =
      wilsonLinkMatrix κ U (shiftSite p.1 α,p.2) (shiftSite q.1 α,q.2)
    unfold wilsonLinkMatrix shiftComplexLinks
    have hdiag : ((shiftSite p.1 α,p.2) = (shiftSite q.1 α,q.2)) ↔ p = q := by
      change e p = e q ↔ p = q
      exact e.injective.eq_iff
    simp only [hdiag,shiftSite_forward_iff]
  rw [h,Matrix.det_submatrix_equiv_self]

/-- The needed staggered reindexing phase is the parity in the
directions after the translated direction. -/
def staggeredSuffixPhase (α : Fin 4) (x : Site4D L) : ℂ :=
  siteParity (Finset.univ.filter (α < ·)) x

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredSuffixPhase_unit (α : Fin 4) (x : Site4D L) :
    star (staggeredSuffixPhase α x) * staggeredSuffixPhase α x = 1 := by
  unfold staggeredSuffixPhase
  change (starRingEnd ℂ) (↑(siteParity _ x) : ℂ) * _ = _
  rw [Complex.conj_ofReal]
  exact_mod_cast siteParity_sq (Finset.univ.filter (α < ·)) x

private theorem staggeredSuffixPhase_shift (hEven : ∀ μ, 2 ∣ L μ)
    (α μ : Fin 4) (x : Site4D L) :
    star (staggeredSuffixPhase α x) * staggeredSuffixPhase α (shiftSite x μ) =
      if α < μ then (-1 : ℂ) else 1 := by
  unfold staggeredSuffixPhase
  change (starRingEnd ℂ) (↑(siteParity _ x) : ℂ) * _ = _
  rw [Complex.conj_ofReal,siteParity_shift hEven]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : α < μ
  · rw [ite_eq_left h, ite_eq_left h]
    push_cast
    rw [mul_neg]
    exact congrArg Neg.neg (by exact_mod_cast siteParity_sq (Finset.univ.filter (α < ·)) x)
  · rw [ite_eq_right h,ite_eq_right h]
    exact_mod_cast siteParity_sq (Finset.univ.filter (α < ·)) x

private theorem staggeredPhase_shiftLinks (hEven : ∀ μ, 2 ∣ L μ)
    (α : Fin 4) (U : Link4D L → ℂ) (x : Site4D L) (μ : Fin 4) :
    sitePhaseLinks (staggeredSuffixPhase α) (shiftComplexLinks α U) (x,μ) =
      (if α < μ then (-1 : ℂ) else 1) * U (shiftSite x α,μ) := by
  unfold sitePhaseLinks shiftComplexLinks
  calc
    _ = (star (staggeredSuffixPhase α x) * staggeredSuffixPhase α (shiftSite x μ)) *
        U (shiftSite x α,μ) := by ring
    _ = _ := by rw [staggeredSuffixPhase_shift hEven]

theorem staggeredLinkMatrix_shift_det (hEven : ∀ μ, 2 ∣ L μ)
    (α : Fin 4) (m : ℝ) (U : Link4D L → ℂ) :
    (staggeredLinkMatrix m (shiftComplexLinks α U)).det = (staggeredLinkMatrix m U).det := by
  let e := noncompactShiftEquiv (L := L) α
  have h : staggeredLinkMatrix m (sitePhaseLinks (staggeredSuffixPhase α) (shiftComplexLinks α U)) =
      (staggeredLinkMatrix m U).submatrix e e := by
    ext x y
    change staggeredLinkMatrix m (sitePhaseLinks (staggeredSuffixPhase α) (shiftComplexLinks α U)) x y =
      staggeredLinkMatrix m U (shiftSite x α) (shiftSite y α)
    unfold staggeredLinkMatrix
    have hdiag : (shiftSite x α = shiftSite y α) ↔ x = y :=
      (noncompactShiftEquiv α).injective.eq_iff
    simp only [hdiag,shiftSite_forward_iff, staggeredEta_shift_direction hEven]
    congr 2
    refine Finset.sum_congr rfl fun (μ : Fin 4) _ ↦ ?_
    rw [staggeredPhase_shiftLinks hEven,staggeredPhase_shiftLinks hEven]
    by_cases h : α < μ
    · simp only [h,ite_true,Complex.ofReal_neg,neg_one_mul,star_neg]
      by_cases h₁ : y=shiftSite x μ
      · by_cases h₂ : x=shiftSite y μ
        · simp only [ite_eq_left h₁,ite_eq_left h₂]; ring
        · simp only [ite_eq_left h₁,ite_eq_right h₂,sub_zero]; ring
      · by_cases h₂ : x=shiftSite y μ
        · simp only [ite_eq_right h₁,ite_eq_left h₂,zero_sub]; ring
        · simp only [ite_eq_right h₁,ite_eq_right h₂,sub_self,mul_zero]
    · simp only [h,ite_false,one_mul]
  have hd := congrArg Matrix.det h
  rw [staggeredLinkMatrix_det_phase m _ (staggeredSuffixPhase_unit α),Matrix.det_submatrix_equiv_self] at hd
  exact hd

/-- The frozen Dirac determinant is the periodic determinant after
the actual harmonic half-period shift. -/
theorem wilsonDiracMatrix_det_periodicHalfShift (hL : 1 < L 0) (κ e₀ : ℝ) (he : e₀ ≠ 0)
    (A : NoncompactGaugeConfig L) :
    (wilsonDiracMatrix L κ e₀ A).det =
      (wilsonLinkMatrix κ (periodicLinks e₀ (A+harmonicAngleShift 0 e₀ Real.pi))).det := by
  rw [wilsonDiracMatrix_eq_linkMatrix,← antiperiodicLinks_halfPeriod hL e₀ he]
  exact (wilsonLinkMatrix_det_phase κ _ (axisSitePhase_unit 0 Real.pi) _).symm

theorem staggeredDiracMatrix_det_periodicHalfShift (hL : 1 < L 0) (m e₀ : ℝ) (he : e₀ ≠ 0)
    (A : NoncompactGaugeConfig L) :
    (staggeredDiracMatrix L m e₀ A).det =
      (staggeredLinkMatrix m (periodicLinks e₀ (A+harmonicAngleShift 0 e₀ Real.pi))).det := by
  rw [staggeredDiracMatrix_eq_linkMatrix,← antiperiodicLinks_halfPeriod hL e₀ he]
  exact (staggeredLinkMatrix_det_phase m _ (axisSitePhase_unit 0 Real.pi) _).symm

def shiftRealLinks (α : Fin 4) (A : NoncompactGaugeConfig L) : NoncompactGaugeConfig L :=
  fun p ↦ A (shiftSite p.1 α,p.2)

omit [∀ μ, NeZero (L μ)] in
theorem shiftRealLinks_harmonicAngleShift (α μ : Fin 4) (e₀ θ : ℝ)
    (A : NoncompactGaugeConfig L) :
    shiftRealLinks α A + harmonicAngleShift μ e₀ θ =
      shiftRealLinks α (A+harmonicAngleShift μ e₀ θ) := rfl

omit [∀ μ, NeZero (L μ)] in
theorem periodicLinks_shiftRealLinks (α : Fin 4) (e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    periodicLinks e₀ (shiftRealLinks α A) = shiftComplexLinks α (periodicLinks e₀ A) := rfl

theorem wilsonFermionWeight_shift (hL : 1 < L 0) (α : Fin 4) (nf : ℕ) (κ e₀ : ℝ)
    (he : e₀ ≠ 0) (A : NoncompactGaugeConfig L) :
    wilsonFermionWeight nf κ e₀ (shiftRealLinks α A) = wilsonFermionWeight nf κ e₀ A := by
  unfold wilsonFermionWeight
  rw [wilsonDiracMatrix_det_periodicHalfShift hL _ _ he, wilsonDiracMatrix_det_periodicHalfShift hL _ _ he,
    shiftRealLinks_harmonicAngleShift,periodicLinks_shiftRealLinks,wilsonLinkMatrix_shift_det]

theorem staggeredFermionWeight_shift (hL : 1 < L 0) (hEven : ∀ μ, 2 ∣ L μ)
    (α : Fin 4) (nf : ℕ) (m e₀ : ℝ) (he : e₀ ≠ 0) (A : NoncompactGaugeConfig L) :
    staggeredFermionWeight nf m e₀ (shiftRealLinks α A) = staggeredFermionWeight nf m e₀ A := by
  unfold staggeredFermionWeight
  rw [staggeredDiracMatrix_det_periodicHalfShift hL _ _ he, staggeredDiracMatrix_det_periodicHalfShift hL _ _ he,
    shiftRealLinks_harmonicAngleShift,periodicLinks_shiftRealLinks,staggeredLinkMatrix_shift_det hEven]

omit [∀ μ, NeZero (L μ)] in
private theorem translateRealLinks_step (a : Site4D L) (A : NoncompactGaugeConfig L) (α : Fin 4) :
    translateRealLinks (shiftSite a α) A = shiftRealLinks α (translateRealLinks a A) := by
  funext p
  unfold translateRealLinks shiftRealLinks
  congr 1
  apply Prod.ext
  · ext μ
    by_cases h : μ = α
    · subst μ; simp [shiftSite]; ring
    · simp [shiftSite,h]
  · rfl

/-- Every function invariant under the forward coordinate shifts
is invariant under arbitrary torus translations. -/
theorem fermionWeight_translate_of_shift (W : NoncompactGaugeConfig L → ℝ)
    (hW : ∀ α A, W (shiftRealLinks α A) = W A) (a : Site4D L) (A : NoncompactGaugeConfig L) :
    W (translateRealLinks a A) = W A := by
  let f : Site4D L → ℝ := fun s ↦ W (translateRealLinks s A)
  have hf (α : Fin 4) (x : Site4D L) : fwdDiff α f x = 0 := by
    unfold fwdDiff f
    rw [translateRealLinks_step,hW,sub_self]
  have h := site_function_constant_of_fwdDiff_zero f hf a 0
  exact h.trans (congrArg W (by funext p; simp [translateRealLinks]))

theorem wilsonFermionWeight_translate (hL : 1 < L 0) (nf : ℕ) (κ e₀ : ℝ)
    (he : e₀ ≠ 0) (a : Site4D L) (A : NoncompactGaugeConfig L) :
    wilsonFermionWeight nf κ e₀ (translateRealLinks a A) = wilsonFermionWeight nf κ e₀ A :=
  fermionWeight_translate_of_shift _ (fun α ↦ wilsonFermionWeight_shift hL α nf κ e₀ he) a A

theorem staggeredFermionWeight_translate (hL : 1 < L 0) (hEven : ∀ μ, 2 ∣ L μ)
    (nf : ℕ) (m e₀ : ℝ) (he : e₀ ≠ 0) (a : Site4D L) (A : NoncompactGaugeConfig L) :
    staggeredFermionWeight nf m e₀ (translateRealLinks a A) = staggeredFermionWeight nf m e₀ A :=
  fermionWeight_translate_of_shift _ (fun α ↦ staggeredFermionWeight_shift hL hEven α nf m e₀ he) a A

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
