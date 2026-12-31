/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FermionMatrixAlgebra
import Mathlib.Tactic.Ring

/-!
# Fermion matrices as functions of the actual link phases

The fixed antiperiodic boundary condition is absorbed into the
complex link values, not into a changed determinant. This permits the
same entry formulas for periodic holonomies, compact Haar averaging,
and the two half-space blocks.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open scoped BigOperators Matrix ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ}

/-- Finite Wilson matrix with forward complex link values and their
conjugates on reverse links. -/
def wilsonLinkMatrix (κ : ℝ) (U : Link4D L → ℂ) :
    Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ :=
  fun p q ↦ (if p = q then (1 : ℂ) else 0) -
    (κ : ℂ) * ∑ μ : Fin 4,
      ((if q.1 = shiftSite p.1 μ then
          U (p.1, μ) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ) p.2 q.2 else 0) +
       (if p.1 = shiftSite q.1 μ then
          star (U (q.1, μ)) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ) p.2 q.2 else 0))

/-- Finite staggered matrix with the actual staggered signs and complex
link values. -/
def staggeredLinkMatrix (m : ℝ) (U : Link4D L → ℂ) : Matrix (Site4D L) (Site4D L) ℂ :=
  fun x y ↦ (if x = y then (m : ℂ) else 0) +
    ((1 / 2 : ℝ) : ℂ) * ∑ μ : Fin 4, (↑(staggeredEta x μ) : ℂ) *
      ((if y = shiftSite x μ then U (x, μ) else 0) -
        (if x = shiftSite y μ then star (U (y, μ)) else 0))

/-- The actual link values with the frozen temporal boundary sign. -/
def antiperiodicLinks (e₀ : ℝ) (A : NoncompactGaugeConfig L) : Link4D L → ℂ :=
  fun p ↦ antiperiodicSign p.1 p.2 * linkU1 e₀ A p.1 p.2

/-- The periodic link values after removing that boundary sign by a
harmonic holonomy shift. -/
def periodicLinks (e₀ : ℝ) (A : NoncompactGaugeConfig L) : Link4D L → ℂ :=
  fun p ↦ linkU1 e₀ A p.1 p.2

theorem wilsonDiracMatrix_eq_linkMatrix [∀ μ, NeZero (L μ)] (κ e₀ : ℝ)
    (A : NoncompactGaugeConfig L) :
    wilsonDiracMatrix L κ e₀ A = wilsonLinkMatrix κ (antiperiodicLinks e₀ A) := by
  ext p q
  simp only [wilsonDiracMatrix, wilsonLinkMatrix, antiperiodicLinks, star_mul,
    antiperiodicSign_star]
  congr 2
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  by_cases h : p.1 = shiftSite q.1 μ
  · simp only [h, ite_true]; ring
  · simp [h]

theorem staggeredDiracMatrix_eq_linkMatrix [∀ μ, NeZero (L μ)] (m e₀ : ℝ)
    (A : NoncompactGaugeConfig L) :
    staggeredDiracMatrix L m e₀ A = staggeredLinkMatrix m (antiperiodicLinks e₀ A) := by
  ext x y
  simp only [staggeredDiracMatrix, staggeredLinkMatrix, antiperiodicLinks, star_mul,
    antiperiodicSign_star]
  congr 2
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  by_cases h : x = shiftSite y μ
  · simp only [h, ite_true]; ring
  · simp [h]

/-- Diagonal unitary change of site phases on a link field. -/
def sitePhaseLinks (u : Site4D L → ℂ) (U : Link4D L → ℂ) : Link4D L → ℂ :=
  fun p ↦ star (u p.1) * U p * u (shiftSite p.1 p.2)

private theorem linkForward_conjugate (u : Site4D L → ℂ) (U : Link4D L → ℂ)
    (x y : Site4D L) (μ : Fin 4) (a : ℂ) :
    (if y = shiftSite x μ then sitePhaseLinks u U (x, μ) * a else 0) =
      star (u x) * (if y = shiftSite x μ then U (x, μ) * a else 0) * u y := by
  by_cases h : y = shiftSite x μ
  · subst y; simp only [ite_true, sitePhaseLinks]; ring
  · simp [h]

private theorem linkBackward_conjugate (u : Site4D L → ℂ) (U : Link4D L → ℂ)
    (x y : Site4D L) (μ : Fin 4) (a : ℂ) :
    (if x = shiftSite y μ then star (sitePhaseLinks u U (y, μ)) * a else 0) =
      star (u x) * (if x = shiftSite y μ then star (U (y, μ)) * a else 0) * u y := by
  by_cases h : x = shiftSite y μ
  · subst x; simp only [ite_true, sitePhaseLinks, star_mul, star_star]; ring
  · simp [h]

private theorem phaseDiagonal_entry {α : Type*} [DecidableEq α] (u : α → ℂ)
    (hu : ∀ x, star (u x) * u x = 1) (m : ℂ) (x y : α) :
    (if x = y then m else 0) =
      star (u x) * (if x = y then m else 0) * u y := by
  by_cases h : x = y
  · subst y
    simp only [ite_true]
    calc
      m = m * (star (u x) * u x) := by rw [hu, mul_one]
      _ = _ := by ring
  · simp [h]

theorem wilsonLinkMatrix_phase_entry (κ : ℝ) (u : Site4D L → ℂ)
    (hu : ∀ x, star (u x) * u x = 1) (U : Link4D L → ℂ)
    (p q : Site4D L × Fin 4) :
    wilsonLinkMatrix κ (sitePhaseLinks u U) p q =
      star (u p.1) * wilsonLinkMatrix κ U p q * u q.1 := by
  unfold wilsonLinkMatrix
  have hsum :
      (∑ μ : Fin 4,
        ((if q.1 = shiftSite p.1 μ then sitePhaseLinks u U (p.1, μ) *
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ) p.2 q.2 else 0) +
         (if p.1 = shiftSite q.1 μ then star (sitePhaseLinks u U (q.1, μ)) *
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ) p.2 q.2 else 0))) =
      star (u p.1) * (∑ μ : Fin 4,
        ((if q.1 = shiftSite p.1 μ then U (p.1, μ) *
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ) p.2 q.2 else 0) +
         (if p.1 = shiftSite q.1 μ then star (U (q.1, μ)) *
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ) p.2 q.2 else 0))) * u q.1 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [linkForward_conjugate, linkBackward_conjugate]
    ring
  conv_lhs => rw [hsum, phaseDiagonal_entry (fun p : Site4D L × Fin 4 ↦ u p.1)
    (fun p ↦ hu p.1)]
  ring

theorem staggeredLinkMatrix_phase_entry (m : ℝ) (u : Site4D L → ℂ)
    (hu : ∀ x, star (u x) * u x = 1) (U : Link4D L → ℂ)
    (x y : Site4D L) :
    staggeredLinkMatrix m (sitePhaseLinks u U) x y =
      star (u x) * staggeredLinkMatrix m U x y * u y := by
  unfold staggeredLinkMatrix
  have hf (μ : Fin 4) :
      (if y = shiftSite x μ then sitePhaseLinks u U (x, μ) else 0) =
        star (u x) * (if y = shiftSite x μ then U (x, μ) else 0) * u y := by
    simpa only [mul_one] using linkForward_conjugate u U x y μ 1
  have hb (μ : Fin 4) :
      (if x = shiftSite y μ then star (sitePhaseLinks u U (y, μ)) else 0) =
        star (u x) * (if x = shiftSite y μ then star (U (y, μ)) else 0) * u y := by
    simpa only [mul_one] using linkBackward_conjugate u U x y μ 1
  have hsum :
      (∑ μ : Fin 4, (↑(staggeredEta x μ) : ℂ) *
        ((if y = shiftSite x μ then sitePhaseLinks u U (x, μ) else 0) -
          (if x = shiftSite y μ then star (sitePhaseLinks u U (y, μ)) else 0))) =
      star (u x) * (∑ μ : Fin 4, (↑(staggeredEta x μ) : ℂ) *
        ((if y = shiftSite x μ then U (x, μ) else 0) -
          (if x = shiftSite y μ then star (U (y, μ)) else 0))) * u y := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hf, hb]
    ring
  conv_lhs => rw [hsum, phaseDiagonal_entry u hu]
  ring

theorem wilsonLinkMatrix_det_phase [∀ μ, NeZero (L μ)] (κ : ℝ) (u : Site4D L → ℂ)
    (hu : ∀ x, star (u x) * u x = 1) (U : Link4D L → ℂ) :
    (wilsonLinkMatrix κ (sitePhaseLinks u U)).det = (wilsonLinkMatrix κ U).det :=
  det_phase_conjugate _ _ (fun p : Site4D L × Fin 4 ↦ u p.1) (fun p ↦ hu p.1)
    (wilsonLinkMatrix_phase_entry κ u hu U)

theorem staggeredLinkMatrix_det_phase [∀ μ, NeZero (L μ)] (m : ℝ) (u : Site4D L → ℂ)
    (hu : ∀ x, star (u x) * u x = 1) (U : Link4D L → ℂ) :
    (staggeredLinkMatrix m (sitePhaseLinks u U)).det = (staggeredLinkMatrix m U).det :=
  det_phase_conjugate _ _ u hu (staggeredLinkMatrix_phase_entry m u hu U)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
