/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FermionLinkRepresentation
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredReflectionSigns
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HalfSpaceNeighbors
import Mathlib.Tactic.Ring

/-!
# Staggered reflected half matrix

The site phase is the actual `η_α` sign. The reflection changes
the signs of the transverse hops and reverses the axial hops, giving
the conjugate transpose of the reflected matrix on each half.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open scoped BigOperators Matrix ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Reflection of the actual complex link field. -/
def axisReflectLinks (α : Fin 4) (U : Link4D L → ℂ) : Link4D L → ℂ :=
  fun p ↦ if p.2 = α then star (U (axisReflectPartner α p)) else U (axisReflectPartner α p)

omit [∀ μ, NeZero (L μ)] in
private theorem reflectSite_injective (α : Fin 4) : Function.Injective (axisReflectSite (L := L) α) :=
  fun _ _ h ↦ by simpa only [axisReflectSite_involutive] using congrArg (axisReflectSite α) h

omit [∀ μ, NeZero (L μ)] in
private theorem reflect_forward_other (α μ : Fin 4) (h : μ ≠ α)
    (x y : Site4D L) :
    axisReflectSite α y = shiftSite (axisReflectSite α x) μ ↔ y = shiftSite x μ := by
  rw [← axisReflectSite_shift_other α μ h, (reflectSite_injective α).eq_iff]

omit [∀ μ, NeZero (L μ)] in
private theorem reflect_forward_axis (α : Fin 4) (x y : Site4D L) :
    axisReflectSite α y = shiftSite (axisReflectSite α x) α ↔ x = shiftSite y α := by
  constructor
  · intro h
    have hh := congrArg (axisReflectSite α) h
    rw [axisReflectSite_involutive, axisReflectSite_shift_axis, axisReflectSite_involutive] at hh
    rw [hh, shift_unshiftSite]
  · intro h
    rw [h, axisReflectSite_shift_axis, shift_unshiftSite]

private theorem etaPair_real (hL : ∀ μ, 2 ∣ L μ) (α μ : Fin 4)
    (x y : Site4D L) (hn : y = shiftSite x μ ∨ x = shiftSite y μ) :
    staggeredEta x α * staggeredEta (axisReflectSite α x) μ * staggeredEta y α =
      if μ = α then staggeredEta y μ else -staggeredEta y μ := by
  have heta : staggeredEta x μ = staggeredEta y μ := by
    rcases hn with h | h
    · rw [h, staggeredEta_shift]
    · rw [h, staggeredEta_shift]
  have hp : staggeredEta x α * staggeredEta y α = if μ < α then -1 else 1 := by
    rcases hn with h | h
    · rw [h, staggeredEta_shift_direction hL]
      split_ifs <;> simp [mul_neg, staggeredEta_sq]
    · rw [h, staggeredEta_shift_direction hL]
      split_ifs <;> simp [neg_mul, staggeredEta_sq]
  rw [staggeredEta_reflect_axis hL]
  rcases lt_trichotomy α μ with h | h | h
  · simp only [h, ite_true, ne_of_gt h, ite_false, neg_mul, mul_neg]
    calc
      _ = -(staggeredEta x α * staggeredEta y α) * staggeredEta x μ := by ring
      _ = _ := by rw [hp, ite_eq_right (not_lt_of_ge h.le), neg_one_mul, heta]
  · subst μ
    simp only [lt_self_iff_false, ite_false, ite_true]
    calc
      _ = (staggeredEta x α * staggeredEta y α) * staggeredEta x α := by ring
      _ = _ := by rw [hp, ite_eq_right (lt_irrefl _), one_mul, heta]
  · simp only [not_lt_of_ge h.le, ite_false, ne_of_lt h]
    calc
      _ = (staggeredEta x α * staggeredEta y α) * staggeredEta x μ := by ring
      _ = _ := by rw [hp, ite_eq_left h, neg_one_mul, heta]

private theorem etaPair (hL : ∀ μ, 2 ∣ L μ) (α μ : Fin 4)
    (x y : Site4D L) (hn : y = shiftSite x μ ∨ x = shiftSite y μ) :
    (↑(staggeredEta x α) : ℂ) * (↑(staggeredEta (axisReflectSite α x) μ) : ℂ) *
      (↑(staggeredEta y α) : ℂ) =
      if μ = α then (↑(staggeredEta y μ) : ℂ) else -(↑(staggeredEta y μ) : ℂ) := by
  have h := etaPair_real hL α μ x y hn
  by_cases hμ : μ = α
  · simp only [hμ, ite_true] at h ⊢
    exact_mod_cast h
  · simp only [hμ, ite_false] at h ⊢
    exact_mod_cast h

omit [∀ μ, NeZero (L μ)] in
private theorem reflectedMassTerm (α : Fin 4) (m : ℝ) (x y : Site4D L) :
    (↑(staggeredEta x α) : ℂ) *
      (if axisReflectSite α x = axisReflectSite α y then (m : ℂ) else 0) *
        (↑(staggeredEta y α) : ℂ) = star (if y = x then (m : ℂ) else 0) := by
  by_cases h : x = y
  · subst y
    simp only [ite_true]
    have hs : (↑(staggeredEta x α) : ℂ) * (↑(staggeredEta x α) : ℂ) = 1 :=
      by exact_mod_cast staggeredEta_sq x α
    calc
      _ = (m : ℂ) * ((↑(staggeredEta x α) : ℂ) * (↑(staggeredEta x α) : ℂ)) := by ring
      _ = _ := by rw [hs, mul_one]; exact (Complex.conj_ofReal m).symm
  · have hn : axisReflectSite α x ≠ axisReflectSite α y := fun hx ↦ h (reflectSite_injective α hx)
    simp [Ne.symm h, hn]

/-- Exact opposite-hop transformation for transverse directions. -/
private theorem reflectedForward_other (hL : ∀ μ, 2 ∣ L μ)
    (α μ : Fin 4) (hμ : μ ≠ α) (U : Link4D L → ℂ) (x y : Site4D L) :
    (↑(staggeredEta x α) : ℂ) *
      ((↑(staggeredEta (axisReflectSite α x) μ) : ℂ) *
        (if axisReflectSite α y = shiftSite (axisReflectSite α x) μ then
          U (axisReflectSite α x, μ) else 0)) * (↑(staggeredEta y α) : ℂ) =
      (↑(staggeredEta y μ) : ℂ) *
        -(if y = shiftSite x μ then axisReflectLinks α U (x, μ) else 0) := by
  simp only [reflect_forward_other α μ hμ x y]
  by_cases h : y = shiftSite x μ
  · simp only [ite_eq_left h, axisReflectLinks, axisReflectPartner, hμ, ite_false]
    calc
      _ = ((↑(staggeredEta x α) : ℂ) *
        (↑(staggeredEta (axisReflectSite α x) μ) : ℂ) * (↑(staggeredEta y α) : ℂ)) *
          U (axisReflectSite α x, μ) := by ring
      _ = _ := by rw [etaPair hL α μ x y (Or.inl h), ite_eq_right hμ]; ring
  · simp [h]

private theorem reflectedBackward_other (hL : ∀ μ, 2 ∣ L μ)
    (α μ : Fin 4) (hμ : μ ≠ α) (U : Link4D L → ℂ) (x y : Site4D L) :
    (↑(staggeredEta x α) : ℂ) *
      ((↑(staggeredEta (axisReflectSite α x) μ) : ℂ) *
        (if axisReflectSite α x = shiftSite (axisReflectSite α y) μ then
          star (U (axisReflectSite α y, μ)) else 0)) * (↑(staggeredEta y α) : ℂ) =
      (↑(staggeredEta y μ) : ℂ) *
        -(if x = shiftSite y μ then star (axisReflectLinks α U (y, μ)) else 0) := by
  simp only [reflect_forward_other α μ hμ y x]
  by_cases h : x = shiftSite y μ
  · simp only [ite_eq_left h, axisReflectLinks, axisReflectPartner, hμ, ite_false]
    calc
      _ = ((↑(staggeredEta x α) : ℂ) *
        (↑(staggeredEta (axisReflectSite α x) μ) : ℂ) * (↑(staggeredEta y α) : ℂ)) *
          star (U (axisReflectSite α y, μ)) := by ring
      _ = _ := by rw [etaPair hL α μ x y (Or.inr h), ite_eq_right hμ]; ring
  · simp [h]

private theorem reflectedForward_axis (hL : ∀ μ, 2 ∣ L μ) (α : Fin 4)
    (U : Link4D L → ℂ) (x y : Site4D L) :
    (↑(staggeredEta x α) : ℂ) *
      ((↑(staggeredEta (axisReflectSite α x) α) : ℂ) *
        (if axisReflectSite α y = shiftSite (axisReflectSite α x) α then
          U (axisReflectSite α x, α) else 0)) * (↑(staggeredEta y α) : ℂ) =
      (↑(staggeredEta y α) : ℂ) *
        (if x = shiftSite y α then star (axisReflectLinks α U (y, α)) else 0) := by
  simp only [reflect_forward_axis α x y]
  by_cases h : x = shiftSite y α
  · simp only [ite_eq_left h, axisReflectLinks, axisReflectPartner, ite_true, star_star]
    calc
      _ = ((↑(staggeredEta x α) : ℂ) *
        (↑(staggeredEta (axisReflectSite α x) α) : ℂ) * (↑(staggeredEta y α) : ℂ)) *
          U (axisReflectSite α x, α) := by ring
      _ = _ := by rw [etaPair hL α α x y (Or.inr h), ite_eq_left rfl, h, axisReflectSite_shift_axis]
  · simp [h]

private theorem reflectedBackward_axis (hL : ∀ μ, 2 ∣ L μ) (α : Fin 4)
    (U : Link4D L → ℂ) (x y : Site4D L) :
    (↑(staggeredEta x α) : ℂ) *
      ((↑(staggeredEta (axisReflectSite α x) α) : ℂ) *
        (if axisReflectSite α x = shiftSite (axisReflectSite α y) α then
          star (U (axisReflectSite α y, α)) else 0)) * (↑(staggeredEta y α) : ℂ) =
      (↑(staggeredEta y α) : ℂ) *
        (if y = shiftSite x α then axisReflectLinks α U (x, α) else 0) := by
  simp only [reflect_forward_axis α y x]
  by_cases h : y = shiftSite x α
  · simp only [ite_eq_left h, axisReflectLinks, axisReflectPartner, ite_true]
    calc
      _ = ((↑(staggeredEta x α) : ℂ) *
        (↑(staggeredEta (axisReflectSite α x) α) : ℂ) * (↑(staggeredEta y α) : ℂ)) *
          star (U (axisReflectSite α y, α)) := by ring
      _ = _ := by rw [etaPair hL α α x y (Or.inl h), ite_eq_left rfl, h, axisReflectSite_shift_axis]
  · simp [h]

/-- Reflection of the actual staggered matrix is adjoint conjugation
by the actual slice sign, for every axis. -/
theorem staggeredLinkMatrix_reflect_entry (hL : ∀ μ, 2 ∣ L μ)
    (α : Fin 4) (m : ℝ) (U : Link4D L → ℂ) (x y : Site4D L) :
    (↑(staggeredEta x α) : ℂ) * staggeredLinkMatrix m U
      (axisReflectSite α x) (axisReflectSite α y) * (↑(staggeredEta y α) : ℂ) =
      star (staggeredLinkMatrix m (axisReflectLinks α U) y x) := by
  unfold staggeredLinkMatrix
  rw [star_add, star_mul, star_sum]
  have hhalf : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [hhalf]
  have hsum :
      (↑(staggeredEta x α) : ℂ) * (∑ μ : Fin 4,
        (↑(staggeredEta (axisReflectSite α x) μ) : ℂ) *
          ((if axisReflectSite α y = shiftSite (axisReflectSite α x) μ then
            U (axisReflectSite α x, μ) else 0) -
           (if axisReflectSite α x = shiftSite (axisReflectSite α y) μ then
            star (U (axisReflectSite α y, μ)) else 0))) * (↑(staggeredEta y α) : ℂ) =
      ∑ μ : Fin 4, star ((↑(staggeredEta y μ) : ℂ) *
        ((if x = shiftSite y μ then axisReflectLinks α U (y, μ) else 0) -
          (if y = shiftSite x μ then star (axisReflectLinks α U (x, μ)) else 0))) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [mul_sub, mul_sub, sub_mul, star_mul, star_sub]
    rw [show star (↑(staggeredEta y μ) : ℂ) = ↑(staggeredEta y μ) from Complex.conj_ofReal _]
    have hF : star (if x = shiftSite y μ then axisReflectLinks α U (y, μ) else 0) =
        if x = shiftSite y μ then star (axisReflectLinks α U (y, μ)) else 0 := by
      split_ifs <;> simp
    have hB : star (if y = shiftSite x μ then star (axisReflectLinks α U (x, μ)) else 0) =
        if y = shiftSite x μ then axisReflectLinks α U (x, μ) else 0 := by
      split_ifs <;> simp
    rw [hF, hB]
    by_cases hμ : μ = α
    · subst μ
      rw [reflectedForward_axis hL, reflectedBackward_axis hL]
      ring
    · rw [reflectedForward_other hL α μ hμ, reflectedBackward_other hL α μ hμ]
      ring
  calc
    _ = (↑(staggeredEta x α) : ℂ) *
        (if axisReflectSite α x = axisReflectSite α y then (m : ℂ) else 0) *
        (↑(staggeredEta y α) : ℂ) + ((1 / 2 : ℝ) : ℂ) *
        ((↑(staggeredEta x α) : ℂ) * (∑ μ : Fin 4,
          (↑(staggeredEta (axisReflectSite α x) μ) : ℂ) *
            ((if axisReflectSite α y = shiftSite (axisReflectSite α x) μ then
              U (axisReflectSite α x, μ) else 0) -
             (if axisReflectSite α x = shiftSite (axisReflectSite α y) μ then
              star (U (axisReflectSite α y, μ)) else 0))) * (↑(staggeredEta y α) : ℂ)) := by ring
    _ = _ := by rw [reflectedMassTerm, hsum]; ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
