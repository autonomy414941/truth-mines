/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombCutGauge
import Mathlib.Tactic.Positivity

/-!
# Exact coordinate fibers of the four-dimensional torus

Every axis slice has the same genuine three-dimensional product of
cyclic groups as transverse coordinates. Its cardinality gives the
specified half-holonomy normalization of the two-cut profile.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Actual three-dimensional torus in the directions other than the
selected reflection axis. -/
abbrev TransverseSite (L : Fin 4 → ℕ) (α : Fin 4) :=
  (μ : {μ : Fin 4 // μ ≠ α}) → ZMod (L μ.val)

/-- The site product splits into its axis coordinate and transverse
coordinates. -/
def axisSliceEquiv (α : Fin 4) : Site4D L ≃ ZMod (L α) × TransverseSite L α where
  toFun x := (x α, fun μ ↦ x μ.val)
  invFun p μ := if h : μ = α then h.symm ▸ p.1 else p.2 ⟨μ, h⟩
  left_inv x := by
    funext μ
    by_cases h : μ = α
    · subst μ; simp
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext μ
      simp [μ.property]

omit [∀ μ, NeZero (L μ)] in
theorem axisSliceEquiv_axis (α : Fin 4) (p : ZMod (L α) × TransverseSite L α) :
    ((axisSliceEquiv α).symm p) α = p.1 := by
  simp [axisSliceEquiv]

omit [∀ μ, NeZero (L μ)] in
theorem axisSliceEquiv_transverse (α : Fin 4) (p : ZMod (L α) × TransverseSite L α)
    (μ : {μ : Fin 4 // μ ≠ α}) :
    ((axisSliceEquiv α).symm p) μ.val = p.2 μ := by
  simp [axisSliceEquiv, μ.property]

theorem siteCard_axis (α : Fin 4) :
    Fintype.card (Site4D L) = L α * Fintype.card (TransverseSite L α) := by
  rw [Fintype.card_congr (axisSliceEquiv α), Fintype.card_prod, ZMod.card]

/-- Site sum in exact axis/transverse coordinates. -/
theorem sum_axis_slice (α : Fin 4) (f : Site4D L → ℝ) :
    (∑ x, f x) = ∑ t : ZMod (L α), ∑ y : TransverseSite L α, f ((axisSliceEquiv α).symm (t, y)) := by
  simpa [Fintype.sum_prod_type] using
    (Equiv.sum_comp (axisSliceEquiv (L := L) α).symm f).symm

/-- Each separate transverse fiber has the same cardinality. -/
theorem siteSum_cutPulse (α : Fin 4) (M : ℕ) (hM : 0 < M) (hML : M < L α) :
    siteSum L (twoCutPulse α M) = 2 * (Fintype.card (TransverseSite L α) : ℝ) := by
  change (∑ x : Site4D L, twoCutPulse α M x) = _
  rw [sum_axis_slice α]
  simp only [twoCutPulse, axisSliceEquiv_axis, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hval (t : ZMod (L α)) : t.val = M ↔ t = (M : ZMod (L α)) := by
    constructor
    · intro he
      apply ZMod.val_injective (L α)
      rw [ZMod.val_natCast_of_lt hML, he]
    · intro he
      rw [he, ZMod.val_natCast_of_lt hML]
  have hM0 : (M : ZMod (L α)) ≠ 0 := by
    intro he
    have hh := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hML, ZMod.val_zero] at hh
    exact hM.ne' hh
  have ht (t : ZMod (L α)) :
      (if t.val = 0 ∨ t.val = M then (1 : ℝ) else 0) =
        (if t = 0 then 1 else 0) + (if t = (M : ZMod (L α)) then 1 else 0) := by
    simp only [ZMod.val_eq_zero, hval]
    by_cases h₀ : t = 0
    · subst t; simp [Ne.symm hM0]
    · by_cases h₁ : t = (M : ZMod (L α)) <;> simp [h₀, h₁, hM0]
  simp_rw [ht, Finset.sum_add_distrib]
  simp
  ring

/-- The actual scalar placed on the crossing slices is half the full
axis holonomy, as opposed to a normalized site average. -/
theorem twoCutAxisProfile_eq_halfHolonomy (α : Fin 4) (M : ℕ) (hM : 0 < M)
    (hML : M < L α) (χ : Site4D L → ℝ) (x : Site4D L) :
    twoCutAxisProfile α M χ x =
      (((L α : ℝ) * ((∑ y : Site4D L, χ y) / (Fintype.card (Site4D L) : ℝ))) / 2) *
        twoCutPulse α M x := by
  change (siteSum L χ / siteSum L (twoCutPulse α M)) * twoCutPulse α M x = _
  rw [siteSum_cutPulse α M hM hML, siteCard_axis α, Nat.cast_mul]
  change ((∑ y : Site4D L, χ y) / (2 * (Fintype.card (TransverseSite L α) : ℝ))) *
      twoCutPulse α M x = _
  have hn : (Fintype.card (TransverseSite L α) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hL : (L α : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (L α)
  field_simp

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
