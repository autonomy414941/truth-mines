/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombSliceProduct
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredHolonomyProjection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact physical holonomy coordinate

The common scalar on the two cut slices is half the actual total
axial holonomy. The original zero-mode box restricts exactly this
scalar to the interval from zero to π/e₀, and the actual
periodic link phases coincide with the already verified
integer-frequency crossing holonomy family.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Erase only the common axial scalar, leaving every other slice
coordinate unchanged. -/
def eraseCoulombScalar (α : Fin 4) (d : CoulombSliceData L α) : CoulombSliceData L α :=
  (d.1,(d.2.1,0))

theorem sliceLinkField_eraseScalar (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α) (p : Link4D L) :
    sliceLinkField α M d p = sliceLinkField α M (eraseCoulombScalar α d) p +
      if AxisCrossingLink α M p then d.2.2 else 0 := by
  by_cases hμ : p.2 = α
  · by_cases hc : (p.1 α).val = 0 ∨ (p.1 α).val = M
    · simp [sliceLinkField,eraseCoulombScalar,AxisCrossingLink,twoCutPulse,hμ]
    · simp [sliceLinkField,eraseCoulombScalar,AxisCrossingLink,twoCutPulse,hμ]
  · simp [sliceLinkField,eraseCoulombScalar,AxisCrossingLink,hμ]

/-- Relating the previous angle projection to the actual gauge field:
its angle is `2 e₀ c` for the actual common scalar `c`. -/
theorem periodicLinks_sliceLinkField_holonomy (α : Fin 4) (M : ℕ) (e₀ : ℝ)
    (d : CoulombSliceData L α) :
    periodicLinks e₀ (sliceLinkField α M d) =
      crossingHolonomyLinks α M (periodicLinks e₀ (sliceLinkField α M (eraseCoulombScalar α d)))
        (2 * e₀ * d.2.2) := by
  funext p
  unfold periodicLinks crossingHolonomyLinks linkU1
  rw [sliceLinkField_eraseScalar α M d p]
  by_cases hc : AxisCrossingLink α M p
  · rw [ite_eq_left hc, ite_eq_left hc]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp [hc]

/-- The actual harmonic mean equals the common cut scalar times
two over the axial length. -/
theorem sliceLinkField_axisMean (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (d : CoulombSliceData L α) :
    harmonicMean L (sliceLinkField α M d) α = 2 * d.2.2 / (L α : ℝ) := by
  have hs := sliceLinkField_axialSum α M d
  change (∑ x : Site4D L, sliceLinkField α M d (x,α)) =
    d.2.2 * siteSum L (twoCutPulse α M) at hs
  change (∑ x : Site4D L, sliceLinkField α M d (x,α)) / (Fintype.card (Site4D L) : ℝ) = _
  rw [hs, siteSum_cutPulse α M (by omega) (by omega), siteCard_axis, Nat.cast_mul]
  have hn : (Fintype.card (TransverseSite L α) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hN : (L α : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (L α)
  field_simp

theorem sliceLinkField_transverseMean_erase (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α)
    (μ : Fin 4) (hμ : μ ≠ α) :
    harmonicMean L (sliceLinkField α M d) μ =
      harmonicMean L (sliceLinkField α M (eraseCoulombScalar α d)) μ := by
  change (∑ x : Site4D L, sliceLinkField α M d (x,μ)) / _ =
    (∑ x : Site4D L, sliceLinkField α M (eraseCoulombScalar α d) (x,μ)) / _
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sliceLinkField_eraseScalar α M d (x,μ)]
  simp [AxisCrossingLink,hμ]

/-- The original harmonic box separates exactly into a transverse
condition involving only the spatial data and the half-holonomy
scalar interval. -/
theorem sliceLinkField_zeroModeDomain (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (e₀ : ℝ) (he : 0 < e₀) (d : CoulombSliceData L α) :
    sliceLinkField α M d ∈ zeroModeDomain L e₀ ↔
      d.2.2 ∈ Set.Ico 0 (Real.pi / e₀) ∧
      (∀ μ : Fin 4, μ ≠ α →
        harmonicMean L (sliceLinkField α M (eraseCoulombScalar α d)) μ ∈
          Set.Ico 0 (2 * Real.pi / (e₀ * (L μ : ℝ)))) := by
  rw [zeroModeDomain_iff_harmonicMean]
  have hN : 0 < (L α : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (L α))
  have hscalar :
      harmonicMean L (sliceLinkField α M d) α ∈ Set.Ico 0 (2 * Real.pi / (e₀ * (L α : ℝ))) ↔
        d.2.2 ∈ Set.Ico 0 (Real.pi / e₀) := by
    rw [sliceLinkField_axisMean α M hL hM]
    change (0 ≤ 2*d.2.2/(L α : ℝ) ∧ 2*d.2.2/(L α : ℝ) < 2*Real.pi/(e₀*(L α : ℝ))) ↔ _
    have hupper : 2*d.2.2/(L α : ℝ) < 2*Real.pi/(e₀*(L α : ℝ)) ↔
      d.2.2 < Real.pi/e₀ := by
      rw [div_lt_iff₀ hN]
      have hcancel : 2 * Real.pi / (e₀ * (L α : ℝ)) * (L α : ℝ) = 2 * (Real.pi / e₀) := by
        field_simp [he.ne', hN.ne']
      rw [hcancel]
      constructor <;> intro hh <;> linarith
    rw [hupper, div_nonneg_iff]
    exact ⟨fun ⟨h,h'⟩ ↦ ⟨by rcases h with h | h <;> linarith,h'⟩,
      fun ⟨h,h'⟩ ↦ ⟨Or.inl ⟨by linarith,hN.le⟩,h'⟩⟩
  constructor
  · intro h
    refine ⟨hscalar.mp (h α), fun μ hμ ↦ ?_⟩
    rw [← sliceLinkField_transverseMean_erase α M d μ hμ]
    exact h μ
  · rintro ⟨hc,ht⟩ μ
    by_cases hμ : μ = α
    · subst μ
      exact hscalar.mpr hc
    · rw [sliceLinkField_transverseMean_erase α M d μ hμ]
      exact ht μ hμ

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
