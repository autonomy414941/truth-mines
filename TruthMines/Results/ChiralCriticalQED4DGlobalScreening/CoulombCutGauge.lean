/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombSliceDecomposition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Residual axis gauge and the two-cut Coulomb complement

After the spatial Poisson equation, only gauge functions constant on
each transverse slice remain. Their forward difference is invertible
on the mean-zero axis functions. The residual solution puts the mean
axis field exclusively on the two crossing slices, preserving the
total harmonic holonomy exactly.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private def exchangeAxis (α : Fin 4) :
    Site4D L × Site4D L ≃ Site4D L × Site4D L where
  toFun p := (Function.update p.1 α (p.2 α), Function.update p.2 α (p.1 α))
  invFun p := (Function.update p.1 α (p.2 α), Function.update p.2 α (p.1 α))
  left_inv p := by simp
  right_inv p := by simp

/-- Slice averaging preserves the total site sum. The exact bijection
exchanging the two axis coordinates proves this without choosing
coordinates on the transverse product. -/
theorem siteSum_sliceAverage (α : Fin 4) (χ : Site4D L → ℝ) :
    siteSum L (sliceAverage α χ) = siteSum L χ := by
  have h := Equiv.sum_comp (exchangeAxis (L := L) α)
    (fun p : Site4D L × Site4D L ↦ χ p.2)
  have hs : (∑ x : Site4D L, ∑ y : Site4D L, χ (Function.update y α (x α))) =
      ∑ x : Site4D L, ∑ y : Site4D L, χ y := by
    simpa [Fintype.sum_prod_type, exchangeAxis] using h
  change (∑ x : Site4D L, (∑ y : Site4D L, χ (Function.update y α (x α))) / (Fintype.card (Site4D L) : ℝ)) =
    ∑ y, χ y
  rw [← Finset.sum_div, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Site4D L) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Axis-constant site fields of total mean zero. -/
def axisZeroMean (α : Fin 4) : Submodule ℝ (Site4D L → ℝ) :=
  (sliceAverage (L := L) α - LinearMap.id).ker ⊓ (siteSum L).ker

theorem mem_axisZeroMean_iff (α : Fin 4) (χ : Site4D L → ℝ) :
    χ ∈ axisZeroMean α ↔ (∀ x y, x α = y α → χ x = χ y) ∧ siteSum L χ = 0 := by
  change (sliceAverage α χ - χ = 0 ∧ siteSum L χ = 0) ↔ _
  rw [sub_eq_zero]
  constructor
  · rintro ⟨h, hmean⟩
    exact ⟨fun x y hxy ↦ by
      rw [← h]; exact sliceAverage_eq_of_axis_eq α χ x y hxy, hmean⟩
  · rintro ⟨hc, hs⟩
    exact ⟨sliceAverage_eq_self_of_axis_constant α χ hc, hs⟩

/-- Forward cyclic derivative on the residual gauge functions. -/
def axisDiffLinear (α : Fin 4) : (Site4D L → ℝ) →ₗ[ℝ] (Site4D L → ℝ) where
  toFun := fwdDiff α
  map_add' χ ψ := by
    ext x
    simp only [fwdDiff, Pi.add_apply]
    ring
  map_smul' r χ := by
    ext x
    simp only [fwdDiff, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sub]

theorem axisDiff_mem (α : Fin 4) (χ : axisZeroMean (L := L) α) :
    fwdDiff α (χ : Site4D L → ℝ) ∈ axisZeroMean α := by
  obtain ⟨hχ, _⟩ := (mem_axisZeroMean_iff α (χ : Site4D L → ℝ)).mp χ.property
  apply (mem_axisZeroMean_iff α _).mpr
  refine ⟨fun x y hxy ↦ ?_, sum_fwdDiff_zero α (χ : Site4D L → ℝ)⟩
  have hxy' : shiftSite x α α = shiftSite y α α := by simp [shiftSite, hxy]
  unfold fwdDiff
  rw [hχ x y hxy, hχ (shiftSite x α) (shiftSite y α) hxy']

def axisDiff (α : Fin 4) :
    axisZeroMean (L := L) α →ₗ[ℝ] axisZeroMean (L := L) α :=
  ((axisDiffLinear α).comp (axisZeroMean α).subtype).codRestrict _ (axisDiff_mem α)

theorem axisDiff_injective (α : Fin 4) :
    Function.Injective (axisDiff (L := L) α) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro χ hχ
  have hD : fwdDiff α (χ : Site4D L → ℝ) = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp hχ)
  obtain ⟨hc, hs⟩ := (mem_axisZeroMean_iff α (χ : Site4D L → ℝ)).mp χ.property
  have hg (μ : Fin 4) (x : Site4D L) : fwdDiff μ (χ : Site4D L → ℝ) x = 0 := by
    by_cases hμ : μ = α
    · subst μ; exact congrFun hD x
    · exact sub_eq_zero.mpr (hc _ _ (by simp [shiftSite, Ne.symm hμ]))
  have hconstant := site_function_constant_of_fwdDiff_zero (χ : Site4D L → ℝ) hg
  apply Subtype.ext
  funext x
  change (∑ y : Site4D L, (χ : Site4D L → ℝ) y) = 0 at hs
  simp_rw [fun y ↦ hconstant y x] at hs
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hc' : (Fintype.card (Site4D L) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp hs).resolve_left hc'

/-- The residual forward difference is a genuine isomorphism. -/
def axisDiffEquiv (α : Fin 4) :
    axisZeroMean (L := L) α ≃ₗ[ℝ] axisZeroMean (L := L) α :=
  LinearEquiv.ofInjectiveEndo (axisDiff α) (axisDiff_injective α)

/-- The two crossing slices have a common normalized indicator. -/
def twoCutPulse (α : Fin 4) (M : ℕ) (x : Site4D L) : ℝ :=
  if (x α).val = 0 ∨ (x α).val = M then 1 else 0

theorem twoCutPulse_pos_sum (α : Fin 4) (M : ℕ) :
    0 < siteSum L (twoCutPulse α M) := by
  change 0 < ∑ x : Site4D L, twoCutPulse α M x
  refine Finset.sum_pos' (fun x _ ↦ ?_) ⟨0, Finset.mem_univ _, ?_⟩
  · unfold twoCutPulse
    split <;> norm_num
  · simp [twoCutPulse]

/-- The common scalar on the two cut slices is chosen to retain the
total axis field. -/
def twoCutAxisProfile (α : Fin 4) (M : ℕ) : (Site4D L → ℝ) →ₗ[ℝ] (Site4D L → ℝ) where
  toFun χ := (siteSum L χ / siteSum L (twoCutPulse α M)) • twoCutPulse α M
  map_add' χ ψ := by rw [map_add, add_div, add_smul]
  map_smul' r χ := by rw [map_smul, RingHom.id_apply, smul_eq_mul, mul_div_assoc, smul_smul]

theorem siteSum_twoCutAxisProfile (α : Fin 4) (M : ℕ) (χ : Site4D L → ℝ) :
    siteSum L (twoCutAxisProfile α M χ) = siteSum L χ := by
  change siteSum L ((siteSum L χ / siteSum L (twoCutPulse α M)) • twoCutPulse α M) =
    siteSum L χ
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (twoCutPulse_pos_sum α M).ne']

theorem twoCutAxisProfile_constant (α : Fin 4) (M : ℕ) (χ : Site4D L → ℝ)
    (x y : Site4D L) (hxy : x α = y α) :
    twoCutAxisProfile α M χ x = twoCutAxisProfile α M χ y := by
  change (siteSum L χ / siteSum L (twoCutPulse α M)) * twoCutPulse α M x =
    (siteSum L χ / siteSum L (twoCutPulse α M)) * twoCutPulse α M y
  simp [twoCutPulse, hxy]

/-- The residual gauge potential is the unique mean-zero primitive of
the difference between the current axis mean and the desired profile. -/
def twoCutPotential (α : Fin 4) (M : ℕ) :
    (Site4D L → ℝ) →ₗ[ℝ] axisZeroMean (L := L) α :=
  (axisDiffEquiv α).symm.toLinearMap.comp
    ((sliceAverage α - twoCutAxisProfile α M).codRestrict _ (fun χ ↦ by
      apply (mem_axisZeroMean_iff α _).mpr
      constructor
      · intro x y hxy
        change sliceAverage α χ x - twoCutAxisProfile α M χ x =
          sliceAverage α χ y - twoCutAxisProfile α M χ y
        rw [sliceAverage_eq_of_axis_eq α χ x y hxy, twoCutAxisProfile_constant α M χ x y hxy]
      · change siteSum L (sliceAverage α χ - twoCutAxisProfile α M χ) = 0
        rw [map_sub, siteSum_sliceAverage, siteSum_twoCutAxisProfile, sub_self]))

theorem twoCutPotential_derivative (α : Fin 4) (M : ℕ) (χ : Site4D L → ℝ) :
    fwdDiff α (twoCutPotential α M χ : Site4D L → ℝ) =
      sliceAverage α χ - twoCutAxisProfile α M χ := by
  have h := (axisDiffEquiv α).apply_symm_apply
    (⟨sliceAverage α χ - twoCutAxisProfile α M χ, by
      apply (mem_axisZeroMean_iff α _).mpr
      constructor
      · intro x y hx
        simp only [Pi.sub_apply, sliceAverage_eq_of_axis_eq α χ x y hx,
          twoCutAxisProfile_constant α M χ x y hx]
      · rw [map_sub, siteSum_sliceAverage, siteSum_twoCutAxisProfile, sub_self]⟩ :
      axisZeroMean (L := L) α)
  exact congrArg Subtype.val h

theorem twoCutPotential_spatial_gradient_zero (α : Fin 4) (M : ℕ)
    (χ : Site4D L → ℝ) (μ : Fin 4) (hμ : μ ≠ α) (x : Site4D L) :
    fwdDiff μ (twoCutPotential α M χ : Site4D L → ℝ) x = 0 :=
  sub_eq_zero.mpr (((mem_axisZeroMean_iff α _).mp (twoCutPotential α M χ).property).1
    _ _ (by simp [shiftSite, Ne.symm hμ]))

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
