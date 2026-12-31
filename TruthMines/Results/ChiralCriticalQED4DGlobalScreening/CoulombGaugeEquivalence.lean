/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombCutGauge
import Mathlib.Tactic.Ring

/-!
# The true two-cut Coulomb complement

The two successive Poisson solutions produce a linear direct-sum
decomposition of the actual real link space. The residual component is
unique because a mean-zero pure gauge satisfying both Coulomb
conditions vanishes.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Extract one link direction as a site field. -/
def directionComponent (α : Fin 4) : NoncompactGaugeConfig L →ₗ[ℝ] (Site4D L → ℝ) where
  toFun A x := A (x, α)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual Coulomb subspace: spatial divergence vanishes on every
slice, and the axis mean equals the fixed common two-cut profile. -/
def twoCutCoulomb (α : Fin 4) (M : ℕ) : Submodule ℝ (NoncompactGaugeConfig L) :=
  (spatialDivergence (L := L) α).ker ⊓
    ((sliceAverage α - twoCutAxisProfile α M).comp (directionComponent α)).ker

theorem mem_twoCutCoulomb_iff (α : Fin 4) (M : ℕ) (A : NoncompactGaugeConfig L) :
    A ∈ twoCutCoulomb α M ↔ spatialDivergence α A = 0 ∧
      sliceAverage α (directionComponent α A) = twoCutAxisProfile α M (directionComponent α A) := by
  change (spatialDivergence α A = 0 ∧
    sliceAverage α (directionComponent α A) - twoCutAxisProfile α M (directionComponent α A) = 0) ↔ _
  rw [sub_eq_zero]

/-- The residual solution uses the axis mean of the spatial Coulomb
projection, not the original field's arbitrary slice means. -/
def residualGaugePotential (α : Fin 4) (M : ℕ) :
    NoncompactGaugeConfig L →ₗ[ℝ] axisZeroMean (L := L) α :=
  (twoCutPotential α M).comp ((directionComponent α).comp (spatialCoulombProjection α))

/-- The gauge potential is the sum of the spatial and residual
mean-zero primitives. -/
def twoCutGaugePotential (α : Fin 4) (M : ℕ) :
    NoncompactGaugeConfig L →ₗ[ℝ] SiteZeroMean L :=
  (((sliceAverage α).ker.subtype.comp (sliceGaugePotential α)) +
    ((axisZeroMean α).subtype.comp (residualGaugePotential α M))).codRestrict _ (fun A ↦ by
      change siteSum L ((sliceGaugePotential α A : Site4D L → ℝ) +
        (residualGaugePotential α M A : Site4D L → ℝ)) = 0
      have h₁ : siteSum L (sliceGaugePotential α A : Site4D L → ℝ) = 0 := by
        rw [← siteSum_sliceAverage α]
        have h : sliceAverage α (sliceGaugePotential α A : Site4D L → ℝ) = 0 :=
          (sliceGaugePotential α A).property
        rw [h, map_zero]
      have h₂ := ((mem_axisZeroMean_iff α (residualGaugePotential α M A : Site4D L → ℝ)).mp
        (residualGaugePotential α M A).property).2
      rw [map_add, h₁, h₂, add_zero])

/-- Actual projection into the two-cut Coulomb subspace. -/
def twoCutCoulombProjection (α : Fin 4) (M : ℕ) :
    NoncompactGaugeConfig L →ₗ[ℝ] NoncompactGaugeConfig L :=
  LinearMap.id - (gaugeGradientLinear L).comp ((siteSum L).ker.subtype.comp (twoCutGaugePotential α M))

theorem twoCutCoulombProjection_eq (α : Fin 4) (M : ℕ) (A : NoncompactGaugeConfig L) :
    twoCutCoulombProjection α M A =
      spatialCoulombProjection α A - gaugeGradient (residualGaugePotential α M A : Site4D L → ℝ) := by
  change A - gaugeGradientLinear L ((sliceGaugePotential α A : Site4D L → ℝ) +
    (residualGaugePotential α M A : Site4D L → ℝ)) =
    A - gaugeGradientLinear L (sliceGaugePotential α A : Site4D L → ℝ) -
      gaugeGradientLinear L (residualGaugePotential α M A : Site4D L → ℝ)
  rw [map_add]
  abel

theorem spatialDivergence_residualGradient (α : Fin 4) (M : ℕ) (A : NoncompactGaugeConfig L) :
    spatialDivergence α (gaugeGradient (residualGaugePotential α M A : Site4D L → ℝ)) = 0 := by
  ext x
  change (∑ μ ∈ Finset.univ.erase α, bwdDiff μ (fwdDiff μ
    (twoCutPotential α M (directionComponent α (spatialCoulombProjection α A)) :
      Site4D L → ℝ)) x) = 0
  refine Finset.sum_eq_zero fun μ hμ ↦ ?_
  unfold bwdDiff
  rw [twoCutPotential_spatial_gradient_zero α M _ μ (Finset.mem_erase.mp hμ).1,
    twoCutPotential_spatial_gradient_zero α M _ μ (Finset.mem_erase.mp hμ).1, sub_self]

theorem twoCutCoulombProjection_mem (α : Fin 4) (M : ℕ) (A : NoncompactGaugeConfig L) :
    twoCutCoulombProjection α M A ∈ twoCutCoulomb α M := by
  rw [mem_twoCutCoulomb_iff, twoCutCoulombProjection_eq]
  constructor
  · rw [map_sub, spatialDivergence_coulombProjection, spatialDivergence_residualGradient, sub_self]
  · let χ := directionComponent α (spatialCoulombProjection α A)
    have hD : directionComponent α (gaugeGradient (residualGaugePotential α M A : Site4D L → ℝ)) =
        sliceAverage α χ - twoCutAxisProfile α M χ := twoCutPotential_derivative α M χ
    rw [map_sub, hD]
    change sliceAverage α (χ - (sliceAverage α χ - twoCutAxisProfile α M χ)) =
      twoCutAxisProfile α M (χ - (sliceAverage α χ - twoCutAxisProfile α M χ))
    have h₁ : sliceAverage α (twoCutAxisProfile α M χ) = twoCutAxisProfile α M χ :=
      sliceAverage_eq_self_of_axis_constant α _ (twoCutAxisProfile_constant α M χ)
    have h₂ : siteSum L (sliceAverage α χ - twoCutAxisProfile α M χ) = 0 := by
      rw [map_sub, siteSum_sliceAverage, siteSum_twoCutAxisProfile, sub_self]
    have h₃ : twoCutAxisProfile α M (sliceAverage α χ - twoCutAxisProfile α M χ) = 0 := by
      change (siteSum L (sliceAverage α χ - twoCutAxisProfile α M χ) /
        siteSum L (twoCutPulse α M)) • twoCutPulse α M = 0
      rw [h₂, zero_div, zero_smul]
    rw [map_sub, map_sub, sliceAverage_idempotent, h₁, map_sub, h₃, sub_zero, sub_sub_cancel]

/-- A pure gauge in the Coulomb complement has zero gradient. -/
theorem gradient_zero_of_twoCutCoulomb (α : Fin 4) (M : ℕ) (χ : Site4D L → ℝ)
    (hχ : gaugeGradient χ ∈ twoCutCoulomb α M) : gaugeGradient χ = 0 := by
  obtain ⟨hd, hcut⟩ := (mem_twoCutCoulomb_iff α M _).mp hχ
  have hs := sum_spatial_gradient_mul α (gaugeGradient χ) χ
  rw [hd] at hs
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero] at hs
  have hg (μ : Fin 4) (hμ : μ ≠ α) (x : Site4D L) : fwdDiff μ χ x = 0 := by
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
      Finset.sum_nonneg fun μ _ ↦ mul_self_nonneg _)).mp hs x (Finset.mem_univ x)
    have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun μ _ ↦ mul_self_nonneg _)).mp h₁ μ
      (Finset.mem_erase.mpr ⟨hμ, Finset.mem_univ μ⟩)
    exact mul_self_eq_zero.mp h₂
  have hc := constant_on_slice_of_gradient_zero α χ hg
  have hconst : ∀ x y : Site4D L, x α = y α →
      fwdDiff α χ x = fwdDiff α χ y := by
    intro x y hxy
    have hxy' : shiftSite x α α = shiftSite y α α := by simp [shiftSite, hxy]
    unfold fwdDiff
    rw [hc x y hxy, hc (shiftSite x α) (shiftSite y α) hxy']
  change sliceAverage α (fwdDiff α χ) = twoCutAxisProfile α M (fwdDiff α χ) at hcut
  rw [sliceAverage_eq_self_of_axis_constant α _ hconst] at hcut
  have hp : twoCutAxisProfile α M (fwdDiff α χ) = 0 := by
    change ((∑ x : Site4D L, fwdDiff α χ x) / siteSum L (twoCutPulse α M)) •
      twoCutPulse α M = 0
    rw [sum_fwdDiff_zero, zero_div, zero_smul]
  rw [hp] at hcut
  ext p
  change fwdDiff p.2 χ p.1 = 0
  by_cases hpμ : p.2 = α
  · rw [hpμ]; exact congrFun hcut p.1
  · exact hg p.2 hpμ p.1

private theorem gradient_zero_mean_zero (χ : SiteZeroMean L) (hχ : gaugeGradient χ.val = 0) :
    χ = 0 := by
  have hg (μ : Fin 4) (x : Site4D L) : fwdDiff μ (χ : Site4D L → ℝ) x = 0 :=
    congrFun hχ (x, μ)
  have hc := site_function_constant_of_fwdDiff_zero (χ : Site4D L → ℝ) hg
  apply Subtype.ext
  funext x
  have hs : (∑ y : Site4D L, (χ : Site4D L → ℝ) y) = 0 := χ.property
  simp_rw [fun y ↦ hc y x] at hs
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hn : (Fintype.card (Site4D L) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp hs).resolve_left hn

/-- Addition of the actual Coulomb component and the actual periodic
gradient of a unique mean-zero gauge potential. -/
def twoCutCoulombAdd (α : Fin 4) (M : ℕ) :
    twoCutCoulomb (L := L) α M × SiteZeroMean L →ₗ[ℝ] NoncompactGaugeConfig L :=
  ((twoCutCoulomb α M).subtype).coprod ((gaugeGradientLinear L).comp (siteSum L).ker.subtype)

theorem twoCutCoulombAdd_bijective (α : Fin 4) (M : ℕ) :
    Function.Bijective (twoCutCoulombAdd (L := L) α M) := by
  constructor
  · intro p q heq
    have he : (p.1 : NoncompactGaugeConfig L) + gaugeGradient (p.2 : Site4D L → ℝ) =
      (q.1 : NoncompactGaugeConfig L) + gaugeGradient (q.2 : Site4D L → ℝ) := heq
    have hdiff : gaugeGradientLinear L ((p.2 : Site4D L → ℝ) - (q.2 : Site4D L → ℝ)) =
      (q.1 : NoncompactGaugeConfig L) - (p.1 : NoncompactGaugeConfig L) := by
      rw [map_sub]
      change gaugeGradient (p.2 : Site4D L → ℝ) - gaugeGradient (q.2 : Site4D L → ℝ) = _
      calc
        _ = (((p.1 : NoncompactGaugeConfig L) + gaugeGradient (p.2 : Site4D L → ℝ)) -
          ((q.1 : NoncompactGaugeConfig L) + gaugeGradient (q.2 : Site4D L → ℝ))) +
            ((q.1 : NoncompactGaugeConfig L) - (p.1 : NoncompactGaugeConfig L)) := by abel
        _ = _ := by rw [he, sub_self, zero_add]
    have hmem : gaugeGradient ((p.2 : Site4D L → ℝ) - (q.2 : Site4D L → ℝ)) ∈ twoCutCoulomb α M := by
      change gaugeGradientLinear L ((p.2 : Site4D L → ℝ) - (q.2 : Site4D L → ℝ)) ∈ _
      rw [hdiff]
      exact (twoCutCoulomb α M).sub_mem q.1.property p.1.property
    have hz := gradient_zero_of_twoCutCoulomb α M _ hmem
    have hpq : p.2 = q.2 := sub_eq_zero.mp (gradient_zero_mean_zero (p.2 - q.2) hz)
    apply Prod.ext
    · apply Subtype.ext
      rw [hpq] at he
      exact add_right_cancel he
    · exact hpq
  · intro A
    refine ⟨(⟨twoCutCoulombProjection α M A, twoCutCoulombProjection_mem α M A⟩,
      twoCutGaugePotential α M A), ?_⟩
    change A - gaugeGradient (twoCutGaugePotential α M A : Site4D L → ℝ) +
      gaugeGradient (twoCutGaugePotential α M A : Site4D L → ℝ) = A
    exact sub_add_cancel _ _

/-- Exact linear direct-sum Coulomb gauge decomposition. -/
def twoCutCoulombEquiv (α : Fin 4) (M : ℕ) :=
  LinearEquiv.ofBijective (twoCutCoulombAdd (L := L) α M) (twoCutCoulombAdd_bijective (L := L) α M)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
