/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.GaugeLinearDecomposition
import Mathlib.Tactic.Ring

/-!
# Exact spatial Coulomb slice at an arbitrary reflection axis

Averaging over a transverse slice is done by resetting the axis
coordinate of every lattice site. The repeated multiplicity cancels
in the average, avoiding an arbitrary ordering of spatial sites.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Spatial sum over the slice with the given axis coordinate. -/
def sliceAverage (α : Fin 4) :
    (Site4D L → ℝ) →ₗ[ℝ] (Site4D L → ℝ) where
  toFun χ x := (∑ y : Site4D L, χ (Function.update y α (x α))) /
      (Fintype.card (Site4D L) : ℝ)
  map_add' χ ψ := by
    ext x
    simp [Finset.sum_add_distrib, add_div]
  map_smul' r χ := by
    ext x
    simp [← Finset.mul_sum, mul_div_assoc]

theorem sliceAverage_eq_of_axis_eq (α : Fin 4) (χ : Site4D L → ℝ)
    (x y : Site4D L) (h : x α = y α) :
    sliceAverage α χ x = sliceAverage α χ y := by
  change (∑ z, χ (Function.update z α (x α))) / _ =
    (∑ z, χ (Function.update z α (y α))) / _
  rw [h]

theorem sliceAverage_eq_self_of_axis_constant (α : Fin 4) (χ : Site4D L → ℝ)
    (h : ∀ x y, x α = y α → χ x = χ y) : sliceAverage α χ = χ := by
  ext x
  change (∑ y, χ (Function.update y α (x α))) / (Fintype.card (Site4D L) : ℝ) = χ x
  have hh (y : Site4D L) : χ (Function.update y α (x α)) = χ x := h _ _ (by simp)
  simp_rw [hh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Site4D L) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem sliceAverage_idempotent (α : Fin 4) (χ : Site4D L → ℝ) :
    sliceAverage α (sliceAverage α χ) = sliceAverage α χ :=
  sliceAverage_eq_self_of_axis_constant α _ (sliceAverage_eq_of_axis_eq α χ)

omit [∀ μ, NeZero (L μ)] in
theorem update_axis_shift_ne (α μ : Fin 4) (h : μ ≠ α) (x : Site4D L) (t : ZMod (L α)) :
    Function.update (shiftSite x μ) α t = shiftSite (Function.update x α t) μ := by
  ext ν
  by_cases hν : ν = α
  · subst ν; simp [shiftSite, Ne.symm h]
  · by_cases hν' : ν = μ
    · subst ν; simp [shiftSite, h]
    · simp [shiftSite, hν, hν']

omit [∀ μ, NeZero (L μ)] in
theorem update_axis_unshift_ne (α μ : Fin 4) (h : μ ≠ α) (x : Site4D L) (t : ZMod (L α)) :
    Function.update (unshiftSite x μ) α t = unshiftSite (Function.update x α t) μ := by
  ext ν
  by_cases hν : ν = α
  · subst ν; simp [unshiftSite, Ne.symm h]
  · by_cases hν' : ν = μ
    · subst ν; simp [unshiftSite, h]
    · simp [unshiftSite, hν, hν']

theorem sliceAverage_bwdDiff_zero (α μ : Fin 4) (h : μ ≠ α) (χ : Site4D L → ℝ) :
    sliceAverage α (bwdDiff μ χ) = 0 := by
  ext x
  change (∑ y, (χ (Function.update y α (x α)) -
    χ (unshiftSite (Function.update y α (x α)) μ))) / _ = 0
  have hh : (∑ y : Site4D L, χ (unshiftSite (Function.update y α (x α)) μ)) =
      ∑ y : Site4D L, χ (Function.update y α (x α)) := by
    simp_rw [← update_axis_unshift_ne α μ h]
    exact (Equiv.sum_comp (noncompactShiftEquiv μ).symm
      (fun y : Site4D L ↦ χ (Function.update y α (x α))))
  rw [Finset.sum_sub_distrib, hh, sub_self, zero_div]

/-- Lattice divergence within a transverse slice. -/
def spatialDivergence (α : Fin 4) :
    NoncompactGaugeConfig L →ₗ[ℝ] (Site4D L → ℝ) where
  toFun A x := ∑ μ ∈ Finset.univ.erase α, bwdDiff μ (fun y ↦ A (y, μ)) x
  map_add' A B := by
    ext x
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [bwdDiff]
    ring
  map_smul' r A := by
    ext x
    simp only [bwdDiff, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub,
      ← Finset.mul_sum]

theorem sliceAverage_spatialDivergence (α : Fin 4) (A : NoncompactGaugeConfig L) :
    sliceAverage α (spatialDivergence α A) = 0 := by
  have h : spatialDivergence α A =
      ∑ μ ∈ Finset.univ.erase α, bwdDiff μ (fun y ↦ A (y, μ)) := by
    ext x
    rw [Finset.sum_apply]
    rfl
  rw [h, map_sum]
  exact Finset.sum_eq_zero fun μ hm ↦ sliceAverage_bwdDiff_zero α μ (Finset.mem_erase.mp hm).1 _

theorem sum_spatial_gradient_mul (α : Fin 4) (A : NoncompactGaugeConfig L)
    (χ : Site4D L → ℝ) :
    (∑ x : Site4D L, ∑ μ ∈ Finset.univ.erase α, A (x, μ) * gaugeGradient χ (x, μ)) =
      -(∑ x : Site4D L, spatialDivergence α A x * χ x) := by
  rw [Finset.sum_comm]
  simp only [gaugeGradient, sum_mul_fwdDiff, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change (∑ μ ∈ Finset.univ.erase α, bwdDiff μ (fun y ↦ A (y, μ)) x * χ x) =
    (∑ μ ∈ Finset.univ.erase α, bwdDiff μ (fun y ↦ A (y, μ)) x) * χ x
  exact (Finset.sum_mul _ _ _).symm

/-- A function with zero differences along the transverse directions
is constant on each slice. -/
theorem constant_on_slice_of_gradient_zero (α : Fin 4) (χ : Site4D L → ℝ)
    (hgrad : ∀ μ, μ ≠ α → ∀ x, fwdDiff μ χ x = 0)
    (x y : Site4D L) (hxy : x α = y α) : χ x = χ y := by
  let g (z : Site4D L) := χ (Function.update z α (x α))
  have hg (μ : Fin 4) (z : Site4D L) : fwdDiff μ g z = 0 := by
    by_cases hμ : μ = α
    · subst μ
      simp [g, fwdDiff, shiftSite]
    · change χ (Function.update (shiftSite z μ) α (x α)) -
        χ (Function.update z α (x α)) = 0
      rw [update_axis_shift_ne α μ hμ]
      exact hgrad μ hμ _
  have hh := site_function_constant_of_fwdDiff_zero g hg x y
  change χ (Function.update x α (x α)) = χ (Function.update y α (x α)) at hh
  have hx : Function.update x α (x α) = x := by simp
  have hy : Function.update y α (x α) = y := by rw [hxy]; simp
  simpa only [hx, hy] using hh

/-- The transverse Laplacian acts on fields with zero mean on every
spatial slice. -/
def sliceLaplacian (α : Fin 4) :
    (sliceAverage (L := L) α).ker →ₗ[ℝ] (sliceAverage (L := L) α).ker :=
  (((spatialDivergence α).comp (gaugeGradientLinear L)).comp
    (sliceAverage α).ker.subtype).codRestrict _ (fun χ ↦ by
      change sliceAverage α (spatialDivergence α (gaugeGradient (χ : Site4D L → ℝ))) = 0
      exact sliceAverage_spatialDivergence α _)

theorem sliceLaplacian_injective (α : Fin 4) :
    Function.Injective (sliceLaplacian (L := L) α) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro χ hχ
  have hd : spatialDivergence α (gaugeGradient (χ : Site4D L → ℝ)) = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp hχ)
  have hs := sum_spatial_gradient_mul α (gaugeGradient (χ : Site4D L → ℝ)) (χ : Site4D L → ℝ)
  rw [hd] at hs
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero] at hs
  have hgrad (μ : Fin 4) (hμ : μ ≠ α) (x : Site4D L) :
      fwdDiff μ (χ : Site4D L → ℝ) x = 0 := by
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
      Finset.sum_nonneg fun μ _ ↦ mul_self_nonneg _)).mp hs x (Finset.mem_univ x)
    have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun μ _ ↦ mul_self_nonneg _)).mp h₁ μ
      (Finset.mem_erase.mpr ⟨hμ, Finset.mem_univ μ⟩)
    exact mul_self_eq_zero.mp h₂
  have hc := sliceAverage_eq_self_of_axis_constant α (χ : Site4D L → ℝ)
    (constant_on_slice_of_gradient_zero α _ hgrad)
  exact Subtype.ext (hc.symm.trans χ.property)

/-- Actual solution on all slices of the spatial gauge-fixing equation. -/
def sliceGaugePotential (α : Fin 4) :
    NoncompactGaugeConfig L →ₗ[ℝ] (sliceAverage (L := L) α).ker :=
  (LinearEquiv.ofInjectiveEndo (sliceLaplacian α) (sliceLaplacian_injective α)).symm.toLinearMap.comp
    ((spatialDivergence α).codRestrict _ (sliceAverage_spatialDivergence α))

theorem spatialDivergence_gradient_sliceGaugePotential (α : Fin 4) (A : NoncompactGaugeConfig L) :
    spatialDivergence α (gaugeGradient (sliceGaugePotential α A : Site4D L → ℝ)) =
      spatialDivergence α A := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjectiveEndo (sliceLaplacian α)
      (sliceLaplacian_injective α)).apply_symm_apply
        ((spatialDivergence α).codRestrict _ (sliceAverage_spatialDivergence α) A))

/-- Remove the periodic spatial gradients while preserving the exact
plaquette field. -/
def spatialCoulombProjection (α : Fin 4) :
    NoncompactGaugeConfig L →ₗ[ℝ] NoncompactGaugeConfig L :=
  LinearMap.id - (gaugeGradientLinear L).comp ((sliceAverage α).ker.subtype.comp (sliceGaugePotential α))

theorem spatialDivergence_coulombProjection (α : Fin 4) (A : NoncompactGaugeConfig L) :
    spatialDivergence α (spatialCoulombProjection α A) = 0 := by
  change spatialDivergence α (A - gaugeGradient (sliceGaugePotential α A : Site4D L → ℝ)) = 0
  rw [map_sub, spatialDivergence_gradient_sliceGaugePotential, sub_self]

theorem fieldStrength_spatialCoulombProjection (α : Fin 4) (A : NoncompactGaugeConfig L)
    (μ ν : Fin 4) (x : Site4D L) :
    fieldStrength (spatialCoulombProjection α A) μ ν x = fieldStrength A μ ν x := by
  change fieldStrength (A - gaugeGradient (sliceGaugePotential α A : Site4D L → ℝ)) μ ν x = _
  rw [sub_eq_add_neg, ← neg_one_smul ℝ, fieldStrength_add, fieldStrength_smul,
    fieldStrength_gradient_zero, mul_zero, add_zero]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
