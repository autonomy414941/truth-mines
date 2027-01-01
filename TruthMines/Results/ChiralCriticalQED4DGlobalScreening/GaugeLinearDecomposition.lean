/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ZeroModeShiftCoulombAndLowerBound
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting-measure lattice Hodge decomposition

The normalized zero-mean site space carries the strictly negative
Laplacian obtained from the specified forward and backward differences.
Solving it gives the exact divergence-free and gauge-gradient factors.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Sum of a real site field. -/
def siteSum (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    (Site4D L → ℝ) →ₗ[ℝ] ℝ where
  toFun χ := ∑ x, χ x
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- Real site fields with zero mean. -/
abbrev SiteZeroMean (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] := (siteSum L).ker

/-- Linear form of the frozen gauge gradient. -/
def gaugeGradientLinear (L : Fin 4 → ℕ) :
    (Site4D L → ℝ) →ₗ[ℝ] NoncompactGaugeConfig L where
  toFun := gaugeGradient
  map_add' χ ψ := by
    ext p
    simp only [gaugeGradient, fwdDiff, Pi.add_apply]
    ring
  map_smul' r χ := by
    ext p
    simp only [gaugeGradient, fwdDiff, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Linear form of the divergence in the frozen action. -/
def gaugeDivergenceLinear (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    NoncompactGaugeConfig L →ₗ[ℝ] (Site4D L → ℝ) where
  toFun := gaugeDivergence
  map_add' A B := funext (gaugeDivergence_add A B)
  map_smul' r A := by
    ext x
    simp only [gaugeDivergence, bwdDiff, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      ← mul_sub, ← Finset.mul_sum]

theorem siteSum_divergence (A : NoncompactGaugeConfig L) :
    siteSum L (gaugeDivergence A) = 0 := by
  change (∑ x : Site4D L, ∑ μ : Fin 4, bwdDiff μ (fun y ↦ A (y, μ)) x) = 0
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have h := sum_shiftSite_real μ (fun x ↦ A (unshiftSite x μ, μ))
  simp only [unshift_shiftSite] at h
  simp only [bwdDiff, Finset.sum_sub_distrib, h, sub_self]

theorem harmonicMean_gradient (χ : Site4D L → ℝ) :
    harmonicMean L (gaugeGradient χ) = 0 := by
  ext μ
  change (∑ x, fwdDiff μ χ x) / _ = 0
  rw [sum_fwdDiff_zero, zero_div]

/-- Discrete summation by parts for the full gradient and divergence. -/
theorem sum_gradient_mul (A : NoncompactGaugeConfig L) (χ : Site4D L → ℝ) :
    (∑ x : Site4D L, ∑ μ : Fin 4, A (x, μ) * gaugeGradient χ (x, μ)) =
      -(∑ x : Site4D L, gaugeDivergence A x * χ x) := by
  rw [Finset.sum_comm]
  simp only [gaugeGradient, sum_mul_fwdDiff, gaugeDivergence,
    ← Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The actual Laplacian restricts to the mean-zero space. -/
def siteLaplacian (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    SiteZeroMean L →ₗ[ℝ] SiteZeroMean L :=
  (((gaugeDivergenceLinear L).comp (gaugeGradientLinear L)).comp
    (siteSum L).ker.subtype).codRestrict _ (fun χ ↦ by
      change siteSum L (gaugeDivergence (gaugeGradient (χ : Site4D L → ℝ))) = 0
      exact siteSum_divergence (gaugeGradient (χ : Site4D L → ℝ)))

theorem siteLaplacian_apply (χ : SiteZeroMean L) :
    (siteLaplacian L χ : Site4D L → ℝ) = gaugeDivergence (gaugeGradient χ) := rfl

theorem siteLaplacian_injective :
    Function.Injective (siteLaplacian L) := by
  apply (LinearMap.ker_eq_bot).mp
  apply (Submodule.eq_bot_iff _).mpr
  intro χ hχ
  have hD : gaugeDivergence (gaugeGradient (χ : Site4D L → ℝ)) = 0 := by
    exact congrArg Subtype.val (LinearMap.mem_ker.mp hχ)
  have hsum := sum_gradient_mul (gaugeGradient (χ : Site4D L → ℝ)) (χ : Site4D L → ℝ)
  rw [hD] at hsum
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero] at hsum
  have hgrad (μ : Fin 4) (x : Site4D L) : fwdDiff μ (χ : Site4D L → ℝ) x = 0 := by
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
      Finset.sum_nonneg fun μ _ ↦ mul_self_nonneg _)).mp hsum x (Finset.mem_univ x)
    have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun μ _ ↦ mul_self_nonneg _)).mp h₁ μ
      (Finset.mem_univ μ)
    exact mul_self_eq_zero.mp h₂
  apply Subtype.ext
  funext x
  have hconst := site_function_constant_of_fwdDiff_zero (χ : Site4D L → ℝ) hgrad
  have hmean : (∑ y : Site4D L, (χ : Site4D L → ℝ) y) = 0 := χ.property
  simp_rw [fun y ↦ hconst y x] at hmean
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmean
  have hc : (Fintype.card (Site4D L) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp hmean).resolve_left hc

/-- The Laplacian has an actual inverse on mean-zero site fields. -/
def siteLaplacianEquiv (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    SiteZeroMean L ≃ₗ[ℝ] SiteZeroMean L :=
  LinearEquiv.ofInjectiveEndo (siteLaplacian L) siteLaplacian_injective

def zeroMeanDivergence (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    NoncompactGaugeConfig L →ₗ[ℝ] SiteZeroMean L :=
  (gaugeDivergenceLinear L).codRestrict _ siteSum_divergence

/-- The unique mean-zero solution of the gauge-fixing Poisson equation. -/
def gaugePotential (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    NoncompactGaugeConfig L →ₗ[ℝ] SiteZeroMean L :=
  (siteLaplacianEquiv L).symm.toLinearMap.comp (zeroMeanDivergence L)

theorem divergence_gradient_gaugePotential (A : NoncompactGaugeConfig L) :
    gaugeDivergence (gaugeGradient (gaugePotential L A : Site4D L → ℝ)) = gaugeDivergence A := by
  have h := congrArg Subtype.val ((siteLaplacianEquiv L).apply_symm_apply (zeroMeanDivergence L A))
  exact h

theorem gaugePotential_gradient (χ : SiteZeroMean L) :
    gaugePotential L (gaugeGradient χ) = χ :=
  (siteLaplacianEquiv L).symm_apply_apply χ

/-- Actual divergence-free link component. -/
def transverseProjection (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    NoncompactGaugeConfig L →ₗ[ℝ] NoncompactGaugeConfig L :=
  LinearMap.id - (gaugeGradientLinear L).comp ((siteSum L).ker.subtype.comp (gaugePotential L))

theorem transverseProjection_apply (A : NoncompactGaugeConfig L) :
    transverseProjection L A = A - gaugeGradient (gaugePotential L A : Site4D L → ℝ) := rfl

theorem divergence_transverseProjection (A : NoncompactGaugeConfig L) :
    gaugeDivergence (transverseProjection L A) = 0 := by
  change gaugeDivergenceLinear L (transverseProjection L A) = 0
  rw [transverseProjection_apply, map_sub]
  exact sub_eq_zero.mpr (divergence_gradient_gaugePotential A).symm

theorem harmonicMean_transverseProjection (A : NoncompactGaugeConfig L) :
    harmonicMean L (transverseProjection L A) = harmonicMean L A := by
  rw [transverseProjection_apply, map_sub, harmonicMean_gradient, sub_zero]

theorem fieldStrength_transverseProjection (A : NoncompactGaugeConfig L)
    (μ ν : Fin 4) (x : Site4D L) :
    fieldStrength (transverseProjection L A) μ ν x = fieldStrength A μ ν x := by
  rw [transverseProjection_apply, sub_eq_add_neg, ← neg_one_smul ℝ, fieldStrength_add,
    fieldStrength_smul, fieldStrength_gradient_zero, mul_zero, add_zero]

/-- Every link field decomposes uniquely into its transverse field and
its mean-zero periodic gauge potential. -/
def transverseGaugeEquiv (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    NoncompactGaugeConfig L ≃ₗ[ℝ] (gaugeDivergenceLinear L).ker × SiteZeroMean L where
  toFun A := (⟨transverseProjection L A, divergence_transverseProjection A⟩, gaugePotential L A)
  invFun p := (p.1 : NoncompactGaugeConfig L) + gaugeGradient (p.2 : Site4D L → ℝ)
  left_inv A := by
    change transverseProjection L A + gaugeGradient (gaugePotential L A : Site4D L → ℝ) = A
    rw [transverseProjection_apply, sub_add_cancel]
  right_inv p := by
    have hp : gaugeDivergence (p.1 : NoncompactGaugeConfig L) = 0 := p.1.property
    have hg : gaugePotential L (p.1 : NoncompactGaugeConfig L) = 0 := by
      change (siteLaplacianEquiv L).symm (zeroMeanDivergence L (p.1 : NoncompactGaugeConfig L)) = 0
      have h : zeroMeanDivergence L (p.1 : NoncompactGaugeConfig L) = 0 := Subtype.ext hp
      rw [h, map_zero]
    have hsum : gaugePotential L ((p.1 : NoncompactGaugeConfig L) + gaugeGradient (p.2 : Site4D L → ℝ)) =
        p.2 := by rw [map_add, hg, zero_add, gaugePotential_gradient]
    apply Prod.ext
    · apply Subtype.ext
      change transverseProjection L ((p.1 : NoncompactGaugeConfig L) + gaugeGradient (p.2 : Site4D L → ℝ)) = (p.1 : NoncompactGaugeConfig L)
      rw [transverseProjection_apply, hsum, add_sub_cancel_right]
    · exact hsum
  map_add' A B := Prod.ext (Subtype.ext (map_add _ _ _)) (map_add _ _ _)
  map_smul' r A := Prod.ext (Subtype.ext (map_smul _ _ _)) (map_smul _ _ _)

/-- A flat real gauge field is exactly a constant mode plus a
periodic real gauge gradient. -/
theorem flat_eq_harmonic_add_gradient (A : NoncompactGaugeConfig L)
    (hF : ∀ μ ν x, fieldStrength A μ ν x = 0) :
    A = harmonicEmbedding L (harmonicMean L A) + gaugeGradient (gaugePotential L A : Site4D L → ℝ) := by
  have hconst := harmonic_of_fieldStrength_divergence_zero (transverseProjection L A)
    (fun μ ν x ↦ (fieldStrength_transverseProjection A μ ν x).trans (hF μ ν x))
    (congrFun (divergence_transverseProjection A))
  have heq : transverseProjection L A = harmonicEmbedding L (fun μ ↦ A (0, μ) -
      gaugeGradient (gaugePotential L A : Site4D L → ℝ) (0, μ)) := by
    ext p
    exact hconst p.2 p.1 0
  have hmean := congrArg (harmonicMean L) heq
  rw [harmonicMean_transverseProjection, harmonicMean_embedding] at hmean
  rw [← hmean] at heq
  rw [transverseProjection_apply] at heq
  exact sub_eq_iff_eq_add.mp heq

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
