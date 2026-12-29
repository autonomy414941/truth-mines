/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import TruthMines.Core.Probability.StatMech.Gibbs.CouplingDerivative
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure

/-!
# Coupling differentiation of the finite Wilson Gibbs measure

The exact finite-volume derivative of a normalized Wilson expectation,
for every rank, period profile and continuous real observable. The
Boltzmann differentiation uses the shared compact-configuration argument. No exchange
with an infinite-volume or continuum limit is performed.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set Finset
open scoped Topology

private theorem hasDerivAt_weighted_boltzmann_integral {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] {F : GaugeConfig N L → ℝ} (hF : Continuous F) (β : ℝ) :
    HasDerivAt
      (fun b : ℝ => ∫ U : GaugeConfig N L, F U * boltzmannWeight b U ∂(configHaar N L))
      (∫ U : GaugeConfig N L,
        (F U * (-wilsonAction 1 U)) * boltzmannWeight β U ∂(configHaar N L)) β := by
  have hbw (b : ℝ) (U : GaugeConfig N L) :
      boltzmannWeight b U = Real.exp (b * (-wilsonAction 1 U)) := by
    unfold boltzmannWeight wilsonAction
    simp only [one_mul, mul_neg]
  simpa only [hbw] using
    (TruthMines.Core.Probability.StatMech.hasDerivAt_compact_exp_integral
      (μ := configHaar N L) (A := fun U => -wilsonAction 1 U) hF
      (continuous_wilsonAction 1).neg β)

/-- Exact `β`-derivative of any continuous Wilson expectation on `wilsonMeasure N L β`:
`d/dβ (∫ F ∂μ_β) = -Cov_{μ_β}(wilsonAction 1, F)`. -/
theorem hasDerivAt_wilsonMeasure_integral (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (β : ℝ) :
    let μ := wilsonMeasure N L β
    let s_mean := ∫ V, wilsonAction 1 V ∂μ
    HasDerivAt (fun b : ℝ => ∫ U, F U ∂(wilsonMeasure N L b))
      (-(∫ U, (wilsonAction 1 U - s_mean) * F U ∂μ)) β := by
  intro μ s_mean
  have hnum := hasDerivAt_weighted_boltzmann_integral hF β
  have hden0 := hasDerivAt_weighted_boltzmann_integral
    (F := fun _ : GaugeConfig N L => (1 : ℝ)) continuous_const β
  have hden : HasDerivAt (partitionFunction N L)
      (∫ U : GaugeConfig N L, (-wilsonAction 1 U) * boltzmannWeight β U ∂(configHaar N L)) β := by
    simp only [one_mul] at hden0
    exact hden0
  have hZ_ne : partitionFunction N L β ≠ 0 := (partitionFunction_pos N L β).ne'
  have hdiv := hnum.div hden hZ_ne
  change HasDerivAt (fun b : ℝ =>
    (∫ U : GaugeConfig N L, F U * boltzmannWeight b U ∂(configHaar N L)) /
      partitionFunction N L b) _ β at hdiv
  have hfn_eq : (fun b : ℝ =>
      (∫ U : GaugeConfig N L, F U * boltzmannWeight b U ∂(configHaar N L)) /
        partitionFunction N L b) =
      fun b : ℝ => ∫ U, F U ∂(wilsonMeasure N L b) := by
    funext b
    rw [integral_wilsonMeasure]
    rfl
  rw [hfn_eq] at hdiv
  convert hdiv using 1
  have hE (G : GaugeConfig N L → ℝ) :
      (∫ U, G U * boltzmannWeight β U ∂(configHaar N L)) =
        (∫ U, G U ∂μ) * partitionFunction N L β := by
    dsimp only [μ]
    rw [integral_wilsonMeasure, wilsonExpectation, div_mul_cancel₀ _ hZ_ne]
  have hnegS : (∫ U, -wilsonAction 1 U ∂μ) = -s_mean := by
    rw [integral_neg]
  have hnegFS : (∫ U, F U * (-wilsonAction 1 U) ∂μ) =
      -(∫ U, wilsonAction 1 U * F U ∂μ) := by
    rw [← integral_neg]
    congr 1
    funext U
    ring
  have hcov_split : (∫ U, (wilsonAction 1 U - s_mean) * F U ∂μ) =
      (∫ U, (wilsonAction 1 U * F U) ∂μ) - s_mean * (∫ U, F U ∂μ) := by
    have hi_SF : Integrable (fun U => wilsonAction 1 U * F U) μ :=
      ((continuous_wilsonAction 1).mul hF).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_F : Integrable F μ :=
      hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hp : (fun U => (wilsonAction 1 U - s_mean) * F U) =
        fun U => wilsonAction 1 U * F U - s_mean * F U := by funext U; ring
    rw [hp, integral_sub hi_SF (hi_F.const_mul s_mean), integral_const_mul]
  rw [hcov_split, hE, hE, hE, hnegFS, hnegS]
  field_simp [hZ_ne]
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory
