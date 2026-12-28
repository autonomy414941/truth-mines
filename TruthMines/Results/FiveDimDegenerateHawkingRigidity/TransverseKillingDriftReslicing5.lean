/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAdaptedClosure5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetInduction5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing
namespace ReslicingOrbitChart

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {C : AffineClockChart S g Ω₁ Ω₂} {T : ReslicingGeodesicTube C}
    (B : ReslicingOrbitChart T)

def adaptedShell : CompactT2HorizonShell3 :=
  S.restrictRadius B.ε B.ε_pos (B.ε_le.trans (by linarith [S.hr₀]))

lemma adaptedShell_horizon : B.adaptedShell.horizonSet5=S.horizonSet5 :=
  S.restrictRadius_horizonSet5 _ _ _

lemma adaptedShell_section : B.adaptedShell.crossSectionSet3=S.crossSectionSet3 :=
  S.restrictRadius_crossSectionSet3 _ _ _

lemma adaptedShell_collar : B.adaptedShell.collarDomain5=B.source := rfl

lemma adapted_mean_zero (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    B.adaptedShell.totalSurfaceGravityIntegral5 B.adaptedMetric=0 := by
  have he : ∀ y∈Icc (-1:ℝ) 1, ∀ θ₁ θ₂ : ℝ,
      B.adaptedShell.horizonSurfaceGravity5 B.adaptedMetric (embed4_5 0 (B.adaptedShell.chart y θ₁ θ₂))=0 := by
    intro y hy θ₁ θ₂
    have hq : S.chart y θ₁ θ₂∈S.crossSectionSet3 := S.chart_mem_section y hy θ₁ θ₂
    have hx : embed4_5 0 (S.chart y θ₁ θ₂)∈S.horizonSet5 := by
      change proj4 (embed4_5 0 (S.chart y θ₁ θ₂))∈S.crossSectionSet3
      rw [proj4_embed4_5]
      exact hq
    exact B.adapted_zero_surfaceGravity D hx
  unfold CompactT2HorizonShell3.totalSurfaceGravityIntegral5
  have hInner (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) (θ₁ : ℝ) :
      (∫ θ₂ in (0:ℝ)..(2*Real.pi), B.adaptedShell.horizonSurfaceGravity5 B.adaptedMetric
        (embed4_5 0 (B.adaptedShell.chart y θ₁ θ₂)) *
        B.adaptedShell.sectionVolDensity4 B.adaptedMetric
        (embed4_5 0 (B.adaptedShell.chart y θ₁ θ₂))*B.adaptedShell.surfJac y)=0 := by
    simp_rw [he y hy,zero_mul,intervalIntegral.integral_zero]
  have hOuter : ∀ y∈Set.uIcc (-1:ℝ) 1,
      (∫ θ₁ in (0:ℝ)..(2*Real.pi), ∫ θ₂ in (0:ℝ)..(2*Real.pi),
        B.adaptedShell.horizonSurfaceGravity5 B.adaptedMetric (embed4_5 0 (B.adaptedShell.chart y θ₁ θ₂))*
        B.adaptedShell.sectionVolDensity4 B.adaptedMetric (embed4_5 0 (B.adaptedShell.chart y θ₁ θ₂))*
        B.adaptedShell.surfJac y)=0 := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hy
    simp_rw [hInner y hy,intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr hOuter,intervalIntegral.integral_zero]

lemma adapted_jet_data (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) :
    FiveDimJetHorizonCollarData B.adaptedShell B.adaptedMetric Ω₁ Ω₂ where
  vacuum := B.adaptedVacuum D
  nonzero_angular_velocity := Or.inl hΩ₁
  killing_T := B.adaptedKilling D
  gaussian_null_gauge := B.adaptedGaussianNullGauge D
  horizon_generator_null := by
    intro x hx
    rw [B.adaptedShell_horizon] at hx
    exact B.adapted_generator_null D hx
  horizon_null_normal := by
    intro x hx v h0 h1
    rw [B.adaptedShell_horizon] at hx
    exact B.adapted_null_normal D hx h0 h1
  section_spacelike := by
    intro q hq w h0 h1
    rw [B.adaptedShell_section] at hq
    exact B.adapted_section_spacelike D hq h0 h1
  non_expanding := by
    intro x hx v w h1 h2
    rw [B.adaptedShell_horizon] at hx
    exact B.adapted_nonexpanding D hx h1 h2
  section_metric_torus_invariant := by
    intro q hq a b u v hu hv
    rw [B.adaptedShell_section] at hq
    exact B.adapted_sectionMetric_torus_invariant D hΩ₁ hIrr q hq a b u v hu hv
  horizon_twist_torus_invariant := by
    intro q hq a b v hv
    rw [B.adaptedShell_section] at hq
    exact B.adapted_twist_torus_invariant D hΩ₁ hIrr q hq a b v hv
  zero_mean_surface_gravity := B.adapted_mean_zero D

end ReslicingOrbitChart
end UnadaptedReslicing

/-- Diophantine-free smooth reslicing, both full torus-invariant intrinsic
horizon tensors, and all-order native Killing jets in precisely the
frozen headline Claim 1. -/
theorem diophantine_free_five_dim_degenerate_horizon_reslicing_and_jets_proof :
    Claim.diophantine_free_five_dim_degenerate_horizon_reslicing_and_jets := by
  intro S g Ω₁ Ω₂ D hΩ₁ hIrr
  obtain ⟨C⟩ := UnadaptedReslicing.exists_affineClockChart D hΩ₁ hIrr
  obtain ⟨T⟩ := UnadaptedReslicing.exists_reslicingGeodesicTube D C
  obtain ⟨B⟩ := UnadaptedReslicing.exists_reslicingOrbitChart D T
  have hjet := B.adapted_jet_data D hΩ₁ hIrr
  refine ⟨B.ε,B.target,B.forward,B.inverse,B.isAdaptedReslicing D,
    B.adapted_sectionMetric_torus_invariant D hΩ₁ hIrr,
    B.adapted_twist_torus_invariant D hΩ₁ hIrr,?_⟩
  intro x hx μ ν L
  have hx' : x∈B.adaptedShell.horizonSet5 := by rw [B.adaptedShell_horizon]; exact hx
  exact ⟨ambient_lieDeriv_K_jet_zero_on_horizon hjet x hx' μ ν L,
    ambient_lieDeriv_Z1_Z2_jet_zero_on_horizon_of_irrational hjet hΩ₁ hIrr x hx' μ ν L⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
