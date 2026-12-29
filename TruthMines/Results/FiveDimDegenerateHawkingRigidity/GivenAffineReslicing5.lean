/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.AffineHorizonJetData5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace CompactT2HorizonShell3

lemma totalSurfaceGravityIntegral_eq_zero_of_pointwise (S : CompactT2HorizonShell3)
    (g : Sym2Field5)
    (hκ : ∀ x∈S.horizonSet5,S.horizonSurfaceGravity5 g x=0) :
    S.totalSurfaceGravityIntegral5 g=0 := by
  have he : ∀ y∈Icc (-1:ℝ) 1, ∀ θ₁ θ₂ : ℝ,
      S.horizonSurfaceGravity5 g (embed4_5 0 (S.chart y θ₁ θ₂))=0 := by
    intro y hy θ₁ θ₂
    apply hκ
    change proj4 (embed4_5 0 (S.chart y θ₁ θ₂))∈S.crossSectionSet3
    rw [proj4_embed4_5]
    exact S.chart_mem_section y hy θ₁ θ₂
  unfold totalSurfaceGravityIntegral5
  have hInner (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) (θ₁ : ℝ) :
      (∫ θ₂ in (0:ℝ)..(2*Real.pi), S.horizonSurfaceGravity5 g
        (embed4_5 0 (S.chart y θ₁ θ₂)) *
        S.sectionVolDensity4 g (embed4_5 0 (S.chart y θ₁ θ₂))*S.surfJac y)=0 := by
    simp_rw [he y hy,zero_mul,intervalIntegral.integral_zero]
  have hOuter : ∀ y∈Set.uIcc (-1:ℝ) 1,
      (∫ θ₁ in (0:ℝ)..(2*Real.pi), ∫ θ₂ in (0:ℝ)..(2*Real.pi),
        S.horizonSurfaceGravity5 g (embed4_5 0 (S.chart y θ₁ θ₂))*
        S.sectionVolDensity4 g (embed4_5 0 (S.chart y θ₁ θ₂))*S.surfJac y)=0 := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hy
    simp_rw [hInner y hy,intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr hOuter,intervalIntegral.integral_zero]

end CompactT2HorizonShell3

namespace IsAdaptedGaussianNullReslicing5

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ r₁ : ℝ}
    {U : Set Vec5} {Φ Ψ : Vec5→Vec5}
    (A : IsAdaptedGaussianNullReslicing5 S g Ω₁ Ω₂ r₁ U Φ Ψ)

def affineInputShell : CompactT2HorizonShell3 :=
  S.restrictRadius r₁ A.hr₁_pos A.hr₁_le

lemma affineInput_pointwise_zero :
    ∀ x∈A.affineInputShell.horizonSet5,
      A.affineInputShell.horizonSurfaceGravity5 (pullbackSym2_5 Φ g) x=0 := by
  intro x hx
  rw [show A.affineInputShell.horizonSet5=S.horizonSet5 from S.restrictRadius_horizonSet5 _ _ _] at hx
  exact A.zero_horizon_surface_gravity x hx

lemma affineInput_data (hΩ₁ : Ω₁≠0) :
    FiveDimUnadaptedDegenerateHorizonData A.affineInputShell (pullbackSym2_5 Φ g) Ω₁ Ω₂ where
  vacuum := A.adapted_vacuum
  nonzero_angular_velocity := Or.inl hΩ₁
  killing_T := A.adapted_killing_T
  gaussian_null_gauge := A.adapted_gaussian_null_gauge
  horizon_generator_null := by
    intro x hx
    rw [show A.affineInputShell.horizonSet5=S.horizonSet5 from S.restrictRadius_horizonSet5 _ _ _] at hx
    exact A.adapted_generator_null x hx
  horizon_null_normal := by
    intro x hx v h0 h1
    rw [show A.affineInputShell.horizonSet5=S.horizonSet5 from S.restrictRadius_horizonSet5 _ _ _] at hx
    exact A.adapted_null_normal x hx v h0 h1
  section_spacelike := by
    intro q hq w h0 h1
    rw [show A.affineInputShell.crossSectionSet3=S.crossSectionSet3 from
      S.restrictRadius_crossSectionSet3 _ _ _] at hq
    exact A.adapted_section_spacelike q hq w h0 h1
  non_expanding := by
    intro x hx w₁ w₂ h0 h1
    rw [show A.affineInputShell.horizonSet5=S.horizonSet5 from S.restrictRadius_horizonSet5 _ _ _] at hx
    exact A.adapted_non_expanding x hx w₁ w₂ h0 h1
  zero_mean_surface_gravity :=
    A.affineInputShell.totalSurfaceGravityIntegral_eq_zero_of_pointwise _ A.affineInput_pointwise_zero

/-- The given reslicing in Claim 2, not a newly chosen gauge, inherits
the native all-order Killing-jet data and the exact subcritical input. -/
theorem affineInput_jet_data (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) :
    FiveDimJetHorizonCollarData A.affineInputShell (pullbackSym2_5 Φ g) Ω₁ Ω₂ :=
  UnadaptedReslicing.jet_data_of_affine (A.affineInput_data hΩ₁) hΩ₁ hIrr A.affineInput_pointwise_zero

lemma affineInput_subcritical
    (h : IsSubcriticalTwistHorizon5 S (pullbackSym2_5 Φ g) Ω₁ Ω₂) :
    IsSubcriticalTwistHorizon5 A.affineInputShell (pullbackSym2_5 Φ g) Ω₁ Ω₂ := by
  intro q hq
  rw [show A.affineInputShell.crossSectionSet3=S.crossSectionSet3 from
    S.restrictRadius_crossSectionSet3 _ _ _] at hq
  exact h q hq

end IsAdaptedGaussianNullReslicing5
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
