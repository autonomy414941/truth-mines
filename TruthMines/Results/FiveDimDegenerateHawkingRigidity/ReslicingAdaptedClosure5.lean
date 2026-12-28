/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingFullTorusTensors5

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

theorem adapted_zero_surfaceGravity (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    S.horizonSurfaceGravity5 B.adaptedMetric x=0 := by
  have h := B.adapted_twist_rescaled_at_quotient D hx (radialCovector_generator hx.1)
  rw [horizonTwist_K_eq_two_alpha] at h
  have hp : proj4 (horizonNullGen5 x)=0 := by
    ext i; fin_cases i <;> simp [horizonNullGen5,basisVec5,EuclideanSpace.single,proj4]
  have hzero : rotT2_4 (-(B.forward x 0)*Ω₁) (-(B.forward x 0)*Ω₂) 0=0 := by
    ext i; fin_cases i <;> simp [rotT2_4,mkVec4]
  rw [hp,hzero,ambientBcoeff_pair D.vacuum (B.quotient_horizon (B.forward_horizon hx)).1] at h
  simp at h
  linarith

lemma adapted_twist_section_eq (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) {q : Vec4} (hq : q∈S.crossSectionSet3)
    {v : Vec4} (hv : @inner ℝ Vec4 _ (S.gradR4 q) v=0) :
    S.horizonTwistForm5 B.adaptedMetric (embed4_5 0 q) (embed4_5 0 v)=ambientRescaledTwistPair S g q v := by
  let x := embed4_5 0 q
  have hx : x∈S.horizonSet5 := by change proj4 x∈S.crossSectionSet3; rw [show proj4 x=q from proj4_embed4_5 _ _]; exact hq
  have hu : radialCovector5 S x (embed4_5 0 v)=0 := by
    rw [radialCovector5_eval hx.1,proj4_embed4_5,proj4_embed4_5]
    exact hv
  have he := B.adapted_twist_rescaled_at_quotient D hx hu
  unfold stationaryQuotient5 at he
  rw [B.forward_horizon_proj hx,proj4_embed4_5,proj4_embed4_5] at he
  exact he.trans (ambientRescaledTwist_torus_invariant D hΩ₁ hIrr hq _ _ hv)

theorem adapted_sectionMetric_torus_invariant (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) :
    ∀ q∈S.crossSectionSet3, ∀ a b : ℝ, ∀ u v : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 q) u=0 →
      @inner ℝ Vec4 _ (S.gradR4 q) v=0 →
      bilinForm5 (B.adaptedMetric (embed4_5 0 (rotT2_4 a b q)))
        (embed4_5 0 (rotT2_4 a b u)) (embed4_5 0 (rotT2_4 a b v))=
      bilinForm5 (B.adaptedMetric (embed4_5 0 q)) (embed4_5 0 u) (embed4_5 0 v) := by
  intro q hq a b u v hu hv
  have hq' := crossSection_rot S hq a b
  have hu' : @inner ℝ Vec4 _ (S.gradR4 (rotT2_4 a b q)) (rotT2_4 a b u)=0 := by
    rw [S.gradR4_rotT2_4 a b hq.1,rotT2_4_inner]; exact hu
  have hv' : @inner ℝ Vec4 _ (S.gradR4 (rotT2_4 a b q)) (rotT2_4 a b v)=0 := by
    rw [S.gradR4_rotT2_4 a b hq.1,rotT2_4_inner]; exact hv
  have hx : embed4_5 0 q∈S.horizonSet5 := by change proj4 (embed4_5 0 q)∈S.crossSectionSet3; rw [proj4_embed4_5]; exact hq
  have hx' : embed4_5 0 (rotT2_4 a b q)∈S.horizonSet5 := by
    change proj4 (embed4_5 0 (rotT2_4 a b q))∈S.crossSectionSet3
    rw [proj4_embed4_5]
    exact hq'
  have h1 := B.adapted_horizon_spatialMetric_eq D hx (by simpa only [proj4_embed4_5] using hu)
    (by simpa only [proj4_embed4_5] using hv)
  have h2 := B.adapted_horizon_spatialMetric_eq D hx' (by simpa only [proj4_embed4_5] using hu')
    (by simpa only [proj4_embed4_5] using hv')
  rw [h1,h2,proj4_embed4_5,proj4_embed4_5]
  exact old_sectionMetric_torus_invariant D hΩ₁ hIrr hq a b hu hv

theorem adapted_twist_torus_invariant (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) :
    ∀ q∈S.crossSectionSet3, ∀ a b : ℝ, ∀ v : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 q) v=0 →
      S.horizonTwistForm5 B.adaptedMetric (embed4_5 0 (rotT2_4 a b q)) (embed4_5 0 (rotT2_4 a b v))=
      S.horizonTwistForm5 B.adaptedMetric (embed4_5 0 q) (embed4_5 0 v) := by
  intro q hq a b v hv
  have hv' : @inner ℝ Vec4 _ (S.gradR4 (rotT2_4 a b q)) (rotT2_4 a b v)=0 := by
    rw [S.gradR4_rotT2_4 a b hq.1,rotT2_4_inner]; exact hv
  rw [B.adapted_twist_section_eq D hΩ₁ hIrr (crossSection_rot S hq a b) hv',
    B.adapted_twist_section_eq D hΩ₁ hIrr hq hv]
  exact ambientRescaledTwist_torus_invariant D hΩ₁ hIrr hq a b hv

/-- The original unadapted data admits the full frozen adapted reslicing
specification, on a uniform generator-preserving collar. -/
theorem isAdaptedReslicing (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    IsAdaptedGaussianNullReslicing5 S g Ω₁ Ω₂ B.ε B.target B.forward B.inverse where
  hr₁_pos := B.ε_pos
  hr₁_le := B.ε_le.trans (by linarith [S.hr₀])
  isOpen_target := B.target_isOpen
  target_subset := B.target_subset
  horizon_subset_target := B.horizon_subset_target
  smooth_Φ := B.forward_smooth D
  smooth_Ψ := B.inverse_smooth D
  mapsTo_Φ := B.forward_maps
  mapsTo_Ψ := B.inverse_maps
  left_inv := fun _ h => B.full_left_inv h
  right_inv := fun _ h => B.full_right_inv h
  horizon_mapsTo_Φ := fun _ h => B.forward_horizon h
  horizon_mapsTo_Ψ := fun _ h => B.inverse_horizon h
  horizon_generator_fixing := fun _ h => B.forward_horizon_proj h
  horizon_generator_pos_scale := fun _ h => B.forward_deriv_horizon_pos D h
  stationary_equivariant := fun s x _ => B.forward_equivariant s x
  adapted_vacuum := B.adaptedVacuum D
  adapted_killing_T := B.adaptedKilling D
  adapted_gaussian_null_gauge := B.adaptedGaussianNullGauge D
  adapted_generator_null := fun _ h => B.adapted_generator_null D h
  adapted_null_normal := fun _ h _ h0 h1 => B.adapted_null_normal D h h0 h1
  adapted_section_spacelike := fun _ h _ h0 h1 => B.adapted_section_spacelike D h h0 h1
  adapted_non_expanding := fun _ h _ _ h1 h2 => B.adapted_nonexpanding D h h1 h2
  zero_horizon_surface_gravity := fun _ h => B.adapted_zero_surfaceGravity D h

end ReslicingOrbitChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
