/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.GivenAffineReslicing5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianShearClosure5

@[expose] public noncomputable section

open Filter Function Matrix Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

/-- Radius restriction retains precisely the affine jet, meridian and
subcritical data on the same compact section. In particular the
normal derivatives and twist are not recalibrated by shrinking. -/
theorem nativeMeridian_restrict5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (hκ : ∀ x∈S.horizonSet5,S.horizonSurfaceGravity5 g x=0)
    (r : ℝ) (hr : 0<r) (hr₀ : r≤S.r₀) :
    FiveDimMeridianOrthogonalHorizonData (S.restrictRadius r hr hr₀) g Ω₁ Ω₂ := by
  let S' := S.restrictRadius r hr hr₀
  have hU : S'.collarDomain5⊆S.collarDomain5 := fun _ hx=>hx.1
  have hH : S'.horizonSet5=S.horizonSet5 := S.restrictRadius_horizonSet5 r hr hr₀
  have hQ : S'.crossSectionSet3=S.crossSectionSet3 := S.restrictRadius_crossSectionSet3 r hr hr₀
  have hκ' : ∀ x∈S'.horizonSet5,S'.horizonSurfaceGravity5 g x=0 := fun x hx=>hκ x (hH ▸ hx)
  refine ⟨{
    vacuum := ⟨S'.isOpen_collarDomain5,fun i j=>(D.vacuum.smooth i j).mono hU,
      fun x hx=>D.vacuum.lorentzian x (hU hx),fun x hx=>D.vacuum.ricci_zero x (hU hx)⟩
    nonzero_angular_velocity := D.nonzero_angular_velocity
    killing_T := fun x hx=>D.killing_T x (hU hx)
    gaussian_null_gauge := fun x hx=>D.gaussian_null_gauge x (hU hx)
    horizon_generator_null := fun x hx=>D.horizon_generator_null x (hH ▸ hx)
    horizon_null_normal := fun x hx=>D.horizon_null_normal x (hH ▸ hx)
    section_spacelike := fun q hq=>D.section_spacelike q (hQ ▸ hq)
    non_expanding := fun x hx=>D.non_expanding x (hH ▸ hx)
    section_metric_torus_invariant := fun q hq=>D.section_metric_torus_invariant q (hQ ▸ hq)
    horizon_twist_torus_invariant := fun q hq=>D.horizon_twist_torus_invariant q (hQ ▸ hq)
    zero_mean_surface_gravity := S'.totalSurfaceGravityIntegral_eq_zero_of_pointwise g hκ'
  },D.section_meridian_orth⟩

lemma nativeSubcritical_restrict5
    (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    (r : ℝ) (hr : 0<r) (hr₀ : r≤S.r₀) :
    IsSubcriticalTwistHorizon5 (S.restrictRadius r hr hr₀) g Ω₁ Ω₂ := by
  intro q hq
  rw [S.restrictRadius_crossSectionSet3 r hr hr₀] at hq
  exact hsub q hq

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
