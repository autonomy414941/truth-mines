/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRadialDual5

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

lemma radialPath_gauge (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {r : ℝ} (hr : r∈Ioo (-B.ε) B.ε) (v : Vec5) :
    bilinForm5 (B.adaptedMetric (radialPath S q r)) (S.radialDir5 (radialPath S q r)) v=v 0 := by
  rw [radialDual5_pair ((B.adaptedVacuum D).lorentzian _ (B.radialPath_source hq hr)).isSymm,
    B.radialDual_constant D hq hr]
  simp [basisVec5,EuclideanSpace.single]

/-- The full compact Gaussian-null collar gauge, at every point including
the axes, follows from null-geodesic covector transport and the original
stationary isometry. -/
theorem adaptedGaussianNullGauge (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ∀ x∈B.source, ∀ v : Vec5, bilinForm5 (B.adaptedMetric x) (S.radialDir5 x) v=v 0 := by
  intro x hx v
  obtain ⟨q,hq,r,hr,he⟩ := B.source_radial_representation hx
  let z := radialPath S q r
  let F := stationaryFlow5 Ω₁ Ω₂ (-(x 0))
  have hz : F x=z := by
    calc
      F x=F (stationaryFlow5 Ω₁ Ω₂ (x 0) z) := congr_arg F he
      _=z := by dsimp [F]; rw [←stationaryFlow5_add,neg_add_cancel,stationaryFlow5_zero]
  have hd : DifferentiableAt ℝ F x :=
    ((stationaryFlow5_joint_smooth Ω₁ Ω₂).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
  have hb := bilinForm5_pullback hd B.adaptedMetric (S.radialDir5 x) v
  rw [B.adaptedStationaryIsometry D (-(x 0)) hx,stationaryFlow_deriv_radial Ω₁ Ω₂ (-(x 0)) hx.1] at hb
  change bilinForm5 (B.adaptedMetric x) (S.radialDir5 x) v=
    bilinForm5 (B.adaptedMetric (F x)) (S.radialDir5 (F x)) (fderiv ℝ F x v) at hb
  rw [hb,hz,B.radialPath_gauge D hq hr]
  exact stationaryFlow_deriv_time Ω₁ Ω₂ _ x v

end ReslicingOrbitChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
