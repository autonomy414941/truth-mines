/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingPullbackVacuum5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingFullHorizon5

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

def adaptedMetric : Sym2Field5 := pullbackSym2_5 B.forward g

lemma target_subset : B.target⊆S.collarDomain5 := inter_subset_left

theorem adaptedVacuum (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    SatisfiesEinsteinVacuum5 B.adaptedMetric B.source := by
  have hg : SatisfiesEinsteinVacuum5 g B.target :=
    ⟨B.target_isOpen,fun i j => (D.vacuum.smooth i j).mono B.target_subset,
      fun _ h => D.vacuum.lorentzian _ h.1,fun _ h => D.vacuum.ricci_zero _ h.1⟩
  exact pullback_vacuum_of_inverse B.source_open (B.forward_smooth D) (B.inverse_smooth D)
    B.forward_maps B.inverse_maps (fun _ h => B.full_left_inv h) (fun _ h => B.full_right_inv h) hg

lemma source_stationary (t : ℝ) : MapsTo (stationaryFlow5 Ω₁ Ω₂ t) B.source B.source :=
  fun _ h => B.spatialSource_rot (show proj4 _∈B.spatialSource from h) _ _

lemma collar_stationary (t : ℝ) : MapsTo (stationaryFlow5 Ω₁ Ω₂ t) S.collarDomain5 S.collarDomain5 :=
  fun _ h => S.rot_invariant_shell _ _ h

lemma adaptedStationaryIsometry (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (t : ℝ) {x : Vec5} (hx : x∈B.source) :
    pullbackSym2_5 (stationaryFlow5 Ω₁ Ω₂ t) B.adaptedMetric x=B.adaptedMetric x := by
  let F := stationaryFlow5 Ω₁ Ω₂ t
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (stationaryFlow5_joint_smooth Ω₁ Ω₂).comp (contDiff_const.prodMk contDiff_id)
  have hm : MapsTo B.forward B.source S.collarDomain5 := fun _ hx => B.target_subset (B.forward_maps hx)
  have hcomp1 := pullbackSym2_5_comp B.source_open B.source_open hF.contDiffOn
    (B.source_stationary t) (B.forward_smooth D) g hx
  have hcomp2 := pullbackSym2_5_comp B.source_open S.isOpen_collarDomain5 (B.forward_smooth D)
    hm hF.contDiffOn g hx
  have h : B.forward ∘ F=F ∘ B.forward := funext fun p => B.forward_equivariant t p
  change pullbackSym2_5 F (pullbackSym2_5 B.forward g) x=_
  rw [←hcomp1,h,hcomp2]
  change (jacobianMat5 B.forward x).transpose * pullbackSym2_5 F g (B.forward x) * jacobianMat5 B.forward x =
    (jacobianMat5 B.forward x).transpose * g (B.forward x) * jacobianMat5 B.forward x
  have hh := pullbackSym2_5_stationaryFlow5_eq S S.isOpen_collarDomain5 D.vacuum.smooth D.killing_T t
    (B.forward x) (hm hx)
  change pullbackSym2_5 F g (B.forward x)=g (B.forward x) at hh
  rw [hh]

theorem adaptedKilling (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    IsKillingField5 (stationaryGen5 Ω₁ Ω₂) B.adaptedMetric B.source :=
  isKillingField5_of_smooth_flow_isometry (ΦZ:=stationaryFlow5 Ω₁ Ω₂) B.source_open (B.adaptedVacuum D).smooth
    (stationaryFlow5_joint_smooth Ω₁ Ω₂).contDiffOn
    (fun x _ => stationaryFlow5_zero Ω₁ Ω₂ x)
    (fun x _ i => hasDerivAt_stationaryFlow5_zero Ω₁ Ω₂ x i)
    (fun t _ hx => B.adaptedStationaryIsometry D t hx)

lemma forward_deriv_horizon_pos (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    0<pderiv5 0 (fun z => B.forward z 0) x := by
  have hd := ((B.forward_smooth D).contDiffAt (B.source_open.mem_nhds (B.horizon_subset_source hx))).differentiableAt (by simp)
  have he := B.forward_generator_deriv D hx
  have hA : 0<clockScale C.w Ω₁ Ω₂ (B.forward x) :=
    clockScale_pos C.w_smooth C.w_radial C.w_drift (section_subset_smallerNativeShell S (B.forward_horizon hx))
  unfold pderiv5 Coordinate.partialAlong
  change 0 < fderiv ℝ ((proj5CLM 0 : Vec5→ℝ) ∘ B.forward) x (basisVec5 0)
  rw [fderiv_comp x (proj5CLM 0).differentiableAt hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv]
  change 0 < fderiv ℝ B.forward x (horizonNullGen5 x) 0
  rw [he]
  simpa [horizonNullGen5,basisVec5,EuclideanSpace.single,PiLp.smul_apply] using inv_pos.mpr hA

end ReslicingOrbitChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
