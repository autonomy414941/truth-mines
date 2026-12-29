/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRetractionDrift5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

abbrev Grad5 := Vec5→L[ℝ] ℝ

def radialCovector5 (S : CompactT2HorizonShell3) (x : Vec5) : Grad5 :=
  fderiv ℝ (fun x => S.r_fn (proj4 x)) x

lemma radialCovector5_eval {S : CompactT2HorizonShell3} {x : Vec5}
    (hx : x∈S.collarDomain5) (V : Vec5) :
    radialCovector5 S x V=@inner ℝ Vec4 _ (S.gradR4 (proj4 x)) (proj4 V) := by
  have hx' : proj4 x∈S.U_shell := hx
  have hd := ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hx')).differentiableAt (by simp))
  unfold radialCovector5
  have hp : proj4=(spatialProj45CLM : Vec5→Vec4) :=
    funext fun z => (spatialProj45CLM_apply z).symm
  change fderiv ℝ (S.r_fn ∘ proj4) x V=_
  rw [hp]
  have hd' : DifferentiableAt ℝ S.r_fn (spatialProj45CLM x) := by rw [spatialProj45CLM_apply]; exact hd
  rw [(hd'.hasFDerivAt.comp x spatialProj45CLM.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  rw [spatialProj45CLM_apply,radialGradient_dot]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
