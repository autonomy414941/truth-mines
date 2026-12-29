/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingTensorTypes5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAmbientNormalized5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingSectionMetricInvariance5
public import Mathlib.Topology.Algebra.Group.Matrix
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAmbientFields5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRotationCLM5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingBoundedShell5
public import TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar

@[expose] public noncomputable section

open Filter Function Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma retractSection_drift (S : CompactT2HorizonShell3) {q : Vec4} (hq : q∈S.U_shell)
    (Ω₁ Ω₂ : ℝ) :
    fderiv ℝ (retractSection S) q (stationaryTorusGen4 Ω₁ Ω₂ q)=
      stationaryTorusGen4 Ω₁ Ω₂ (retractSection S q) := by
  have hd := ((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp)
  have hrot := hasDerivAt_rotT2_4_at_zero Ω₁ Ω₂ q
  have hd' : DifferentiableAt ℝ (retractSection S) (rotT2_4 ((0:ℝ)*Ω₁) ((0:ℝ)*Ω₂) q) := by
    simpa [rotT2_4_zero] using hd
  have h1 := hd'.hasFDerivAt.comp_hasDerivAt (0:ℝ) hrot
  have h1' : HasDerivAt (fun t : ℝ => retractSection S (rotT2_4 (t*Ω₁) (t*Ω₂) q))
      (fderiv ℝ (retractSection S) q (stationaryTorusGen4 Ω₁ Ω₂ q)) 0 := by
    change HasDerivAt (fun t : ℝ => retractSection S (rotT2_4 (t*Ω₁) (t*Ω₂) q)) _ 0 at h1
    simpa [rotT2_4_zero] using h1
  have he : (fun t : ℝ => retractSection S (rotT2_4 (t*Ω₁) (t*Ω₂) q))=
      fun t => rotT2_4 (t*Ω₁) (t*Ω₂) (retractSection S q) :=
    funext fun t => retractSection_rot S hq _ _
  rw [he] at h1'
  exact h1'.unique (hasDerivAt_rotT2_4_at_zero Ω₁ Ω₂ (retractSection S q))

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
