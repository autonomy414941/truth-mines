/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingStationaryQuotient5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRadialCovector5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingCompactFlow5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

lemma retractSection_initial_deriv (S : CompactT2HorizonShell3) {q : Vec4}
    (hq : q∈S.crossSectionSet3) (v : Vec4) :
    fderiv ℝ (retractSection S) q v=tangentProj4CLM S q v := by
  have hr := ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
  have hn := ((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
  have hh := (hasFDerivAt_id q).sub (hr.smul hn)
  change HasFDerivAt (retractSection S) _ q at hh
  rw [hh.fderiv,tangentProj4CLM_apply,CompactT2HorizonShell3.tangentProj4]
  simp [hq.2,radialGradient_dot]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
