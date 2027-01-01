/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonMinimum
import Mathlib.Tactic

   /-! # A genuine rigid collar from the actual non-strict horizon index

The non-strict stable index gives the positive null trial and its
actual smooth marginal graph. The original normal trajectories and
the true minimum-area comparison supply the rigid interior collar. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace MarginalHorizonGraph

variable {S:Space}{x:ℝ}{d:ℝ→ℝ}(F:MarginalHorizonGraph S x d)

theorem physical_axis_tangent {a t:ℝ}(ha:a=0∨a=Real.pi)(ht:t∈Ioo (-F.δ) F.δ):
    (F.physical (a,t)).2=a ∧ (planeD 0 F.physical (a,t)).1=0∧0<(planeD 0 F.physical (a,t)).2:=by
  have aa:a∈Icc 0 Real.pi:=by
    rcases ha with rfl|rfl
    · exact ⟨le_rfl,Real.pi_pos.le⟩
    · exact ⟨Real.pi_pos.le,le_rfl⟩
  have w:(a,t)∈graphProjectionDomain F.δ:=⟨⟨by linarith [aa.1],by linarith [aa.2]⟩,ht⟩
  have E:=F.family.reflected_endpoint (marginalHamiltonian_smooth S x F.C_smooth)
    F.d_smooth (F.source_sub w).1 (marginalHamiltonian_reflect S x F.C_reflect0 F.C_reflectπ ha)
    (fun s=>F.d_reflect a s ha) (F.source_sub w).2
  change graphCharY F.X (a,t)=a ∧ _
  rw [F.physical_s_direction w]
  refine ⟨E.1,?_,?_⟩
  · simp [physicalSpan,E.2]
  · simpa [physicalSpan] using (F.project_pos (a,t) (F.source_proj_closed w)).1

end MarginalHorizonGraph

theorem exists_nativeMarginalRigidCollar (S:Space)(W:GlobalTwist S){x:ℝ}(hx:minimumHorizon S x)
    {c:ℝ}(hc:0≤c)(hn:horizonGraphIndex S x (nativeAreaTrial S x c)≤0):
    ∃F:MarginalHorizonGraph S x (nativeAreaTrial S x c),
      (∀t∈Ioo 0 F.δ,(∫s in (0:ℝ)..Real.pi,F.characteristicDensity (s,t))=
        ∫s in (0:ℝ)..Real.pi,meridianDensity S (x,s)) ∧
      ∀z∈F.logTimeDomain,lapseFlowMean S W F.normalFlow z=0∧
        lapseFlowSecondFormSq S W F.normalFlow z=0∧
        lapseFlowTwistNormal S W F.normalFlow z=0∧lapseFlowAngular S F.normalFlow z=0 := by
  obtain ⟨⟨F⟩,hres⟩:=exists_nativeMarginalHorizonGraph S hx hc hn
  have A:=F.marginalHorizon_rigid W hx hres
  refine ⟨F,?_,A.2⟩
  intro t ht
  rw [A.1 t ht]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le Real.pi_pos.le] at hs
  exact F.initial_characteristic_density ⟨by linarith [hs.1],by linarith [hs.2]⟩

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
