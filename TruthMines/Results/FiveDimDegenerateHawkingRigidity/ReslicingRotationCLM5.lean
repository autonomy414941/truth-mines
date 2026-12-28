/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAmbientFields5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def rotationCLM (a b : ℝ) : Vec4→L[ℝ] Vec4 :=
  ∑ i : Fin 4,(proj4CLM i).smulRight (rotT2_4 a b (basisVec4 i))

lemma rotationCLM_apply (a b : ℝ) (v : Vec4) : rotationCLM a b v=rotT2_4 a b v := by
  conv_rhs => rw [vec4_eq_sum_basis v]
  simp [rotationCLM,Fin.sum_univ_four,rotT2_4_linear_add,rotT2_4_linear_smul,proj4CLM]

lemma sectionChartPoint_rot (S : CompactT2HorizonShell3) (x : Vec3) (a b : ℝ) :
    rotT2_4 a b (sectionChartPoint S x)=sectionChartPoint S (shiftBelt x a b) := by
  unfold sectionChartPoint
  rw [shiftBelt_eq,S.chart_equivariant]
  simp [mkVec3]

lemma sectionChartTangent_rot (S : CompactT2HorizonShell3) {x : Vec3} (hx : x∈beltDomain3)
    (a b : ℝ) (i : Fin 3) :
    rotT2_4 a b (sectionChartTangent S x i)=sectionChartTangent S (shiftBelt x a b) i := by
  have h (z : Vec3) (hz : z∈beltDomain3) :
      sectionChartTangent S z i=(WithLp.equiv 2 (Fin 4→ℝ)).symm fun j =>
        pderiv3 i (fun w => S.chart (w 0) (w 1) (w 2) j) z := by
    ext j
    exact sectionChartTangent_coord S hz i j
  rw [h x hx,h _ (shiftBelt_mem hx a b)]
  have hx' : mkVec3 (x 0) (x 1) (x 2)=x := by ext j; fin_cases j <;> simp [mkVec3]
  rw [shiftBelt_eq]
  simpa only [hx'] using pderiv3_chart_rotT2_4 S hx (x 1) (x 2) a b i

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
