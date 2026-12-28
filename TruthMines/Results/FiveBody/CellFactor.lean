module

public import TruthMines.Results.FiveBody.CellMeasurable

/-!
# Scale-independent factors and support of the phase tests
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

set_option synthInstance.maxSize 4096

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

def centerSet (F : ℝ) : Set PairPhase := Metric.closedBall 0 F

lemma center_meas (F : ℝ) : MeasurableSet (centerSet F) := measurableSet_closedBall

lemma center_finite (F : ℝ) : volume (centerSet F) ≠ ⊤ := measure_closedBall_lt_top.ne

def unitCost (F : ℝ) : Test → ℝ
  | .incoming | .tube _ _ => 524288 * (256 * (64 * width hm p F * π))
  | .direct => 64 * 524288 * (64 * width hm p F * π)
  | .double => 8192*F^3 * 524288 * (64 * width hm p F * π)

omit [Fintype ι] in
lemma unit_nonneg {F : ℝ} (hF : 0 < F) (j : Test) : 0 ≤ unitCost hm p F j := by
  have hw := width_nonneg hm p hF.le
  cases j <;> unfold unitCost <;> positivity

def freeFactor (F : ℝ) : Test → ENNReal
  | .incoming | .tube _ _ => jacFactor hm p .triple e (centerSet F)
  | .direct => jacobian (directJacobi hm p .triple e) * volume (centerSet F)
  | .double => jacobian (directJacobi hm p .two e) * volume (centerSet F)

def factor (F : ℝ) (j : Test) := freeFactor hm p e F j * ENNReal.ofReal (unitCost hm p F j)

lemma factor_finite (F : ℝ) (j : Test) : factor hm p e F j ≠ ⊤ := by
  apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
  cases j <;> exact ENNReal.mul_ne_top (jacobian_finite _) (center_finite F)

variable {s : Shell} {F v : ℝ} {a : FullPhase ι} {j : Test}
    {w : PairPhase} {o : Exterior} {y u x z : Space}

lemma cell_center (ha : a ∈ cell hm p e s F v j) :
    (jacobi hm p j.group e a).1 ∈ centerSet F := by
  rw [centerSet,Metric.mem_closedBall,dist_zero_right]
  exact ha.1

lemma coords_test (ha : a ∈ cell hm p e s F v j)
    (hc : jacobi hm p j.group e a = (w,o,(y,u),x,z)) :
    physicalTest hm p s.V s.Q s.R F s.r s.N F a w o x z ∧
    detail (labelMasses M hm p) e s F v o y u x z j := by
  simp only [cell,mem_ofPred_eq,hc] at ha
  exact ha.2

lemma coords_direct (ha : a ∈ cell hm p e s F v j)
    (hc : directJacobi hm p j.group e a = (w,(y,u),o,x,z)) :
    physicalTest hm p s.V s.Q s.R F s.r s.N F a w o x z ∧
    detail (labelMasses M hm p) e s F v o y u x z j :=
  coords_test hm p e ha
    (congrArg (fun r : PairPhase × DirectPhase => (r.1,r.2.2.1,r.2.1,r.2.2.2)) hc)

end PhaseChange
end TruthMines.FiveBody
