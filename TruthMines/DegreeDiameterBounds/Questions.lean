import TruthMines.Frontier
import TruthMines.DegreeDiameterBounds.DiameterThreeCertificate
import TruthMines.DegreeDiameterBounds.WitnessDeg19Diam3
import TruthMines.DegreeDiameterBounds.WitnessDeg20Diam3

/-!
# Named Questions and Frontier for the Degree-Diameter Problem `N(Δ, 3)`

Exports two pure-kernel machine-checked lower bounds improving the best-known records on the
maximum order `N(Δ, D)` of a connected simple graph of maximum degree at most `Δ` and diameter at
most `D` (at diameter `D = 3`), together with the corresponding open optimality upper-bound
questions:

* `N(19, 3) ≥ 2,814` (`degreeDiameterBound19_3_proved`, improving `2,783` by `+31` vertices).
* `N(20, 3) ≥ 2,909` (`degreeDiameterBound20_3_proved`, improving `2,882` by `+27` vertices).
-/

namespace TruthMines.DegreeDiameterBounds

/-- Pure-kernel machine-checked lower bound `N(19, 3) ≥ 2,814`. -/
theorem degreeDiameter_19_3_ge_2814 : DegreeDiameterLowerBound 19 3 2814 :=
  degreeDiameterLowerBound_of_twoSlices 12 19 2814 1407 adjDeg19Diam3
    adjDeg19Diam3_len (by omega)
    adjDeg19Diam3_adjSlice1 adjDeg19Diam3_adjSlice2
    adjDeg19Diam3_weights
    adjDeg19Diam3_b3Slice1 adjDeg19Diam3_b3Slice2

/-- Proposition asserting the improved lower bound `N(19, 3) ≥ 2,814`: there exists a connected
simple graph on `2,814` vertices of maximum degree at most `19` and diameter at most `3`. -/
def DegreeDiameterBound19_3 : Prop :=
  DegreeDiameterLowerBound 19 3 2814

/-- Pure-kernel machine-checked proof of `N(19, 3) ≥ 2,814`. -/
theorem degreeDiameterBound19_3_proved : DegreeDiameterBound19_3 :=
  degreeDiameter_19_3_ge_2814

/-- Pure-kernel machine-checked lower bound `N(20, 3) ≥ 2,909`. -/
theorem degreeDiameter_20_3_ge_2909 : DegreeDiameterLowerBound 20 3 2909 :=
  degreeDiameterLowerBound_of_twoSlices 12 20 2909 1455 adjDeg20Diam3
    adjDeg20Diam3_len (by omega)
    adjDeg20Diam3_adjSlice1 adjDeg20Diam3_adjSlice2
    adjDeg20Diam3_weights
    adjDeg20Diam3_b3Slice1 adjDeg20Diam3_b3Slice2

/-- Proposition asserting the improved lower bound `N(20, 3) ≥ 2,909`: there exists a connected
simple graph on `2,909` vertices of maximum degree at most `20` and diameter at most `3`. -/
def DegreeDiameterBound20_3 : Prop :=
  DegreeDiameterLowerBound 20 3 2909

/-- Pure-kernel machine-checked proof of `N(20, 3) ≥ 2,909`. -/
theorem degreeDiameterBound20_3_proved : DegreeDiameterBound20_3 :=
  degreeDiameter_20_3_ge_2909

/-- **Open Optimality Question for `N(19, 3)`**: Is `N(19, 3) ≤ 2,814`?
With `degreeDiameterBound19_3_proved` (`N(19, 3) ≥ 2,814`) and the Bannai-Ito defect-2 upper bound
`N(19, 3) ≤ 6,516` (1981), closing the interval `2,814 ≤ N(19, 3) ≤ 6,516` remains open. -/
@[open_question, search_keys "degree-diameter problem N(19,3) <= 2814 Moore bound diameter 3"]
def DegreeDiameterOptimality19_3 : Prop :=
  DegreeDiameterUpperBound 19 3 2814

/-- **Open Optimality Question for `N(20, 3)`**: Is `N(20, 3) ≤ 2,909`?
With `degreeDiameterBound20_3_proved` (`N(20, 3) ≥ 2,909`) and the Bannai-Ito defect-2 upper bound
`N(20, 3) ≤ 7,619` (1981), closing the interval `2,909 ≤ N(20, 3) ≤ 7,619` remains open. -/
@[open_question, search_keys "degree-diameter problem N(20,3) <= 2909 Moore bound diameter 3"]
def DegreeDiameterOptimality20_3 : Prop :=
  DegreeDiameterUpperBound 20 3 2909

#frontier

end TruthMines.DegreeDiameterBounds
