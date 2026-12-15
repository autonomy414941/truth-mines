import TruthMines.RectilinearCrossingNumber.WitnessK70
import TruthMines.RectilinearCrossingNumber.WitnessK74
import TruthMines.RectilinearCrossingNumber.WitnessK78
import TruthMines.RectilinearCrossingNumber.WitnessK85
import TruthMines.RectilinearCrossingNumber.WitnessK94
import TruthMines.RectilinearCrossingNumber.WitnessK96
import TruthMines.RectilinearCrossingNumber.WitnessK98

/-!
# Named Questions and Frontier for the Rectilinear Crossing Number `cr_bar(K_n)`

Exports seven pure-kernel machine-checked upper bounds improving the best-known records on the
rectilinear crossing number `cr_bar(K_n)` (OEIS A014540) together with the corresponding open
optimality lower-bound questions:

* `cr_bar(K_{70}) ≤ 339,235` (`rectilinearCrossingBound70_proved`, improving `339,237` by `2`).
* `cr_bar(K_{74}) ≤ 426,372` (`rectilinearCrossingBound74_proved`, improving `426,381` by `9`).
* `cr_bar(K_{78}) ≤ 529,257` (`rectilinearCrossingBound78_proved`, improving `529,258` by `1`).
* `cr_bar(K_{85}) ≤ 752,963` (`rectilinearCrossingBound85_proved`, improving `752,965` by `2`).
* `cr_bar(K_{94}) ≤ 1,136,549` (`rectilinearCrossingBound94_proved`, improving `1,136,563` by `14`).
* `cr_bar(K_{96}) ≤ 1,238,547` (`rectilinearCrossingBound96_proved`, improving `1,238,548` by `1`).
* `cr_bar(K_{98}) ≤ 1,347,486` (`rectilinearCrossingBound98_proved`, improving `1,347,493` by `7`).
-/

namespace TruthMines.RectilinearCrossingNumber

/-- **Improved Upper Bound (`cr_bar(K_{70}) ≤ 339,235`)**:
there exists a `70`-point general-position planar configuration with at most `339,235`
rectilinear crossings, improving the previous best-known upper bound `339,237` by `2` crossings. -/
def RectilinearCrossingBound70 : Prop :=
  RectilinearCrossingUpperBound 70 339235

theorem rectilinearCrossingBound70_proved : RectilinearCrossingBound70 :=
  rectilinearCrossing_K70_le_339235

/-- **Improved Upper Bound (`cr_bar(K_{74}) ≤ 426,372`)**:
there exists a `74`-point general-position planar configuration with at most `426,372`
rectilinear crossings, improving the previous best-known upper bound `426,381` by `9` crossings. -/
def RectilinearCrossingBound74 : Prop :=
  RectilinearCrossingUpperBound 74 426372

theorem rectilinearCrossingBound74_proved : RectilinearCrossingBound74 :=
  rectilinearCrossing_K74_le_426372

/-- **Improved Upper Bound (`cr_bar(K_{78}) ≤ 529,257`)**:
there exists a `78`-point general-position planar configuration with at most `529,257`
rectilinear crossings, improving the previous best-known upper bound `529,258` by `1` crossing. -/
def RectilinearCrossingBound78 : Prop :=
  RectilinearCrossingUpperBound 78 529257

theorem rectilinearCrossingBound78_proved : RectilinearCrossingBound78 :=
  rectilinearCrossing_K78_le_529257

/-- **Improved Upper Bound (`cr_bar(K_{85}) ≤ 752,963`)**:
there exists an `85`-point general-position planar configuration with at most `752,963`
rectilinear crossings, improving the previous best-known upper bound `752,965` by `2` crossings. -/
def RectilinearCrossingBound85 : Prop :=
  RectilinearCrossingUpperBound 85 752963

theorem rectilinearCrossingBound85_proved : RectilinearCrossingBound85 :=
  rectilinearCrossing_K85_le_752963

/-- **Improved Upper Bound (`cr_bar(K_{94}) ≤ 1,136,549`)**:
there exists a `94`-point general-position planar configuration with at most `1,136,549`
rectilinear crossings, improving the previous best-known upper bound `1,136,563` by `14` crossings. -/
def RectilinearCrossingBound94 : Prop :=
  RectilinearCrossingUpperBound 94 1136549

theorem rectilinearCrossingBound94_proved : RectilinearCrossingBound94 :=
  rectilinearCrossing_K94_le_1136549

/-- **Improved Upper Bound (`cr_bar(K_{96}) ≤ 1,238,547`)**:
there exists a `96`-point general-position planar configuration with at most `1,238,547`
rectilinear crossings, improving the previous best-known upper bound `1,238,548` by `1` crossing. -/
def RectilinearCrossingBound96 : Prop :=
  RectilinearCrossingUpperBound 96 1238547

theorem rectilinearCrossingBound96_proved : RectilinearCrossingBound96 :=
  rectilinearCrossing_K96_le_1238547

/-- **Improved Upper Bound (`cr_bar(K_{98}) ≤ 1,347,486`)**:
there exists a `98`-point general-position planar configuration with at most `1,347,486`
rectilinear crossings, improving the previous best-known upper bound `1,347,493` by `7` crossings. -/
def RectilinearCrossingBound98 : Prop :=
  RectilinearCrossingUpperBound 98 1347486

theorem rectilinearCrossingBound98_proved : RectilinearCrossingBound98 :=
  rectilinearCrossing_K98_le_1347486

/-- **Open Optimality Question for `K_{70}`**: does every `70`-point general-position planar
configuration have at least `339,235` rectilinear crossings (current best lower bound: `338,913`,
Ábrego et al. 2012)? -/
def RectilinearCrossingOptimality70 : Prop :=
  RectilinearCrossingLowerBound 70 339235

/-- **Open Optimality Question for `K_{74}`**: does every `74`-point general-position planar
configuration have at least `426,372` rectilinear crossings (current best lower bound: `425,980`,
Ábrego et al. 2012)? -/
def RectilinearCrossingOptimality74 : Prop :=
  RectilinearCrossingLowerBound 74 426372

/-- **Open Optimality Question for `K_{78}`**: does every `78`-point general-position planar
configuration have at least `529,257` rectilinear crossings (current best lower bound: `528,738`,
Ábrego et al. 2012)? -/
def RectilinearCrossingOptimality78 : Prop :=
  RectilinearCrossingLowerBound 78 529257

/-- **Open Optimality Question for `K_{85}`**: does every `85`-point general-position planar
configuration have at least `752,963` rectilinear crossings (current best lower bound: `752,217`,
Ábrego et al. 2012)? -/
def RectilinearCrossingOptimality85 : Prop :=
  RectilinearCrossingLowerBound 85 752963

/-- **Open Optimality Question for `K_{94}`**: does every `94`-point general-position planar
configuration have at least `1,136,549` rectilinear crossings (current best lower bound: `1,135,377`,
Ábrego et al. 2012)? -/
def RectilinearCrossingOptimality94 : Prop :=
  RectilinearCrossingLowerBound 94 1136549

/-- **Open Optimality Question for `K_{96}`**: does every `96`-point general-position planar
configuration have at least `1,238,547` rectilinear crossings (current best lower bound: `1,237,263`,
Ábrego et al. 2012)? -/
def RectilinearCrossingOptimality96 : Prop :=
  RectilinearCrossingLowerBound 96 1238547

/-- **Open Optimality Question for `K_{98}`**: does every `98`-point general-position planar
configuration have at least `1,347,486` rectilinear crossings (current best lower bound: `1,346,029`,
Ábrego et al. 2012)? -/
def RectilinearCrossingOptimality98 : Prop :=
  RectilinearCrossingLowerBound 98 1347486


end TruthMines.RectilinearCrossingNumber
