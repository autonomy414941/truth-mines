import TruthMines.Frontier
import TruthMines.UnitEquilateralTriangleDensity.MainBound

/-!
# Named Questions and Frontier for Unit Equilateral Triangle Avoiding Planar Density (`C₁₀₀`)

Registers the settled unconditional bounds `1 / 2 ≤ unitEquilateralSupremeDensity ≤ 1726 / 3125`
(`= 0.55232`) on Terence Tao's Optimization Constant `C₁₀₀` (strictly improving both the best
refereed upper bound `9 / 16 = 0.5625` of Czifra, Dúcz, Madarasi, Varga, and Zsámboki (2026) and
Ricardo Pinho's strongest numerical candidate `276167 / 500000 = 0.552334`), together with open
follow-up questions in `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

/-! ## Settled questions -/

/-- **Unconditional `1726 / 3125 = 0.55232` Upper Bound on Optimization Constant `C₁₀₀`**:
The supremum `unitEquilateralSupremeDensity` of upper Banach densities over all Lebesgue-measurable
subsets of `ℝ²` avoiding unit equilateral triangles is at most `1726 / 3125 = 0.55232`. -/
@[open_question, search_keys "Optimization Constant C100" "sets avoiding unit equilateral triangles" "1726/3125" "upper Banach density"]
def UnitEquilateralTriangleDensityBound1726Div3125 : Prop :=
  unitEquilateralSupremeDensity ≤ 1726 / 3125

theorem unitEquilateralTriangleDensityBound1726Div3125_proved :
    UnitEquilateralTriangleDensityBound1726Div3125 :=
  unitEquilateralSupremeDensity_le_1726_div_3125

/-- **Measurable Planar Set Upper Banach Density Bound `1726 / 3125 = 0.55232`**:
Every Lebesgue-measurable subset `E ⊆ ℝ²` avoiding unit equilateral triangles has upper Banach
density `upperBanachDensity E ≤ 1726 / 3125`. -/
@[open_question, search_keys "AvoidsUnitEquilateralTriangle" "upperBanachDensity" "1726/3125" "Euclidean Ramsey equilateral triangle"]
def UnitEquilateralTriangleAvoidingMeasurableSetBound1726Div3125 : Prop :=
  ∀ E : Set Plane, MeasurableSet E → AvoidsUnitEquilateralTriangle E →
    upperBanachDensity E ≤ 1726 / 3125

theorem unitEquilateralTriangleAvoidingMeasurableSetBound1726Div3125_proved :
    UnitEquilateralTriangleAvoidingMeasurableSetBound1726Div3125 :=
  fun _ hEm hEa => upperBanachDensity_le_1726_div_3125 hEm hEa

/-- **Periodic Horizontal-Strip Lower Bound `1 / 2 ≤ C₁₀₀`**:
Periodic horizontal strips of width `√3 / 2` and period `√3` avoid all unit equilateral triangles
and achieve upper Banach density `1 / 2`. -/
@[open_question, search_keys "Optimization Constant C100 lower bound" "horizontal strips width sqrt(3)/2" "1/2 <= C100"]
def UnitEquilateralTriangleDensityLowerBoundOneHalf : Prop :=
  (1 / 2 : ℝ) ≤ unitEquilateralSupremeDensity

theorem unitEquilateralTriangleDensityLowerBoundOneHalf_proved :
    UnitEquilateralTriangleDensityLowerBoundOneHalf :=
  half_le_unitEquilateralSupremeDensity

/-! ## Open next questions in the vein -/

/-- **Breaking the `11 / 20 = 0.55` Threshold for Unit Equilateral Triangle Avoiding Density**:
Does `unitEquilateralSupremeDensity ≤ 11 / 20` (`= 0.55`) hold? -/
@[open_question, search_keys "Optimization Constant C100" "unit equilateral triangle avoiding density <= 11/20" "C100 <= 0.55"]
def UnitEquilateralTriangleDensityAtMostElevenTwentieths : Prop :=
  unitEquilateralSupremeDensity ≤ 11 / 20

/-- **Optimality of Erdős's Periodic Horizontal-Strip Construction (`C₁₀₀ = 1 / 2`)**:
Is `unitEquilateralSupremeDensity = 1 / 2`, as conjectured by Erdős, Graham, Montgomery,
Rothschild, Spencer, and Straus (1973)? -/
@[open_question, search_keys "Erdos equilateral triangle density conjecture" "C100 = 1/2" "horizontal strip optimality"]
def UnitEquilateralTriangleDensityEqualsOneHalf : Prop :=
  unitEquilateralSupremeDensity = 1 / 2

end TruthMines.UnitEquilateralTriangleDensity
