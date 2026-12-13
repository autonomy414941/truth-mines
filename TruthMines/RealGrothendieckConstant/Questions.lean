import TruthMines.Frontier
import TruthMines.RealGrothendieckConstant.KrivineUpperBound
import TruthMines.RealGrothendieckConstant.CubicHyperplaneMixtureUpperBound

/-!
# Named Questions and Frontier for the Real Grothendieck Constant

Registers the settled unconditional upper bounds
`realGrothendieckConstant < 1779685 / 1000000` (`= 1.779685`) and
`realGrothendieckConstant < 1779688 / 1000000` (`= 1.779688`), strictly improving Ali Uyar's 2026
numerical certificate (`1779706143292 / 1000000000000 = 1.779706143292`) and Bo Peng's October 2026
bound (`44496791 / 25000000 = 1.77987164`), alongside open follow-up questions in `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

/-! ## Settled questions -/

/-- **Unconditional `1779688 / 1000000 = 1.779688` Upper Bound on `K_G^ℝ`**:
The real Grothendieck constant `realGrothendieckConstant` is strictly less than
`1779688 / 1000000 = 1.779688`. -/
@[open_question, search_keys "real Grothendieck constant upper bound" "K_G^R < 1.779688" "1779688/1000000" "Grothendieck's constant"]
def RealGrothendieckConstantMilestoneUpperBound : Prop :=
  realGrothendieckConstant < 1779688 / 1000000

theorem realGrothendieckConstantMilestoneUpperBound_proved :
    RealGrothendieckConstantMilestoneUpperBound :=
  realGrothendieckConstant_lt_1779688_div_1000000

/-- **Sharpened Unconditional `1779685 / 1000000 = 1.779685` Upper Bound on `K_G^ℝ`**:
The real Grothendieck constant `realGrothendieckConstant` is strictly less than
`1779685 / 1000000 = 1.779685`, strictly improving Uyar's `1.779706143292` and Peng's `1.77987164`. -/
@[open_question, search_keys "real Grothendieck constant" "K_G^R < 1.779685" "1779685/1000000" "1.779706143292"]
def RealGrothendieckConstantDoublyPeriodicUpperBound : Prop :=
  realGrothendieckConstant < 1779685 / 1000000

theorem realGrothendieckConstantDoublyPeriodicUpperBound_proved :
    RealGrothendieckConstantDoublyPeriodicUpperBound :=
  realGrothendieckConstant_lt_1779685_div_1000000

/-- **Strict Improvement over Uyar's Outward-Rounded Certificate (`K_G^ℝ < 1.779706143292`)**:
The real Grothendieck constant `realGrothendieckConstant` is strictly less than
`1779706143292 / 1000000000000 = 1.779706143292`. -/
@[open_question, search_keys "real Grothendieck constant" "Ali Uyar" "1.779706143292" "24852153"]
def RealGrothendieckConstantBelowUyarCertificate : Prop :=
  realGrothendieckConstant < 1779706143292 / 1000000000000

theorem realGrothendieckConstantBelowUyarCertificate_proved :
    RealGrothendieckConstantBelowUyarCertificate :=
  realGrothendieckConstant_lt_uyar

/-! ## Open next questions in the vein -/

/-- **Sub-`1.778` Upper Bound on the Real Grothendieck Constant (`K_G^ℝ < 1778 / 1000`)**:
Does higher-dimensional non-separable multi-stream Gaussian rounding establish
`realGrothendieckConstant < 1778 / 1000` (`= 1.778`)? -/
@[open_question, search_keys "real Grothendieck constant" "K_G^R < 1.778" "Grothendieck constant upper bound"]
def RealGrothendieckConstantMultiStreamUpperBound : Prop :=
  realGrothendieckConstant < 1778 / 1000

/-- **Closing the Lower-Bound Gap Above `1.774` (`1774 / 1000 < K_G^ℝ`)**:
Heilman, Jones, and Malavolta (2026) established `K_G^ℝ ≥ 1.773` and Uyar (2026) certified
`K_G^ℝ > 1.77321150574`. Does `1774 / 1000 < realGrothendieckConstant` hold? -/
@[open_question, search_keys "real Grothendieck constant lower bound" "K_G^R > 1.774" "Grothendieck constant exact value"]
def RealGrothendieckConstantSharpenedLowerBound : Prop :=
  1774 / 1000 < realGrothendieckConstant

end TruthMines.RealGrothendieckConstant
