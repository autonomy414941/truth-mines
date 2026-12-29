/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact cubic-defect quotient at p = 26/25

The Sturm-side estimate uses a polynomial whose fourth-order factor
at one leaves a quotient with nonnegative integer coefficients. The
explicit certificate below is checked as a real polynomial identity.
-/

@[expose] public section

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo

def cubicDefectCoeffs26 : List ℕ :=
  [2499,9996,24990,49980,87465,139944,209916,299880,412335,549780,714714,909636,
   1137045,1399440,1699320,2039184,2421531,2848860,3323670,3848460,4425729,5057976,5747700,6497400,
   7309575,8176826,9091855,10047364,11036055,12050630,13083791,14128240,15176679,16221810,17256335,18272956,
   19264375,20223294,21142415,22014440,22832071,23588010,24274959,24885620,25412695,25848886,26186895,26419424,
   26539175,26538850,26416100,26178474,25833521,25388790,24851830,24230190,23531419,22763066,21932680,21047810,
   20116005,19144814,18141786,17114470,16070415,15017170,13962284,12913306,11877785,10863270,9877310,8927454,
   8021251,7166250,6370000,5635000,4958800,4338950,3773000,3258500,2793000,2374050,1999200,1666000,
   1372000,1114750,891800,700700,539000,404250,294000,205800,137200,85750,49000,24500,
   9800,2450]

def evalNatPoly (u : ℝ) : List ℕ → ℝ
  | [] => 0
  | a::t => a+u*evalNatPoly u t

private theorem evalNatPoly_nonneg (u : ℝ) (hu : 0≤u) (q : List ℕ) :
    0≤evalNatPoly u q := by
  induction q with
  | nil => simp [evalNatPoly]
  | cons a t ih =>
    simp only [evalNatPoly]
    positivity

def cubicDefectNumerator26 (u : ℝ) : ℝ :=
  4949*(1-u^25)^2*(1-u^26) -
    (5050*(1+u^75)*(1-u^26)-2600*(1-u^101))

theorem cubic_defect_exact_quotient26 (u : ℝ) :
    cubicDefectNumerator26 u = (u-1)^4 * evalNatPoly u cubicDefectCoeffs26 := by
  simp only [cubicDefectNumerator26,cubicDefectCoeffs26,evalNatPoly]
  ring

/-- Strictly no floating-point sign test is needed, including at the
endpoints of the transformed ratio interval. -/
theorem cubic_defect_numerator_nonneg26 (u : ℝ) (hu : 0≤u) :
    0≤cubicDefectNumerator26 u := by
  rw [cubic_defect_exact_quotient26]
  exact mul_nonneg (by positivity) (evalNatPoly_nonneg u hu _)

/-- The exact coefficient-normalized expression used by the p=26/25
bridge estimate, after taking the twenty-fifth root ratio u. -/
theorem bridge_cubic_defect_26 (u : ℝ) (hu : 0≤u) :
    (1/2:ℝ)*(1+u^75)*(26/25+3)*(1-u^26)-(26/25)*(1-u^101) ≤
      ((3-26/25)/4)*(1-u^25)^2*(26/25+3)*(1-u^26) := by
  have h := cubic_defect_numerator_nonneg26 u hu
  unfold cubicDefectNumerator26 at h
  nlinarith only [h]

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
