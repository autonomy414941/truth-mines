module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card

/-!
# Statements for Multicolor Classical Ramsey Upper Bounds

Defines symmetric `r`-colorings, monochromatic cliques, the predicate `RamseyUpperBound`,
the structured literature hypothesis records `SurveyRamseyHypotheses` and
`FrontierRamseyHypotheses`, and the sixteen settled multicolor Ramsey upper-bound claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.MulticolorRamsey

/-- A symmetric `r`-coloring of the edges of the complete graph on `Fin n`
(diagonal values are ignored by off-diagonal clique and degree predicates). -/
def IsSymmetricColoring {n r : ℕ} (c : Fin n → Fin n → Fin r) : Prop :=
  ∀ u v : Fin n, c u v = c v u

/-- `HasMonochromaticClique c col m` holds when `Fin n` contains a subset `S` of cardinality `m`
all of whose pairs of distinct vertices receive color `col`. -/
def HasMonochromaticClique {n r : ℕ} (c : Fin n → Fin n → Fin r) (col : Fin r) (m : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = m ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v = col

/-- `IsAvoidingColoring c t` holds when `c` is symmetric and avoids a monochromatic `K_{t col}`
in every color `col : Fin r`. -/
def IsAvoidingColoring {n r : ℕ} (c : Fin n → Fin n → Fin r) (t : Fin r → ℕ) : Prop :=
  IsSymmetricColoring c ∧ ∀ col : Fin r, ¬ HasMonochromaticClique c col (t col)

/-- `RamseyUpperBound t n` expresses `R(t₀, …, t_{r-1}) ≤ n`: every symmetric `r`-coloring of
the complete graph on `n` vertices contains a monochromatic clique of size `t col` in some
color `col`. -/
def RamseyUpperBound {r : ℕ} (t : Fin r → ℕ) (n : ℕ) : Prop :=
  ∀ c : Fin n → Fin n → Fin r, IsSymmetricColoring c →
    ∃ col : Fin r, HasMonochromaticClique c col (t col)

/-- Bounds listed in DS1 revision 18 or obtained by recurrence from its entries.
The hypotheses at `(5,6)` and `(6,6)` use Table Ib, which includes unpublished computations. -/
structure SurveyRamseyHypotheses : Prop where
  twoColor3_6 : RamseyUpperBound ![3, 6] 18
  twoColor4_5 : RamseyUpperBound ![4, 5] 25
  twoColor4_6 : RamseyUpperBound ![4, 6] 41
  twoColor5_5 : RamseyUpperBound ![5, 5] 46
  twoColor5_6 : RamseyUpperBound ![5, 6] 85
  twoColor6_6 : RamseyUpperBound ![6, 6] 160
  threeColor3_3_4 : RamseyUpperBound ![3, 3, 4] 30
  threeColor3_3_5 : RamseyUpperBound ![3, 3, 5] 57
  threeColor3_3_6 : RamseyUpperBound ![3, 3, 6] 91
  threeColor3_4_5 : RamseyUpperBound ![3, 4, 5] 157
  threeColor4_4_4 : RamseyUpperBound ![4, 4, 4] 229
  fourColorAllTriangles : RamseyUpperBound ![3, 3, 3, 3] 62
  fiveColorFourTrianglesFour : RamseyUpperBound ![3, 3, 3, 3, 4] 900

/-- Literature inputs for the stronger certificate bounds. These include DS1 Table Ib,
Tatarević's four-color triangle bound, Dauth's three-color bounds, and Mouhib's `R(4,4,5) ≤ 471`. -/
structure FrontierRamseyHypotheses : Prop where
  twoColor3_6 : RamseyUpperBound ![3, 6] 18
  twoColor4_5 : RamseyUpperBound ![4, 5] 25
  twoColor4_6 : RamseyUpperBound ![4, 6] 40
  twoColor5_5 : RamseyUpperBound ![5, 5] 46
  twoColor6_6 : RamseyUpperBound ![6, 6] 160
  threeColor3_3_4 : RamseyUpperBound ![3, 3, 4] 30
  threeColor3_3_5 : RamseyUpperBound ![3, 3, 5] 57
  threeColor3_3_6 : RamseyUpperBound ![3, 3, 6] 86
  threeColor3_4_4 : RamseyUpperBound ![3, 4, 4] 73
  threeColor3_4_5 : RamseyUpperBound ![3, 4, 5] 137
  threeColor3_4_6 : RamseyUpperBound ![3, 4, 6] 245
  threeColor3_5_5 : RamseyUpperBound ![3, 5, 5] 316
  threeColor3_5_6 : RamseyUpperBound ![3, 5, 6] 619
  threeColor4_4_4 : RamseyUpperBound ![4, 4, 4] 198
  threeColor4_4_5 : RamseyUpperBound ![4, 4, 5] 471
  fourColorAllTriangles : RamseyUpperBound ![3, 3, 3, 3] 60

/-- `R(3, 3, 4, 4) ≤ 429` follows from `R(3, 3, 4) ≤ 30`. -/
def FourColorTwoTrianglesTwoFoursUpperBound : Prop :=
  RamseyUpperBound ![3, 3, 4] 30 → RamseyUpperBound ![3, 3, 4, 4] 429

def Claim.fourColorTwoTrianglesTwoFoursUpperBound_proved : Prop :=
  FourColorTwoTrianglesTwoFoursUpperBound

/-- `R(4, 4, 4, 4) ≤ 6053` under the survey hypotheses. -/
def SurveyFourColorDiagonalFourCliquesBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![4, 4, 4, 4] 6053

def Claim.surveyFourColorDiagonalFourCliquesBound_proved : Prop :=
  SurveyFourColorDiagonalFourCliquesBound

/-- `R(3, 3, 3, 4, 4) ≤ 3083` under the survey hypotheses. -/
def SurveyFiveColorThreeTrianglesTwoFoursBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![3, 3, 3, 4, 4] 3083

def Claim.surveyFiveColorThreeTrianglesTwoFoursBound_proved : Prop :=
  SurveyFiveColorThreeTrianglesTwoFoursBound

/-- `R(4, 5, 5) ≤ 1321` under the survey hypotheses. -/
def SurveyThreeColorFourFiveFiveBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![4, 5, 5] 1321

def Claim.surveyThreeColor4_5_5Bound_proved : Prop :=
  SurveyThreeColorFourFiveFiveBound

/-- `R(3, 6, 6) ≤ 1456` under the survey hypotheses. -/
def SurveyThreeColorThreeSixSixBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![3, 6, 6] 1456

def Claim.surveyThreeColor3_6_6Bound_proved : Prop :=
  SurveyThreeColorThreeSixSixBound

/-- `R(3, 3, 4, 6) ≤ 2131` under the survey hypotheses. -/
def SurveyFourColorTwoTrianglesFourSixBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![3, 3, 4, 6] 2131

def Claim.surveyFourColorTwoTriangles4_6Bound_proved : Prop :=
  SurveyFourColorTwoTrianglesFourSixBound

/-- `R(3, 4, 4, 5) ≤ 4105` under the survey hypotheses. -/
def SurveyFourColorTriangleTwoFoursFiveBound : Prop :=
  SurveyRamseyHypotheses → RamseyUpperBound ![3, 4, 4, 5] 4105

def Claim.surveyFourColorTriangleTwoFoursFiveBound_proved : Prop :=
  SurveyFourColorTriangleTwoFoursFiveBound

/-- `R(4, 5, 5) ≤ 1201` under the frontier hypotheses. -/
def FrontierThreeColorFourFiveFiveBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![4, 5, 5] 1201

def Claim.frontierThreeColor4_5_5Bound_proved : Prop :=
  FrontierThreeColorFourFiveFiveBound

/-- `R(3, 6, 6) ≤ 1330` under the frontier hypotheses. -/
def FrontierThreeColorThreeSixSixBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![3, 6, 6] 1330

def Claim.frontierThreeColor3_6_6Bound_proved : Prop :=
  FrontierThreeColorThreeSixSixBound

/-- `R(3, 4, 4, 5) ≤ 3979` under the frontier hypotheses. -/
def FrontierFourColorTriangleTwoFoursFiveBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![3, 4, 4, 5] 3979

def Claim.frontierFourColorTriangleTwoFoursFiveBound_proved : Prop :=
  FrontierFourColorTriangleTwoFoursFiveBound

/-- `R(3, 3, 4, 6) ≤ 2037` under the frontier hypotheses. -/
def FrontierFourColorTwoTrianglesFourSixBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![3, 3, 4, 6] 2037

def Claim.frontierFourColorTwoTriangles4_6Bound_proved : Prop :=
  FrontierFourColorTwoTrianglesFourSixBound

/-- Five-color consequence of the three-color bound 30 and the four-color bound 60. -/
def FiveColorThreeTrianglesTwoFoursBound : Prop :=
  RamseyUpperBound ![3, 3, 4] 30 → RamseyUpperBound ![3, 3, 3, 3] 60 →
    RamseyUpperBound ![3, 3, 3, 4, 4] 3047

def Claim.fiveColorThreeTrianglesTwoFoursBound_proved : Prop :=
  FiveColorThreeTrianglesTwoFoursBound

/-- `R(4, 5, 5) ≤ 1197` under the frontier hypotheses. -/
def Ramsey4_5_5MixedBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![4, 5, 5] 1197

def Claim.ramsey4_5_5MixedBound_proved : Prop :=
  Ramsey4_5_5MixedBound

/-- `R(3, 6, 6) ≤ 1314` under the frontier hypotheses. -/
def Ramsey3_6_6MixedBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![3, 6, 6] 1314

def Claim.ramsey3_6_6MixedBound_proved : Prop :=
  Ramsey3_6_6MixedBound

/-- `R(5, 5, 5) ≤ 3590` under the frontier hypotheses. -/
def DiagonalFiveCliqueMixedBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![5, 5, 5] 3590

def Claim.diagonalFiveCliqueMixedBound_proved : Prop :=
  DiagonalFiveCliqueMixedBound

/-- `R(6, 6, 6) ≤ 70885` under the frontier hypotheses. -/
def DiagonalSixCliqueMixedBound : Prop :=
  FrontierRamseyHypotheses → RamseyUpperBound ![6, 6, 6] 70885

def Claim.diagonalSixCliqueMixedBound_proved : Prop :=
  DiagonalSixCliqueMixedBound

end TruthMines.Results.MulticolorRamsey
