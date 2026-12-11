import TruthMines.Frontier
import TruthMines.LebesgueUniversalCovering.MainBound

/-!
# Named Questions and Frontier for Lebesgue's Universal Covering Problem

Henri Lebesgue (1914) asked for the minimum area of a planar region `C ⊆ ℝ²` capable of covering
every planar set of diameter at most `1` under Euclidean rigid motions (`E(2)`).

Prior upper bounds progressed through Pál (1920, `√3 / 2 ≈ 0.8660254` and `≈ 0.84529946`),
Sprague (1936, `0.8441377`), Hansen (1975, `0.8441377084`; 1992, `0.8441153`), Baez, Bagdasaryan,
and Gibbs (2015, `arXiv:1502.01251`, `0.8441153`), Philip Gibbs (2018, `arXiv:1810.10089`,
`0.8440935944`), and Ali Uyar (2026, `doi:10.5281/zenodo.24852139`,
`168817577271531 / 200000000000000 = 0.844087886357655`), while lower bounds reached `0.832`
(Brass and Sharifi 2005), `0.8366` (Tomar 2026), and `0.8368` (Eren 2026).

This module registers for `#frontier`:
* Our explicit `196`-gon convex universal cover bounds `< 844087 / 1000000` and
  `< 8440869555 / 10000000000 = 0.8440869555`.
* Strict improvement over Ali Uyar's `2026` upper bound `168817577271531 / 200000000000000`.
* Refutation of beating Uyar's bound via any convex superset containing both Stage 5 single-cut
  polygons in their fixed hexagon-inscribed coordinates (`area > 0.8440880122`).
* Open frontier questions on `< 844 / 1000 = 0.844`, convex vs. general universal covers, and
  raising the lower bound to `0.84`.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open MeasureTheory

/-! ## Settled questions -/

/-- **Sub-`0.844087` Convex Universal Cover Upper Bound**:
There exists a convex planar region of two-dimensional Lebesgue measure strictly less than
`844087 / 1000000` covering every planar set of diameter at most `1` under Euclidean isometries. -/
@[open_question, search_keys "Lebesgue universal covering problem" "0.844087" "844087/1000000" "1810.10089" "universal cover diameter 1"]
def LebesgueUniversalCoverSubMillionthBound : Prop :=
  ∃ C : Set Plane, Convex ℝ C ∧ IsUniversalCover C ∧
    volume C < ENNReal.ofReal (844087 / 1000000 : ℝ)

theorem lebesgueUniversalCoverSubMillionthBound_proved :
    LebesgueUniversalCoverSubMillionthBound :=
  exists_convex_universal_cover_lt_bound

/-- **Tight Six-Stage Convex Universal Cover Bound (`< 0.8440869555`)**:
The infimal area `convexLebesgueUniversalCoverConstant` of a convex planar universal cover for
diameter-`1` sets is strictly less than `8440869555 / 10000000000`. -/
@[open_question, search_keys "Lebesgue universal covering problem" "0.8440869555" "convex universal cover" "1810.10089" "24852139"]
def LebesgueUniversalCoverTightSixStageBound : Prop :=
  convexLebesgueUniversalCoverConstant < ENNReal.ofReal (8440869555 / 10000000000 : ℝ)

theorem lebesgueUniversalCoverTightSixStageBound_proved :
    LebesgueUniversalCoverTightSixStageBound :=
  convexLebesgueUniversalCoverConstant_lt_tight_bound

/-- **Strict Improvement over Uyar's `2026` Universal Cover Bound (`0.844087886357655`)**:
Lebesgue's universal covering constant `lebesgueUniversalCoverConstant` is strictly smaller than
`168817577271531 / 200000000000000`. -/
@[open_question, search_keys "Lebesgue universal cover" "0.844087886357655" "168817577271531/200000000000000" "Ali Uyar" "24852139"]
def LebesgueUniversalCoverBeatsUyarBound : Prop :=
  lebesgueUniversalCoverConstant < ENNReal.ofReal (168817577271531 / 200000000000000 : ℝ)

theorem lebesgueUniversalCoverBeatsUyarBound_proved :
    LebesgueUniversalCoverBeatsUyarBound :=
  lebesgueUniversalCoverConstant_lt_uyar_bound

/-- **Fixed-Coordinate Union-Hull Obstruction for Disjunctive Stage-Five Single-Cut Polygons**:
Does there exist a convex planar set `C ⊆ Plane` of area at most Uyar's bound
`168817577271531 / 200000000000000` containing both `gentleLeftCutUniversalCoverPolygon` and
`gentleRightCutUniversalCoverPolygon` in their canonical hexagon-inscribed coordinates? -/
@[open_question, search_keys "Lebesgue universal cover" "single-cut convex hull" "0.8440880122" "0.844087886357655"]
def LebesgueGentleSingleCutUnionHullAtMostUyar : Prop :=
  ∃ C : Set Plane, Convex ℝ C ∧
    gentleLeftCutUniversalCoverPolygon ⊆ C ∧
    gentleRightCutUniversalCoverPolygon ⊆ C ∧
    volume C ≤ ENNReal.ofReal (168817577271531 / 200000000000000 : ℝ)

theorem lebesgueGentleSingleCutUnionHullAtMostUyar_refuted :
    ¬ LebesgueGentleSingleCutUnionHullAtMostUyar := by
  rintro ⟨C, hC, hL, hR, hle⟩
  exact not_lt_of_ge hle (volume_gt_uyar_of_convex_superset_gentleSingleCutPolygons hC hL hR)

/-! ## Open next questions in the vein -/

/-- **Sub-`0.844` Lebesgue Universal Covering Question**:
Does there exist a planar universal cover for sets of diameter at most `1` with two-dimensional
Lebesgue measure strictly less than `844 / 1000 = 0.844`? -/
@[open_question, search_keys "Lebesgue universal covering problem" "0.844" "minimum area universal cover" "1502.01251" "1810.10089"]
def LebesgueUniversalCoverBelowEightFourFour : Prop :=
  lebesgueUniversalCoverConstant < ENNReal.ofReal (844 / 1000 : ℝ)

/-- **Convex vs. Nonconvex Coincidence Question for Lebesgue's Universal Covering Problem**:
Does the infimal area `convexLebesgueUniversalCoverConstant` over convex universal covers equal the
infimal area `lebesgueUniversalCoverConstant` over arbitrary planar universal covers? -/
@[open_question, search_keys "Lebesgue universal covering problem" "nonconvex universal cover" "convex universal cover" "Brass Sharifi"]
def LebesgueUniversalCoverConvexEqualsGeneralQuestion : Prop :=
  convexLebesgueUniversalCoverConstant = lebesgueUniversalCoverConstant

/-- **`0.84` Lower-Bound Question for Lebesgue's Universal Covering Problem**:
Does every planar universal cover for sets of diameter at most `1` have two-dimensional Lebesgue
measure at least `84 / 100 = 0.84`? -/
@[open_question, search_keys "Lebesgue universal covering lower bound" "0.84" "0.832" "0.8368" "Brass Sharifi"]
def LebesgueUniversalCoverLowerBoundPointEightFourQuestion : Prop :=
  ENNReal.ofReal (84 / 100 : ℝ) ≤ lebesgueUniversalCoverConstant

end TruthMines.LebesgueUniversalCovering
