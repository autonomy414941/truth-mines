import TruthMines.Frontier
import TruthMines.LebesgueUniversalCovering.MainBound

/-!
# Named Questions and Frontier for Lebesgue's Universal Covering Problem

Henri Lebesgue (1914) asked for the minimum area of a planar region `C ⊆ ℝ²` capable of covering
every planar set of diameter at most `1` under Euclidean rigid motions (`E(2)`).

Prior upper bounds progressed through Pál (1920, `√3 / 2 ≈ 0.8660254` and `≈ 0.84529946`),
Sprague (1936, `0.8441377`), Hansen (1975, `0.8441377084`; 1992, `0.8441153`), Baez, Bagdasaryan,
and Gibbs (2015, `arXiv:1502.01251`, `0.8441153`), Philip Gibbs (2018, `arXiv:1810.10089`,
`0.8440935944`), and Ali Uyar (Dec 2026, `doi:10.5281/zenodo.24852139`,
`168817577271531 / 200000000000000 = 0.844087886357655`), while lower bounds reached `0.832`
(Brass and Sharifi 2005), `0.8366` (Tomar 2026), and `0.8368` (Eren 2026).

This module registers for `#frontier`:
* Our explicit `196`-gon convex universal cover upper bound `< 8440875 / 10000000 = 0.8440875`
  on both `convexLebesgueUniversalCoverConstant` and `lebesgueUniversalCoverConstant` (strictly
  improving on Uyar's `2026` bound `168817577271531 / 200000000000000 = 0.844087886357655` and
  Gibbs's `2018` bound `0.8440935944`).
* Open frontier questions on `< 844087 / 1000000`, `< 844 / 1000 = 0.844`, convex vs. general
  universal covers, and raising the lower bound to `0.84`.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open MeasureTheory

/-! ## Settled questions -/

/-- **Five-Stage Convex Universal Cover Upper Bound (`< 8440875 / 10000000 = 0.8440875`)**:
There exists a convex planar region of two-dimensional Lebesgue measure strictly less than
`8440875 / 10000000` covering every planar set of diameter at most `1` under Euclidean isometries
(strictly improving on Ali Uyar's `2026` bound `168817577271531 / 200000000000000` and Philip
Gibbs's `2018` bound `0.8440935944`). -/
@[open_question, search_keys "Lebesgue universal covering problem" "0.8440875" "8440875/10000000" "1810.10089" "24852139"]
def LebesgueUniversalCoverGentleBound : Prop :=
  ∃ C : Set Plane, Convex ℝ C ∧ IsUniversalCover C ∧
    volume C < ENNReal.ofReal (8440875 / 10000000 : ℝ)

theorem lebesgueUniversalCoverGentleBound_proved :
    LebesgueUniversalCoverGentleBound :=
  exists_convex_universal_cover_lt_gentle_bound

/-- **Lebesgue Universal Covering Constant Upper Bound (`< 0.8440875`)**:
Lebesgue's universal covering constant `lebesgueUniversalCoverConstant` over arbitrary planar
universal covers for diameter-`1` sets is strictly less than `8440875 / 10000000`. -/
@[open_question, search_keys "Lebesgue universal covering constant" "0.8440875" "Ali Uyar" "24852139" "1810.10089"]
def LebesgueUniversalCoverConstantGentleBound : Prop :=
  lebesgueUniversalCoverConstant < ENNReal.ofReal (8440875 / 10000000 : ℝ)

theorem lebesgueUniversalCoverConstantGentleBound_proved :
    LebesgueUniversalCoverConstantGentleBound :=
  lebesgueUniversalCoverConstant_lt_gentle_bound

/-! ## Open next questions in the vein -/

/-- **Sub-`0.844087` Lebesgue Universal Covering Question**:
Does there exist a planar universal cover for sets of diameter at most `1` with two-dimensional
Lebesgue measure strictly less than `844087 / 1000000 = 0.844087`? -/
@[open_question, search_keys "Lebesgue universal covering problem" "0.844087" "844087/1000000" "24852139" "1810.10089"]
def LebesgueUniversalCoverBelow0844087Question : Prop :=
  lebesgueUniversalCoverConstant < ENNReal.ofReal (844087 / 1000000 : ℝ)

/-- **Sub-`0.844` Lebesgue Universal Covering Question**:
Does there exist a planar universal cover for sets of diameter at most `1` with two-dimensional
Lebesgue measure strictly less than `844 / 1000 = 0.844`? -/
@[open_question, search_keys "Lebesgue universal covering problem" "0.844" "minimum area universal cover" "1502.01251" "1810.10089"]
def LebesgueUniversalCoverBelow0844Question : Prop :=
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
def LebesgueUniversalCoverLowerBound084Question : Prop :=
  ENNReal.ofReal (84 / 100 : ℝ) ≤ lebesgueUniversalCoverConstant

end TruthMines.LebesgueUniversalCovering
