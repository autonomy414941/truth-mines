import TruthMines.Frontier
import TruthMines.MoserWormProblem.DirectCoverBound

/-!
# Named Questions and Frontier for Moser's Worm Problem

Leo Moser (1966) asked for the minimum area of a planar region capable of covering every planar
curve of length `1` under rigid motions. Two distinct isometric regimes appear in the literature:

* **Direct rigid motions `SE(2)`** (`DirectCovers`, rotations and translations only, no
  reflections), corresponding to Terence Tao's optimization constant `C13a`
  (`convexDirectCoverConstant`) and its general measurable counterpart (`directCoverConstant`).
  Prior convex `SE(2)` upper bounds include `0.27524` (Norwood, Poole, and Laidacker 1992),
  `π / 12 ≈ 0.261799` (Panraksa and Wichiramala 2021), and
  `11511821678274125 / 44639604443512928 ≈ 0.25788360` (Deng 2026, `arXiv:2609.04591`). Each
  convex construction also bounds the general infimum. Ploymaklam and Wichiramala (2018)
  constructed a nonconvex cover of area `0.26007`.
* **Full Euclidean isometries `E(2)`** (`CongruentCovers`, allowing reflections), where
  Khandhawit, Pagonakis, and Sriswasdi (2013) proved `≥ 0.232239` and Ethan Keller (2026,
  `arXiv:2609.21968`) proved `≥ 0.239` together with a chiral 4-sided convex `E(2)` cover
  `kellerQuad` of area `≈ 0.246332`.

This module registers for `#frontier`:

* Our explicit mirror-symmetric convex kite `symKite` upper bound
  `convexDirectCoverConstant ≤ 6586486847528767067 / 25548294529600000000 ≈ 0.257805343519`.
* A strict improvement over Deng's convex bound, which also lowers the upper bound for
  unrestricted covers.
* Refutation of `SE(2)` direct coverage for Keller's chiral `E(2)` quadrilateral `kellerQuad`,
  demonstrating that chiral `E(2)` covers do not transfer to `SE(2)`.
* Open frontier questions on whether `convexDirectCoverConstant ≤ 1 / 4` and whether reflections
  strictly separate `convexCongruentCoverConstant` from `convexDirectCoverConstant`.
-/

set_option autoImplicit false

namespace TruthMines.MoserWormProblem

open _root_.MoserWormProblem

/-! ## Settled questions -/

/-- **Mirror-Symmetric Kite `SE(2)` Convex Worm-Cover Upper Bound (`≈ 0.257805343519`)**:
The infimal area `convexDirectCoverConstant` of a convex planar region covering every unit-length
curve under direct rigid motions `SE(2)` is at most
`6586486847528767067 / 25548294529600000000`. -/
@[open_question, search_keys "Moser worm problem" "convex universal cover" "direct rigid motions" "C13a" "2609.04591"]
def MoserWormSymmetricKiteDirectCoverBound : Prop :=
  convexDirectCoverConstant ≤ ENNReal.ofReal (6586486847528767067 / 25548294529600000000)

/-- Proof of `MoserWormSymmetricKiteDirectCoverBound` from `convexDirectCoverConstant_le_symKite`. -/
theorem moserWormSymmetricKiteDirectCoverBound_proved :
    MoserWormSymmetricKiteDirectCoverBound :=
  convexDirectCoverConstant_le_symKite

/-- **Strict Improvement over Deng's 2026 `SE(2)` Convex Worm-Cover Bound**:
`convexDirectCoverConstant` is strictly smaller than Deng's bound
`11511821678274125 / 44639604443512928 ≈ 0.257883595112` (`arXiv:2609.04591`). -/
@[open_question, search_keys "Moser worm problem" "2609.04591" "Zhipeng Deng" "0.257884" "direct rigid motion"]
def MoserWormDirectCoverBeatsDengBound : Prop :=
  convexDirectCoverConstant < ENNReal.ofReal (11511821678274125 / 44639604443512928)

/-- Proof of `MoserWormDirectCoverBeatsDengBound` from `convexDirectCoverConstant_lt_deng_bound`. -/
theorem moserWormDirectCoverBeatsDengBound_proved :
    MoserWormDirectCoverBeatsDengBound :=
  convexDirectCoverConstant_lt_deng_bound

/-- **Strict Improvement over the `0.26007` General `SE(2)` Worm-Cover Bound**:
The infimal area `directCoverConstant` of a (not necessarily convex) measurable `SE(2)` universal
worm cover is strictly smaller than `26007 / 100000 = 0.26007`. -/
@[open_question, search_keys "Moser worm problem" "nonconvex worm cover" "0.26007" "Ploymaklam Wichiramala" "direct rigid motions"]
def MoserWormGeneralDirectCoverBeatsNonconvexRecord : Prop :=
  directCoverConstant < ENNReal.ofReal (26007 / 100000)

/-- Proof of `MoserWormGeneralDirectCoverBeatsNonconvexRecord` from
`directCoverConstant_lt_general_record`. -/
theorem moserWormGeneralDirectCoverBeatsNonconvexRecord_proved :
    MoserWormGeneralDirectCoverBeatsNonconvexRecord :=
  directCoverConstant_lt_general_record

/-- **Chirality Obstruction for Keller's `E(2)` Quadrilateral under `SE(2)`**:
Does Keller's chiral convex quadrilateral `kellerQuad` (`arXiv:2609.21968`) cover all unit-length
planar curves under direct rigid motions `SE(2)` without reflections? -/
@[open_question, search_keys "Moser worm problem" "2609.21968" "Ethan Keller" "reflection" "direct rigid motions"]
def MoserWormKellerQuadIsDirectCover : Prop :=
  kellerQuad ∈ DirectCovers

/-- Refutation of `MoserWormKellerQuadIsDirectCover` via `kellerQuad_not_mem_directCovers`. -/
theorem moserWormKellerQuadIsDirectCover_refuted :
    ¬ MoserWormKellerQuadIsDirectCover :=
  kellerQuad_not_mem_directCovers

/-! ## Open next questions in the vein -/

/-- **Sub-Quarter Convex `SE(2)` Universal Worm-Cover Question (`≤ 1 / 4`)**:
Does there exist a convex planar region of area at most `1 / 4` covering every unit-length curve
under direct rigid motions `SE(2)` (without reflections)? -/
@[open_question, search_keys "Moser worm problem" "0.25" "1/4" "direct rigid motions" "C13a"]
def MoserWormDirectCoverQuarterBoundQuestion : Prop :=
  convexDirectCoverConstant ≤ ENNReal.ofReal (1 / 4)

/-- **Reflection Separation Question for Convex Worm Covers (`SE(2)` vs. `E(2)`)**:
Do the infimal areas of convex universal worm covers under direct rigid motions `SE(2)` and full
Euclidean isometries `E(2)` coincide (`convexDirectCoverConstant = convexCongruentCoverConstant`),
or does allowing reflections strictly reduce the infimal area? -/
@[open_question, search_keys "Moser worm problem" "reflections" "congruent cover" "direct cover" "chiral cover"]
def MoserWormConvexDirectEqualsCongruentQuestion : Prop :=
  convexDirectCoverConstant = convexCongruentCoverConstant

end TruthMines.MoserWormProblem
