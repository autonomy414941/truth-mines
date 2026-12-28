module

public import TruthMines.Results.LebesgueUniversalCovering.Statement
import TruthMines.Results.LebesgueUniversalCovering.GentleStageBound

/-!
# Five-Stage Upper Bound (`< 8440875 / 10000000 = 0.8440875`) for Lebesgue's Universal Covering Problem

Exports the top-level universal covering existence theorem and infimal-constant upper bounds from
the five-stage corner-cut chain (`StageBaselineExclusion` through `StageGentlePositiveKnot`) in
pure Lean 4 (`0` `sorry`, `0` `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only):
* `gentleUniversalCoverPolygon`: an explicit `196`-sided rational convex universal cover of planar
  Lebesgue measure `< 8440875 / 10000000 = 0.8440875` (`0.844087487354400…`), strictly improving on
  Philip Gibbs (`2018`, `0.8440935944`) and Ali Uyar (`Dec 2026`,
  `168817577271531 / 200000000000000 = 0.844087886357655`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open MeasureTheory Set

/-- **Five-Stage Convex Universal Cover Theorem (`< 8440875 / 10000000 = 0.8440875`)**:
There exists a convex planar universal cover for sets of diameter at most `1` with two-dimensional
Lebesgue measure strictly less than `8440875 / 10000000`. -/
theorem exists_convex_universal_cover_lt_gentle_bound :
    ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      Convex ℝ C ∧
      IsUniversalCover C ∧
      volume C < ENNReal.ofReal (8440875 / 10000000 : ℝ) :=
  ⟨gentleUniversalCoverPolygon,
   convex_gentleUniversalCoverPolygon,
   isUniversalCover_gentleUniversalCoverPolygon,
   volume_gentleUniversalCoverPolygon_lt⟩

/-- Lebesgue's universal covering constant (over arbitrary planar sets) is strictly less than
`8440875 / 10000000 = 0.8440875`. -/
theorem lebesgueUniversalCoverConstant_lt_gentle_bound :
    lebesgueUniversalCoverConstant < ENNReal.ofReal (8440875 / 10000000 : ℝ) :=
  lt_of_le_of_lt lebesgueUniversalCoverConstant_le_convex
    convexLebesgueUniversalCoverConstant_lt_gentle_bound

/-- Lebesgue's universal covering constant is strictly below Philip Gibbs's `2018` upper bound
(`0.844093594386…`). -/
theorem lebesgueUniversalCoverConstant_lt_gibbs_bound :
    lebesgueUniversalCoverConstant < ENNReal.ofReal (8440935943 / 10000000000 : ℝ) := by
  refine lt_trans lebesgueUniversalCoverConstant_lt_gentle_bound ?_
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end TruthMines.LebesgueUniversalCovering
