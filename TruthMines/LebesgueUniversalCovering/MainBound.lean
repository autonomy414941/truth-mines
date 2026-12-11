import TruthMines.LebesgueUniversalCovering.GentleStageBound
import TruthMines.LebesgueUniversalCovering.StageFinalPositiveKnot
import TruthMines.LebesgueUniversalCovering.FinalCoverInclusion
import TruthMines.LebesgueUniversalCovering.TightFinalPolygonCheckpoint

/-!
# Six-Stage Upper Bounds (`< 844087 / 1000000` and `< 8440869555 / 10000000000`) for Lebesgue's Universal Covering Problem

Completes the six-stage corner-cut chain (`StageBaselineExclusion` through `StageFinalPositiveKnot`)
in pure Lean 4 (`0` `sorry`, `0` `native_decide`, standard axioms only), certifying both:
* `finalUniversalCoverPolygon`: an explicit `196`-sided rational convex universal cover of planar
  Lebesgue measure `< 844087 / 1000000` (`42204347804820286807 / 50000000000000000000 ≈ 0.8440869560964`).
* `tightFinalUniversalCoverPolygon`: the exact `196`-sided active-plane polygon of the six-stage
  configuration, of planar Lebesgue measure `< 8440869555 / 10000000000` (`0.844086955492462…`).
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open MeasureTheory Set

/-- Every compact convex body `K₀` of constant width `1` admits a planar rigid motion into the
accumulated six-stage half-plane configuration `finalAccumulatedStagePlanes`. -/
theorem isoStageCover_stageFinalPositiveKnot {K₀ : Set Plane} (hK₀ : IsConstantWidthOne K₀) :
    IsoStageCover finalAccumulatedStagePlanes K₀ := by
  have hprev :
      IsoStageCover
        (collectB0Planes ((autoWavePrimary ++ autoWaveSecondary) ++
          [hUtPlane, hSlantFivePlane, hSlantOnePlane]) stageFinalPositiveKnotCert.b0Layers) K₀ := by
    rw [stageFinalPositiveKnot_collect_eq]
    exact isoStageCover_stageGentlePositiveKnot hK₀
  have hnext := verifyTelescopedStage_sound autoPlanes_valid stageFinalPositiveKnot_valid hprev
  rwa [stageFinalPositiveKnot_collect_eq] at hnext

/-- `finalUniversalCoverPolygon` covers every planar subset of diameter at most `1` under
Euclidean isometries. -/
theorem isUniversalCover_finalUniversalCoverPolygon :
    IsUniversalCover finalUniversalCoverPolygon :=
  (isUniversalCover_iff_forall_constantWidthOne finalUniversalCoverPolygon).mpr
    fun _ hK₀ => isoStageCover_subset_finalUniversalCoverPolygon
      (isoStageCover_stageFinalPositiveKnot hK₀)

/-- **Sub-`0.844087` Convex Universal Cover Theorem**:
There exists a convex planar universal cover for sets of diameter at most `1` with two-dimensional
Lebesgue measure strictly less than `844087 / 1000000`. -/
theorem exists_convex_universal_cover_lt_bound :
    ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      Convex ℝ C ∧
      IsUniversalCover C ∧
      volume C < ENNReal.ofReal (844087 / 1000000 : ℝ) :=
  ⟨finalUniversalCoverPolygon,
   convex_finalUniversalCoverPolygon,
   isUniversalCover_finalUniversalCoverPolygon,
   volume_finalUniversalCoverPolygon_lt⟩

/-- `tightFinalUniversalCoverPolygon` covers every planar subset of diameter at most `1` under
Euclidean isometries. -/
theorem isUniversalCover_tightFinalUniversalCoverPolygon :
    IsUniversalCover tightFinalUniversalCoverPolygon :=
  (isUniversalCover_tightFinalUniversalCoverPolygon_of_stage
    fun _ hK₀ => isoStageCover_stageFinalPositiveKnot hK₀).2.1

/-- **Tightened Six-Stage Convex Universal Cover Theorem (`< 8440869555 / 10000000000`)**:
There exists a convex planar universal cover for sets of diameter at most `1` with two-dimensional
Lebesgue measure strictly less than `8440869555 / 10000000000 = 0.8440869555`. -/
theorem exists_convex_universal_cover_lt_tight_bound :
    ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      Convex ℝ C ∧
      IsUniversalCover C ∧
      volume C < ENNReal.ofReal (8440869555 / 10000000000 : ℝ) :=
  ⟨tightFinalUniversalCoverPolygon,
   convex_tightFinalUniversalCoverPolygon,
   isUniversalCover_tightFinalUniversalCoverPolygon,
   volume_tightFinalUniversalCoverPolygon_lt⟩

theorem convexLebesgueUniversalCoverConstant_lt_sub_millionth :
    convexLebesgueUniversalCoverConstant < ENNReal.ofReal (844087 / 1000000 : ℝ) :=
  lt_of_le_of_lt
    (convexLebesgueUniversalCoverConstant_le_of_cover
      convex_finalUniversalCoverPolygon isUniversalCover_finalUniversalCoverPolygon)
    volume_finalUniversalCoverPolygon_lt

theorem convexLebesgueUniversalCoverConstant_lt_tight_bound :
    convexLebesgueUniversalCoverConstant < ENNReal.ofReal (8440869555 / 10000000000 : ℝ) :=
  lt_of_le_of_lt
    (convexLebesgueUniversalCoverConstant_le_of_cover
      convex_tightFinalUniversalCoverPolygon isUniversalCover_tightFinalUniversalCoverPolygon)
    volume_tightFinalUniversalCoverPolygon_lt

theorem lebesgueUniversalCoverConstant_lt_tight_bound :
    lebesgueUniversalCoverConstant < ENNReal.ofReal (8440869555 / 10000000000 : ℝ) :=
  lt_of_le_of_lt lebesgueUniversalCoverConstant_le_convex
    convexLebesgueUniversalCoverConstant_lt_tight_bound

end TruthMines.LebesgueUniversalCovering
