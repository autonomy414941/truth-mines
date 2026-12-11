import TruthMines.LebesgueUniversalCovering.StageBaselineExclusion
import TruthMines.LebesgueUniversalCovering.StageNegativeKnotAnchor
import TruthMines.LebesgueUniversalCovering.StageDeepNegativeKnot
import TruthMines.LebesgueUniversalCovering.StageSlightNegativeKnot
import TruthMines.LebesgueUniversalCovering.StageGentlePositiveKnot
import TruthMines.LebesgueUniversalCovering.GentleStagePolygonCheckpoint
import TruthMines.LebesgueUniversalCovering.GentleSingleCutCheckpoints
import TruthMines.LebesgueUniversalCovering.GentleDisjunctiveHullObstruction

/-!
# Stage-Five (`StageGentlePositiveKnot`) Unconditional Universal Cover Bounds (`< 0.8440875`)

Chains the kernel-verified certificates from `StageBaselineExclusion` through
`StageGentlePositiveKnot` to establish unconditionally (`0` `sorry`, `0` `native_decide`) that every
compact convex body of constant width `1` admits a planar rigid motion into the Stage 5 accumulated
half-plane configuration `gentleAccumulatedStagePlanes`.

Combining this placement theorem with `GentleStagePolygonCheckpoint` and
`GentleSingleCutCheckpoints` certifies three explicit `196`-sided rational convex universal covers,
each strictly improving on Philip Gibbs (`2018`, `0.8440935944`) and Ali Uyar (`2026`,
`168817577271531 / 200000000000000 = 0.844087886357655`):
* `gentleUniversalCoverPolygon`: area `< 8440875 / 10000000 = 0.8440875` (`0.844087487354400…`).
* `gentleLeftCutUniversalCoverPolygon`: area `< 844087651 / 1000000000` (`0.844087650573967…`).
* `gentleRightCutUniversalCoverPolygon`: area `< 844087803 / 1000000000` (`0.844087802997971…`).
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open MeasureTheory Set

/-- **Lebesgue's Universal Covering Constant (1914)**:
The infimum of two-dimensional Lebesgue measure `volume C` over all planar universal covers
`C ⊆ Plane` for sets of diameter at most `1`. -/
noncomputable def lebesgueUniversalCoverConstant : ENNReal :=
  ⨅ (C : Set Plane) (_ : IsUniversalCover C), volume C

/-- **Convex Lebesgue Universal Covering Constant**:
The infimum of two-dimensional Lebesgue measure `volume C` over all convex planar universal covers
`C ⊆ Plane` for sets of diameter at most `1`. -/
noncomputable def convexLebesgueUniversalCoverConstant : ENNReal :=
  ⨅ (C : Set Plane) (_ : Convex ℝ C ∧ IsUniversalCover C), volume C

theorem lebesgueUniversalCoverConstant_le_convex :
    lebesgueUniversalCoverConstant ≤ convexLebesgueUniversalCoverConstant :=
  le_iInf₂ fun C hC => iInf₂_le C hC.2

theorem convexLebesgueUniversalCoverConstant_le_of_cover {C : Set Plane}
    (hconv : Convex ℝ C) (hcov : IsUniversalCover C) :
    convexLebesgueUniversalCoverConstant ≤ volume C :=
  iInf₂_le C ⟨hconv, hcov⟩

/-! ## Five-Stage Isometric Placement Chain (`StageBaselineExclusion` -> `StageGentlePositiveKnot`) -/

theorem isoStageCover_stageBaselineExclusion {K₀ : Set Plane} (hK₀ : IsConstantWidthOne K₀) :
    IsoStageCover stageBaselineExclusionCoverPlanes K₀ :=
  verifyStage0_sound autoPlanes_valid prop10_valid baselineStage_valid hK₀

theorem isoStageCover_stageNegativeKnotAnchor {K₀ : Set Plane} (hK₀ : IsConstantWidthOne K₀) :
    IsoStageCover stageNegativeKnotAnchorCoverPlanes K₀ :=
  verifyTelescopedStage_sound autoPlanes_valid stageNegativeKnotAnchor_valid
    (isoStageCover_stageBaselineExclusion hK₀)

theorem isoStageCover_stageDeepNegativeKnot {K₀ : Set Plane} (hK₀ : IsConstantWidthOne K₀) :
    IsoStageCover stageDeepNegativeKnotCoverPlanes K₀ := by
  have hprev :
      IsoStageCover
        (collectB0Planes ((autoWavePrimary ++ autoWaveSecondary) ++
          [hUtPlane, hSlantFivePlane, hSlantOnePlane]) stageDeepNegativeKnotCert.b0Layers) K₀ := by
    rw [stageDeepNegativeKnot_collect_eq]
    exact isoStageCover_stageNegativeKnotAnchor hK₀
  have hnext := verifyTelescopedStage_sound autoPlanes_valid stageDeepNegativeKnot_valid hprev
  rwa [stageDeepNegativeKnot_collect_eq] at hnext

theorem isoStageCover_stageSlightNegativeKnot {K₀ : Set Plane} (hK₀ : IsConstantWidthOne K₀) :
    IsoStageCover stageSlightNegativeKnotCoverPlanes K₀ := by
  have hprev :
      IsoStageCover
        (collectB0Planes ((autoWavePrimary ++ autoWaveSecondary) ++
          [hUtPlane, hSlantFivePlane, hSlantOnePlane]) stageSlightNegativeKnotCert.b0Layers) K₀ := by
    rw [stageSlightNegativeKnot_collect_eq]
    exact isoStageCover_stageDeepNegativeKnot hK₀
  have hnext := verifyTelescopedStage_sound autoPlanes_valid stageSlightNegativeKnot_valid hprev
  rwa [stageSlightNegativeKnot_collect_eq] at hnext

theorem isoStageCover_stageGentlePositiveKnot {K₀ : Set Plane} (hK₀ : IsConstantWidthOne K₀) :
    IsoStageCover gentleAccumulatedStagePlanes K₀ := by
  have hprev :
      IsoStageCover
        (collectB0Planes ((autoWavePrimary ++ autoWaveSecondary) ++
          [hUtPlane, hSlantFivePlane, hSlantOnePlane]) stageGentlePositiveKnotCert.b0Layers) K₀ := by
    rw [stageGentlePositiveKnot_collect_eq]
    exact isoStageCover_stageSlightNegativeKnot hK₀
  have hnext := verifyTelescopedStage_sound autoPlanes_valid stageGentlePositiveKnot_valid hprev
  rwa [stageGentlePositiveKnot_collect_eq] at hnext

/-! ## Unconditional Stage-Five Universal Cover Theorems -/

theorem isUniversalCover_gentleUniversalCoverPolygon :
    IsUniversalCover gentleUniversalCoverPolygon :=
  (isUniversalCover_gentleUniversalCoverPolygon_of_stage
    fun _ hK₀ => isoStageCover_stageGentlePositiveKnot hK₀).2.1

theorem isoStageCover_gentleRightCut {K₀ : Set Plane} (hK₀ : IsConstantWidthOne K₀) :
    IsoStageCover gentleRightCutAccumulatedStagePlanes K₀ := by
  rcases isoStageCover_stageGentlePositiveKnot hK₀ with ⟨M, hCW, hhex, hsub⟩
  refine ⟨M, hCW, hhex, fun p hp h hh => hsub hp h ?_⟩
  rw [List.mem_append] at hh ⊢
  rcases hh with hprev | hcut
  · exact Or.inl hprev
  · simp only [List.mem_singleton] at hcut
    subst hcut
    exact Or.inr (List.mem_cons_self)

theorem isoStageCover_gentleLeftCut {K₀ : Set Plane} (hK₀ : IsConstantWidthOne K₀) :
    IsoStageCover gentleLeftCutAccumulatedStagePlanes K₀ := by
  rcases isoStageCover_stageGentlePositiveKnot hK₀ with ⟨M, hCW, hhex, hsub⟩
  refine ⟨M, hCW, hhex, fun p hp h hh => hsub hp h ?_⟩
  rw [List.mem_append] at hh ⊢
  rcases hh with hprev | hcut
  · exact Or.inl hprev
  · simp only [List.mem_singleton] at hcut
    subst hcut
    exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)

theorem isUniversalCover_gentleRightCutUniversalCoverPolygon :
    IsUniversalCover gentleRightCutUniversalCoverPolygon :=
  (isUniversalCover_gentleRightCutUniversalCoverPolygon_of_stage
    fun _ hK₀ => isoStageCover_gentleRightCut hK₀).2.1

theorem isUniversalCover_gentleLeftCutUniversalCoverPolygon :
    IsUniversalCover gentleLeftCutUniversalCoverPolygon :=
  (isUniversalCover_gentleLeftCutUniversalCoverPolygon_of_stage
    fun _ hK₀ => isoStageCover_gentleLeftCut hK₀).2.1

theorem convexLebesgueUniversalCoverConstant_lt_gentle_bound :
    convexLebesgueUniversalCoverConstant < ENNReal.ofReal (8440875 / 10000000 : ℝ) :=
  lt_of_le_of_lt
    (convexLebesgueUniversalCoverConstant_le_of_cover
      convex_gentleUniversalCoverPolygon isUniversalCover_gentleUniversalCoverPolygon)
    volume_gentleUniversalCoverPolygon_lt

theorem convexLebesgueUniversalCoverConstant_lt_uyar_bound :
    convexLebesgueUniversalCoverConstant < ENNReal.ofReal (168817577271531 / 200000000000000 : ℝ) := by
  refine lt_trans convexLebesgueUniversalCoverConstant_lt_gentle_bound ?_
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

theorem lebesgueUniversalCoverConstant_lt_uyar_bound :
    lebesgueUniversalCoverConstant < ENNReal.ofReal (168817577271531 / 200000000000000 : ℝ) :=
  lt_of_le_of_lt lebesgueUniversalCoverConstant_le_convex
    convexLebesgueUniversalCoverConstant_lt_uyar_bound

end TruthMines.LebesgueUniversalCovering
