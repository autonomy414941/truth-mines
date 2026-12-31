module

public import TruthMines.Results.FanSubfieldObstruction.GlynnRepresentativeCertificates
public import TruthMines.Results.FanSubfieldObstruction.GlynnLineCover
public import TruthMines.Results.FanSubfieldObstruction.GlynnOrbitPaths

@[expose] public section

namespace TruthMines.FanSubfieldObstruction

open GlynnOrbitTable GlynnSplitInputs

private theorem glynn_cover (line : GlynnChartLine) (ha : line.Admissible) :
    ∃ j, GlynnOrbitPath (rep j) line := by
  obtain ⟨i,rfl⟩ := covers line ha
  exact paths i

/-- Every nonrational parameter on an admissible base-field height line gives
an arc with trivial degree-two Chowdhury left kernel in any extension. -/
theorem glynn_height_line_exclusion {K : Type*} [Field K] (φ : F9 →+* K)
    (line : GlynnChartLine) (ha : line.Admissible) (t : K) (ht : ∀ s, t ≠ φ s) :
    TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs.IsArc (glynnLift φ (line.eval φ t)) ∧
      ¬ DeficientGlynnHeight φ (line.eval φ t) := by
  refine ⟨(line.arc_iff φ t ht).mpr ha, ?_⟩
  obtain ⟨j,path⟩ := glynn_cover line ha
  exact exclude_glynn_orbit path (representative_certificates j).some φ t ht

/-- Every arc lift of the full Glynn 10-arc to GF(81) has trivial
degree-two Chowdhury left kernel. Heights range over the full extension. -/
theorem glynn_lift_exclusion : GlynnLiftExclusionStatement :=
  glynn_exclusion_of_orbit_cover rep glynn_cover representative_certificates

end TruthMines.FanSubfieldObstruction
