module

public import TruthMines.Results.FanSubfieldObstruction.GlynnIndexedPencil
public import TruthMines.Results.FanSubfieldObstruction.GlynnLineTransport

@[expose] public section

namespace TruthMines.FanSubfieldObstruction

/-- A path of base-field row operations and Glynn symmetries. -/
abbrev GlynnOrbitPath := Relation.ReflTransGen (fun a b => Nonempty (GlynnLineTransport a b))

/-- A certificate at an orbit representative excludes every nonrational
height on each line reached from it, in every extension. -/
theorem exclude_glynn_orbit {source target : GlynnChartLine} (path : GlynnOrbitPath source target)
    (cert : SplitRowCertificate (GlynnBoundary.mixed source.origin) (GlynnBoundary.mixed source.direction))
    {K : Type*} [Field K] (φ : F9 →+* K) :
    ∀ t : K, (∀ s, t ≠ φ s) → ¬ DeficientGlynnHeight φ (target.eval φ t) := by
  induction path with
  | refl => exact GlynnBoundary.exclude_line source cert φ
  | tail _ edge ih =>
    intro t ht hd
    obtain ⟨u,hu,hd'⟩ := edge.some.pullback φ t ht hd
    exact ih u hu hd'

/-- Orbit coverage and a split certificate at every listed representative
suffice for the full exclusion over the quadratic extension. -/
theorem glynn_exclusion_of_orbit_cover {ι : Type*} (rep : ι → GlynnChartLine)
    (cover : ∀ line : GlynnChartLine, line.Admissible → ∃ j, GlynnOrbitPath (rep j) line)
    (cert : ∀ j, Nonempty (SplitRowCertificate (GlynnBoundary.mixed (rep j).origin)
      (GlynnBoundary.mixed (rep j).direction))) : GlynnLiftExclusionStatement := by
  apply glynnLiftExclusionStatement_iff_admissible_lines.mpr
  intro line ha φ
  obtain ⟨j,path⟩ := cover line ha
  exact exclude_glynn_orbit path (cert j).some φ

end TruthMines.FanSubfieldObstruction
