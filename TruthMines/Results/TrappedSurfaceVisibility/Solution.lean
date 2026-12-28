module

public import TruthMines.Results.TrappedSurfaceVisibility.Statement
public import TruthMines.Results.TrappedSurfaceVisibility.ShadowAreaBound
public import TruthMines.Results.TrappedSurfaceVisibility.TwistedFlatVisibility
public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildCurvedWitness

/-! # Trapped-surface visibility: four-clause assembly -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Bundle
open scoped Topology ContDiff Manifold ENNReal
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.TrappedSurfaceVisibility

/-- The unchanged four-clause statement, with both actual vacuum witnesses. -/
public theorem trappedSurfaceVisibility.{u,v,w} : Claim.trappedSurfaceVisibility.{u,v,w} := by
  refine ⟨?_,?_,TwistedFlat.sharpness_witness,Schwarzschild.curved_witness⟩
  · intro M _ _ _ _ _ _ _ g T D hcompat ht hs hgh hncc S _ _ _ _ _ _ _ _ _ _ W B _ _ _ _ _ _ _ _ N
    letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V₄ M
    exact trapped_surface_shadow_area_bound g T D hcompat ht hs hgh hncc W N
  · exact cauchy_exterior_strip_censorship_of_ncc

end TruthMines.Results.TrappedSurfaceVisibility
