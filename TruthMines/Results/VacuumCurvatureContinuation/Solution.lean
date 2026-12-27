module

public import TruthMines.Results.VacuumCurvatureContinuation.Statement
import TruthMines.Results.VacuumCurvatureContinuation.AllLabels

/-! # Curvature continuation at a shrinking vacuum end -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation

/-- A critical curvature integral in a vertically transported frame gives a
regular point of the original maximal globally hyperbolic development. -/
public theorem curvatureContinuation.{u} : Claim.curvatureContinuation.{u} := by
  intro Λ hΛ X _ _ _ _ P S₀ hmax R hR Φ W hc E hE hfin
  let U := W.toCone hmax.1
  let h := Energy.context hR hΛ U hE
  obtain ⟨M,⟨c⟩⟩ := Radial.control h hfin
  obtain ⟨r,hr⟩ := Radial.small c
  let b := Radial.facing U h hc
  obtain ⟨p,hp⟩ := Fermi.Setup.axis_endpoint U ⟨hr,c,b⟩ (maximal_dev hmax)
  exact ⟨p,Terminal.all_labels U c hc hp⟩

end TruthMines.Results.VacuumCurvatureContinuation
