module

public import TruthMines.Results.VacuumCurvatureContinuation.Statement
import TruthMines.Results.VacuumCurvatureContinuation.AllLabels
import TruthMines.Results.VacuumCurvatureContinuation.KasnerCost
import TruthMines.Results.VacuumCurvatureContinuation.KasnerWall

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

open TruthMines.Results.VacuumCumulativeContinuation

/-- All input predicates are jointly realized in a nonflat maximal development. -/
private theorem realized :
    ∃ (P : Presentation V) (S₀ : Set V), maximal P S₀ ∧
      (∃ (Φ : V → V) (E : Tetrad), Nonempty (Window P S₀ 1 32 Φ) ∧
        clearance (form P Φ) 1 32 ∧ Nonempty (Transport (form P Φ) E 1 32) ∧
        finiteCurvature (form P Φ) E 1) ∧
      ∃ e ∈ P.charts, e.target = univ ∧
        ∀ q : V, Coordinate.riemann dx (Coordinate.christoffel dx (P.metric e)) q 0 1 0 1 ≠ 0 := by
  refine ⟨present kasnerDevelopment4,kasnerDevelopment4.cauchySlice,
    present_maximal kasnerDevelopment4_isMaximal,
    ⟨kasnerWindowMap4,Kasner.legs,⟨fromCone kasnerWindow4⟩,?_⟩,
    OpenPartialHomeomorph.refl V,?_,rfl,fun q => (riemann4_kasnerLogMetric4_0101 q).2⟩
  · rw [Kasner.metric]
    exact ⟨Kasner.clear,⟨Kasner.transport⟩,Kasner.budget⟩
  · exact Set.mem_singleton _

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
