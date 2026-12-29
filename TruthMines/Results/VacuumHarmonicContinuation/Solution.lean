module

public import TruthMines.Results.VacuumHarmonicContinuation.Statement
import TruthMines.Results.VacuumHarmonicContinuation.Closure
import TruthMines.Results.VacuumHarmonicContinuation.ModelBlock
import TruthMines.Results.VacuumHarmonicContinuation.WindowPassage
import TruthMines.Results.VacuumCumulativeContinuation.Solution

/-! # A one-sided continuation theorem for harmonic time -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open Clock

open TruthMines.Results.VacuumCumulativeContinuation

/-- All input predicates hold together in a nonflat maximal development. -/
private theorem realized :
    ∃ (P : Presentation V) (S₀ : Set V), maximal P S₀ ∧
      (∃ (Φ : V → V) (W : Window P S₀ 1 32 Φ), Margin (form P Φ) 1 32 ∧
        (∃ U : Set V, IsOpen U ∧ outer 1 ⊆ U ∧ U ⊆ W.chart.target ∧ waveTime (form P Φ) U) ∧
        integrated (form P Φ) 1) ∧
      ∃ e ∈ P.charts, e.target = univ ∧
        ∀ q : V, Coordinate.riemann dx (Coordinate.christoffel dx (P.metric e)) q 0 1 0 1 ≠ 0 := by
  refine ⟨present kasnerDevelopment4,kasnerDevelopment4.cauchySlice,
    present_maximal kasnerDevelopment4_isMaximal,
    ⟨kasnerWindowMap4,fromCone kasnerWindow4,?_⟩,
    OpenPartialHomeomorph.refl V,?_,rfl,fun q => (riemann4_kasnerLogMetric4_0101 q).2⟩
  · rw [VacuumCurvatureContinuation.Kasner.metric]
    exact ⟨Model.margin,⟨univ,isOpen_univ,subset_univ _,fun _ _ => trivial,Model.harmonic⟩,
      Model.budget⟩
  · exact Set.mem_singleton _

/-- Integrable upper control of the critical block rules out a missing
tip of the smaller cone in the given maximal vacuum development. -/
public theorem harmonicContinuation.{u} : Claim.harmonicContinuation.{u} := by
  intro X _ _ _ _ P S₀ hmax R Λ hr hl Φ W hm hw h
  obtain ⟨U,b⟩ := window_patch hmax.1 hr hl W hm hw
  obtain ⟨f,hf⟩ := from_root b h
  obtain ⟨ε,he,hc⟩ := VacuumCumulativeContinuation.cumulativeContinuation.{u} Λ hl
  exact hc X P S₀ hmax R hr Φ W (cumulative_bound hmax.1 W hf hf.closes he)

end TruthMines.Results.VacuumHarmonicContinuation
