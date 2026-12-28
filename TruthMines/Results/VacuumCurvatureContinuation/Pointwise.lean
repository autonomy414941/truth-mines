module

public import TruthMines.Results.VacuumCurvatureContinuation.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unweighted supremum rates on full spatial balls -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Energy
namespace Estimates

open Time

def Point (R : ℝ) (f : V → ℝ) (d : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∃ B : ℝ, 0 < B ∧ ∀ p ∈ cone r, f p ≤ B * power d (p 0)

variable {g : Tensor} {E : Tetrad} {R Λ d : ℝ}

theorem point_of_growth {f : V → ℝ} {v : ℝ → ℝ} (hR : 0 < R) (hv : Growth v d)
    (he : ∀ᶠ t in edge, ∀ x ∈ ball, f (location t x) ≤ v t) : Point R f d := by
  obtain ⟨C,hC,hc⟩ := hv
  obtain ⟨r,hr,hr',hb⟩ := choose_tail hR (he.and hc)
  refine ⟨r,hr,hr',C,hC,?_⟩
  intro p hp
  obtain ⟨x,hx,hxp⟩ := represent hp
  have ht : p 0 ∈ Time.span r := ⟨hp.1,hp.2.1⟩
  exact (congrArg f hxp.symm).trans_le (((hb _ ht).1 x hx).trans (hb _ ht).2)

theorem EstimatesOn.point (h : EstimatesOn g E R Λ) (j : ℕ) :
    Point R (amplitude g E j) (3/2 + order j) := by
  have he := (h.moment (j+1)).time.weaken
    (by rw [order_succ];linarith : 3/2+order (j+1)-1 ≤ 3/2+order j)
  have hg := ((h.moment j).add he).scale (stepCost_pos h.toData.positive j)
  apply point_of_growth h.pos hg
  filter_upwards [on_tail h.pos,small_late h.toData h.finite j] with t ht hs
  exact fun _ hx => gain_max h.toData ht hs hx

theorem first_slice {Y : Type*} [NormedAddCommGroup Y] {f : V → Y}
    (hR : 0 < R) (hf : ContinuousOn f (cone R)) :
    ∃ B : ℝ, 0 < B ∧ ∀ q ∈ cone R, q 0 = -R → ‖f q‖ ≤ B := by
  have hc := strip_compact R (neg_neg_of_pos hR)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hf.mono (show strip R (-R) ⊆ cone R
    from fun _ h => h.1))
  exact ⟨|B|+1,by positivity,fun q hq ht =>
    (hB q ⟨hq,ht.le⟩).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation
