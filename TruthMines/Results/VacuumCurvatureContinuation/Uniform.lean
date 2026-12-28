module

public import TruthMines.Results.VacuumCurvatureContinuation.Descent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform curvature bounds through arbitrary order -/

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

variable {g : Tensor} {E : Tetrad} {R Λ d : ℝ} {j n : ℕ}

theorem descend_many (h : Data g E R Λ) (hd : 0 < d)
    (he : Point R (amplitude g E (j+n)) (d+n)) : Point R (amplitude g E j) d := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    apply ih
    apply descend h (by positivity)
    rw [Nat.cast_succ,← add_assoc d] at he
    exact he

theorem descend_last (h : Data g E R Λ) (he : Point R (amplitude g E (j+1)) (1/2)) :
    Point R (amplitude g E j) 0 := by
  obtain ⟨s,hs,hs',B,hB,hb⟩ := he
  obtain ⟨C,hC,hc⟩ := vertical_cost h hs hs' hB hb
  obtain ⟨A,hA⟩ := (root_budget hs).finite
  have hk := scale_pos h.positive
  refine ⟨s,hs,hs',C+scale Λ*B*|A|,by positivity,?_⟩
  intro p hp
  rw [power_zero,mul_one]
  exact (hc p hp).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((hA _ ⟨hp.1,hp.2.1⟩).trans (le_abs_self _)) (mul_pos hk hB).le))

theorem EstimatesOn.late (h : EstimatesOn g E R Λ) (j : ℕ) :
    Point R (amplitude g E j) 0 := by
  apply descend_last h.toData
  apply descend_many (n := j+3) h.toData (by norm_num)
  have he : 1/2 + ((j+3:ℕ):ℝ) = 3/2 + order (j+1+(j+3)) := by
    unfold order
    push_cast
    ring
  rw [he]
  exact h.point _

theorem EstimatesOn.uniform (h : EstimatesOn g E R Λ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ cone R, amplitude g E j p ≤ C := by
  obtain ⟨s,hs,_,B,hB,hb⟩ := h.late j
  obtain ⟨A,hA⟩ := (strip_compact R (neg_neg_of_pos hs)).exists_bound_of_continuousOn
    ((h.toData.amp_cont j).mono (fun _ hp => hp.1))
  refine ⟨max A B,hB.trans_le (le_max_right _ _),?_⟩
  intro p hp
  rcases le_total (p 0) (-s) with he|he
  · exact ((le_abs_self _).trans (hA p ⟨hp,he⟩)).trans (le_max_left _ _)
  have hh := hb p ⟨he,hp.2⟩
  rw [power_zero,mul_one] at hh
  exact hh.trans (le_max_right _ _)

/-- A bound on all ordered covariant derivatives, in a fixed chart.
Each constant can depend on the derivative order. -/
theorem curvature_estimates (h : Context g E R Λ) (hf : finiteCurvature g E R) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ cone R, amplitude g E j p ≤ C := by
  obtain ⟨e⟩ := assemble h hf
  exact e.uniform j

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation
