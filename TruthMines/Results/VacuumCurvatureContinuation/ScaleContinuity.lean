module

public import TruthMines.Results.VacuumCurvatureContinuation.ScaleTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Continuous dependence of integrated concentration on the profile -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Average

variable {f g : Space → ℝ} {C : ℝ}

theorem scales_sub (hf : ContinuousOn f ball) (hg : ContinuousOn g ball) (hc : 0 ≤ C)
    (h : ∀ x ∈ ball, |f x - g x| ≤ C) :
    scales f - scales g ≤ 2*(coverCost*C) := by
  refine sub_le_iff_le_add.mpr ?_
  have hl := scales_add (f := fun x => f x - g x) (hf.sub hg) hg
  simp only [sub_add_cancel] at hl
  exact hl.trans (add_le_add_left (scales_sup (hf.sub hg) hc h) _)

theorem scales_cont {P : Type*} [MetricSpace P] {K : Set P}
    {F : P → Space → ℝ} (hk : IsCompact K)
    (hF : ContinuousOn (Function.uncurry F) (K ×ˢ ball)) :
    ContinuousOn (fun p => scales (F p)) K := by
  have hf (p : P) (hp : p ∈ K) : ContinuousOn (F p) ball :=
    hF.comp (f := fun x => (p,x)) (by fun_prop) fun _ h => ⟨hp,h⟩
  apply UniformContinuousOn.continuousOn
  rw [Metric.uniformContinuousOn_iff]
  intro ε he
  have hpos := cover_pos
  let η := ε/(4*coverCost)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((hk.prod ball_compact).uniformContinuousOn_of_continuous hF) η hη
  refine ⟨δ,hd,?_⟩
  intro p hp q hq hpq
  have hb (x : Space) (hx : x ∈ ball) : |F p x - F q x| ≤ η := by
    have hs : dist (p,x) (q,x) < δ := by simp [Prod.dist_eq,hpq]
    simpa only [Function.uncurry_apply_pair,Real.dist_eq] using
      (hu (p,x) ⟨hp,hx⟩ (q,x) ⟨hq,hx⟩ hs).le
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (b := 2*(coverCost*η))
  · exact abs_sub_le_iff.mpr ⟨scales_sub (hf _ hp) (hf _ hq) hη.le hb,
      scales_sub (hf _ hq) (hf _ hp) hη.le fun x hx => by rw [abs_sub_comm]; exact hb x hx⟩
  unfold η
  field_simp
  linarith

end Average

end TruthMines.Results.VacuumCurvatureContinuation
