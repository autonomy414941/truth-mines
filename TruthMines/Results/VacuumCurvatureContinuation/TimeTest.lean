module

public import TruthMines.Results.VacuumCurvatureContinuation.FrameDirection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Linear clocks in the approximate Minkowski coordinates -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

namespace Setup

variable {g : Tensor} {E : Tetrad} {R Λ M r d T : ℝ} {q : V} (c : Setup g E R Λ M r)

variable {c} {A : ℝ} (w : c.Width A T)

include w

theorem Width.cone_test {p v : V} (hp : p ∈ deeper A 0) (hv : causal g p v) :
    let y := fderiv ℝ (auxiliary g E A) p v
    ‖y‖ < 5*y 0 := by
  let x := localize g E p v
  let y := fderiv ℝ (auxiliary g E A) p v
  have h := cone_subset w.cut (late_cone A hp)
  obtain ⟨ht,hs⟩ := to_frame c.ctrl.data c.facing h hv
  have hm := c.ctrl.positive
  have ha := w.old
  have hb : ‖v‖ ≤ 3*M*x 0 :=
    (undo c.ctrl h v).trans (by
      change M*‖x‖ ≤ _
      linarith [mul_le_mul_of_nonneg_left hs hm.le, mul_pos hm ht])
  have he : ‖y-x‖ ≤ 1/16*x 0 :=
    (op_le (auxiliary_control c.ctrl w.old w.cut hp).2 hb).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right w.error ht.le)
  have hz : |y 0 - x 0| ≤ 1/16*x 0 := (time_le _).trans he
  change ‖y‖ < 5*y 0
  change 0 < x 0 at ht
  change ‖x‖ ≤ 2*x 0 at hs
  linarith [(abs_le.mp hz).1,norm_sub_norm_le y x]

omit w in
def test (x : V) : V →L[ℝ] ℝ :=
  (5:ℝ) • timeProj - innerSL ℝ (probe x)

omit w in
theorem test_value (x y : V) : test x y = 5*y 0 - inner ℝ (probe x) y := rfl

theorem Width.propagate {a b : ℝ} (hab : a < b) {z : ℝ → V} (h : Motion g a b z)
    (hz : MapsTo z (Icc a b) (deeper A 0)) :
    let Δ := auxiliary g E A (z b) - auxiliary g E A (z a)
    ‖Δ‖ < 5*Δ 0 := by
  let F := auxiliary g E A
  let Δ := F (z b) - F (z a)
  have hh (t) (ht : t ∈ Icc a b) : ContDiffAt ℝ 1 F (z t) :=
    (auxiliary_control c.ctrl w.old w.cut (hz ht)).1
  have hi : test Δ (F (z a)) < test Δ (F (z b)) := by
    refine h.advance hab (u := test Δ ∘ F)
      (fun t ht => (test Δ).contDiff.contDiffAt.comp _ (hh t ht)) ?_
    intro t ht v hv
    rw [((test Δ).hasFDerivAt.comp (z t)
      ((hh t ht).differentiableAt one_ne_zero).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply,test_value]
    exact sub_pos.mpr ((probe_test Δ _).trans_lt (w.cone_test (hz ht) hv))
  have he : 0 < test Δ Δ := (sub_pos.mpr hi).trans_eq (map_sub (test Δ) _ _).symm
  rw [test_value,probe_value] at he
  exact sub_pos.mp he

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
