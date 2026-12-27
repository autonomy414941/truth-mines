module

public import TruthMines.Results.VacuumCurvatureContinuation.FourthDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform mean square control of homothetic averages -/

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

namespace Average

open TruthMines.VacuumShrinkingEndContinuation

variable {g : Space → ℝ} {s : ℝ}

def sample (s : ℝ) (g : Space → ℝ) (x : Space) :=
  ∫ u in ball, g (mix s x u)

theorem mix_cont (hg : ContinuousOn g ball) (hs : s ∈ Icc (0:ℝ) 1)
    {x : Space} (hx : x ∈ ball) :
    ContinuousOn (fun u => g (mix s x u)) ball :=
  hg.comp (by unfold mix;fun_prop) (fun _ hu => mix_ball hx hu hs)

theorem mixed_cont (hg : ContinuousOn g ball) (hs : s ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun q : Space × Space => g (mix s q.1 q.2)) (ball ×ˢ ball) :=
  hg.comp (by unfold mix;fun_prop) (fun _ h => mix_ball h.1 h.2 hs)

theorem moving_cont (hg : ContinuousOn g ball) :
    ContinuousOn (fun q : Space × ℝ => sample q.2 g q.1) (ball ×ˢ Icc (0:ℝ) 1) := by
  apply continuousOn_setIntegral_closedBall (ball_compact.prod isCompact_Icc) 0 1
    (F := fun q => g (mix q.1.2 q.1.1 q.2))
  exact hg.comp (by unfold mix;fun_prop) (fun _ h => mix_ball h.1.1 h.2 h.1.2)

theorem fixed_cont (hg : ContinuousOn g ball) (hs : s ∈ Icc (0:ℝ) 1) :
    ContinuousOn (sample s g) ball :=
  continuousOn_setIntegral_closedBall ball_compact 0 1 (mixed_cont hg hs)

theorem mix_square_large (hg : ContinuousOn g ball) (hs : s ∈ Icc (0:ℝ) 1)
    (hb : 1/2 ≤ s) :
    (∫ x in ball, ∫ u in ball, g (mix s x u)^2) ≤ vol * (8 * two g ^ 2) := by
  have hc := fixed_cont (g := fun u => g u^2) (hg.pow 2) hs
  rw [show vol * (8 * two g ^ 2) = ∫ _ in ball, (8 * two g ^ 2) by
    rw [setIntegral_const,smul_eq_mul]; rfl]
  refine setIntegral_mono_on (hc.integrableOn_compact ball_compact)
    (continuousOn_const.integrableOn_compact ball_compact) ball_compact.measurableSet ?_
  intro x hx
  change (∫ u in ball, g (mix s x u)^2) ≤ _
  rw [← two_sq (fun u => g (mix s x u))]
  have hp : 0 < s := by linarith
  have hb' : (1:ℝ)/8 ≤ s^3 := by
    have hh := pow_le_pow_left₀ (by norm_num) hb 3
    norm_num at hh
    exact hh
  linarith only [mul_le_mul_of_nonneg_right hb' (sq_nonneg (two (fun u => g (mix s x u)))),
    sample_two hg hx hs hp]

theorem mix_square (hg : ContinuousOn g ball) (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ x in ball, ∫ u in ball, g (mix s x u)^2) ≤ vol * (8 * two g ^ 2) := by
  rcases le_total (1/2) s with he | he
  · exact mix_square_large hg hs he
  have h₁ := swap_balls (a := 1) (b := 1) (F := fun x u => g (mix s x u)^2)
    (mixed_cont (g := fun u => g u ^ 2) (hg.pow 2) hs)
  have hm (x u : Space) : mix s x u = mix (1-s) u x := by
    rw [mix,mix,sub_sub_cancel,add_comm]
  rw [h₁]
  simp_rw [hm]
  exact mix_square_large hg ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩ (by linarith)

end Average

end TruthMines.Results.VacuumCurvatureContinuation
