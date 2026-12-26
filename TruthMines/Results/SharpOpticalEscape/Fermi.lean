/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpOpticalEscape.Statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpOpticalEscape
noncomputable section

theorem normal_smooth {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (normal f) z := by
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem normal_eq {f : ℝ × ℝ → ℝ} {s y : ℝ} (h : ContDiffAt ℝ ∞ f (s,y)) :
    normal f (s,y) = deriv (fun t => f (s,t)) y := by
  have hd : HasDerivAt (fun r : ℝ => (s,r)) (0,1) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id' y)
  have h' := (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y hd
  exact h'.deriv.symm

theorem restrict_smooth {f : ℝ × ℝ → ℝ} {s : ℝ} (h : ContDiffAt ℝ ∞ f (s,0)) :
    ContDiffAt ℝ ∞ (fun a => f (a,0)) s :=
  h.comp s (contDiffAt_id.prodMk contDiffAt_const)

namespace Strip

theorem ray_smooth {g : Strip} (h : g.Ray) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ g.along s ∧ ContDiffAt ℝ ∞ g.across s ∧ ContDiffAt ℝ ∞ g.K s := by
  obtain ⟨_, hJ, hl⟩ := (h.2 s hs).1.self_of_nhds
  have h0 := restrict_smooth hl
  refine ⟨?_, restrict_smooth (normal_smooth hl), ?_⟩
  · exact (h0.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  · exact (restrict_smooth (normal_smooth (normal_smooth hJ))).neg

theorem continuous_K {g : Strip} (h : g.Ray) : ContinuousOn g.K (Icc 0 1) :=
  fun s hs => (ray_smooth h s hs).2.2.continuousAt.continuousWithinAt

/-- The trace and the upper bound on H control its first column in norm. -/
theorem curvature_disk {g : Strip} (h : g.Ray) (hr : g.RicNonneg)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    0 ≤ g.K s ∧
    (deriv g.along s + g.along s ^ 2 + g.across s ^ 2) ^ 2 +
      deriv g.across s ^ 2 ≤ g.K s ^ 2 := by
  obtain ⟨ht, h1, h2, hdet⟩ := hr s hs
  have hc : normal g.J (s,0) = g.across s := (h.2 s hs).2.2
  have huv : g.Hss s ^ 2 + g.Hsy s ^ 2 ≤ g.K s ^ 2 := by
    nlinarith only [hdet, mul_nonneg h1 ht]
  refine ⟨by linarith, ?_⟩
  simpa only [Hss, Hsy, hc, sub_self, zero_mul, add_zero, sq] using huv

end Strip

end
end TruthMines.Results.SharpOpticalEscape
