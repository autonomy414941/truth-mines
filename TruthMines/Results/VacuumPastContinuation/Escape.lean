module

public import TruthMines.Results.VacuumPastContinuation.FuturePart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A noncompact future portion contains a vertical chain without an endpoint -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} (B : Origin P S₀ c D)

include B

theorem Origin.chain_escape [T2Space X] (h : chainsClose P S₀ D) :
    IsCompact (closure (futurePart P S₀ D)) := by
  by_contra hn
  rw [B.part] at hn
  obtain ⟨z,hz⟩ := B.center hn
  let s (r : ℝ) := Real.exp (-r)
  let γ (r : ℝ) := c.symm (event (-s r) z)
  have he (r : ℝ) : c (γ r) 0 = -s r := by
    rw [show c (γ r) = _ from c.right_inv (B.point (Real.exp_pos (-r)) z),event_time]
  have hu (r : ℝ) (hr : 0 ≤ r) : γ r ∈ futurePart P S₀ D := by
    have hs : s r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
    rw [B.part]
    exact ⟨hz _ ⟨Real.exp_pos _,hs⟩,by rw [he]; exact neg_le_neg hs⟩
  have hm (a b : ℝ) (_ : 0 ≤ a) (hab : a < b) : reaches P (γ a) (γ b) :=
    B.vertical_path z (Real.exp_pos (-b)) (Real.exp_lt_exp.mpr (neg_lt_neg hab))
  obtain ⟨x,hx⟩ := h γ hu hm
  have hc : Continuous (fun p : X => c p 0) :=
    (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous.comp B.continuous
  have hl : Tendsto (fun r => c (γ r) 0) atTop (𝓝 0) := by
    simp only [he,s]
    simpa only [neg_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  exact (B.negative x).ne (tendsto_nhds_unique ((hc.tendsto x).comp hx) hl)

end Geometry

end TruthMines.Results.VacuumPastContinuation
