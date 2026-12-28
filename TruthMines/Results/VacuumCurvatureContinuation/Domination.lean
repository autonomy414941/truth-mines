module

public import TruthMines.Results.VacuumCurvatureContinuation.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining late-time estimates with a common majorant -/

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

namespace Time

def Under (f g : ℝ → ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in edge, f t ≤ C * g t

variable {f g h : ℝ → ℝ} {d e : ℝ}

theorem Under.add (hu : Under f h) (hv : Under g h) :
    Under (fun t => f t + g t) h := by
  obtain ⟨A,hA,ha⟩ := hu
  obtain ⟨B,hB,hb⟩ := hv
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ha,hb] with t ht hu
  exact (add_le_add ht hu).trans_eq (add_mul _ _ _).symm

theorem Under.compare (hu : Under f h) (hv : ∀ᶠ t in edge, g t ≤ f t) :
    Under g h := by
  obtain ⟨C,hC,h⟩ := hu
  exact ⟨C,hC,(h.and hv).mono fun _ hb => hb.2.trans hb.1⟩

theorem Under.sum (F : ℕ → ℝ → ℝ) (hn : ∀ᶠ t in edge, 0 ≤ h t) {n : ℕ}
    (he : ∀ i < n, Under (F i) h) :
    Under (fun t => ∑ i ∈ Finset.range n, F i t) h := by
  induction n with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [hn] with t ht
    simpa using ht
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun i hi => he i (Nat.lt_succ_of_lt hi)).add (he n (Nat.lt_succ_self _))

theorem Growth.mul (hf : Growth f d) (hg : Growth g e) (hn : ∀ᶠ t in edge, 0 ≤ g t) :
    Growth (fun t => f t * g t) (d+e) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A*B,mul_pos hA hB,?_⟩
  filter_upwards [ha,hb,hn,close_to_end] with t ht hu hv hs
  rw [← power_mul hs.1]
  exact (mul_le_mul ht hu hv (mul_nonneg hA.le (power_pos hs.1 _).le)).trans_eq (by ring)

end Time

end TruthMines.Results.VacuumCurvatureContinuation
