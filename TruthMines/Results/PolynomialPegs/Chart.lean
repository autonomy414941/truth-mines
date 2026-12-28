module

public import TruthMines.Results.PolynomialPegs.Local

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Polynomial
open scoped ComplexConjugate
variable {d : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Set Topology Filter
namespace Nodes
variable (s : Nodes d ι) (a : ι)

/-- Continuous phase choices, defined even off the feasible hypersurface. -/
structure Chart where
  δ : ℝ
  pos : 0 < δ
  pick : (ι → ℝ) → Frame d
  cont : Continuous pick
  leading : ∀ y, 0 < (pick y).1
  slit : ∀ y i, 0 < (sample (s.z i) (pick y)).re
  exact_fit : ∀ y, (∀ i, |y i - 1| ≤ δ) → s.defect a y = 0 →
    ∀ i, ‖sample (s.z i) (pick y)‖^2 = y i

theorem same_energy {y : ι → ℝ} {u : Frame d}
    (hy : s.defect a y = 0) (he : s.energy a u = project a y) :
    ∀ i, ‖sample (s.z i) u‖^2 = y i := by
  let v (i : ι) := ‖sample (s.z i) u‖^2
  have hd : s.decode a v = s.decode a y :=
    congrArg (s.sectionMap a).symm he
  intro i
  have h := (s.defect_iff a v).mp (s.annihilate a u) i
  rw [hd, (s.defect_iff a y).mp hy] at h
  exact h.symm

theorem existsChart : Nonempty (Chart s a) := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (s.unwind_good a)
  let r := δ/2
  have hr : 0 < r := by unfold r; linarith
  let clip (y : ι → ℝ) (i : ι) := max (1-r) (min (1+r) (y i))
  have hc : Continuous clip := continuous_pi fun i =>
    continuous_const.max (continuous_const.min (continuous_apply i))
  have hmem (y : ι → ℝ) : clip y ∈ Metric.ball (fun _ => 1) δ := by
    refine Metric.mem_ball.mpr ((dist_pi_lt_iff hδ).mpr ?_)
    intro i
    rw [Real.dist_eq]
    have h1 : 1-r ≤ clip y i := le_max_left _ _
    have h2 : clip y i ≤ 1+r := max_le (by linarith) (min_le_left _ _)
    change |clip y i - 1| < δ
    apply abs_lt.mpr
    unfold r at *
    constructor <;> linarith
  have hw (y : ι → ℝ) := hh (hmem y)
  refine ⟨⟨r, hr, s.unwind a ∘ clip, continuous_iff_continuousAt.mpr
    (fun y => (hw y).1.comp hc.continuousAt), fun y => (hw y).2.1,
      fun y => (hw y).2.2.1, ?_⟩⟩
  intro y hclose he
  have hclip : clip y = y := by
    ext i
    have e := abs_le.mp (hclose i)
    unfold clip
    rw [min_eq_right (by linarith),max_eq_right (by linarith)]
  exact s.same_energy a he ((hw y).2.2.2.trans (congrArg (project a) hclip))
end Nodes

end TruthMines.PolynomialPegs
