module

public import TruthMines.Results.MetricVoting.GroupScores.GridChecks
import TruthMines.Results.PPWEigenvalueSumConjecture3D.BrouwerFixedPoint5D
import TruthMines.Results.MetricVoting.GroupScores.Metric

/-!
# Group scores for unrestricted randomized metric distortion

This is the kernel-checked reduction. The univariate tables and their
computational proof are in `certificates/randomized-metric-distortion`.
`Tables.GridChecks` specifies the interpolation conventions and grid tests.
-/

@[expose] public section

namespace TruthMines.MetricVoting.GroupScores

open TruthMines.PPWEigenvalueSumConjecture3D
open scoped Classical

private theorem fixed_points (C : Type) [Fintype C] : CubeFP C := by
  intro G hc hb
  let e := Fintype.equivFin C
  let w (u : Fin (Fintype.card C) → ℝ) (i : C) := u (e i)
  let H (u : Fin (Fintype.card C) → ℝ) (j : Fin (Fintype.card C)) :=
    G (w u) (e.symm j)
  have cw : Continuous w := continuous_pi fun i => continuous_apply _
  have ch : Continuous H :=
    continuous_pi fun j => (continuous_apply (e.symm j)).comp (hc.comp cw)
  obtain ⟨u, _, hu⟩ := brouwer_fixed_point_box zero_lt_one ch (fun _ _ _ => hb _ _)
  refine ⟨w u, ?_⟩
  ext i
  simpa only [H, e.symm_apply_apply, w] using congrFun hu (e i)

/-- The witness obligations are precisely the grid tests and the upper
bound on L. All quantification over elections and metrics is in `Universal`. -/
theorem distortion (f : Tables) {m M : Mesh} {X H : ℝ → ℝ}
    (hf : f.GridChecks m M X H) (bound : f.L ≤ 0.562187113365) :
    Universal 2.12437422673 := by
  intro C V _ _ _ _ P hp
  obtain ⟨p, h⟩ := universal_of_checks hf.checks fixed_points C V P hp
  refine ⟨p, fun d hd a => (h d hd a).trans ?_⟩
  let _ : PseudoMetricSpace (V ⊕ C) := d
  exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => dist_nonneg)

end TruthMines.MetricVoting.GroupScores
