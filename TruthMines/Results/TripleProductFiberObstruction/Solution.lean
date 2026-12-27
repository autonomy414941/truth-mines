/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement
import TruthMines.Results.TripleProductFiberObstruction.Attainment
import TruthMines.Results.TripleProductFiberObstruction.Existence
import TruthMines.Results.TripleProductFiberObstruction.ExactResponse
import TruthMines.Results.TripleProductFiberObstruction.Hankel
import TruthMines.Results.TripleProductFiberObstruction.InductionModel
import TruthMines.Results.TripleProductFiberObstruction.SuccessBounds

/-!
# Finite recovery from arbitrary families of zeta restrictions

The forward test and the two actual operations give a common response
on a whole circle, including singular points. Compare two realizations
of that response after eliminating their separate exceptional factors.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open Chart MeasureTheory

public theorem fiberRecovery : Claim.fiberRecovery := by
  refine ⟨inducing_exists,?_⟩
  intro D
  refine ⟨induction_model D,hankel_exists D,simultaneous D.root,probes_exist D,?_⟩
  intro W
  obtain ⟨T,ht⟩ := compact_test W
  refine ⟨T,ht,activity ht,?_⟩
  intro U Z ι _ _ _ _ μ ν _ hμ d hd slices k w β rule
  apply success_bounds hμ
  intro x s hx y hy
  have he : (fun i => zeta (d i) (slices i) (y,s)) =
      fun i => zeta (d i) (slices i) (x,s) := by
    funext i
    exact zeta_eq ht hμ (hd i) (slices i) x y s
  simp only [successes,Set.mem_ofPred_eq,twists] at hx hy
  rw [information_eq D x y s,he] at hy
  exact recovered hx hy

end TruthMines.Results.TripleProductFiberObstruction
