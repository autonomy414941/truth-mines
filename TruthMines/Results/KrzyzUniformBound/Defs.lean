module

public import TruthMines.Results.KrzyzUniformBound.Statement

/-!
# Atomic Singular Inner Configuration Lemmas for the Uniform Krzyż Bound
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.KrzyzUniformBound

/-- `atomicPhase cfg` is `2π`-periodic. -/
lemma atomicPhase_periodic (cfg : AtomicConfig) :
    Function.Periodic (atomicPhase cfg) (2 * Real.pi) := by
  intro θ
  unfold atomicPhase
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have harg : (θ + 2 * Real.pi - cfg.angle j) / 2 = (θ - cfg.angle j) / 2 + Real.pi := by ring
  rw [harg, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]

end TruthMines.Results.KrzyzUniformBound
