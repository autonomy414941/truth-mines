module

public import TruthMines.Results.PerfectCompletenessQPCP.Statement.Defs

/-!
# Statements for Constant-Query Uniform Non-Adaptive Simulation of Perfect-Completeness Quantum PCPs

Defines `TruthMines.Results.PerfectCompletenessQPCP.Claim.uniform_adaptive_to_nonadaptive_perfect_completeness`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PerfectCompletenessQPCP

/-- **Constant-Query Uniform Non-Adaptive Simulation of Perfect-Completeness Adaptive Quantum PCPs**
(resolving the perfect-completeness adaptive-vs.-non-adaptive simulation question of Buhrman,
Helsen, and Weggemans, *Quantum* **9**, 1791 (2025), `arXiv:2403.04841v3`, Section 1.4, p. 9, in the
per-instance hardcoded-input `UnivGate` model `UniformAdaptiveQPCP1` / `UniformNonAdaptiveQPCP1`):

For every constant adaptive query count `q ≥ 1`, every soundness parameter `s ∈ [0, 1)`, every
target soundness `s' > 0`, and every bitstring promise problem `P : PromiseProblem (List Bool)`,
`UniformAdaptiveQPCP1 q (fun _ => s) P` is contained in
`UniformNonAdaptiveQPCP1 (amplificationRounds q s s' * q) (fun _ => s') P` — with zero-error
`UnivGate` synthesis, polynomial-time circuit generation via `FinStackTM2ComputableInPolyTime`,
explicit `Polynomial ℕ` register and gate bounds in `n = x.length`, exact perfect completeness
`c' = 1`, and untouched single-copy quantum witnesses (`outputWitnessState ξ = ξ`). -/
def Claim.uniform_adaptive_to_nonadaptive_perfect_completeness : Prop :=
  ∀ {q : ℕ}, 1 ≤ q → ∀ {s s' : ℝ}, 0 ≤ s → s < 1 → 0 < s' →
    ∀ {P : PromiseProblem (List Bool)},
      UniformAdaptiveQPCP1 q (fun _ => s) P →
      UniformNonAdaptiveQPCP1 (amplificationRounds q s s' * q) (fun _ => s') P

end TruthMines.Results.PerfectCompletenessQPCP
end
