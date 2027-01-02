module

public import TruthMines.Combinatorics.LongestCycles.Statement
import TruthMines.Combinatorics.LongestCycles.Proof.Counterexample

/-!
# Proofs for Voss's 1991 Conjecture on Longest Cycles (`k = 5` and All `k ≥ 5`)

This module proves the claims declared in `TruthMines.Combinatorics.LongestCycles.Statement`:
1. `vossConjectureAtFive_disproved`: refutes `VossConjectureAtFive` (`VossConjecture 5`) via
   `vossGraph 11 3 = K₁₁ ∨ 12 K₁,₃` (59 vertices, `r = 12`, `circumference = 44 < 45`, every
   cycle avoids a full `K₁,₃` of order `4 = 5 - 1`).
2. `vossConjectureFailsForAllKGeFive`: proves `∀ k ≥ 5, ¬ VossConjecture k` from
   `voss_conjecture_counterexample_all_ge_five` (covering all `r ≥ max (2 * k) 12`, arbitrary
   component-order thresholds `ℓ : ℕ`, and every cycle of `vossGraph (r - 1) (max 2 ℓ)`).
-/

namespace TruthMines.Combinatorics.LongestCycles

/-- Refutation of `VossConjectureAtFive` via `vossGraph 11 3` (`K₁₁ ∨ 12 K₁,₃`, 59 vertices,
`r = 12`, `circumference = 44 < 45`). -/
public theorem vossConjectureAtFive_disproved : Claim.vossConjectureAtFive_disproved := by
  intro hVoss
  obtain ⟨_, hconn, hdeg, hcirc, hlt, ⟨u, C, hC, hlen⟩, hnotDl⟩ :=
    voss_conjecture_counterexample_k5_59
  have h := hVoss (VossVert 11 3) (vossGraph 11 3) 12 (by omega) hconn (by omega) u C hC hlen
  rcases h with hDl | hge
  · exact hnotDl u C hC hDl
  · omega

/-- Uniform refutation of `VossConjecture k` for every `k ≥ 5`. -/
public theorem vossConjectureFailsForAllKGeFive : Claim.vossConjectureFailsForAllKGeFive := by
  intro k hk hVoss
  let r := max (2 * k) 12
  have hr2k : 2 * k ≤ r := le_max_left _ _
  have hr12 : 12 ≤ r := le_max_right _ _
  obtain ⟨hconn, hdeg, _, hlt, ⟨u, C, hC, hlen⟩, hnotDl⟩ :=
    voss_conjecture_counterexample_all_ge_five k r (k - 1) hk hr2k hr12
  have h := hVoss (VossVert (r - 1) (max 2 (k - 1))) (vossGraph (r - 1) (max 2 (k - 1)))
    r hr2k hconn (by omega) u C hC hlen
  rcases h with hDl | hge
  · exact hnotDl u C hC hDl
  · omega

end TruthMines.Combinatorics.LongestCycles
