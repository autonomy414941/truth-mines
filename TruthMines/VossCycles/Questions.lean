import TruthMines.Frontier
import TruthMines.VossCycles.Counterexample

/-!
# Named Questions and Frontier for Voss's 1991 Conjecture on Longest Cycles

This module registers Voss's 1991 conjecture on `D_{k-1}`-cycles and longest cycles in
`k`-connected graphs as stated in Section 7.2 of:
- Jie Ma, Bo Ning, and Ziyuan Zhao, *Longest cycles and Dirac-type results in highly connected
  graphs*, `arXiv:2606.03696v1` (indexed by OpenAlex as *International Mathematics Research
  Notices* 2026(21), `rnag249`, `doi:10.1093/imrn/rnag249`; only `arXiv:2606.03696v1` was read
  directly here), citing H.-J. Voss, *Cycles and Bridges in Graphs*, Kluwer Academic Publishers /
  VEB Deutscher Verlag der Wissenschaften, 1991, p. 151.

In Section 7.2 of `arXiv:2606.03696v1`, Ma–Ning–Zhao report that the conjecture was proved for
`2 ≤ k ≤ 4` (citing Voss 1991, p. 151) and prove a refutation for all `k ≥ 6` via
`K_{2k} ∨ (K_{1, 2k} ∪ 2k K₃)`, without mentioning `k = 5`. Note that their Introduction states
Jung's conjecture in terms of path order (`G - V(C)` contains a path on at least `k - 1` vertices)
and reports it verified for `k ≤ 6`; the star-based counterexamples below specifically refute the
component-order (`D_{k-1}`-cycle) wording stated in Section 7.2 of `arXiv:2606.03696v1`.

## Settled
1. `VossConjectureAtFive` (`VossConjecture 5`, **refuted**, `holds = false`): The exact statement
   of Voss's 1991 conjecture at `k = 5` is false, witnessed by `vossGraph 11 3 = K₁₁ ∨ 12 K₁,₃`
   (59 vertices, `IsKConnected G 5`, `minDegree = 12 ≥ 10`,
   `circumference = 44 < 45 = 5 * (12 - 5 + 2)`, every cycle avoids a full `K₁,₃` of order
   `4 = 5 - 1`).
2. `VossConjectureFailsForAllKGeFive` (`∀ k ≥ 5, ¬ VossConjecture k`, **proved**, `holds = true`):
   Uniform refutation of `VossConjecture k` for every `k ≥ 5`, proved as a corollary of
   `voss_conjecture_counterexample_all_ge_five` (which covers all `r ≥ max (2 * k) 12`, arbitrary
   component-order thresholds `ℓ : ℕ`, and every cycle of `vossGraph (r - 1) (max 2 ℓ)`).

## Open next question in the vein (formulated here)
- `VossConjectureAtFiveSmallR`: A boundary question formulated here (not an open problem stated in
  the literature): does Voss's conjecture at `k = 5` hold for the two small-degree values
  `r ∈ {10, 11}`, where `4 * (r - 1) ≥ 5 * (r - 3)`?
-/

set_option autoImplicit false

namespace TruthMines.VossCycles

open SimpleGraph

/-- **Voss's 1991 Conjecture for connectivity `k`** (Voss 1991, p. 151, as stated in Ma–Ning–Zhao
`arXiv:2606.03696v1`, Section 7.2): If `G` is a `k`-connected finite simple graph with
`δ(G) ≥ r ≥ 2k`, then every longest cycle `C` of `G` is either a `D_{k-1}`-cycle (every component
of `G - V(C)` has order `< k - 1`) or has length at least `k(r - k + 2)`. -/
def VossConjecture (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ), 2 * k ≤ r → IsKConnected G k → r ≤ G.minDegree →
    ∀ (u : V) (C : G.Walk u u), C.IsCycle → C.length = circumference G →
      IsDlCycle C (k - 1) ∨ k * (r - k + 2) ≤ C.length

/-! ## Settled questions -/

/-- **Voss's 1991 Conjecture at `k = 5`** (`VossConjecture 5`): If `G` is a `5`-connected finite
simple graph with `δ(G) ≥ r ≥ 10`, then every longest cycle `C` of `G` is either a `D₄`-cycle
(every component of `G - V(C)` has order `< 4`) or has length at least `5(r - 3)`. -/
@[open_question, search_keys "Voss conjecture" "Veldman" "D_4-cycle" "2606.03696" "longest cycle"]
def VossConjectureAtFive : Prop :=
  VossConjecture 5

/-- Refutation of `VossConjectureAtFive` via `vossGraph 11 3` (`K₁₁ ∨ 12 K₁,₃`, 59 vertices,
`r = 12`, `circumference = 44 < 45`). -/
theorem vossConjectureAtFive_disproved : ¬ VossConjectureAtFive := by
  intro hVoss
  obtain ⟨_, hconn, hdeg, hcirc, hlt, ⟨u, C, hC, hlen⟩, hnotDl⟩ :=
    voss_conjecture_counterexample_k5_59
  have h := hVoss (VossVert 11 3) (vossGraph 11 3) 12 (by omega) hconn (by omega) u C hC hlen
  rcases h with hDl | hge
  · exact hnotDl u C hC hDl
  · omega

/-- **Refutation of Voss's 1991 Conjecture for All `k ≥ 5`**: `VossConjecture k` is false for
every integer `k ≥ 5`. (See `voss_conjecture_counterexample_all_ge_five` in `Counterexample.lean`
for the stronger parametric statement covering all `r ≥ max (2 * k) 12`, arbitrary `D_ℓ`
thresholds `ℓ : ℕ`, and every cycle of `vossGraph (r - 1) (max 2 ℓ)`.) -/
@[open_question, search_keys "Voss conjecture" "Veldman" "D_4-cycle" "2606.03696" "longest cycle"]
def VossConjectureFailsForAllKGeFive : Prop :=
  ∀ k : ℕ, 5 ≤ k → ¬ VossConjecture k

theorem vossConjectureFailsForAllKGeFive_proved : VossConjectureFailsForAllKGeFive := by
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

/-! ## Open next question in the vein -/

/-- **Small-Degree Boundary of Voss's Conjecture at `k = 5`** (boundary question formulated here,
not an open problem stated in the literature): Does Voss's conjecture at `k = 5` hold when
`r ∈ {10, 11}`? On the family `K_{r-1} ∨ r K_{1, m}`, the circumference `4(r - 1)` equals
`40 = 5(11 - 3)` at `r = 11` and `36 > 35 = 5(10 - 3)` at `r = 10`, so any counterexample for
`r ∈ {10, 11}` (if one exists) requires a different structure. -/
@[open_question, search_keys "Voss conjecture" "Veldman" "D_4-cycle" "2606.03696" "longest cycle"]
def VossConjectureAtFiveSmallR : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ), (r = 10 ∨ r = 11) → IsKConnected G 5 → r ≤ G.minDegree →
    ∀ (u : V) (C : G.Walk u u), C.IsCycle → C.length = circumference G →
      IsDlCycle C 4 ∨ 5 * (r - 3) ≤ C.length

end TruthMines.VossCycles
