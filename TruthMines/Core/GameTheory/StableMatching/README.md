# Two-Sided Stable Matching and Shapley–Scarf Housing Markets

Unconditional, pure-MIT Lean 4.35.0 formalizations of the foundational theorems of
two-sided matching theory (with unacceptable partners) and indivisible-goods housing
markets on arbitrary finite agent sets:

1. **Gale–Shapley Existence, Optimality, and Pessimality** (Gale & Shapley 1962;
   McVitie & Wilson 1971)
2. **Blocking Lemma** (Gale & Sotomayor 1985; Hwang)
3. **Rural Hospitals / Lone Wolf Theorem** (McVitie & Wilson 1970; Gale & Sotomayor 1985;
   Roth 1986)
4. **Conway–Knuth Distributive Lattice Theorem & Opposition of Interests** (Knuth 1976;
   Blair 1984)
5. **Dubins–Freedman / Roth Group Strategy-Proofness of Deferred Acceptance**
   (Dubins & Freedman 1981; Roth 1982; Demange, Gale & Sotomayor 1987)
6. **Roth's Impossibility Theorem** (Roth 1982)
7. **Shapley–Scarf Strict-Core Existence, Roth–Postlewaite Uniqueness, and Strong Group
   Strategy-Proofness of Top Trading Cycles (TTC)** (Shapley & Scarf 1974;
   Roth & Postlewaite 1977; Roth 1982; Bird 1984)

## Modules and Main Declarations

| Declaration(s) | Module | Literature Locator | Summary |
| --- | --- | --- | --- |
| `Market`, `Matching`, `Matching.swap`, `Market.swap`, `Market.IndividuallyRational`, `Market.Blocks`, `Market.IsStable`, `isStable_swap_iff` | `Basic` | Gale & Shapley (1962); Roth & Sotomayor (1990), Ch. 2 | General two-sided matching markets with unacceptable partners (`LinearOrder (Option W)` / `LinearOrder (Option M)` where `none` is unmatched), partial bijections, stability, and role-reversal duality. |
| `Market.leW_of_leM_of_isStable`, `Market.leM_iff_leW_of_isStable` | `Basic` | Knuth (1976); Roth & Sotomayor (1990), Theorem 2.13 | Opposition of interests: for stable matchings `μ, ν`, `μ ≤_M ν ↔ ν ≤_W μ`. |
| `Market.AllAcceptable`, `forall_matchedM_or_forall_matchedW_of_isStable_of_allAcceptable`, `isPerfect_of_isStable_of_allAcceptable` | `Basic` | Gale & Shapley (1962); Roth & Sotomayor (1990), Ch. 2 | Complete marriage market specialization: when `|M| = |W|` and all pairs are mutually acceptable, every stable matching is perfect. |
| `bestOption`, `applicants`, `hold`, `daStep`, `daFinalAvail`, `daProposer`, `daReceiver` | `DeferredAcceptance` | Gale & Shapley (1962); Roth & Sotomayor (1990), Section 2.3 | Explicit synchronous Gale–Shapley Deferred Acceptance algorithms (proposer-proposing and receiver-proposing via `Market.swap`), terminating in at most `|M| · |W|` rounds. |
| `isStable_daProposer`, `exists_stable_matching`, `isStable_daReceiver` | `DeferredAcceptance` | Gale & Shapley (1962), Theorem 1; Roth & Sotomayor (1990), Theorem 2.8 | Gale–Shapley Existence Theorem: every finite two-sided market admits a stable matching. |
| `leM_daProposer`, `daProposer_leW`, `leW_daReceiver`, `daReceiver_leM` | `DeferredAcceptance` | Gale & Shapley (1962), Theorem 2; McVitie & Wilson (1971); Roth & Sotomayor (1990), Theorems 2.12–2.13 | Proposer-optimality and receiver-pessimality of `daProposer`, and dual receiver-optimality and proposer-pessimality of `daReceiver`. |
| `blocking_lemma` | `DeferredAcceptance` | Gale & Sotomayor (1985); Hwang; Roth & Sotomayor (1990), Lemma 3.5 | Blocking Lemma: for any individually rational `μ'` strictly preferred to `daProposer P` by a nonempty set `S` of proposers, some `(m, w)` with `m ∉ S` and `w ∈ μ'(S)` blocks `μ'`. |
| `matchedFinsetM_eq_of_isStable`, `matchedFinsetW_eq_of_isStable`, `toW_eq_none_iff_of_isStable`, `toM_eq_none_iff_of_isStable`, `matchedM_eq_of_isStable`, `matchedW_eq_of_isStable` | `DeferredAcceptance` | McVitie & Wilson (1970); Gale & Sotomayor (1985); Roth (1986); Roth & Sotomayor (1990), Theorem 2.22 | Rural Hospitals / Lone Wolf Theorem: the exact sets of matched proposers and matched receivers are identical across all stable matchings. |
| `joinMatching`, `meetMatching`, `isStable_joinMatching`, `isStable_meetMatching`, `StableMatching`, `DistribLattice (StableMatching P)`, `BoundedOrder (StableMatching P)`, `StableMatching.le_iff_leW` | `LatticeAndIncentives` | Knuth (1976/1997); Roth & Sotomayor (1990), Theorems 2.16 and 3.8 (cf. Blair 1984 for the converse representation) | Conway–Knuth Distributive Lattice Theorem: `StableMatching P` forms a bounded distributive lattice under `≤_M` with pointwise `max`/`min` operations, `⊤ = daProposer P`, and `⊥ = daReceiver P`. |
| `no_coalition_manipulation_stable`, `group_strategyProof_daProposer`, `strategyProof_daProposer` | `LatticeAndIncentives` | Dubins & Freedman (1981); Roth (1982); Demange–Gale–Sotomayor (1987); Roth & Sotomayor (1990), Theorem 4.10 | Group and individual strategy-proofness of proposer-proposing Deferred Acceptance for the proposing side. |
| `IsStableMechanism`, `IsStrategyProofM`, `IsStrategyProofW`, `roth_impossibility`, `roth_impossibility_fin2` | `LatticeAndIncentives` | Roth (1982), Theorem 3; Roth & Sotomayor (1990), Theorem 4.4 | Roth's Impossibility Theorem: no matching mechanism on finite markets with `|M| ≥ 2` and `|W| ≥ 2` is simultaneously stable and strategy-proof for both sides. |
| `HousingMarket`, `HousingMarket.WeaklyBlocks`, `HousingMarket.IsStrictCore`, `topChoice`, `cycleAgents`, `ttc` | `LatticeAndIncentives` | Shapley & Scarf (1974); Roth & Postlewaite (1977) | Shapley–Scarf housing markets with strict preferences and the explicit Top Trading Cycles (TTC) permutation mechanism. |
| `isStrictCore_ttc`, `unique_strictCore`, `existsUnique_strictCore` | `LatticeAndIncentives` | Roth & Postlewaite (1977), Theorem 2 (building on Shapley & Scarf 1974) | Strict-core existence and uniqueness under strict preferences: `ttc H` is the unique allocation in the strict core of `H`. |
| `ttc_eq_of_coalition_weak_improve`, `strong_group_strategyProof_ttc`, `group_strategyProof_ttc`, `strategyProof_ttc` | `LatticeAndIncentives` | Roth (1982); Bird (1984); Sandholtz & Tai (2024), Theorems 1–2 | Strong group strategy-proofness, coalition strategy-proofness, and individual strategy-proofness of Top Trading Cycles. |

## Mathlib v4.35.0 Reuse and Gap Notes

- **What Mathlib v4.35.0 provides and this package reuses directly**:
  - Order and lattice typeclasses (`LinearOrder`, `PartialOrder`, `DistribLattice`,
    `BoundedOrder`, `LinearOrder.lift'`) from `Mathlib.Order.Lattice` and
    `Mathlib.Order.BoundedOrder.Basic`.
  - Finite sets, extrema, bijective counting, and pigeonhole (`Finset.max'`,
    `Finset.card_bij`, `Finset.eq_of_subset_of_card_le`,
    `Fintype.exists_ne_map_eq_of_card_lt`) from `Mathlib.Data.Finset.Max`,
    `Mathlib.Data.Finset.Card`, and `Mathlib.Data.Fintype.Pigeonhole`.
  - Partial bijections (`PEquiv` / `≃.`) from `Mathlib.Basic.PEquiv` (`Matching M W := PEquiv M W`, reusing `PEquiv.ext`, `PEquiv.symm`, `PEquiv.symm_symm`, `PEquiv.inj`, and `⊥`).
  - Permutations (`Equiv.Perm`) from `Mathlib.GroupTheory.Perm.Basic`.
- **What is missing from Mathlib v4.35.0 and `TruthMines/Core/`**:
  - Mathlib v4.35.0 contains no two-sided stable matching theory (no Gale–Shapley
    Deferred Acceptance, blocking lemma, Rural Hospitals theorem, Conway–Knuth stable
    matching lattice, Dubins–Freedman/Roth strategy-proofness, Roth impossibility, or
    Shapley–Scarf housing markets and Top Trading Cycles).
  - Existing modules under `TruthMines/Core/GameTheory/` and `TruthMines/GameTheory/` cover
    unrelated areas with zero overlap (`AdditiveEFX/` for indivisible-goods fair division,
    `TruthMines/GameTheory/CooperativeGames/` for TU cooperative games, `NashEquilibrium/` for
    strategic-form games, and `ShapleyNetworkDesign.lean` for network-design potential games).
    Elsewhere in
    `TruthMines/Core/`, `TruthMines/Core/Combinatorics/BipartiteListColoring.lean`
    (`exists_stable_matching`) proves stable-matching existence only in the special case of
    shared-rank opposing preferences on bipartite multigraphs used for Galvin's theorem and
    does not subsume general two-sided preference profiles, Deferred Acceptance, the stable
    matching lattice, strategic incentives, or housing markets.

## License

All files in this package are released under the MIT license
(`SPDX-License-Identifier: MIT`), with zero Apache-2.0 `TruthMines/Core/` imports
(all external imports are standard Mathlib v4.35.0 modules).

## References

- D. Gale and L. S. Shapley, *College admissions and the stability of marriage*,
  Amer. Math. Monthly 69 (1962), 9–15.
- D. G. McVitie and L. B. Wilson, *Stable marriage assignment for unequal sets*,
  BIT 10 (1970), 295–309.
- D. G. McVitie and L. B. Wilson, *The stable marriage problem*,
  Comm. ACM 14 (1971), 486–490.
- L. Shapley and H. Scarf, *On cores and indivisibility*,
  J. Math. Econom. 1 (1974), 23–37.
- D. E. Knuth, *Mariages stables et leurs relations avec d'autres problèmes combinatoires*,
  Presses de l'Université de Montréal (1976); English edition: *Stable Marriage and Its
  Relation to Other Combinatorial Problems*, AMS CRM Proc. & Lecture Notes 10 (1997).
- A. E. Roth and A. Postlewaite, *Weak versus strong domination in a market with
  indivisible goods*, J. Math. Econom. 4 (1977), 131–137.
- L. E. Dubins and D. A. Freedman, *Machiavelli and the Gale–Shapley algorithm*,
  Amer. Math. Monthly 88 (1981), 485–494.
- A. E. Roth, *The economics of matching: stability and incentives*,
  Math. Oper. Res. 7 (1982), 617–628.
- A. E. Roth, *Incentive compatibility in a market with indivisible goods*,
  Econom. Lett. 9 (1982), 127–132.
- C. G. Bird, *Group incentive compatibility in a market with indivisible goods*,
  Econom. Lett. 14 (1984), 309–313.
- C. Blair, *Every finite distributive lattice is a set of stable matchings*,
  J. Combin. Theory Ser. A 37 (1984), 353–356.
- D. Gale and M. Sotomayor, *Some remarks on the stable matching problem*,
  Discrete Appl. Math. 11 (1985), 223–232.
- A. E. Roth, *On the allocation of residents to rural hospitals: a general property of
  two-sided matching markets*, Econometrica 54 (1986), 425–427.
- G. Demange, D. Gale, and M. Sotomayor, *A further note on the stable matching problem*,
  Discrete Appl. Math. 16 (1987), 217–222.
- A. E. Roth and M. A. O. Sotomayor, *Two-Sided Matching: A Study in Game-Theoretic
  Modeling and Analysis*, Econometric Society Monographs 18, Cambridge University Press
  (1990), Chapters 2–4.
- T. Sandholtz and A. Tai, *A short proof of Bird's theorem on the Top Trading Cycles
  mechanism*, Games and Economic Behavior 148 (2024), 489–495 (Theorems 1–2).
