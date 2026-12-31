# Descriptive Determinacy and Infinite Games

This package provides a pure-MIT formalization of three classical cornerstones of descriptive set
theory and infinite two-player games:

1. **Infinite Games and the Gale–Stewart Determinacy Theorem** (`InfiniteGames.lean`):
   two-player perfect-information infinite games on an arbitrary move type `α` (equipped with the
   discrete topology on `α` and product topology `Pi.topologicalSpace` on `ℕ → α`, with no
   countability or nonemptiness hypothesis on `α`), including even-/odd-length history strategies
   (`StrategyI`, `StrategyII`), infinite plays (`play`), prefix consistency (`ConsistentI`,
   `ConsistentII`), mutual exclusivity (`not_both_winning`), subgame shifts and Player I / Player II
   duality, position-based subgames (`HasWinningStrategyIFrom`, `HasWinningStrategyIIFrom`), and
   the **Gale–Stewart Determinacy Theorem** (`gale_stewart_open`, `gale_stewart_closed`,
   `gale_stewart_of_isOpen_or_isClosed`, `gale_stewart_from_open`, `gale_stewart_from_closed`).
2. **Wolfe's Determinacy Theorem for $\Sigma^0_2$ ($F_\sigma$) and $\Pi^0_2$ ($G_\delta$) Games**
   (`SigmaTwoDeterminacy.lean`): Wolfe's open-escape forcing lemma (`wolfe_avoid_step`) and
   inductive stage-patching construction proving that every $F_\sigma$ ($\Sigma^0_2$) game
   `⋃ n : ℕ, F n` with closed `F n` (`wolfe_sigmaTwo_determinacy`) and every $G_\delta$ ($\Pi^0_2$)
   game `⋂ n : ℕ, U n` with open `U n` (`wolfe_piTwo_determinacy`, `wolfe_isGδ_determinacy`) is
   determined on `ℕ → α`, together with corollaries for differences of closed sets
   ($D_2(\Pi^0_1)$), locally closed sets, and countable unions thereof (covering all finite Boolean
   combinations of open and closed sets).
3. **The Banach–Mazur Game, Oxtoby's Theorems, Baire Spaces, and Determinacy of Baire-Measurable
   Sets** (`BanachMazur.lean`): the Banach–Mazur game (`BMOpen`, `IsBMChain`, `BMStrategyI`,
   `BMStrategyII`, `bmPlay`, `bmInter`) directly over Mathlib's `TopologicalSpace`, `IsMeagre`,
   `residual`, `BaireSpace`, `BaireMeasurableSet`, and `CompleteSpace`, proving:
   - **Oxtoby's Player-II Theorem** (`hasBMWinningII_iff_mem_residual`,
     `hasBMWinningII_iff_isMeagre_compl`): on *every* topological space `X` (no metrizability,
     countability, or Baire hypothesis), Player II has a winning strategy for `⋂ n, V n ⊆ A` iff
     `A ∈ residual X` (equivalently `IsMeagre Aᶜ`), proved via Zorn's Lemma maximal pairwise-disjoint
     families of open responses.
   - **Banach–Mazur Characterization of Baire Spaces** (`baireSpace_iff_not_hasBMWinningI_empty`,
     `hasBMWinningI_empty_iff_exists_isMeagre`): `BaireSpace X ↔ ¬ HasBMWinningI_Empty X`, proved
     by transferring a Player I empty-intersection strategy to a Player II strategy on the open
     subspace of Player I's opening move.
   - **Player-I Characterization and Determinacy of `BaireMeasurableSet`**
     (`hasBMWinningI_iff_exists_isMeagre_inter`, `isBMDetermined_of_baireMeasurableSet`,
     `isBMDetermined_of_measurableSet`): on any complete metric space `X`, Player I has a winning
     strategy for `∃ x ∈ ⋂ n, V n, x ∉ A` iff there exists a nonempty open set `U` with
     `IsMeagre (U ∩ A)`; consequently, every `BaireMeasurableSet` (and hence every Borel set) is
     determined in the Banach–Mazur game.

## Reuse and Gap in Mathlib v4.35.0 and `TruthMines/Core/`

This package builds directly on Mathlib v4.35.0 without duplicating existing infrastructure or
declaring global orphan instances:

- **Streams and list chains** (`Mathlib.Data.Stream.Defs`, `Mathlib.Data.Stream.Init`,
  `List.IsChain`): directly reuses `Stream'.take`, `Stream'.appendStream'`, `Stream'.drop`, and
  `List.IsChain` for finite play prefixes, concatenation, tail shifts, and legal Banach–Mazur
  chains.
- **Product and discrete topologies** (`Mathlib.Topology.Constructions`,
  `Mathlib.Topology.DiscreteQuotient`): directly reuses `Pi.topologicalSpace`, `DiscreteTopology`,
  `isOpen_pi_iff`, and `continuous_pi_iff` on `ℕ → α`.
- **$G_\delta$, residual, nowhere dense, and meager sets** (`Mathlib.Topology.GDelta.Basic`):
  directly reuses `IsGδ`, `isGδ_iff_eq_iInter_nat`, `residual`, `mem_residual_iff`,
  `residual_of_dense_open`, `IsNowhereDense`, `IsMeagre`,
  `isMeagre_iff_countable_union_isNowhereDense`, `isMeagre_iUnion`, and `IsMeagre.image_val`.
- **Baire spaces and Baire-measurable sets** (`Mathlib.Topology.Baire.Lemmas`,
  `Mathlib.Topology.Baire.BaireMeasurable`): directly reuses `BaireSpace`,
  `not_isMeagre_of_isOpen`, `BaireMeasurableSet`, `BaireMeasurableSet.residualEq_isOpen`, and
  `MeasurableSet.baireMeasurableSet`.
- **Complete metric spaces and Zorn's Lemma** (`Mathlib.Topology.MetricSpace.Basic`,
  `Mathlib.Topology.MetricSpace.Cauchy`, `Mathlib.Topology.UniformSpace.CompleteSeparated`,
  `Mathlib.Order.Zorn`): directly reuses `MetricSpace`, `CompleteSpace.complete`, `CauchySeq`,
  `Metric.ball`, `Metric.closedBall`, and `zorn_subset`.

Mathlib v4.35.0 and `TruthMines/Core/` do not contain infinite perfect-information games on
`ℕ → α`, Gale–Stewart open/closed determinacy, Wolfe's $\Sigma^0_2$/$\Pi^0_2$ determinacy theorem,
the Banach–Mazur game, Oxtoby's residual/Baire-space game characterizations, or Banach–Mazur
determinacy of Baire-measurable sets. (Note: `TruthMines/Results/Martin/` develops Martin's
Borel determinacy as a result-specific package, whereas this `Core/` package provides a
general-purpose foundation directly over Mathlib's `Pi.topologicalSpace`, `IsGδ`, `residual`,
`IsMeagre`, `BaireSpace`, and `BaireMeasurableSet`.)

## Modules and Main Declarations

| Module | Main declarations | Standard references |
|---|---|---|
| `InfiniteGames.lean` | `StrategyI`, `StrategyII`, `play`, `ConsistentI`, `ConsistentII`, `IsWinningStrategyI`, `IsWinningStrategyII`, `HasWinningStrategyI`, `HasWinningStrategyII`, `IsDetermined`, `not_both_winning`, `shiftSet`, `isDetermined_of_forall_shiftCompl`, `HasWinningStrategyIFrom`, `HasWinningStrategyIIFrom`, `IsDeterminedFrom`, `gale_stewart_open`, `gale_stewart_closed`, `gale_stewart_of_isOpen_or_isClosed`, `gale_stewart_from_open`, `gale_stewart_from_closed` | Gale & Stewart (1953); Kechris, GTM 156, §20.B, Thm. 20.1 |
| `SigmaTwoDeterminacy.lean` | `Avoids`, `wolfe_avoid_step`, `wolfe_sigmaTwo_determinacy`, `wolfe_piTwo_determinacy`, `wolfe_isGδ_determinacy`, `isOpen_eq_iUnion_isClopen`, `isDetermined_diff_of_isClosed`, `isDetermined_inter_of_isClosed_isOpen`, `isDetermined_union_of_isClosed_isOpen`, `isDetermined_isLocallyClosed`, `isDetermined_iUnion_isLocallyClosed` | Wolfe (1955) |
| `BanachMazur.lean` | `BMOpen`, `IsBMChain`, `BMStrategyI`, `BMStrategyII`, `bmPlay`, `bmInter`, `IsBMWinningI`, `IsBMWinningII`, `HasBMWinningI`, `HasBMWinningII`, `IsBMDetermined`, `not_both_bmWinning`, `HasBMWinningI_Empty`, `exists_maximal_disjoint_responses`, `hasBMWinningII_iff_mem_residual`, `hasBMWinningII_iff_isMeagre_compl`, `baireSpace_iff_forall_bmOpen_not_isMeagre`, `hasBMWinningI_empty_iff_exists_isMeagre`, `baireSpace_iff_not_hasBMWinningI_empty`, `exists_isMeagre_inter_of_hasBMWinningI`, `hasBMWinningI_of_exists_isMeagre_inter`, `hasBMWinningI_iff_exists_isMeagre_inter`, `isBMDetermined_of_baireMeasurableSet`, `isBMDetermined_of_measurableSet` | Oxtoby (1957), Thms. 1–2; Oxtoby, *Measure and Category*, Ch. 6; Kechris, GTM 156, §8.H, Thms. 8.11 & 8.33 |

## References

- D. Gale and F. M. Stewart, *Infinite games with perfect information*, in *Contributions to the
  Theory of Games*, Vol. II, Annals of Mathematics Studies **28**, Princeton University Press
  (1953), 245–266.
- P. Wolfe, *The strict determinateness of certain infinite games*, Pacific J. Math. **5** (1955),
  841–847.
- J. C. Oxtoby, *The Banach–Mazur game and Banach category theorem*, in *Contributions to the
  Theory of Games*, Vol. III, Annals of Mathematics Studies **39**, Princeton University Press
  (1957), 159–163.
- J. C. Oxtoby, *Measure and Category*, 2nd ed., Graduate Texts in Mathematics **2**, Springer,
  1980 (Chapter 6).
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer, 1995 (§8.H, Theorems 8.11 and 8.33; §20.B, Theorem 20.1).

## License

All Lean files in this directory carry `/- SPDX-License-Identifier: MIT -/` and are pure MIT files
with zero Apache-2.0 `TruthMines/Core/` imports: all external imports are standard Mathlib
modules.
